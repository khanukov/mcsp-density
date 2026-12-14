import MCSP.Direct.Limits

/-! End-to-end theorems. The random object is the uniform seed,
    including the multiplicity of every truth table it represents. -/
namespace Direct
open Filter Finset
open scoped Classical
noncomputable section

def samples (n S d : ℕ) : Seeds n S d → Word (2^n) :=
  if h : Window n S d then (source h).choose else fun _ _ => false

theorem supported (n S d : ℕ) (a : Seeds n S d) :
    samples n S d a ∈ yes (binaryAddress n) S := by
  unfold samples
  split
  · rename_i h
    exact (source h).choose_spec.1 a
  · refine mem_image.mpr ⟨(0 : Wire (2^n)),mem_biUnion.mpr
      ⟨init (binaryAddress n),reachable.mpr (Build.zero.pad (Nat.zero_le S)),by simp [init]⟩,?_⟩
    funext i
    simp [readBit]

def Tail (S : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    (∀ n a, samples n (S n) (n/c) a ∈ yes (binaryAddress n) (S n)) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) (A : ℕ),
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
      #{s | fast M ((2^n*S n)/(C*n)) (samples n (S n) (n/c) s)} * (2^n)^A ≤
        Fintype.card (Seeds n (S n) (n/c))

theorem tailFromGrowth {S : ℕ → ℕ} {μ : ℝ} (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    Tail S := by
  obtain ⟨c,hc,h⟩ := grow hp hu bounds
  refine ⟨c,hc,fun n => supported _ _ _,?_⟩
  intro Q Γ _ _ M A
  let g := Fintype.card Γ + 1
  have hg : 0 < g := by unfold g; omega
  have alpha : Fintype.card Γ ≤ 2^g :=
    (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have win : ∀ᶠ n in atTop, Window n (S n) (n/c) := h.mono fun _ a => a.1
  refine ⟨denominator (2*c) g A,by unfold denominator scale; positivity,?_⟩
  filter_upwards [h,eventualLarge win hg A,eventually_ge_atTop (Fintype.card Q)]
    with n hn large q
  intro sound
  have law : Spread (samples n (S n) (n/c)) (Few (2^n.log2) (order n (S n) (n/c)))
      (Fintype.card (Seeds n (S n) (n/c))) := by
    rw [samples,dif_pos hn.1]
    exact (source hn.1).choose_spec.2
  exact fastTail hn.1 law M (q.trans Nat.lt_two_pow_self.le) hg alpha large hn.2 sound

/-- For all fixed 0 < μ < 1, on the same YES distribution for all machines
    and exponents, short acceptance has probability at most N^(-A). -/
theorem distributional {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) : Tail (dyadic μ) :=
  tailFromGrowth hp hu (bracket hp)

theorem roundedDistributional {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) : Tail (threshold μ) :=
  tailFromGrowth hp hu (roundedBracket hp)

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem hard {S : ℕ → ℕ} (M : Machine Q Γ) (h : Tail S) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (S n)) →
      ∃ y ∈ yes (binaryAddress n) (S n), accepts M y ∧
        ∀ t a, Run M y t a → 2^n*S n < C*n*t := by
  obtain ⟨c,_,hx,p⟩ := h
  obtain ⟨C,hC,q⟩ := p M 1
  refine ⟨C,hC,?_⟩
  filter_upwards [q,eventually_gt_atTop 0] with n tail hn
  intro correct
  obtain ⟨y,h₁,h₂,h₃⟩ := witness M hn (show 0 < 1 by decide) correct (hx n)
    (tail fun y => (correct y).mp)
  refine ⟨y,h₁,h₂,?_⟩
  intro t a r
  rw [Nat.mul_comm (C*n)]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (h₃ t a r)

/-- A YES table on which every accepting path takes Ω(NS/log₂ N) steps.
    The only premise on the algorithm is exact recognition at that length. -/
theorem mcsp (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊)) →
      ∃ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊), accepts M y ∧
        ∀ t a, Run M y t a → 2^n * 2^⌊μ*n⌋₊ < C*n*t :=
  hard M (distributional hp hu)

theorem roundedMCSP (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (threshold μ n)) →
      ∃ y ∈ yes (binaryAddress n) (threshold μ n), accepts M y ∧
        ∀ t a, Run M y t a → 2^n * threshold μ n < C*n*t :=
  hard M (roundedDistributional hp hu)
end
end Direct
