import MCSP.Direct.Bridge

namespace Direct
open Finset Filter
open scoped Classical
noncomputable section

theorem growLarge {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop, Large n (S n) (n/c) ∧ n ≤ (2*c)*(n/c) := by
  have hp' : 0 < μ/2 := by linarith
  have b : 1 < (2:ℝ)^μ/(2:ℝ)^(μ/2) := by
    rw [one_lt_div (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨_,_,full⟩ := grow hp hu bounds
  obtain ⟨c,hc,small⟩ := grow hp' (by linarith) (bracket hp')
  refine ⟨c,hc,?_⟩
  filter_upwards [full,small,dominates 128 1 b] with n hf hs gap
  let m := dyadic (μ/2) n
  have hn := hs.1.hn
  have low := (bounds n).1
  have ub : (m : ℝ) ≤ ((2:ℝ)^(μ/2))^n := (bracket hp' n).2
  norm_num only [Nat.cast_ofNat,pow_one] at gap
  rw [div_pow,le_div_iff₀ (by positivity)] at gap
  have mass : n*m ≤ S n/64 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    have e : (n:ℝ)*m*64 ≤ S n := by
      linarith only [gap,low,mul_le_mul_of_nonneg_left ub (by positivity : (0:ℝ) ≤ 128*n)]
    exact_mod_cast e
  have rows : n*rowsAt n m ≤ rowsAt n (S n/64) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*n^3)).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)).trans mass
  have e := (Nat.le_mul_of_pos_left (rowsAt n m) hn).trans rows
  have sp : 64*n*(S n/64) ≤ 2^n :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans hf.1.sparse
  refine ⟨⟨⟨hs.1.positive,hs.1.width,hs.1.many.trans e,hs.1.lookup.trans e,sp⟩,
    ?_,(Nat.mul_le_mul_left _ hs.1.lookup).trans rows,hf.1.sparse⟩,hs.2⟩
  rw [sq]
  exact (Nat.mul_le_mul_left _ hs.1.many).trans rows

def ScaledTail (S f t : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    (∀ n a, bigSamples n (S n) (n/c) (t n) a ∈ yes (binaryAddress n) (S n)) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) (A : ℕ),
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
      #{s | fast M ((2^n*S n)/(C*f n)) (bigSamples n (S n) (n/c) (t n) s)} * (2^n)^A ≤
        Fintype.card (BigSeed n (S n) (n/c) (t n))

theorem scaled {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S f t : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    (r : ∀ᶠ n in atTop, FastRank n (t n) ∧ n ≤ f n * t n) :
    ScaledTail S f t := by
  obtain ⟨c,hc,h⟩ := growLarge hp hu bounds
  refine ⟨c,hc,fun n => bigSupported _ _ _ _,?_⟩
  intro Q Γ _ _ M A
  let g := Fintype.card Γ + 1
  have hg : 0 < g := by unfold g; omega
  have alpha : Fintype.card Γ ≤ 2^g := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have win : ∀ᶠ n in atTop, Window n (S n/64) (n/c) := h.mono fun _ a => a.1.toWindow
  refine ⟨128*denominator (2*c) g A,by unfold denominator scale; positivity,?_⟩
  filter_upwards [h,eventualLarge win hg A,eventually_ge_atTop (Fintype.card Q),r]
    with n hn large q hr
  exact fun sound => rankTail hn.1 hr.1 M (q.trans Nat.lt_two_pow_self.le) hg alpha
    large hn.2 hr.2 sound

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem scaledHard {S f t : ℕ → ℕ} (M : Machine Q Γ) (h : ScaledTail S f t)
    (pos : ∀ᶠ n in atTop, 0 < f n) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (S n)) →
      ∃ y ∈ yes (binaryAddress n) (S n), accepts M y ∧
        ∀ l a, Run M y l a → 2^n*S n < C*f n*l := by
  obtain ⟨c,_,hx,p⟩ := h
  obtain ⟨C,hC,q⟩ := p M 1
  refine ⟨C,hC,?_⟩
  filter_upwards [q,eventually_gt_atTop 0,pos] with n tail hn fp
  intro correct
  obtain ⟨y,h₁,h₂,h₃⟩ := witness M hn (show 0 < 1 by decide) correct (hx n)
    (tail fun y => (correct y).mp)
  refine ⟨y,h₁,h₂,?_⟩
  intro l a r
  rw [Nat.mul_comm (C*f n)]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (h₃ l a r)

/-- The external mathematical input for the strongest rate. This is a
    proposition, only used as an explicit hypothesis of the following results. -/
def LinearRank : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ D ≤ 68*n, Nonempty (Decomp (GaloisField 2 n) D)

theorem fast_of_rank (hr : LinearRank) :
    ∀ᶠ n : ℕ in atTop, FastRank n n ∧ n ≤ 1*n := by
  filter_upwards [hr,eventually_gt_atTop 0] with n h hn
  obtain ⟨D,hd,e⟩ := h
  exact ⟨⟨hn,le_rfl,D,by simpa only [sq,mul_assoc] using Nat.mul_le_mul_right n hd,e⟩,by simp⟩

theorem strongTail (hr : LinearRank) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ScaledTail (dyadic μ) (fun _ => 1) id :=
  scaled hp hu (bracket hp) (fast_of_rank hr)

theorem strongMCSP (hr : LinearRank) (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊)) →
      ∃ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊), accepts M y ∧
        ∀ l a, Run M y l a → 2^n * 2^⌊μ*n⌋₊ < C*l := by
  simpa only [mul_one,dyadic] using scaledHard M (strongTail hr hp hu) (Eventually.of_forall
    (fun _ => Nat.zero_lt_one))
end
end Direct
