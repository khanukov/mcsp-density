import MCSP.Direct.OrbitRate

/-! End-to-end full-rate lower bounds, using only the Frobenius construction.
Neither the rank-based compiler nor its assumptions are imported. -/
namespace Direct
open Filter Finset
open scoped Classical
noncomputable section

theorem Orbit.growthAt {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    {c : ℕ} (hc : 2/μ < (c : ℝ)) :
    ∀ᶠ n in atTop, Ready n (S n) (n/c) ∧ n ≤ (2*c)*(n/c) := by
  obtain ⟨_,_,sparse⟩ := grow hp hu bounds
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  have cp : 0 < c := by exact_mod_cast pc
  have cμ : (2:ℝ)/c < μ := (div_lt_iff₀ pc).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp hc)
  have b : 1 < (2:ℝ)^μ/(2:ℝ)^((2:ℝ)/c) := by
    rw [one_lt_div (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) cμ
  filter_upwards [eventually_ge_atTop c,dominates 49152 6 b,sparse] with n hn mid sp
  let d := n/c
  have dp : 0 < d := (Nat.le_div_iff_mul_le cp).mpr (by simpa)
  have dn : d ≤ n := Nat.div_le_self _ _
  have np := cp.trans_le hn
  refine ⟨⟨dp,dn,?_,sp.1.sparse⟩,?_⟩
  · have ex : ((2*d : ℕ) : ℝ) ≤ 2/(c:ℝ)*n := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pc]
      exact_mod_cast (show 2*d*c ≤ 2*n by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    have y := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ex
    rw [Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num),pow_mul,
      show (2:ℝ)^2 = 4 by norm_num] at y
    rw [div_pow,le_div_iff₀ (by positivity)] at mid
    norm_num only [Nat.cast_ofNat] at mid
    have e : (4:ℝ)^d*(24576*n^6) ≤ S n := by
      linarith only [(bounds n).1,mid,mul_le_mul_of_nonneg_left y
        (by positivity : (0:ℝ) ≤ 49152*n^6)]
    have en : (4:ℕ)^d*(24576*n^6) ≤ S n := by exact_mod_cast e
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4096*n^3)).mpr
    apply le_trans _ en
    have st := (strideHigh dp).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left dn 3))
    have many : 0 < n^3*4^d := by positivity
    change (stride d * 4^d + 3) * (4096*n^3) ≤ _
    linarith only [Nat.mul_le_mul_right (4^d*n^3) st,Nat.mul_le_mul_right (n^3) many]
  · change 0 < n/c at dp
    linarith only [Nat.lt_div_mul_add (a := n) cp,Nat.le_mul_of_pos_left c dp]

theorem Orbit.growth {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop, Ready n (S n) (n/c) ∧ n ≤ (2*c)*(n/c) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (2/μ)
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  exact ⟨c,by exact_mod_cast pc,growthAt hp hu bounds hc⟩

/-- Uniform seeds counted with multiplicity. One fixed sampler works for
all machines and all polynomial tail exponents. -/
def FullTail (S : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    (∀ n a, Orbit.samples n (S n) (n/c) a ∈ yes (binaryAddress n) (S n)) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) (A : ℕ),
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
      #{s | fast M (2^n*S n/C) (Orbit.samples n (S n) (n/c) s)} * (2^n)^A ≤
        Fintype.card (Orbit.Seed n (S n) (n/c))

theorem fullFromGrowth {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    FullTail S := by
  obtain ⟨c,hc,h⟩ := Orbit.growth hp hu bounds
  refine ⟨c,hc,fun n => Orbit.supported _ _ _,?_⟩
  intro Q Γ _ _ M A
  let g := Fintype.card Γ + 1
  have hg : 0 < g := by unfold g; omega
  have alpha : Fintype.card Γ ≤ 2^g := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  refine ⟨Orbit.den (2*c) g A,by unfold Orbit.den scale; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (Fintype.card Q),eventually_ge_atTop (scale A*(64*g)*c)]
    with n hn q num
  have many : scale A ≤ Orbit.length n (S n) (n/c) / (64*g) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*g)).mpr
    exact ((Nat.le_div_iff_mul_le hc).mpr num).trans
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hn.1.heightPos))
  exact Orbit.finiteTail hn.1 hn.2 M (q.trans Nat.lt_two_pow_self.le) hg alpha many

theorem fullTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) : FullTail (dyadic μ) :=
  fullFromGrowth hp hu (bracket hp)

theorem fullRoundedTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) : FullTail (threshold μ) :=
  fullFromGrowth hp hu (roundedBracket hp)

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem fullHard {S : ℕ → ℕ} (M : Machine Q Γ) (h : FullTail S) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (S n)) →
      ∃ y ∈ yes (binaryAddress n) (S n), accepts M y ∧
        ∀ l a, Run M y l a → 2^n*S n < C*l := by
  obtain ⟨c,_,hx,p⟩ := h
  obtain ⟨C,hC,q⟩ := p M 1
  refine ⟨C,hC,?_⟩
  filter_upwards [q,eventually_gt_atTop 0] with n tail hn
  intro correct
  obtain ⟨y,h₁,h₂,h₃⟩ := witness M hn (show 0 < 1 by decide) correct (hx n)
    (tail fun y => (correct y).mp)
  refine ⟨y,h₁,h₂,?_⟩
  intro l a r
  rw [Nat.mul_comm C]
  exact (Nat.div_lt_iff_lt_mul hC).mp (h₃ l a r)

/-- The full Ω(NS) bound. Only the range of μ and exact recognition enter. -/
theorem fullMCSP (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊)) →
      ∃ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊), accepts M y ∧
        ∀ l a, Run M y l a → 2^n * 2^⌊μ*n⌋₊ < C*l :=
  fullHard M (fullTail hp hu)

theorem fullRoundedMCSP (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (threshold μ n)) →
      ∃ y ∈ yes (binaryAddress n) (threshold μ n), accepts M y ∧
        ∀ l a, Run M y l a → 2^n * threshold μ n < C*l :=
  fullHard M (fullRoundedTail hp hu)

end
end Direct
