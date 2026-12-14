import MCSP.Direct.Bound
import MCSP.Direct.Asymptotic
namespace Direct
open Filter Finset
open scoped Classical
noncomputable section

def dyadic (μ : ℝ) (n : ℕ) : ℕ := 2^⌊μ*n⌋₊

theorem bracket {μ : ℝ} (hp : 0 < μ) (n : ℕ) :
    ((2 : ℝ)^μ)^n ≤ 2 * (dyadic μ n : ℝ) ∧ (dyadic μ n : ℝ) ≤ ((2 : ℝ)^μ)^n := by
  rw [← Real.rpow_mul_natCast (by norm_num)]
  simp only [dyadic,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.lt_floor_add_one (μ*n)).le
    rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one,mul_comm _ (2:ℝ)] at h
    exact h
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact Nat.floor_le (by positivity)

theorem roundedBracket {μ : ℝ} (hp : 0 < μ) (n : ℕ) :
    ((2 : ℝ)^μ)^n ≤ 2 * (threshold μ n : ℝ) ∧
    (threshold μ n : ℝ) ≤ ((2 : ℝ)^μ)^n := by
  have h : 1 ≤ ((2:ℝ)^μ)^n := one_le_pow₀ (Real.one_lt_rpow (by norm_num) hp).le
  unfold threshold
  rw [Real.rpow_mul_natCast (by norm_num)]
  have f : 1 ≤ ⌊((2:ℝ)^μ)^n⌋₊ := Nat.le_floor (by simpa using h)
  have f' : (1 : ℝ) ≤ ↑⌊((2:ℝ)^μ)^n⌋₊ := by exact_mod_cast f
  exact ⟨by linarith only [Nat.lt_floor_add_one (((2:ℝ)^μ)^n),f'],Nat.floor_le (by positivity)⟩

theorem grow {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop, Window n (S n) (n/c) ∧ n ≤ (2*c)*(n/c) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/μ)
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  have cp : 0 < c := by exact_mod_cast pc
  have cμ : (1:ℝ)/c < μ := (one_div_lt pc hp).mpr hc
  have h : 1 < (2:ℝ)^μ := Real.one_lt_rpow (by norm_num) hp
  have g : 1 < (2:ℝ)/(2:ℝ)^μ := by
    rw [one_lt_div (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hu
  have b : 1 < (2:ℝ)^μ/(2:ℝ)^((1:ℝ)/c) := by
    rw [one_lt_div (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) cμ
  refine ⟨c,cp,?_⟩
  filter_upwards [eventually_ge_atTop c,dominates 128 4 h,dominates 128 3 b,dominates 64 1 g]
    with n hn lo mid hi
  have dp : 0 < n/c := (Nat.le_div_iff_mul_le cp).mpr (by simpa)
  have np := cp.trans_le hn
  obtain ⟨lb,ub⟩ := bounds n
  norm_num only [Nat.cast_ofNat] at lo mid hi
  refine ⟨⟨dp,Nat.div_le_self _ _,?_,?_,?_⟩,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*n^3)).mpr
    have e : (n : ℝ)*(64*n^3) ≤ S n := by linarith only [lb,lo]
    exact_mod_cast e
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*n^3)).mpr
    have ex : ((n/c : ℕ) : ℝ) ≤ 1/(c:ℝ)*n := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pc]
      exact_mod_cast Nat.div_mul_le_self n c
    have y := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ex
    rw [Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num)] at y
    rw [div_pow,le_div_iff₀ (by positivity)] at mid
    have e : (2:ℝ)^(n/c)*(64*n^3) ≤ S n := by
      linarith only [lb,mid,mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 128*n^3)]
    exact_mod_cast e
  · rw [div_pow,pow_one,le_div_iff₀ (by positivity)] at hi
    have z := (mul_le_mul_of_nonneg_left ub (show 0 ≤ (64 : ℝ)*n by positivity)).trans hi
    exact_mod_cast z
  · linarith only [Nat.lt_div_mul_add (a := n) cp,Nat.le_mul_of_pos_left c dp]

theorem eventualLarge {S d : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, Window n (S n) (d n)) {g : ℕ} (hg : 0 < g) (A : ℕ) :
    ∀ᶠ n in atTop, scale A ≤ reps n (S n) (d n) g := by
  filter_upwards [h,eventually_ge_atTop (scale A * (64*g))] with n hd hn
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*g)).mpr
  exact (hn.trans hd.many).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd.hn hd.positive))

end
end Direct
