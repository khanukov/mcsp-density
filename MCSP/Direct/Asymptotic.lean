import MCSP.Direct.Main
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Direct
open Filter
noncomputable section

def threshold (μ : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ)^(μ*n)⌋₊

theorem dominates (c k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, (c : ℝ) * (n : ℝ)^k ≤ a^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k ha).const_mul (c : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  change (c : ℝ) * ((n : ℝ)^k / a^n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (by linarith : 0 < a) _),one_mul] at hn
  exact hn.le

end
end Direct
