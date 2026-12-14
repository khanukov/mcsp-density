import MCSP.Direct.Source

namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {N n m b L : ℕ} {Q : Type} [Fintype Q]

theorem description_bound (hn : 0 < n) (hm : 0 < m) (size : n+m+2 ≤ 2^n) :
    descriptions n m ≤ 2^(6*n*m) := by
  let r := n+m+2
  have e : 1+3*r^2 ≤ 2^(4*n) := by
    have sr := Nat.pow_le_pow_left size 2
    have h₁ : 1+3*r^2 ≤ 4*r^2 := by
      have hp : 0 < r^2 := by unfold r; positivity
      omega
    apply h₁.trans
    have two : 4 ≤ 2^(2*n) := by
      exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2*n by omega)
    apply (Nat.mul_le_mul two sr).trans
    rw [← pow_mul,← pow_add]
    exact le_of_eq (by congr 1; omega)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left e m) size).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [Nat.le_mul_of_pos_right n hm,Nat.zero_le n]

end
end Direct
