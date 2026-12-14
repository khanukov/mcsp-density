import MCSP.Direct.LoadedFull
import MCSP.Direct.Rational
import MCSP.Direct.ScanMachine

namespace Direct.Loaded
open Filter Finset
open scoped Classical
noncomputable section
variable {S : ℕ → ℕ} {μ : ℝ} {c : ℕ}

/-- The exponent is real and uniform in the machine. The dependence on
the finite control occurs only in the time constant. -/
theorem probability (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    (hc : 2/μ < (c : ℝ)) {Q Γ : Type} [Fintype Q] (M : TM Q Γ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
      (↑(#{a | fast M (2^n*n*S n/C) (Orbit.samples n (S n) (n/c) a)}) : ℝ) /
        Fintype.card (Orbit.Seed n (S n) (n/c)) ≤
          (2:ℝ)^(-((n:ℝ)*S n/(2*loss (2*c)))) := by
  obtain ⟨C,hC,h⟩ := fromGrowth hp hu bounds hc M
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  have cp : 0 < c := by exact_mod_cast pc
  have bp : 0 < loss (2*c) := by unfold loss; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Orbit.growthAt hp hu bounds hc] with n p hn
  intro sound
  let L := bitsPerCore n (S n) (n/c)
  have e : (n:ℝ)*S n/(2*loss (2*c)) ≤ (((L+1)/2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have z : n*S n ≤ loss (2*c)*L := (coreScale hn.1 hn.2).1
    have m : L ≤ 2*((L+1)/2) := by omega
    exact_mod_cast (show n*S n ≤ ((L+1)/2)*(2*loss (2*c)) by
      linarith only [z,Nat.mul_le_mul_left (loss (2*c)) m])
  have pos : 0 < Fintype.card (Orbit.Seed n (S n) (n/c)) := Fintype.card_pos
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg e))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div,
    div_le_div_iff₀ (by exact_mod_cast pos) (by positivity),one_mul]
  exact_mod_cast p sound

end
end Direct.Loaded
