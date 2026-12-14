import MCSP.Direct.Full

namespace Direct
open Filter Finset
open scoped Classical
noncomputable section

/-- The normalized version of the acceptance tail for any real exponent. -/
theorem FullTail.probability {S : ℕ → ℕ} (h : FullTail S) :
    ∃ c : ℕ, 0 < c ∧
    (∀ n a, Orbit.samples n (S n) (n/c) a ∈ yes (binaryAddress n) (S n)) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) (A : ℝ),
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
      (↑(#{s | fast M (2^n*S n/C) (Orbit.samples n (S n) (n/c) s)}) : ℝ) /
        Fintype.card (Orbit.Seed n (S n) (n/c)) ≤ ((2:ℝ)^n)^(-A) := by
  obtain ⟨c,hc,hx,tail⟩ := h
  refine ⟨c,hc,hx,?_⟩
  intro Q Γ _ _ M A
  obtain ⟨j,hj⟩ := exists_nat_gt A
  obtain ⟨C,hC,e⟩ := tail M j
  refine ⟨C,hC,?_⟩
  filter_upwards [e] with n p
  intro sound
  have pos : 0 < Fintype.card (Orbit.Seed n (S n) (n/c)) := Fintype.card_pos
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) (neg_le_neg hj.le))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div,
    div_le_div_iff₀ (by exact_mod_cast pos) (by positivity),one_mul]
  exact_mod_cast p sound

/-- The number of fully independent aligned blocks is a fixed positive
fraction of the gate budget. The circuit is constructed for every seed. -/
theorem fullSource {S : ℕ → ℕ} {μ : ℝ} (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop,
      S n ≤ 8192*(2*c)^3*Orbit.length n (S n) (n/c) ∧
      Orbit.length n (S n) (n/c) ≤ S n ∧
      (∀ a, Orbit.samples n (S n) (n/c) a ∈ yes (binaryAddress n) (S n)) ∧
      Spread (Orbit.samples n (S n) (n/c))
        (Few (2^n.log2) (Orbit.length n (S n) (n/c)))
        (Fintype.card (Orbit.Seed n (S n) (n/c))) := by
  obtain ⟨c,hc,h⟩ := Orbit.growth hp hu bounds
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1.mass hn.2,hn.1.le,Orbit.supported _ _ _,?_⟩
  rw [Orbit.samples,dif_pos hn.1]
  exact (Orbit.source hn.1).choose_spec.2.1

end
end Direct
