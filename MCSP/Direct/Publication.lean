import MCSP.Direct.Tolerant
import MCSP.Direct.LoadedProbability

namespace Direct.Gap
open Finset Filter
open scoped Classical
noncomputable section
variable {S : ℕ → ℕ} {μ : ℝ} {c : ℕ}

theorem Result.probability (h : Result S c) (g : ℕ) (hg : 0 < g) (A : ℝ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ),
      Fintype.card Q ≤ 2^n → Fintype.card Γ ≤ 2^g →
      (∀ y, fast M (2^n*S n/C+2^n) y → y ∈ outer n) →
      ∀ e : Finset (Fin (2^n)),
      (↑(#{a | fast M (2^n*S n/C) (flip e (Orbit.samples n (S n) (n/c) a))}) : ℝ) /
        Fintype.card (Orbit.Seed n (S n) (n/c)) ≤ ((2:ℝ)^n)^(-A) := by
  obtain ⟨j,hj⟩ := exists_nat_gt A
  obtain ⟨C,hC,p⟩ := h g j hg
  refine ⟨C,hC,?_⟩
  filter_upwards [p] with n hn
  intro Q Γ _ _ M q a b e
  have pos : 0 < Fintype.card (Orbit.Seed n (S n) (n/c)) := Fintype.card_pos
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) (neg_le_neg hj.le))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div,
    div_le_div_iff₀ (by exact_mod_cast pos) (by positivity),one_mul]
  exact_mod_cast (hn.2.2 M q a b e).2

theorem simultaneous {Q Γ P Δ : Type} [Fintype Q] [Fintype Γ] [Fintype P]
    (M : Machine Q Γ) (D : Loaded.TM P Δ)
    (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    (hc : 2/μ < (c : ℝ)) :
    ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (S n)) →
      (∀ y, Loaded.accepts D y ↔ y ∈ yes (binaryAddress n) (S n)) →
      ∃ a : Orbit.Seed n (S n) (n/c), let y := Orbit.samples n (S n) (n/c) a
        y ∈ yes (binaryAddress n) (S n) ∧ accepts M y ∧ Loaded.accepts D y ∧
        (∀ t p, Run M y t p → 2^n*S n < C*t) ∧
        (∀ t p, Loaded.run D y t p → 2^n*n*S n < K*t) := by
  let g := Fintype.card Γ + 1
  have pg : 0 < g := Nat.succ_pos _
  obtain ⟨C,hC,b⟩ := result hp hu bounds hc g 1 pg
  obtain ⟨K,hK,d⟩ := Loaded.fromGrowth hp hu bounds hc D
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [b,d,Orbit.growthAt hp hu bounds hc,eventually_ge_atTop (Fintype.card Q),
    eventually_ge_atTop 2] with n p q h big hn
  intro mOk dOk
  let Z := Orbit.Seed n (S n) (n/c)
  let X := Orbit.samples n (S n) (n/c)
  let U := univ.filter (fun a : Z => fast M (2^n*S n/C) (X a))
  let V := univ.filter (fun a : Z => Loaded.fast D (2^n*n*S n/K) (X a))
  have ms (y) (e : fast M (2^n*S n/C+2^n) y) : y ∈ outer n := by
    refine (mem_close _).mpr ⟨y,mono p.1 ((mOk _).mp e.accepts),?_⟩
    simp [errors]
  have smallU : U.card * 4 ≤ Fintype.card Z := by
    have r := (p.2.2 M (big.trans Nat.lt_two_pow_self.le)
      ((Nat.le_succ _).trans Nat.lt_two_pow_self.le) ms ∅).2
    have fe (x : Word (2^n)) : flip ∅ x = x := by funext i; simp [flip]
    simp only [fe,pow_one] at r
    exact (Nat.mul_le_mul_left U.card (show 2^2 ≤ 2^n from Nat.pow_le_pow_right
      (by decide) hn)).trans r
  have smallV : V.card * 2 ≤ Fintype.card Z := by
    have pos : 0 < Loaded.bitsPerCore n (S n) (n/c) := by
      have := h.1.heightPos
      have := h.1.positive
      unfold Loaded.bitsPerCore Orbit.length
      positivity
    apply le_trans _ (q fun y => (dOk y).mp)
    apply Nat.mul_le_mul_left
    exact Nat.one_lt_two_pow (by omega)
  have proper : (U ∪ V).card < Fintype.card Z := by
    have := card_union_le U V
    have : 0 < Fintype.card Z := Fintype.card_pos
    omega
  obtain ⟨a,ha⟩ : ∃ a, a ∉ U ∪ V := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ] at proper
    exact lt_irrefl _ proper
  have y := Orbit.supported n (S n) (n/c) a
  refine ⟨a,y,(mOk _).mpr y,(dOk _).mpr y,?_,?_⟩
  · intro t l r
    rw [mul_comm C,← Nat.div_lt_iff_lt_mul hC]
    exact lt_of_not_ge fun le => ha (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t,le,l,r⟩))
  · intro t l r
    rw [mul_comm K,← Nat.div_lt_iff_lt_mul hK]
    exact lt_of_not_ge fun le => ha (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t,le,l,r⟩))

/-- The two models use the same sampler parameter. Both statements and
both choices of S require only the numerical range of μ and c. -/
theorem publication (hp : 0 < μ) (hu : μ < 1) (hc : 2/μ < (c : ℝ)) :
    (Density (dyadic μ) c ∧ Result (dyadic μ) c ∧ Hard (dyadic μ) ∧
      Loaded.Tail (dyadic μ) c) ∧
    (Density (threshold μ) c ∧ Result (threshold μ) c ∧ Hard (threshold μ) ∧
      Loaded.Tail (threshold μ) c) := by
  obtain ⟨d,t⟩ := both hp hu hc
  exact ⟨⟨density hp hu (bracket hp) hc,d,d.hard,Loaded.tail hp hu hc⟩,
         ⟨density hp hu (roundedBracket hp) hc,t,t.hard,Loaded.roundedTail hp hu hc⟩⟩

end
end Direct.Gap
