import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

namespace MCSP
open Finset
open scoped Classical
variable {I K : Type} [Field K]

/-- Walsh cancellation on a weighted support. A row is the actual vector
    of signs, so different seeds with the same output do not add dimension. -/
theorem rao (Y : Finset (I → K)) (wt : ↥Y → K)
    (unit : ∀ x : ↥Y, ∀ i, x.val i * x.val i = 1)
    (total : ∑ x, wt x = 1) (r : ℕ)
    (balanced : ∀ s : Finset I, s.Nonempty → s.card ≤ 2*r →
      ∑ x : ↥Y, wt x * (∏ i ∈ s, x.val i) = 0)
    (family : Finset (Finset I)) (small : ∀ s ∈ family, s.card ≤ r) :
    family.card ≤ Y.card := by
  classical
  let χ : ↥family → ↥Y → K := fun s x => ∏ i ∈ s.val, x.val i
  have sq : ∀ s : Finset I, ∀ x : ↥Y, (∏ i ∈ s, x.val i) * (∏ i ∈ s, x.val i) = 1 := by
    intro s x
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => unit x i
  have orth : ∀ s t : ↥family,
      ∑ x : ↥Y, wt x * (χ s x * χ t x) = if s = t then 1 else 0 := by
    intro s t
    by_cases eq : s = t
    · subst t
      simp only [χ, sq, mul_one, if_true, total]
    rw [if_neg eq]
    let u := (s.val \ t.val) ∪ (t.val \ s.val)
    have ne : u.Nonempty := by
      by_contra hn
      have hu := not_nonempty_iff_eq_empty.mp hn
      simp only [u, union_eq_empty, sdiff_eq_empty_iff_subset] at hu
      exact eq (Subtype.ext (Subset.antisymm hu.1 hu.2))
    have sz : u.card ≤ 2*r := by
      refine (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add ((card_le_card sdiff_subset).trans (small _ s.property))
        ((card_le_card sdiff_subset).trans (small _ t.property))
    have dis : Disjoint (s.val \ t.val) (t.val \ s.val) := by
      exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    refine (sum_congr rfl ?_).trans (balanced u ne sz)
    intro x _
    change wt x * ((∏ i ∈ s.val, x.val i) * (∏ i ∈ t.val, x.val i)) = _
    rw [← prod_inter_mul_prod_diff s.val t.val, ← prod_inter_mul_prod_diff t.val s.val,
        inter_comm t.val s.val, prod_union dis, mul_mul_mul_comm, sq, one_mul]
  have li : LinearIndependent K χ := by
    rw [Fintype.linearIndependent_iff]
    intro g zero t
    calc
      g t = ∑ s, g s * (∑ x, wt x * (χ s x * χ t x)) := by
        simp only [orth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      _ = ∑ x, wt x * ((∑ s, g s • χ s) x * χ t x) := by
        simp only [sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro s _
        ring
      _ = 0 := by rw [zero]; simp
  simpa only [Module.finrank_pi, Fintype.card_coe] using li.fintype_card_le_finrank

theorem rao_choose [Fintype I] (Y : Finset (I → K)) (wt : ↥Y → K)
    (unit : ∀ x : ↥Y, ∀ i, x.val i * x.val i = 1)
    (total : ∑ x, wt x = 1) (r : ℕ)
    (balanced : ∀ s : Finset I, s.Nonempty → s.card ≤ 2*r →
      ∑ x : ↥Y, wt x * (∏ i ∈ s, x.val i) = 0) :
    (Fintype.card I).choose r ≤ Y.card := by
  classical
  have h := rao Y wt unit total r balanced (univ.powersetCard r)
    fun _ hs => (mem_powersetCard.mp hs).2.le
  rwa [card_powersetCard, card_univ] at h
end MCSP
