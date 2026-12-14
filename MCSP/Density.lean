import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact integer counting. One global record type, including the run times.
    There is no union bound over the time horizon. -/
namespace MCSP
open Finset
open scoped Classical

variable {Ω W R : Type} [Fintype Ω] {V : R → Type}

/-- Count a rectangle by choosing one accepted preimage per tuple. -/
theorem rectangle (A : Finset W) (pieces : Finset R)
    (π : ∀ r, W → V r) (vals : ∀ r, Finset (V r))
    (replay : ∀ v : (r : ↥pieces) → ↥(vals r),
      ∃ z ∈ A, ∀ r : ↥pieces, π r z = (v r).val) :
    ∏ r ∈ pieces, (vals r).card ≤ A.card := by
  classical
  let T := (r : ↥pieces) → ↥(vals r)
  have h : ∀ v : T, ∃ z : ↥A, ∀ r : ↥pieces, π r z.val = (v r).val := by
    intro v
    obtain ⟨z, hz, hv⟩ := replay v
    exact ⟨⟨z,hz⟩, hv⟩
  let f : T → ↥A := fun v => (h v).choose
  have inj : Function.Injective f := by
    intro v u he
    funext r
    apply Subtype.ext
    calc
      _ = π r (f v).val := ((h v).choose_spec r).symm
      _ = π r (f u).val := by rw [he]
      _ = _ := (h u).choose_spec r
  have hh := Fintype.card_le_of_injective f inj
  rw [← prod_coe_sort pieces (fun r => (vals r).card)]
  simpa only [T, Fintype.card_pi, Fintype.card_coe] using hh

variable [Fintype R]

/-- Padded disjoint binary code cylinders give integer Kraft. -/
theorem kraft (len : R → ℕ) (d : ℕ)
    (code : (Σ r, Fin (2 ^ (d - len r))) ↪ Fin (2 ^ d)) :
    ∑ r, 2 ^ (d - len r) ≤ (2 : ℕ) ^ d := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_le_of_injective code code.injective

/-- A coordinate fiber bound suffices also when the seed map has collisions. -/
theorem projection_count {U : Type} (f : Ω → U) (D : Finset Ω)
    (S : Finset U) (b : ℕ)
    (sub : ∀ i ∈ D, f i ∈ S)
    (fair : ∀ y, (univ.filter (fun i => f i = y)).card * 2 ^ b ≤ Fintype.card Ω) :
    D.card * 2 ^ b ≤ S.card * Fintype.card Ω := by
  classical
  have h : D ⊆ S.biUnion (fun y => univ.filter (fun i => f i = y)) := by
    intro i hi
    exact mem_biUnion.mpr ⟨f i, sub i hi, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum fun y _ => fair y).trans (by simp)

/-- A small union of records cannot cover all fast seeds. -/
theorem good_seed (D : Finset Ω) (uses : Ω → Finset R)
    (freq : R → Finset Ω) (active : ∀ i ∈ D, ∀ r ∈ uses i, i ∈ freq r)
    (len : R → ℕ) (d t : ℕ) (bound : ∀ r, len r ≤ d)
    (hc : ∑ r, 2 ^ (d - len r) ≤ (2 : ℕ) ^ d)
    (mass : Fintype.card Ω < D.card * 2 ^ t) :
    ∃ i ∈ D, ∀ r ∈ uses i, Fintype.card Ω ≤ (freq r).card * 2 ^ (len r + t) := by
  classical
  let B := univ.filter (fun r => (freq r).card * 2 ^ (len r + t) < Fintype.card Ω)
  by_contra! hn
  have hsub : D ⊆ B.biUnion freq := by
    intro i hi
    obtain ⟨r, hr, low⟩ := hn i hi
    exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, low⟩, active i hi r hr⟩
  have hb : ∀ r ∈ B, (freq r).card * (2 ^ t * 2 ^ d) ≤
      Fintype.card Ω * 2 ^ (d - len r) := by
    intro r hr
    have small := (mem_filter.mp hr).2.le
    refine le_trans ?_ (Nat.mul_le_mul_right (2 ^ (d - len r)) small)
    rw [Nat.mul_assoc, ← pow_add, ← pow_add, show len r + t + (d - len r) = t + d by
        have := bound r; omega]
  have key := (Nat.mul_le_mul_right (2 ^ t * 2 ^ d)
    ((card_le_card hsub).trans card_biUnion_le))
  rw [sum_mul] at key
  have hh := key.trans (sum_le_sum hb)
  rw [← mul_sum, ← Nat.mul_assoc] at hh
  have hk := (sum_le_sum_of_subset (subset_univ B) (f := fun r => (2:ℕ) ^ (d - len r))).trans hc
  exact (Nat.not_le_of_lt mass) (Nat.le_of_mul_le_mul_right
    (hh.trans (Nat.mul_le_mul_left _ hk)) (by positivity))

/-- General certificate density theorem. No assumption about a product count. -/
theorem density (X : Ω → W) (A : Finset W) (D : Finset Ω)
    (uses : Ω → Finset R) (π : ∀ r, W → V r) (vals : ∀ r, Finset (V r))
    (bits len : R → ℕ) (d t N K : ℕ)
    (bound : ∀ r, len r ≤ d)
    (hc : ∑ r, 2 ^ (d - len r) ≤ (2 : ℕ) ^ d)
    (fair : ∀ r y, (univ.filter (fun i => π r (X i) = y)).card * 2 ^ bits r ≤ Fintype.card Ω)
    (localOK : ∀ i ∈ D, ∀ r ∈ uses i, π r (X i) ∈ vals r)
    (replay : ∀ i ∈ D, ∀ v : (r : ↥(uses i)) → ↥(vals r),
      ∃ z ∈ A, ∀ r : ↥(uses i), π r z = (v r).val)
    (cover : ∀ i ∈ D, N ≤ ∑ r ∈ uses i, bits r)
    (cost : ∀ i ∈ D, (∑ r ∈ uses i, (len r + t)) ≤ K)
    (mass : Fintype.card Ω < D.card * 2 ^ t) :
    2 ^ N ≤ A.card * 2 ^ K := by
  classical
  let F := fun r => D.filter (fun i => r ∈ uses i)
  obtain ⟨i, hi, good⟩ := good_seed D uses F
    (fun _ hi _ hr => mem_filter.mpr ⟨hi, hr⟩) len d t bound hc mass
  have pp : ∀ r ∈ uses i, 2 ^ bits r ≤ (vals r).card * 2 ^ (len r + t) := by
    intro r hr
    have h := projection_count (fun j => π r (X j)) (F r) (vals r) (bits r)
      (fun j hj => localOK j (mem_filter.mp hj).1 r (mem_filter.mp hj).2) (fair r)
    have pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨i⟩
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ 2 ^ bits r * ((F r).card * 2 ^ (len r + t)) := Nat.mul_le_mul_left _ (good r hr)
      _ = (F r).card * 2 ^ bits r * 2 ^ (len r + t) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have p := prod_le_prod (s := uses i) (fun _ _ => Nat.zero_le _) pp
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum] at p
  exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (cover i hi)).trans
    (p.trans (Nat.mul_le_mul (rectangle A (uses i) π vals (replay i hi))
       (Nat.pow_le_pow_right (by decide) (cost i hi))))

end MCSP
