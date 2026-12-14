import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Uniform polynomial coefficients give exactly independent blocks.
    The proof counts fibers, even if the full truth table map is not injective. -/
namespace MCSP
open Finset Polynomial
open scoped Classical

theorem equal_fibers {G B : Type} [AddCommGroup G] [AddCommGroup B]
    [Fintype G] [Fintype B] (f : G → B) (add : ∀ x y, f (x + y) = f x + f y)
    (surj : Function.Surjective f) (y : B) :
    (univ.filter (fun x => f x = y)).card * Fintype.card B = Fintype.card G := by
  classical
  have one : ∀ z, (univ.filter (fun x => f x = z)).card =
      (univ.filter (fun x => f x = y)).card := by
    intro z
    obtain ⟨u,hu⟩ := surj (y - z)
    let e : {x // f x = z} ≃ {x // f x = y} := {
      toFun := fun x => ⟨x.val + u, by rw [add, hu, x.property, add_sub_cancel]⟩
      invFun := fun x => ⟨x.val - u, by
        have h := add (x.val - u) u
        rw [sub_add_cancel, x.property, hu] at h
        exact add_right_cancel (h.symm.trans (add_sub_cancel z y).symm)⟩
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have h := sum_fiberwise (univ : Finset G) f (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h
  rw [← h, Nat.mul_comm]
  exact (sum_const_nat (s := (univ : Finset B)) (fun z _ => one z)).symm

variable {F B I : Type} [Field F] [AddCommGroup B]

noncomputable def blocks (k : ℕ) (nodes : I → F) (out : F →+ B)
    (seed : Fin k → F) (i : I) : B :=
  out (eval (nodes i) ((degreeLTEquiv F k).symm seed).val)

theorem block_surjective [Fintype I] (k : ℕ) (nodes : I → F) (out : F →+ B)
    (inj : Function.Injective nodes) (onto : Function.Surjective out)
    (size : Fintype.card I ≤ k) : Function.Surjective (blocks k nodes out) := by
  classical
  intro y
  let lift := fun i => (onto (y i)).choose
  have hi : Set.InjOn nodes ↑(univ : Finset I) := inj.injOn
  let p : ↥(degreeLT F k) := ⟨Lagrange.interpolate univ nodes lift, by
    rw [mem_degreeLT]
    exact (Lagrange.degree_interpolate_lt lift hi).trans_le
      (by rw [card_univ]; exact_mod_cast size)⟩
  refine ⟨degreeLTEquiv F k p, ?_⟩
  funext i
  unfold blocks
  rw [LinearEquiv.symm_apply_apply]
  change out (eval _ (Lagrange.interpolate _ _ lift)) = _
  rw [Lagrange.eval_interpolate_at_node lift hi (mem_univ i)]
  exact (onto (y i)).choose_spec

theorem block_fair [Fintype I] [Fintype B] [Fintype F] (k m : ℕ)
    (nodes : I → F) (out : F →+ B) (inj : Function.Injective nodes)
    (onto : Function.Surjective out) (size : Fintype.card I ≤ k)
    (alphabet : Fintype.card B = 2 ^ m) (y : I → B) :
    (univ.filter (fun x => blocks k nodes out x = y)).card *
      2 ^ (m * Fintype.card I) = Fintype.card (Fin k → F) := by
  classical
  have add : ∀ x y, blocks k nodes out (x + y) =
      blocks k nodes out x + blocks k nodes out y := by
    intro x y
    funext i
    simp [blocks, map_add]
  have h := equal_fibers _ add (block_surjective k nodes out inj onto size) y
  rw [Fintype.card_fun, alphabet, ← pow_mul] at h
  convert h using 2
  congr 2

/-- Low address bits choose an output coordinate by twisting the SECOND
    power table. Here K is the ground field, F its extension. -/
theorem twisted_tensor {K : Type} [Field K] [Algebra K F]
    {J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (a : I → J → F) (U : I → F) (V : J → F) (e : F)
    (L R : T → F → K) (c : T → F)
    (rank : ∀ x y, x * y = ∑ t, (L t x * R t y) • c t)
    (out : F →ₗ[K] K) :
    out (e * ∑ i, ∑ j, a i j * U i * V j) =
      ∑ t, ∑ i, ∑ j, L t (U i) * R t (e * V j) * out (a i j * c t) := by
  simp only [Finset.mul_sum, map_sum]
  calc
    _ = ∑ i, ∑ j, ∑ t, L t (U i) * R t (e * V j) * out (a i j * c t) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show e * (a i j * U i * V j) = a i j * (U i * (e * V j)) by ring,
        rank (U i) (e * V j), Finset.mul_sum, map_sum]
      apply sum_congr rfl
      intro t _
      rw [mul_smul_comm, map_smul, smul_eq_mul]
    _ = _ := by
      rw [sum_comm (γ := T)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

end MCSP
