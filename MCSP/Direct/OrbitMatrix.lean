import MCSP.Direct.Orbit

/-! Evaluation by a single binary matrix and a short field inner product.
The matrix is allowed to depend on all coefficients of the polynomial. -/
namespace Direct
namespace Orbit
open Finset
open scoped Classical
noncomputable section

variable {N n d v : ℕ} {F : Type} [CommRing F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {s : Store N} {x : Fin N → F}

def inputs (d : ℕ) (z : F) (i : Fin (cols d)) := z ^ base d i

/-- Each monomial contributes to just one row. All its iterated squarings
are part of a binary linear map, never evaluated by separate gates. -/
theorem factor [ExpChar F 2] (hd : 0 < d) (wide : stride d * 4^d + 3 ≤ v)
    (a : Fin (v*d^3) → F) :
    ∃ L : Row v → (Fin (cols d) → F) →ₗ[Bit] F,
      ∀ z : F, (∑ e, a e * z ^ e.val) = ∑ j, L j (inputs d z) * z ^ shift d j := by
  choose row col t rep using fun e : Fin (v*d^3) => cover hd wide e.isLt
  let G := fun e : Fin (v*d^3) => iterateFrobenius F 2 (2*t e)
  let linRow := fun j : Row v => fun X : Fin (cols d) → F =>
    ∑ e, if row e = j then a e * G e (X (col e)) else 0
  let L : Row v → (Fin (cols d) → F) →ₗ[Bit] F := fun j => {
    toFun := linRow j
    map_add' := by
      intro X Y
      simp only [linRow,Pi.add_apply,map_add,mul_add,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      split <;> simp
    map_smul' := by
      intro c X
      rcases binary c with rfl|rfl <;> simp [linRow] }
  refine ⟨L,?_⟩
  intro z
  change _ = ∑ j, linRow j (inputs d z) * z ^ shift d j
  unfold linRow
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single (row e)]
  · rw [if_pos rfl,rep e,pow_add,pow_mul]
    simp only [G,inputs,iterateFrobenius_def,pow_mul 2 2,show (2:ℕ)^2 = 4 by decide,mul_assoc]
  · intro j _ ne
    rw [if_neg (Ne.symm ne),zero_mul]
  · simp

theorem expand (B : Basis (Fin n) Bit F) (X : Fin (cols d) → F) :
    X = ∑ p : Fin (4*d) × Fin n, ∑ l : Fin d,
      B.coord p.2 (X (finProdFinEquiv (p.1,l))) •
      (Pi.single (finProdFinEquiv (p.1,l)) (B p.2) : Fin (cols d) → F) := by
  rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  let f := fun i : Fin (cols d) => ∑ j, B.coord j (X i) •
    (Pi.single i (B j) : Fin (cols d) → F)
  change X = ∑ i : Fin (4*d), ∑ l : Fin d, f (finProdFinEquiv (i,l))
  rw [← Fintype.sum_prod_type' (fun i l => f (finProdFinEquiv (i,l))),
    Equiv.sum_comp]
  funext i
  rw [sum_apply]
  change X i = ∑ c : Fin (cols d), f c i
  rw [sum_eq_single i]
  · simp only [f,sum_apply,Pi.smul_apply,Pi.single_eq_same,Basis.coord_apply,B.sum_repr]
  · intro j _ ne
    simp [f,sum_apply,Pi.single_eq_of_ne (Ne.symm ne)]
  · simp

def matrixCost (n d v : ℕ) :=
  ((4*d*n)*2^d)*(4*d)+(4*v*n)*(4*(4*d*n))

theorem matrix (L : Row v → (Fin (cols d) → F) →ₗ[Bit] F)
    (z : (0 : Wire N) ∈ s) (hx : ∀ i, Has B s (fun a => inputs d (x a) i)) :
    ∃ t, Build s (matrixCost n d v) t ∧
      ∀ j, Has B t (fun a => L j (inputs d (x a))) := by
  let Y := fun p : Fin (4*d) × Fin n => fun l : Fin d => fun a =>
    B.coord p.2 (inputs d (x a) (finProdFinEquiv (p.1,l)))
  let C := fun q : Row v × Fin n => fun p : Fin (4*d) × Fin n => fun l : Fin d =>
    B.coord q.2 (L q.1 (Pi.single (finProdFinEquiv (p.1,l)) (B p.2)))
  obtain ⟨t,b,h⟩ := tabulate Y C z (fun p l => hx _ _)
  simp only [Row,Fintype.card_prod,Fintype.card_fin] at b
  refine ⟨t,b,?_⟩
  intro j r
  have eq : coordWire B (fun a => L j (inputs d (x a))) r =
      ∑ p, lin (Y p) (C (j,r) p) := by
    funext a
    change B.coord r (L j (inputs d (x a))) = _
    conv_lhs => rw [expand B (inputs d (x a))]
    simp only [map_sum,map_smul,smul_eq_mul,Y,C,lin,sum_apply]
  rw [eq]
  exact h _
end
end Orbit
end Direct
