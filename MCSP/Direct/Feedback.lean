import MCSP.Direct.Full
import Mathlib.RingTheory.AdjoinRoot

/-! A binary polynomial verifier. The feedback vector can be arbitrary,
even the zero vector. Soundness follows by running the circuit construction
over a monic quotient algebra. No test for irreducibility is needed. -/
namespace Direct.Checker
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n k t s d : ℕ}
abbrev V (n : ℕ) := Fin n → Bit

def shift : {n : ℕ} → V n → V n → V n
  | 0, _, _ => 0
  | n+1, r, z => (Fin.cons (α := fun _ => Bit) 0 (fun j => z j.castSucc)) +
      z (Fin.last n) • r

def madd (r x : V n) : {t : ℕ} → V t → V n
  | 0, _ => 0
  | _+1, y => y 0 • x + shift r (madd r x (fun j => y j.succ))

def horner (r x : V n) : {k : ℕ} → (Fin k → V n) → V n
  | 0, _ => 0
  | _+1, a => a 0 + madd r x (horner r x (fun j => a j.succ))

def output (h : 2^n.log2 ≤ n) (r : V n) (a : Fin k → V n) : Word (2^n) :=
  fun i => readBit (horner r (bits n (i.val / 2^n.log2)) a (slot h i))

variable {F : Type} [CommRing F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {g : F} {r : V n}

theorem feedback (hg : ∀ i, B i = g^i.val) (hr : B.equivFun.symm r = g^n) (z : V n) :
    B.equivFun.symm (shift r z) = B.equivFun.symm z * g := by
  cases n with
  | zero => simp [shift,Basis.equivFun_symm_apply]
  | succ n =>
    rw [shift,map_add,map_smul,hr,Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,
      Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => z i • B i),add_mul,sum_mul]
    simp only [Fin.cons_zero,zero_smul,zero_add,Fin.cons_succ,hg,Fin.val_succ,
      Fin.val_last,smul_mul_assoc,pow_succ]
    rfl

theorem maddValue (hg : ∀ i, B i = g^i.val) (hr : B.equivFun.symm r = g^n)
    (x : V n) (y : V t) :
    B.equivFun.symm (madd r x y) = B.equivFun.symm x * ∑ i, y i • g^i.val := by
  induction t with
  | zero => simp [madd]
  | succ t ih =>
    rw [madd,map_add,map_smul,feedback hg hr,ih,Fin.sum_univ_succ,mul_add,mul_sum,
      sum_mul,mul_sum]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_smul_comm,mul_one,
      smul_mul_assoc,mul_assoc]

theorem value (hg : ∀ i, B i = g^i.val) (hr : B.equivFun.symm r = g^n)
    (x : V n) (a : Fin k → V n) :
    B.equivFun.symm (horner r x a) = ∑ i, B.equivFun.symm (a i) * (B.equivFun.symm x)^i.val := by
  induction k with
  | zero => simp [horner]
  | succ k ih =>
    have e (z : V n) : (∑ i, z i • g^i.val) = B.equivFun.symm z := by
      simp only [Basis.equivFun_symm_apply,hg]
    rw [horner,map_add,maddValue hg hr,e,ih,Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem block (hg : ∀ i, B i = g^i.val) (hr : B.equivFun.symm r = g^n)
    (h : 2^n.log2 ≤ n) (a : Fin k → V n) :
    output h r a = blockTable B h (fun i => B.equivFun.symm (a i)) := by
  funext i
  have e := value hg hr (bits n (i.val / 2^n.log2)) a
  rw [LinearEquiv.symm_apply_eq] at e
  unfold output
  rw [e]
  rfl

def modulus (r : V n) : Bit[X] := X^n - ∑ i, C (r i) * X^i.val

theorem quotient (r : V n) :
    ∃ (B : Basis (Fin n) Bit (AdjoinRoot (modulus r))) (g : AdjoinRoot (modulus r)),
      (∀ i, B i = g^i.val) ∧ B.equivFun.symm r = g^n := by
  have mon : (modulus r).Monic := monic_X_pow_sub (degree_sum_fin_lt r)
  have deg : (modulus r).degree = (n : WithBot ℕ) :=
    (degree_sub_eq_left_of_degree_lt ((degree_sum_fin_lt r).trans_eq (degree_X_pow n).symm)).trans
      (degree_X_pow n)
  let pb := AdjoinRoot.powerBasis' mon
  have dim : pb.dim = n := natDegree_eq_of_degree_eq_some deg
  let B := pb.basis.reindex (finCongr dim)
  let g := AdjoinRoot.root (modulus r)
  have hg (i : Fin n) : B i = g ^ i.val := by
    rw [show B = _ from rfl,Basis.reindex_apply,pb.basis_eq_pow]
    rfl
  refine ⟨B,g,hg,?_⟩
  have root : aeval g (modulus r) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [Basis.equivFun_symm_apply]
  conv_lhs => arg 2; ext; rw [hg,Algebra.smul_def]
  change aeval g (X^n - ∑ i, C (r i) * X^i.val) = 0 at root
  simp only [map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C] at root
  exact (sub_eq_zero.mp root).symm

/-- Even a reducible modulus is safe on the verifier branch. -/
theorem sound (h : Orbit.Ready n s d) (r : V n) (a : Fin (Orbit.length n s d) → V n) :
    output (Nat.log2_self_le (h.positive.trans_le h.width).ne') r a ∈ yes (binaryAddress n) s := by
  obtain ⟨B,g,hg,hr⟩ := quotient r
  haveI : Nonempty (Fin n) := ⟨⟨0,h.positive.trans_le h.width⟩⟩
  haveI : Nontrivial (AdjoinRoot (modulus r)) := B.equivFun.symm.injective.nontrivial
  haveI : CharP (AdjoinRoot (modulus r)) 2 := charP_of_injective_algebraMap' Bit _ 2
  rw [block hg hr]
  exact Orbit.small hg h.positive h.width h.wide (Nat.mul_div_le _ _) _

theorem complete (h : Orbit.Ready n s d) :
    ∃ (r : V n) (enc : GaloisField 2 n ≃ V n), ∀ a : Orbit.Seed n s d,
      output (Nat.log2_self_le (h.positive.trans_le h.width).ne') r (fun i => enc (a i)) =
        Orbit.samples n s d a := by
  obtain ⟨B,g,hg,hx⟩ := (Orbit.source h).choose_spec.2.2
  refine ⟨B.equivFun (g^n),B.equivFun.toEquiv,?_⟩
  intro a
  rw [block hg (B.equivFun.symm_apply_apply _),Orbit.samples,dif_pos h,hx]
  simp only [LinearEquiv.coe_toEquiv,LinearEquiv.symm_apply_apply]

end
end Direct.Checker
