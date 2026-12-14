import MCSP.Direct.Address
import MCSP.Direct.Matrix

namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {n l u v d : ℕ} {F : Type} [CommRing F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F} {s : Store (2^n)}

def check (n j : ℕ) (I : Finset (Fin l)) : Wire (2^n) :=
  fun i => if ∀ a ∈ I, bits l i.val a = bits l j a then 1 else 0

theorem checkBuild (le : init (binaryAddress n) ⊆ s) (hl : l ≤ n) (j : ℕ)
    (I : Finset (Fin l)) : ∃ t, Build s (I.card*2) t ∧ check n j I ∈ t := by
  induction I using Finset.induction_on with
  | empty =>
    have h : check n j (∅ : Finset (Fin l)) = 1 := by funext i; simp [check]
    rw [h,card_empty,zero_mul]
    exact ⟨_,.zero,le (by simp [init])⟩
  | @insert a I ha ih =>
    obtain ⟨t,b,c⟩ := ih
    let x : Wire (2^n) := fun i => bits l i.val a
    let f : Wire (2^n) := fun i => if x i = bits l j a then 1 else 0
    have hx : x ∈ t := b.sub (le (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨⟨a.val,lt_of_lt_of_le a.isLt hl⟩,mem_univ _,rfl⟩))))
    have one : ∃ w, Build t 1 w ∧ f ∈ w := by
      rcases binary (bits l j a) with e|e
      · have eq : f = gate 2 x x := by
          funext i
          rcases binary (x i) with z|z <;> simp [f,e,gate,z]
        rw [eq]
        exact ⟨_,addGate 2 hx hx,mem_insert_self _ _⟩
      · have eq : f = x := by
          funext i
          rcases binary (x i) with z|z <;> simp [f,e,z]
        rw [eq]
        exact ⟨_,Build.zero.pad (by decide),hx⟩
    obtain ⟨w,g,hw⟩ := one
    obtain ⟨r,p,q⟩ := timesGate hw (g.sub c)
    have eq : check n j (insert a I) = f * check n j I := by
      funext i
      simp only [check,forall_mem_insert, Pi.mul_apply,f,x]
      by_cases e : bits l i.val a = bits l j a <;> simp [e]
    rw [eq,card_insert_of_not_mem ha,Nat.succ_mul]
    exact ⟨r,b.thenDo (g.thenDo p),q⟩

def muxCost (l : ℕ) := 2^l * (l*2+1) + 4*2^l

theorem mux (le : init (binaryAddress n) ⊆ s) (h : 2^l ≤ n)
    {X : Fin (2^n) → F} (hx : Has B s X) :
    ∃ t, Build s (muxCost l) t ∧ (fun i => B.coord (slot h i) (X i)) ∈ t := by
  let idx := fun a : Fin (2^l) => (⟨a.val,lt_of_lt_of_le a.isLt h⟩ : Fin n)
  let f := fun a : Fin (2^l) => check n a.val (univ : Finset (Fin l)) * coordWire B X (idx a)
  have one (a : Fin (2^l)) (_ : a ∈ univ) (t : Store (2^n)) (sub : s ⊆ t) :
      ∃ w, Build t (l*2+1) w ∧ f a ∈ w := by
    obtain ⟨w,g,p⟩ := checkBuild (le.trans sub) (Nat.lt_two_pow_self.le.trans h)
      a.val (univ : Finset (Fin l))
    rw [card_univ,Fintype.card_fin] at g
    obtain ⟨r,b,q⟩ := timesGate p (g.sub (sub (hx (idx a))))
    exact ⟨r,g.thenDo b,q⟩
  obtain ⟨t,b,p⟩ := batch univ f (fun _ => l*2+1) one
  obtain ⟨w,g,q⟩ := wireSum univ f (b.sub (le (by simp [init]))) p
  have e : (fun i => B.coord (slot h i) (X i)) = ∑ a, f a := by
    funext i
    let r : Fin (2^l) := ⟨i.val % 2^l,Nat.mod_lt _ (by positivity)⟩
    have iff (a : Fin (2^l)) :
        (∀ j ∈ (univ : Finset (Fin l)), bits l i.val j = bits l a.val j) ↔ r = a := by
      have same : bits l i.val = bits l r.val := by
        funext j
        simp [bits,r,Nat.testBit_mod_two_pow,j.isLt]
      rw [same]
      exact ⟨fun h' => Fin.ext (bits_inj r.isLt a.isLt (funext fun j => h' j (mem_univ _))),
        by rintro rfl; simp⟩
    rw [sum_apply,sum_eq_single r]
    · simp only [f,Pi.mul_apply,check,if_pos ((iff r).mpr rfl),one_mul]
      rfl
    · intro a _ ha
      simp only [f,Pi.mul_apply,check,if_neg (mt (iff a).mp (Ne.symm ha)),zero_mul]
    · simp
  rw [e]
  have c := b.thenDo g
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at c
  exact ⟨_,c,q⟩

theorem smallTable (hg : ∀ j, B j = gen ^ (j : Fin n).val) (h : 2^l ≤ n)
    {S : ℕ} (size : evalCost n d u v + muxCost l ≤ S)
    (a : Fin (v*(u*d)) → F) : blockTable B h a ∈ yes (binaryAddress n) S := by
  obtain ⟨t,p,q⟩ := packed hg (by simp [init]) (by simp [init]) (hasNodes B l) a
  obtain ⟨w,b,c⟩ := mux p.sub h q
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨w,reachable.mpr ((p.thenDo b).pad size),c⟩,rfl⟩
end
end Direct
