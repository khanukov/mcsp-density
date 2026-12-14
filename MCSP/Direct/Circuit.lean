import MCSP.Direct.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange

namespace Direct
open Finset
open scoped Classical
noncomputable section
abbrev Bit := ZMod 2
abbrev Wire (N : ℕ) := Fin N → Bit
abbrev Store (N : ℕ) := Finset (Wire N)
abbrev Address (N n : ℕ) := Fin N ≃ (Fin n → Bit)
variable {N n m k l : ℕ} {s t u : Store N} {x y : Wire N}

def bit (a : Bool) : Bit := if a then 1 else 0
def readBit (a : Bit) : Bool := decide (a = 1)
theorem binary (a : Bit) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a
@[simp] theorem read_bit (a : Bool) : readBit (bit a) = a := by cases a <;> simp [readBit,bit]
@[simp] theorem bit_read (a : Bit) : bit (readBit a) = a := by
  rcases binary a with rfl|rfl <;> simp [bit,readBit]

def gate (j : Fin 3) (x y : Wire N) :=
  if j = 0 then x*y else if j = 1 then 1-(1-x)*(1-y) else 1-x

-- Each step adds at most one AND, OR or NOT wire to the available wires.
def options (s : Store N) : Finset (Store N) :=
  insert s ((univ ×ˢ (s ×ˢ s)).image fun p : Fin 3 × Wire N × Wire N =>
    insert (gate p.1 p.2.1 p.2.2) s)

inductive Build (s : Store N) : ℕ → Store N → Prop where
  | zero : Build s 0 s
  | step {m t u} : Build s m t → u ∈ options t → Build s (m+1) u

theorem Build.sub (h : Build s m t) : s ⊆ t := by
  induction h with
  | zero => exact Subset.rfl
  | step _ f ih =>
    rcases mem_insert.mp f with rfl | h
    · exact ih
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact ih.trans (subset_insert _ _)

theorem Build.size (h : Build s m t) : t.card ≤ s.card + m := by
  induction h with
  | zero => simp
  | @step m t u _ f ih =>
    rcases mem_insert.mp f with rfl | h
    · omega
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact (card_insert_le _ _).trans (by omega)

theorem Build.thenDo (h : Build s m t) (g : Build t l u) : Build s (m+l) u := by
  induction g with
  | zero => exact h
  | step _ f ih => exact .step ih f

theorem Build.pad (h : Build s m t) (e : m ≤ l) : Build s l t := by
  induction e with
  | refl => exact h
  | step _ ih => exact .step ih (mem_insert_self _ _)

theorem addGate (j : Fin 3) (hx : x ∈ s) (hy : y ∈ s) :
    Build s 1 (insert (gate j x y) s) := by
  exact .step .zero (mem_insert_of_mem (mem_image.mpr
    ⟨(j,x,y),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩,rfl⟩))

theorem timesGate (hx : x ∈ s) (hy : y ∈ s) : ∃ t, Build s 1 t ∧ x*y ∈ t :=
  ⟨_,addGate 0 hx hy,mem_insert_self (gate 0 x y) _⟩

theorem plusGate (hx : x ∈ s) (hy : y ∈ s) : ∃ t, Build s 4 t ∧ x+y ∈ t := by
  have h := addGate 0 hx hy
  have f := addGate 1 (h.sub hx) (h.sub hy)
  have e := f.sub (mem_insert_self (gate 0 x y) s)
  have j := addGate 2 e e
  have g := addGate 0 (j.sub (mem_insert_self (gate 1 x y) _)) (mem_insert_self _ _)
  refine ⟨_,((h.thenDo f).thenDo j).thenDo g,?_⟩
  have eq : x+y = gate 0 (gate 1 x y) (gate 2 (gate 0 x y) (gate 0 x y)) := by
    funext i
    have truth : ∀ a b : ZMod 2, a+b = (1-(1-a)*(1-b))*(1-a*b) := by decide
    simpa [gate] using truth (x i) (y i)
  rw [eq]
  exact mem_insert_self _ _

-- Iterate with a common initial store and account for nonuniform costs.
theorem batch {ι : Type} (I : Finset ι) (f : ι → Wire N) (cost : ι → ℕ)
    (doOne : ∀ i ∈ I, ∀ t : Store N, s ⊆ t → ∃ u, Build t (cost i) u ∧ f i ∈ u) :
    ∃ t, Build s (∑ i ∈ I, cost i) t ∧ ∀ i ∈ I, f i ∈ t := by
  induction I using Finset.induction_on with
  | empty => exact ⟨s,by simpa using (Build.zero (s := s)),by simp⟩
  | @insert i I hi ih =>
    obtain ⟨t,h,g⟩ := ih (fun j hj => doOne j (mem_insert_of_mem hj))
    obtain ⟨u,p,q⟩ := doOne i (mem_insert_self _ _) t h.sub
    rw [sum_insert hi,add_comm]
    refine ⟨u,h.thenDo p,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact q
    exact p.sub (g j hj)

theorem wireSum {ι : Type} (I : Finset ι) (f : ι → Wire N)
    (z : (0 : Wire N) ∈ s) (h : ∀ i ∈ I, f i ∈ s) :
    ∃ t, Build s (4*I.card) t ∧ (∑ i ∈ I, f i) ∈ t := by
  induction I using Finset.induction_on with
  | empty => exact ⟨s,by simp; exact .zero,by simpa⟩
  | @insert i I hi ih =>
    obtain ⟨t,p,q⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨u,r,v⟩ := plusGate (p.sub (h i (mem_insert_self _ _))) q
    rw [card_insert_of_not_mem hi,mul_add,mul_one,sum_insert hi]
    exact ⟨u,p.thenDo r,v⟩

def init (A : Address N n) : Store N :=
  insert 0 (insert 1 (univ.image fun j => fun i => A i j))

def states (s : Store N) : ℕ → Finset (Store N)
  | 0 => {s}
  | m+1 => (states s m).biUnion options

theorem reachable : t ∈ states s m ↔ Build s m t := by
  induction m generalizing t with
  | zero =>
    simp only [states,mem_singleton]
    exact ⟨by rintro rfl; exact .zero,by intro h; cases h; rfl⟩
  | succ m ih =>
    rw [states,mem_biUnion]
    constructor
    · rintro ⟨u,hu,h⟩
      exact .step (ih.mp hu) h
    · intro h
      cases h with
      | step g f => exact ⟨_,ih.mpr g,f⟩

def descriptions (n m : ℕ) := (1+3*(n+m+2)^2)^m * (n+m+2)
def yes (A : Address N n) (m : ℕ) : Finset (Word N) :=
  ((states (init A) m).biUnion id).image fun x => fun i => readBit (x i)

theorem initSize (A : Address N n) : (init A).card ≤ n+2 := by
  have h : (univ.image fun j => fun i => A i j).card ≤ n :=
    card_image_le.trans (le_of_eq (card_fin _))
  unfold init
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (card_insert_le _ _) 1).trans
  omega

theorem yesSize (A : Address N n) (m : ℕ) : (yes A m).card ≤ descriptions n m := by
  have small {i : ℕ} (le : i ≤ m) (u : Store N) (hu : u ∈ states (init A) i) :
      u.card ≤ n+m+2 := ((reachable.mp hu).size).trans (by have := initSize A; omega)
  have num (i : ℕ) (le : i ≤ m) :
      (states (init A) i).card ≤ (1+3*(n+m+2)^2)^i := by
    induction i with
    | zero => simp [states]
    | succ i ih =>
      rw [states,pow_succ]
      apply card_biUnion_le.trans
      apply le_trans _ (Nat.mul_le_mul_right _ (ih (by omega)))
      rw [← Nat.cast_id (n := (states (init A) i).card),← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro u hu
      unfold options
      apply (card_insert_le _ _).trans
      rw [add_comm]
      apply Nat.add_le_add_left
      apply card_image_le.trans
      simp only [card_product,card_fin,sq]
      have h := small (by omega : i ≤ m) u hu
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
  apply card_image_le.trans
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (num m le_rfl))
  simpa using sum_le_sum (s := states (init A) m) (fun u hu => small le_rfl u hu)
end
end Direct
