import MCSP.Density
import MCSP.Geometry
import MCSP.Replay
import MCSP.Source

/-! Composition for block words. The input hypotheses specify a family of
    linked plans with charged headers. They do not assume a rectangle count,
    projection frequencies, or a bound on the proportion of fast seeds. -/
namespace MCSP
open Finset
open scoped Classical

variable {I R B F S Q M : Type}
abbrev Chunk (idx : R → Finset I) (B : Type) (r : R) := ↥(idx r) → B

def proj (idx : R → Finset I) (r : R) (x : I → B) : Chunk idx B r := fun j => x j

theorem assemble [Inhabited B] (idx : R → Finset I) (parts : Finset R)
    (disjoint : ∀ r ∈ parts, ∀ s ∈ parts, ∀ j ∈ idx r, j ∈ idx s → r = s)
    (v : ∀ r : ↥parts, Chunk idx B r) :
    ∃ z : I → B, ∀ r : ↥parts, proj idx r z = v r := by
  classical
  have h : ∀ j : I, ∃ y : B, ∀ r : ↥parts, ∀ h : j ∈ idx r, y = v r ⟨j,h⟩ := by
    intro j
    by_cases hj : ∃ r : ↥parts, j ∈ idx r
    · obtain ⟨r, hr⟩ := hj
      refine ⟨v r ⟨j,hr⟩, ?_⟩
      intro s hs
      have e : r = s := Subtype.ext (disjoint r r.property s s.property j hr hs)
      subst s
      rfl
    · exact ⟨default, fun r hr => False.elim (hj ⟨r,hr⟩)⟩
  exact ⟨fun j => (h j).choose, fun r => funext fun j => (h j.val).choose_spec r j.property⟩

/-- Data to be compiled from a fast computation on ONE seed.
    Local witnesses have to work at all occurrences of their record.
    No equality is required between other records of different seeds. -/
structure Certificate [DecidableEq S] (idx : R → Finset I)
    (vals : ∀ r, Finset (Chunk idx B r)) (A : Finset (I → B))
    (word : I → B) (blank : M) (q : Q) (last : Q → Prop) (site : R → S)
    (runs snaps : R → ℕ) (k w h total : ℕ) where
  parts : Finset R
  plan : Plan S Q M (Chunk idx B)
  link : Linked last plan q (fun _ => .inl blank)
  fixed : ∀ j ∈ plan, j.strip = site j.owner
  listed : ∀ j ∈ plan, j.owner ∈ parts
  sound : ∀ z, Executes (proj idx) z last plan q (fun _ => blank) → z ∈ A
  witness : ∀ r ∈ parts, ∀ y ∈ vals r, ∃ x : I → B,
    proj idx r x = y ∧ Private (proj idx) x r plan blank
  occurs : ∀ r ∈ parts, proj idx r word ∈ vals r
  disjoint : ∀ r ∈ parts, ∀ s ∈ parts, ∀ j ∈ idx r, j ∈ idx s → r = s
  cover : total ≤ ∑ r ∈ parts, (idx r).card
  nonempty : ∀ r ∈ parts, 1 ≤ runs r
  rbound : (∑ r ∈ parts, runs r) ≤ 1 + h/w + total/k
  sbound : (∑ r ∈ parts, snaps r) ≤ 2*(total/k)

/-- Sparse languages. The denominator counts coefficients, not distinct tables. -/
theorem block_tail [Fintype I] [Fintype R] [Field F] [Fintype F]
    [AddCommGroup B] [Fintype B] [DecidableEq S]
    (k m g w h L t d : ℕ)
    (nodes : I → F) (out : F →+ B)
    (inj : Function.Injective nodes) (onto : Function.Surjective out)
    (alphabet : Fintype.card B = 2 ^ m)
    (idx : R → Finset I) (size : ∀ r, (idx r).card ≤ k)
    (vals : ∀ r, Finset (Chunk idx B r)) (A : Finset (I → B))
    (D : Finset (Fin k → F)) (blank : M) (q : Q) (last : Q → Prop) (site : R → S)
    (len runs snaps : R → ℕ)
    (bound : ∀ r, len r ≤ d)
    (code : (Σ r, Fin (2 ^ (d - len r))) ↪ Fin (2 ^ d))
    (desc : ∀ r, len r ≤ 6*L + 8*L*runs r + g*w*snaps r)
    (cert : ∀ i ∈ D, Nonempty (Certificate idx vals A (blocks k nodes out i)
      blank q last site runs snaps k w h (Fintype.card I)))
    (sparse : A.card ≤ 2 ^ (m * Fintype.card I / 2))
    (small : 2 * budget g w (Fintype.card I) k h L t < m * Fintype.card I) :
    D.card * 2 ^ t ≤ Fintype.card (Fin k → F) := by
  classical
  letI : Inhabited B := ⟨0⟩
  let C := fun i hi => Classical.choice (cert i hi)
  let uses := fun i => if hi : i ∈ D then (C i hi).parts else ∅
  have used : ∀ i, ∀ hi : i ∈ D, uses i = (C i hi).parts := by
    intro i hi
    simp only [uses, dif_pos hi]
  by_contra! mass
  have bad : 2 ^ (m * Fintype.card I) ≤ A.card * 2 ^ budget g w (Fintype.card I) k h L t := by
    refine density (blocks k nodes out) A D uses (proj idx) vals
      (fun r => m * (idx r).card) len d t _ _ bound (kraft _ _ code) ?_ ?_ ?_ ?_ ?_ mass
    · intro r y
      let f := fun j : ↥(idx r) => nodes j
      have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj e)
      have ff := block_fair k m f out fi onto (by simpa using size r) alphabet y
      rw [Fintype.card_coe] at ff
      convert ff.le using 2
      congr 2
    · intro i hi
      rw [used i hi]
      exact (C i hi).occurs
    · intro i hi
      rw [used i hi]
      let c := C i hi
      refine splice _ vals A c.parts blank q last site c.plan c.link c.fixed
        c.listed c.sound ?_ c.witness
      intro v
      exact assemble idx c.parts c.disjoint (fun r => (v r).val)
    · intro i hi
      rw [used i hi, ← mul_sum]
      exact Nat.mul_le_mul_left m (C i hi).cover
    · intro i hi
      rw [used i hi]
      let c := C i hi
      exact charge c.parts len runs snaps g w _ k h L t c.nonempty
        (fun r _ => desc r) c.rbound c.sbound
  have hh := bad.trans (Nat.mul_le_mul_right _ sparse)
  rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at hh
  omega

end MCSP
