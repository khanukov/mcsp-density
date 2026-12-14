import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace MCSP
open Finset
open scoped Classical

abbrev Wire (n s : ℕ) := Fin (n+s+2)
abbrev Gate (n s : ℕ) := Fin 3 × Wire n s × Wire n s
abbrev Circuit (n s : ℕ) := (Fin s → Gate n s) × Wire n s
abbrev Table (n : ℕ) := (Fin n → Bool) → Bool

def gateValue (tag : Fin 3) (a b : Bool) : Bool :=
  if tag.val = 0 then a && b else if tag.val = 1 then a || b else !a

/-- Wires 0 and 1 are constants. Then come n inputs, then s gates.
    A pointer to a gate not yet built reads constant false. Empty slots
    can be filled with unused gates. -/
def compute {n s : ℕ} (c : Circuit n s) : Table n := fun x =>
  let initial : ℕ → Bool := fun j =>
    if j = 1 then true else if j < 2 then false
    else if h : j-2 < n then x ⟨j-2,h⟩ else false
  let tick := fun (a : ℕ → Bool) (i : Fin s) =>
    let gate := c.1 i
    Function.update a (n+2+i.val)
      (gateValue gate.1 (a gate.2.1.val) (a gate.2.2.val))
  ((List.finRange s).foldl tick initial) c.2.val

noncomputable def yes (n s : ℕ) : Finset (Table n) :=
  univ.image (fun c : Circuit n s => compute c)

/-- Every S-gate DAG admits an encoding with S gate slots and one output.
    The upper bound counts descriptions, allowing arbitrary collisions. -/
theorem circuit_count (n s : ℕ) :
    (yes n s).card ≤ (3 * ((n+s+2) * (n+s+2)))^s * (n+s+2) := by
  classical
  refine card_image_le.trans ?_
  simp only [Circuit, Gate, Wire, card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, le_refl]

theorem xor_cost (a b : Bool) :
    ((a || b) && !(a && b)) = xor a b := by cases a <;> cases b <;> rfl

end MCSP
