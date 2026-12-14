import MCSP.Direct.Feedback

/-! The verifier's scan semantics. A pass is a left-to-right Mealy
transduction. A pass over w cells and a return to the start cost 2w.
Simultaneous tracks use products of finite alphabets. -/
namespace Direct.Checker
open List
noncomputable section
variable {n k : ℕ}

section
variable {A B C : Type}

def scan (step : C → A → C × B) : C → List A → C × List B
  | q, [] => (q,[])
  | q, a::as =>
    let p := step q a
    let t := scan step p.1 as
    (t.1,p.2 :: t.2)

def drag (c : A) (xs : List A) := scan (fun q a => (a,q)) c xs

theorem carry (c a : A) (xs : List A) :
    drag c (xs ++ [a]) = (a, c :: xs) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change ((drag x (xs ++ [a])).1,c :: (drag x (xs ++ [a])).2) = _
    rw [ih]

def slide (c : A) : ℕ → List A → List A
  | 0, xs => xs
  | t+1, xs => slide c t (drag c xs).2

/-- Start with t vacant cells immediately after the data. Each pass
moves the entire string by exactly one. Use the reverse tape orientation
for a translation to the left. -/
theorem translate (c : A) (xs : List A) (t : ℕ) :
    slide c t (xs ++ replicate t c) = replicate t c ++ xs := by
  induction t generalizing xs with
  | zero => simp [slide]
  | succ t ih =>
    rw [slide,replicate_succ',← append_assoc,carry]
    change slide c t ((c :: xs) ++ replicate t c) = _
    rw [ih,append_assoc,singleton_append]

theorem parallel (a : Fin n → A) (f : A → B) :
    (scan (fun (_ : Unit) i => ((), f i)) () (ofFn a)).2 = ofFn (fun j => f (a j)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [ofFn_succ, ofFn_succ (f := fun j => f (a j)),scan]
    exact congrArg (List.cons _) (ih _)

end

/-- One register holds the previous digit and returns the discarded top bit. -/
def roll (z : V n) := drag (0 : Bit) (ofFn z)

def padded : {n : ℕ} → V n → V n
  | 0,_ => 0
  | _+1,z => Fin.cons (α := fun _ => Bit) 0 (fun j => z j.castSucc)

theorem roll_spec (z : V n) :
    (roll z).2 = ofFn (padded z) := by
  cases n with
  | zero => simp [roll,drag,scan]
  | succ n =>
    rw [roll,ofFn_succ',concat_eq_append,carry,padded,ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem reduce (r z : V n) : padded z + (roll z).1 • r = shift r z := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => rw [roll,ofFn_succ',concat_eq_append,carry,padded,shift]

/-- Pointwise logic on three tracks, with two held bits. -/
def logic (b u : Bit) (p : Bit × Bit × Bit) := b * p.1 + (p.2.1 + u*p.2.2)

def update (r x z : V n) (b : Bit) :=
  (scan (fun (_ : Unit) p => ((),logic b (roll z).1 p)) ()
    (ofFn (fun j => (x j,padded z j,r j)))).2

theorem update_spec (r x z : V n) (b : Bit) :
    update r x z b = ofFn (b • x + shift r z) := by
  rw [update,parallel,← reduce]
  rfl

/-- The multiplier is held on another track. A blank is injected at the
low end on every cycle. The first blank to leave the high end stops the loop. -/
inductive Multiply (r x : V n) : List (Option Bit) → V n → ℕ → V n → Prop where
  | done {q z} : (drag none q).1 = none → q.length = n → Multiply r x q z (2*n) z
  | step {q z b z' t out} :
      (drag none q).1 = some b → q.length = n →
      update r x z b = ofFn z' →
      Multiply r x (drag none q).2 z' t out →
      Multiply r x q z (2*n + 2*n + 2*n + t) out

def times (n k : ℕ) := 6*n*k + 2*n

/-- The recurrence can start with an arbitrary partial accumulator. -/
def foldDigits (r x : V n) : {k : ℕ} → V k → V n → V n
  | 0, _, z => z
  | _+1, y, z => y 0 • x + shift r (foldDigits r x (fun j => y j.succ) z)

theorem fold_last (r x z : V n) (y : V (k+1)) :
    foldDigits r x y z = foldDigits r x (fun i : Fin k => y i.castSucc)
      (y (Fin.last k) • x + shift r z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [foldDigits,ih (fun i => y i.succ)]
    conv_rhs => rw [foldDigits]
    rfl

theorem fold_zero (r x : V n) (y : V k) : foldDigits r x y 0 = madd r x y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [foldDigits,madd,ih]

def queue (y : V k) (p : ℕ) : List (Option Bit) :=
  replicate p none ++ ofFn (fun j => some (y j))

theorem sweepDigits (r x z : V n) (y : V k) (p : ℕ) (e : p+k = n) (hn : 0 < n) :
    Multiply r x (queue y p) z (times n k) (foldDigits r x y z) := by
  induction k generalizing p z with
  | zero =>
    have h : p = (n-1)+1 := by omega
    rw [foldDigits,show times n 0 = 2*n by simp [times]]
    apply Multiply.done
    · simp only [queue,ofFn_zero,append_nil,h,replicate_succ',carry]
    · simp [queue,e.symm]
  | succ k ih =>
    have h : queue y p = queue (fun i : Fin k => y i.castSucc) p ++ [some (y (Fin.last k))] := by
      rw [queue,ofFn_succ',concat_eq_append,queue,append_assoc]
    rw [h,fold_last,show times n (k+1) = 2*n + 2*n + 2*n + times n k by unfold times; ring]
    apply Multiply.step (b := y (Fin.last k)) (z' := y (Fin.last k) • x + shift r z)
    · rw [carry]
    · simp [queue]; omega
    · exact update_spec _ _ _ _
    · rw [carry]
      exact ih _ _ (p+1) (by omega)

theorem sweepMultiply (r x y : V n) (hn : 0 < n) :
    Multiply r x (queue y 0) 0 (times n n) (madd r x y) := by
  rw [← fold_zero]
  exact sweepDigits _ _ _ _ _ (by omega) hn

theorem Multiply.unique {r x z a a' : V n} {t t' : ℕ} {q : List (Option Bit)}
    (p : Multiply r x q z t a) (p' : Multiply r x q z t' a') : a = a' ∧ t = t' := by
  induction p generalizing t' a' with
  | done d l =>
    cases p' with
    | done => exact ⟨rfl,rfl⟩
    | step e => simp [d] at e
  | step d l u _ ih =>
    cases p' with
    | done e => simp [e] at d
    | step e _ u' p =>
      rw [d] at e
      cases e
      cases ofFn_injective (u.symm.trans u')
      obtain ⟨rfl,rfl⟩ := ih p
      exact ⟨rfl,rfl⟩

abbrev Tracks := Option (Bit × Bit × Bit)
def pack (r x y : V n) : List Tracks := ofFn fun j => some (r j,x j,y j)
def addPass (a u : V n) :=
  (scan (fun (_ : Unit) (p : Bit × Bit) => ((),p.1 + p.2)) ()
    (ofFn (fun j => (a j,u j)))).2

theorem addPass_eq (a u : V n) : addPass a u = ofFn (a+u) := by
  rw [addPass,parallel]
  rfl

/-- Read the coefficients in descending order. The base case occupies
one empty slot. The immutable coefficient track is separate from the
three tracks translated into the adjacent slot at each stage. -/
inductive Eval (r x : V n) : List (V n) → ℕ → V n → Prop where
  | start : Eval r x [] (2*n) 0
  | next {l t a y u z} :
    Eval r x l t y →
    slide none n (pack r x y ++ replicate n none) = replicate n none ++ pack r x y →
    Multiply r x (queue y 0) 0 (times n n) u →
    addPass a u = ofFn z →
    Eval r x (a::l) (t + n*(2*(n+n)) + n + times n n + 2*n) z

def work (n k : ℕ) := 2*n + k*(10*n*n + 5*n)

theorem eval (r x : V n) (a : Fin k → V n) (hn : 0 < n) :
    Eval r x (ofFn a) (work n k) (horner r x a) := by
  induction k with
  | zero =>
    rw [ofFn_zero,horner,show work n 0 = 2*n by simp [work]]
    exact .start
  | succ k ih =>
    rw [ofFn_succ,horner,show work n (k+1) =
      work n k + n*(2*(n+n)) + n + times n n + 2*n by unfold work times; ring]
    exact .next (ih _) (translate _ _ _) (sweepMultiply _ _ _ hn) (addPass_eq _ _)

theorem Eval.unique {r x z z' : V n} {l : List (V n)} {t t' : ℕ}
    (p : Eval r x l t z) (p' : Eval r x l t' z') : z = z' ∧ t = t' := by
  induction p generalizing t' z' with
  | start =>
    cases p'
    exact ⟨rfl,rfl⟩
  | next _ _ m h ih =>
    cases p' with
    | next p _ m' h' =>
      obtain ⟨rfl,rfl⟩ := ih p
      cases (m.unique m').1
      exact ⟨ofFn_injective (h.symm.trans h'),rfl⟩

end
end Direct.Checker
