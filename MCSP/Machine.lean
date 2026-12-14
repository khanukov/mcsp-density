import MCSP.Transfer

/-! Single-cell semantics and the soundness direction of the run abstraction. -/
namespace MCSP.Machine
open MCSP

inductive Event (B : Type)
  | silent
  | symbol (b : B)
  | eof

inductive Move
  | left | stay | right

def move (p : ℕ) : Move → ℕ
  | .left => p-1
  | .stay => p
  | .right => p+1

structure Boundary (Q : Type) where
  state : Q
  head : ℕ
  cursor : ℕ
  clock : ℕ

structure NTM (Q Γ B : Type) where
  start : Q
  blank : Γ
  final : Q → Prop
  rule : Q → Γ → Event B → Q → Γ → Move → Prop

variable {Q Γ B S R : Type} {n : ℕ}
abbrev Tape (Γ : Type) := ℕ → Γ

def readOK (n : ℕ) (access : ℕ → B → Prop) (i : ℕ) : Event B → Prop
  | .silent => True
  | .symbol b => i < n ∧ access i b
  | .eof => i = n

def advance (i : ℕ) : Event B → ℕ
  | .symbol _ => i+1
  | _ => i

def next (q : Boundary Q) (e : Event B) (state : Q) (dir : Move) : Boundary Q :=
  ⟨state, move q.head dir, advance q.cursor e, q.clock+1⟩

/-- Each cons is one transition. All reads and writes use the source head. -/
inductive Path (M : NTM Q Γ B) (n : ℕ) (access : ℕ → B → Prop) (inside : ℕ → Prop) :
    Boundary Q → Tape Γ → Boundary Q → Tape Γ → Prop
  | stop (q t) : Path M n access inside q t q t
  | cons {q t ev state write dir u v} :
    inside q.head → ¬M.final q.state → readOK n access q.cursor ev →
    M.rule q.state (t q.head) ev state write dir →
    Path M n access inside (next q ev state dir) (Function.update t q.head write) u v →
    Path M n access inside q t u v

variable {M : NTM Q Γ B} {q u v : Boundary Q} {a b c : Tape Γ}

theorem append {f : ℕ → B → Prop} {P : ℕ → Prop}
    (p : Path M n f P q a u b) (s : Path M n f P u b v c) :
    Path M n f P q a v c := by
  induction p with
  | stop => exact s
  | cons h hq hr step _ ih => exact .cons h hq hr step (ih s)

def full (x : Fin n → B) (i : ℕ) (y : B) : Prop :=
  ∃ j : Fin n, j.val = i ∧ x j = y

def partialRead (I : Finset (Fin n)) (x : ↥I → B) (i : ℕ) (y : B) : Prop :=
  ∃ j : ↥I, j.val.val = i ∧ x j = y

def flatten (loc : ℕ → S) (strips : S → Tape Γ) : Tape Γ :=
  fun i => strips (loc i) i

/-- Changing the global tape outside the selected strip does not affect any
    legal local execution. The final transition can leave that strip. -/
theorem lift_path [DecidableEq S] (loc : ℕ → S) (s : S) (I : Finset (Fin n))
    (x : Fin n → B) (strips : S → Tape Γ)
    (p : Path M n (partialRead I (fun j => x j)) (fun i => loc i = s) q a u b) :
    Path M n (full x) (fun _ => True) q (flatten loc (Function.update strips s a))
      u (flatten loc (Function.update strips s b)) := by
  induction p with
  | stop => exact .stop _ _
  | @cons q t ev state write dir u v here normal ok step rest ih =>
    have rd : readOK n (full x) q.cursor ev := by
      cases ev with
      | silent => trivial
      | eof => exact ok
      | symbol y =>
        obtain ⟨hi, j, hj, val⟩ := ok
        exact ⟨hi, j.val, hj, val⟩
    refine Path.cons (ev := ev) (state := state) (write := write) (dir := dir)
      trivial normal rd ?_ ?_
    · simpa only [flatten, here, Function.update_self] using step
    · have eq : Function.update (flatten loc (Function.update strips s t)) q.head write =
          flatten loc (Function.update strips s (Function.update t q.head write)) := by
        funext i
        by_cases e : i = q.head
        · subst i
          simp [flatten, here]
        · by_cases inside : loc i = s <;> simp [flatten, inside, e]
      rw [eq]
      exact ih

def start (M : NTM Q Γ B) : Boundary Q := ⟨M.start,0,0,0⟩
def done (M : NTM Q Γ B) (n H : ℕ) (q : Boundary Q) : Prop :=
  M.final q.state ∧ q.cursor = n ∧ q.clock ≤ H

def Accepts (M : NTM Q Γ B) (H : ℕ) (x : Fin n → B) : Prop :=
  ∃ q tape, Path M n (full x) (fun _ => True) (start M) (fun _ => M.blank) q tape ∧
    done M n H q

abbrev Schedule (Q Γ B S : Type) {R : Type} (idx : R → Finset (Fin n)) :=
  Plan S (Boundary Q) (Tape Γ) (Chunk idx B)

def Physical (M : NTM Q Γ B) (loc : ℕ → S) (idx : R → Finset (Fin n))
    (p : Schedule Q Γ B S idx) : Prop :=
  ∀ j ∈ p, ∀ y a b, j.step y a b →
    Path M n (partialRead (idx j.owner) y) (fun i => loc i = j.strip) j.src a j.dst b

theorem flatten_plan [DecidableEq S] (loc : ℕ → S) (idx : R → Finset (Fin n))
    (p : Schedule Q Γ B S idx) (strips : S → Tape Γ) (x : Fin n → B) (H : ℕ)
    (physical : Physical M loc idx p)
    (exec : Executes (proj idx) x (done M n H) p q strips) :
    ∃ u tape, Path M n (full x) (fun _ => True) q (flatten loc strips) u tape ∧
      done M n H u := by
  induction p generalizing q strips with
  | nil => exact ⟨_, _, .stop _ _, exec⟩
  | cons j p ih =>
    obtain ⟨eq, t, step, tail⟩ := exec
    subst q
    have run := physical j (by simp) _ _ _ step
    have ph : Physical M loc idx p := fun i hi => physical i (by simp [hi])
    obtain ⟨u, tape, path, fin⟩ := ih _ ph tail
    have lifted := lift_path loc j.strip _ x strips run
    rw [Function.update_eq_self] at lifted
    exact ⟨u, tape, append lifted path, fin⟩

theorem accepts_of_executes [DecidableEq S] (loc : ℕ → S) (idx : R → Finset (Fin n))
    (p : Schedule Q Γ B S idx) (x : Fin n → B) (H : ℕ)
    (physical : Physical M loc idx p)
    (exec : Executes (proj idx) x (done M n H) p (start M) (fun _ _ => M.blank)) :
    Accepts M H x :=
  flatten_plan loc idx p (fun _ _ => M.blank) x H physical exec

end MCSP.Machine
