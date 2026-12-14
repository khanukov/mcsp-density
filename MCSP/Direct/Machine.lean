import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A read-only stream and one work tape over an arbitrary alphabet.  Time is discrete.
    The end marker persists.  The input cursor counts consumed bits.
    The work head moves by at most one. -/
namespace Direct
variable {Γ : Type}
open Finset
open scoped Classical
abbrev Word (N : ℕ) := Fin N → Bool
variable {Q Z : Type} {N T : ℕ}

def symbol (x : Word N) (i : ℕ) : Option Bool :=
  if h : i < N then some (x ⟨i,h⟩) else none

structure Machine (Q Γ : Type) where
  blankSymbol : Γ
  start : Q
  final : Q → Prop
  step : Q → Option Bool → Γ → Q → Γ → Bool → Option Bool → Prop
-- step q input old q' new advance move, with none = stay, some false = left
def move (h : ℕ) : Option Bool → ℕ
  | none => h
  | some true => h+1
  | some false => h-1

structure Path (Q Γ : Type) where
  q : ℕ → Q
  p : ℕ → ℕ
  h : ℕ → ℕ
  tape : ℕ → ℕ → Γ

variable {M : Machine Q Γ} {x : Word N} {a : Path Q Γ}

structure Run (M : Machine Q Γ) (x : Word N) (T : ℕ) (a : Path Q Γ) : Prop where
  start : a.q 0 = M.start
  zero : a.p 0 = 0
  home : a.h 0 = 0
  blank : ∀ i, a.tape 0 i = M.blankSymbol
  next : ∀ t < T, ∃ adv dir,
    M.step (a.q t) (symbol x (a.p t)) (a.tape t (a.h t))
      (a.q (t+1)) (a.tape (t+1) (a.h t)) adv dir ∧
    a.h (t+1) = move (a.h t) dir ∧
    a.p (t+1) = min N (a.p t + (if adv then 1 else 0))
  idle : ∀ t < T, ∀ i, i ≠ a.h t → a.tape (t+1) i = a.tape t i
  accept : M.final (a.q T)

def Full (M : Machine Q Γ) (x : Word N) (T : ℕ) (a : Path Q Γ) :=
  Run M x T a ∧ a.p T = N

theorem Run.bound (r : Run M x T a) {t : ℕ} (ht : t ≤ T) :
    a.p t ≤ N ∧ a.h t ≤ t := by
  induction t with
  | zero => simp [r.zero, r.home]
  | succ t ih =>
    obtain ⟨_, d, _, e, f⟩ := r.next t ht
    specialize ih (by omega)
    rw [e, f]
    cases d with
    | none => simp [move]; omega
    | some b => cases b <;> simp [move] <;> omega

theorem Run.inc (r : Run M x T a) {t : ℕ} (ht : t < T) :
    a.p t ≤ a.p (t+1) ∧ a.p (t+1) ≤ a.p t + 1 := by
  obtain ⟨b, _, _, _, e⟩ := r.next t ht
  have := (r.bound (Nat.le_of_lt ht)).1
  rw [e]
  split <;> omega

theorem Run.mono (r : Run M x T a) {s t : ℕ} (st : s ≤ t) (ht : t ≤ T) :
    a.p s ≤ a.p t := by
  induction t with
  | zero => simp [show s = 0 by omega]
  | succ t ih =>
    by_cases e : s = t+1
    · simp [e]
    exact le_trans (ih (by omega) (by omega)) (r.inc ht).1

def Takes (a : Path Q Γ) (t j : ℕ) := a.p t = j ∧ a.p (t+1) = j+1

theorem Full.taken (r : Full M x T a) (j : Fin N) : ∃ t < T, Takes a t j := by
  suffices ∀ s ≤ T, j.val < a.p s → ∃ t < s, Takes a t j from
    this T le_rfl (r.2.symm ▸ j.isLt)
  intro s
  induction s with
  | zero => simp [r.1.zero]
  | succ s ih =>
    intro h he
    by_cases hh : j.val < a.p s
    · obtain ⟨t,lt,e⟩ := ih (by omega) hh
      exact ⟨t,by omega,e⟩
    have := r.1.inc h
    exact ⟨s, by omega, by unfold Takes; omega⟩

theorem Run.unique (r : Run M x T a) {s t j : ℕ}
    (hs : s < T) (ht : t < T) (u : Takes a s j) (v : Takes a t j) : s = t := by
  obtain ⟨us,vs⟩ := u
  obtain ⟨ut,vt⟩ := v
  rcases lt_trichotomy s t with h|h|h
  · have := r.mono h ht.le
    rw [Nat.succ_eq_add_one,vs,ut] at this
    omega
  · exact h
  · have := r.mono h hs.le
    rw [Nat.succ_eq_add_one,vt,us] at this
    omega

-- A color owns each space-time cell. Its step set is induced by the head.
abbrev Paint (Z : Type) := ℕ → ℕ → Z
def task (c : Paint Z) (a : Path Q Γ) (t : ℕ) := c t (a.h t)
noncomputable def part (T N : ℕ) (c : Paint Z) (a : Path Q Γ) (z : Z) : Finset (Fin N) :=
  univ.filter fun j => ∃ t < T, Takes a t j ∧ task c a t = z

theorem inPart {c : Paint Z} {z : Z} {j : Fin N} :
    j ∈ part T N c a z ↔ ∃ t < T, Takes a t j ∧ task c a t = z := by
  simp [part]

-- Public ports and memory cuts. Only the side belonging to z is exposed.
def front (a : Path Q Γ) (x : Word N) (t : ℕ) :=
  (a.q t, a.h t, a.p t, symbol x (a.p t))

structure Match (T : ℕ) (z : Z) (c d : Paint Z) (x y : Word N)
    (a b : Path Q Γ) : Prop where
  own : ∀ t ≤ T, ∀ i, c t i = z ↔ d t i = z
  active : ∀ t ≤ T, task c a t = z ↔ task d b t = z
  edge : ∀ t < T, ¬(task c a t = z ↔ task c a (t+1) = z) →
    front a x (t+1) = front b y (t+1)
  cut : ∀ t < T, ∀ i, ¬(c t i = z ↔ c (t+1) i = z) →
    a.tape (t+1) i = b.tape (t+1) i

variable {c d : Paint Z} {y : Word N} {b : Path Q Γ} {z : Z}

theorem Match.sameColor (m : Match T z c d x y a b) (ra : Run M x T a)
    (rb : Run M y T b) {s t j : ℕ} (hs : s < T) (ht : t < T)
    (u : Takes a s j) (v : Takes b t j) :
    task c a s = z ↔ task d b t = z := by
  rw [← m.active t ht.le]
  obtain ⟨u₁,u₂⟩ := u
  obtain ⟨v₁,v₂⟩ := v
  have aux : ∀ i < T, min s t ≤ i → i < max s t →
      (task c a i = z ↔ task c a (i+1) = z) := by
    intro i hi l h
    by_contra hf
    have e := congrArg (fun f => f.2.2.1) (m.edge i hi hf)
    change a.p (i+1) = b.p (i+1) at e
    by_cases se : s ≤ i
    · have ha := ra.mono (Nat.succ_le_succ se) hi
      have hb := rb.mono (show i+1 ≤ t by omega) ht.le
      simp only [Nat.succ_eq_add_one,u₂,e] at ha
      rw [v₁] at hb
      omega
    · have ha := ra.mono (show i+1 ≤ s by omega) hs.le
      have hb := rb.mono (Nat.succ_le_succ (show t ≤ i by omega)) hi
      simp only [Nat.succ_eq_add_one,v₂] at hb
      rw [u₁,e] at ha
      omega
  have eq : ∀ i, min s t ≤ i → i ≤ max s t →
      (task c a (min s t) = z ↔ task c a i = z) := by
    intro i
    induction i with
    | zero => intro hl _; rw [show min s t = 0 by omega]
    | succ i ih =>
      intro hl hr
      by_cases he : min s t = i+1
      · rw [he]
      exact (ih (by omega) (by omega)).trans (aux i (by omega) (by omega) hr)
  exact (eq s (by omega) (by omega)).symm.trans (eq t (by omega) (by omega))

theorem Match.parts (m : Match T z c d x y a b) (ra : Full M x T a)
    (rb : Full M y T b) : part T N c a z = part T N d b z := by
  ext j
  rw [inPart, inPart]
  constructor
  · rintro ⟨s,hs,u,hz⟩
    obtain ⟨t,ht,v⟩ := rb.taken j
    exact ⟨t,ht,v,(m.sameColor ra.1 rb.1 hs ht u v).mp hz⟩
  · rintro ⟨t,ht,v,hz⟩
    obtain ⟨s,hs,u⟩ := ra.taken j
    exact ⟨s,hs,u,(m.sameColor ra.1 rb.1 hs ht u v).mpr hz⟩

variable (c : Paint Z) (a : Path Q Γ) (D : Z → Path Q Γ)
def weave : Path Q Γ where
  q t := (D (task c a t)).q t
  p t := (D (task c a t)).p t
  h t := (D (task c a t)).h t
  tape t i := (D (c t i)).tape t i

variable {c a D} {dye : Z → Paint Z} {src : Z → Word N}
variable (R : ∀ i, Full M (src i) T (D i))
  (H : ∀ i, Match T i c (dye i) x (src i) a (D i))

include H in
theorem joinFront {t : ℕ} (ht : t < T) :
    front (D (task c a (t+1))) (src (task c a (t+1))) (t+1) =
    front (D (task c a t)) (src (task c a t)) (t+1) := by
  by_cases he : task c a t = task c a (t+1)
  · rw [he]
  exact ((H _).edge t ht (fun e => he (e.mpr rfl))).symm.trans
    ((H _).edge t ht (fun e => he (e.mp rfl).symm))

include H in
theorem joinCell {t : ℕ} (ht : t < T) (i : ℕ) :
    (weave c a D).tape (t+1) i = (D (c t i)).tape (t+1) i := by
  change (D (c (t+1) i)).tape (t+1) i = _
  by_cases he : c t i = c (t+1) i
  · rw [he]
  exact ((H _).cut t ht i (fun e => he (e.mpr rfl))).symm.trans
    ((H _).cut t ht i (fun e => he (e.mp rfl).symm))

include R H in
theorem readWeave (ra : Full M x T a)
    (copy : ∀ i, ∀ j ∈ part T N c a i, y j = src i j) :
    ∀ t ≤ T, symbol y ((D (task c a t)).p t) =
      symbol (src (task c a t)) ((D (task c a t)).p t) := by
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => simp [(R _).2, symbol]
  | of_succ t ht ih =>
    let i := task c a t
    have r := (R i).1
    by_cases eq : (D i).p (t+1) = (D i).p t
    · have f := joinFront H ht
      simp only [front, Prod.mk.injEq] at f
      rw [f.2.2.2,f.2.2.1] at ih
      change symbol y ((D i).p t) = symbol (src i) ((D i).p t)
      rw [← eq]
      exact ih
    have inc := r.inc ht
    have bd := (r.bound (show t+1 ≤ T from ht)).1
    have hp : (D i).p t < N := by omega
    let j : Fin N := ⟨(D i).p t,hp⟩
    have hj : j ∈ part T N c a i := by
      rw [(H i).parts ra (R i), inPart]
      exact ⟨t,ht,⟨rfl,show (D i).p (t+1) = (D i).p t + 1 by omega⟩,
        ((H i).active t ht.le).mp rfl⟩
    change symbol y ((D i).p t) = symbol (src i) ((D i).p t)
    simp only [symbol, dif_pos hp]
    exact congrArg some (copy i j hj)

include H in
theorem owner {t : ℕ} (ht : t ≤ T) :
    c t ((D (task c a t)).h t) = task c a t :=
  ((H _).own t ht _).mpr (((H _).active t ht).mp rfl)

include R H in
theorem splice (ra : Full M x T a)
    (copy : ∀ i, ∀ j ∈ part T N c a i, y j = src i j) :
    Full M y T (weave c a D) := by
  refine ⟨⟨(R _).1.start,(R _).1.zero,(R _).1.home,
    fun i => (R _).1.blank i,?_,?_,(R _).1.accept⟩,(R _).2⟩
  · intro t ht
    have f := joinFront H ht
    simp only [front, Prod.mk.injEq] at f
    obtain ⟨adv,dir,hs,hm,hp⟩ := (R (task c a t)).1.next t ht
    refine ⟨adv,dir,?_,?_,?_⟩
    · rw [joinCell H ht]
      simp only [weave, f.1, readWeave R H ra copy t ht.le, owner H ht.le]
      exact hs
    · exact f.2.1.trans hm
    · exact f.2.2.1.trans hp
  · intro t ht i hi
    rw [joinCell H ht]
    apply (R _).1.idle t ht
    intro he
    have e : task c a t = c t i := ((H _).active t ht.le).mpr (by
      unfold task
      rw [← he]
      exact ((H _).own t ht.le i).mp rfl)
    apply hi
    change i = (D (task c a t)).h t
    rw [e]
    exact he
end Direct
