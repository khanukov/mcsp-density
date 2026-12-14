import MCSP.Direct.Sweeps
import MCSP.Direct.Loaded

/-! Compile a Mealy sweep on an already delimited track to physical steps.
The forward states are tagged false. The returning states are tagged true.
No size parameter occurs in the transition table. -/
namespace Direct.Checker
open Loaded
noncomputable section

variable {A C Q Γ : Type}

/-- A finite fragment, with both endpoints specified. -/
inductive Segment (M : TM Q Γ) :
    Q → ℕ → (ℕ → Γ) → ℕ → Q → ℕ → (ℕ → Γ) → Prop where
  | nil {q i X} : Segment M q i X 0 q i X
  | more {q i X p a d t r j Y} : M.step q (X i) p a d →
      Segment M p (move i d) (Function.update X i a) t r j Y →
      Segment M q i X (t+1) r j Y

variable {M : TM Q Γ} {q p r : Q} {X Y Z : ℕ → Γ} {i j k t u : ℕ}

theorem Segment.follow (h : Segment M q i X t p j Y) (e : Segment M p j Y u r k Z) :
    Segment M q i X (t+u) r k Z := by
  induction h with
  | nil => simpa using e
  | more s _ ih =>
    rw [Nat.succ_add]
    exact .more s (ih e)

theorem Segment.exec (h : Segment M q i X t p j Y) {l : Log Q} (e : Exec M p j Y u l) :
    ∃ l', Exec M q i X (t+u) l' := by
  induction h with
  | nil => rw [zero_add]; exact ⟨_,e⟩
  | more s _ ih =>
    obtain ⟨a,w⟩ := ih e
    rw [Nat.succ_add]
    exact ⟨_,.next s w⟩

def action (f : C → A → C × A) : Option Bool × C → Option A → (Option Bool × C) × Option A × Option Bool
  | (some false,c), some a => ((some false,(f c a).1),some (f c a).2,some true)
  | (some false,c), none => ((some true,c),none,some false)
  | (some true,c), some a => ((some true,c),some a,some false)
  | (some true,c), none => ((none,c),none,none)
  | (none,c), a => ((none,c),a,none)

def hardware (f : C → A → C × A) (start : C) : TM (Option Bool × C) (Option A) where
  start := (some false,start)
  init := fun _ => none
  final := fun q => q.1 = none
  step := fun q a p b d => q.1 ≠ none ∧ (p,b,d) = action f q a

def patch (W : ℕ → Option A) : ℕ → List A → ℕ → Option A
  | _, [] => W
  | i, a::as => Function.update (patch W (i+1) as) i (some a)

theorem patch_before (W : ℕ → Option A) (xs : List A) (lt : j < i) :
    patch W i xs j = W j := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [patch,Function.update_of_ne lt.ne,ih (by omega)]

theorem patch_after (W : ℕ → Option A) (xs : List A) (ge : i + xs.length ≤ j) :
    patch W i xs j = W j := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons] at ge
    rw [patch,Function.update_of_ne (show j ≠ i by omega),ih (by omega)]

theorem patch_update (W : ℕ → Option A) (xs : List A) (a : Option A) (lt : j < i) :
    patch (Function.update W j a) i xs = Function.update (patch W i xs) j a := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [patch,ih (by omega),patch,Function.update_comm lt.ne]

theorem implement (f : C → A → C × A) (start c : C) (W : ℕ → Option A) (xs : List A)
    (stop : W (i + xs.length) = none) :
    Segment (hardware f start) (some false,c) i (patch W i xs) (2*xs.length+1)
      (some true,(scan f c xs).1) (i-1) (patch W i (scan f c xs).2) := by
  induction xs generalizing c W i with
  | nil =>
    simp only [List.length_nil,add_zero] at stop
    simp only [List.length_nil,patch,scan,mul_zero]
    apply Segment.more (p := (some true,c)) (a := W i) (d := some false)
    · refine ⟨by simp,?_⟩
      rw [stop]; rfl
    · rw [Function.update_eq_self]
      exact .nil
  | cons a xs ih =>
    let u := some (f c a).2
    have h : Function.update (patch W i (a::xs)) i u =
        patch (Function.update W i u) (i+1) xs := by
      rw [patch,Function.update_idem,patch_update W xs u (Nat.lt_succ_self i)]
    have hi : Function.update W i u (i+1+xs.length) = none := by
      rw [Function.update_of_ne (by omega : i+1+xs.length ≠ i)]
      simpa only [List.length_cons,add_assoc,add_comm 1 xs.length] using stop
    have e := ih (f c a).1 _ hi
    rw [patch_update W (scan f (f c a).1 xs).2 u (Nat.lt_succ_self i),Nat.add_sub_cancel] at e
    rw [List.length_cons,show 2*(xs.length+1)+1 = (2*xs.length+1+1)+1 by omega]
    apply Segment.more (p := (some false,(f c a).1)) (a := u) (d := some true)
    · refine ⟨by simp,?_⟩
      rw [patch,Function.update_self]
      rfl
    · rw [h,move]
      refine e.follow (u := 1) ?_
      apply Segment.more (p := (some true,(scan f (f c a).1 xs).1)) (a := u) (d := some false)
      · refine ⟨by simp,?_⟩
        rw [Function.update_self]
        rfl
      · rw [Function.update_idem,scan,patch]
        exact .nil

/-- Delimit the left edge too, then halt on that delimiter. -/
theorem roundTrip (f : C → A → C × A) (c : C) (W : ℕ → Option A) (xs : List A)
    (hi : 0 < i) (home : W (i-1) = none) (stop : W (i + xs.length) = none) :
    Segment (hardware f c) (some false,c) i (patch W i xs) (2*xs.length+2)
      (none,(scan f c xs).1) (i-1) (patch W i (scan f c xs).2) := by
  refine (implement f c c W xs stop).follow (u := 1) ?_
  apply Segment.more (p := (none,(scan f c xs).1)) (a := patch W i (scan f c xs).2 (i-1))
    (d := none)
  · refine ⟨by simp,?_⟩
    rw [patch_before W _ (by omega : i-1 < i),home]
    rfl
  · rw [Function.update_eq_self]
    exact .nil

theorem forced {f : C → A → C × A} {c : C} {X Y : ℕ → Option A}
    {a b : Option Bool × C} {l : Log (Option Bool × C)}
    (h : Segment (hardware f c) a i X t b j Y) (done : b.1 = none)
    (e : Exec (hardware f c) a i X u l) : t = u := by
  induction h generalizing u l with
  | nil =>
    cases e with
    | stop => rfl
    | next s => exact (s.1 done).elim
  | more s _ ih =>
    cases e with
    | stop z => exact (s.1 z).elim
    | next p r =>
      obtain ⟨e₁,e₂,e₃⟩ := (show _ ∧ _ ∧ _ from by
        simpa only [Prod.mk.injEq] using s.2.trans p.2.symm)
      cases e₁
      cases e₂
      cases e₃
      exact congrArg Nat.succ (ih done r)


/-- Same transition relation on the work tape, with stationary input. -/
def stationary (M : TM Q Γ) : Machine Q Γ where
  start := M.start
  blankSymbol := M.init none
  final := M.final
  step := fun a _ b r y adv d => adv = false ∧ M.step a b r y d

/-- A path fragment on the stream machine. Both endpoints are supplied,
so this makes no assumption that a prepared work tape is initially blank. -/
theorem Segment.stream {N : ℕ} (x : Word N) (cursor : ℕ) (pc : cursor ≤ N)
    (h : Segment M q i X t p j Y) :
    ∃ a : Path Q Γ, a.q 0 = q ∧ a.h 0 = i ∧ a.tape 0 = X ∧
      a.q t = p ∧ a.h t = j ∧ a.tape t = Y ∧ (∀ s, a.p s = cursor) ∧
      (∀ s < t, ∃ adv dir,
        (stationary M).step (a.q s) (symbol x (a.p s)) (a.tape s (a.h s))
          (a.q (s+1)) (a.tape (s+1) (a.h s)) adv dir ∧
        a.h (s+1) = move (a.h s) dir ∧
        a.p (s+1) = min N (a.p s + (if adv then 1 else 0))) ∧
      (∀ s < t, ∀ l, l ≠ a.h s → a.tape (s+1) l = a.tape s l) := by
  induction h with
  | @nil q i X =>
    exact ⟨⟨fun _ => q,fun _ => cursor,fun _ => i,fun _ => X⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ e => (Nat.not_lt_zero _ e).elim,
      fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | @more q i X p a d t r j Y s _ ih =>
    obtain ⟨b,bq,bh,bt,qf,hf,tf,pos,st,idle⟩ := ih
    refine ⟨⟨(fun u => Nat.casesOn u q b.q), (fun u => Nat.casesOn u cursor b.p), (fun u => Nat.casesOn u i b.h),
      (fun u => Nat.casesOn u X b.tape)⟩,rfl,rfl,rfl,qf,hf,tf,?_,?_,?_⟩
    · rintro (_|s)
      · rfl
      exact pos s
    · rintro (_|u) hu
      · refine ⟨false,d,⟨rfl,?_⟩,bh,?_⟩
        · change M.step q (X i) (b.q 0) (b.tape 0 i) d
          rw [bq,bt,Function.update_self]
          exact s
        · change b.p 0 = min N (cursor + 0)
          rw [pos,add_zero,min_eq_right pc]
      exact st u (Nat.lt_of_succ_lt_succ hu)
    · rintro (_|u) hu l ne
      · change b.tape 0 l = X l
        rw [bt,Function.update_of_ne (show l ≠ i from ne)]
      exact idle u (Nat.lt_of_succ_lt_succ hu) l ne

/-- A length-independent transition table for moving a track one cell,
including the final delimiter test. -/
theorem moveTrack (c : A) (W : ℕ → Option A) (xs : List A) (a : A)
    (hi : 0 < i) (home : W (i-1) = none) (stop : W (i + xs.length + 1) = none) :
    Segment (hardware (fun q x => (x,q)) c) (some false,c) i
      (patch W i (xs ++ [a])) (2*(xs.length+1)+2) (none,a) (i-1)
      (patch W i (c :: xs)) := by
  have e := roundTrip (fun q x => (x,q)) c W (xs ++ [a]) hi home
    (by simpa [add_assoc] using stop)
  have s := carry c a xs
  unfold drag at s
  rw [s,List.length_append,List.length_singleton] at e
  exact e

end
end Direct.Checker
