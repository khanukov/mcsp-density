import MCSP.Density

/-! Run-level semantics. M is a full strip, Q the tuple of boundary
    control, time, head and cursor. A transition may be nondeterministic.
    A private M is retained while the program visits other strips. -/
namespace MCSP
open scoped Classical
variable {S R M Q W : Type} {V : R → Type}

/-- A run uses exactly one record's projection. Its relation describes
    execution between its two public boundary values on the local strip. -/
structure Visit (S Q M : Type) {R : Type} (V : R → Type) where
  owner : R
  strip : S
  src : Q
  dst : Q
  step : V owner → M → M → Prop
  enter : Option M
  leave : Option M

abbrev Plan (S Q M : Type) {R : Type} (V : R → Type) := List (Visit S Q M V)

/-- None keeps a strip private. Some publishes its agreed snapshot. -/
def port (r : R) : Option M → M ⊕ R
  | some m => .inl m
  | none => .inr r

/-- Public checks on the schedule, including every epoch handoff. -/
def Linked [DecidableEq S] (last : Q → Prop) :
    Plan S Q M V → Q → (S → M ⊕ R) → Prop
  | [], q, _ => last q
  | h :: a, q, p => q = h.src ∧ p h.strip = port h.owner h.enter ∧
    Linked last a h.dst (Function.update p h.strip (port h.owner h.leave))

/-- A single donor witnesses all visits by one record. -/
def Private (π : ∀ r, W → V r) (x : W) (r : R) :
    Plan S Q M V → M → Prop
  | [], _ => True
  | h :: a, m =>
    if h.owner = r then
      ∃ u, h.step (π h.owner x) (h.enter.getD m) u ∧
        (∀ v, h.leave = some v → u = v) ∧ Private π x r a u
    else Private π x r a m

/-- Ordinary shared-memory semantics, with no access to donor identities,
    epoch flags, private memories or snapshots. -/
def Executes [DecidableEq S] (π : ∀ r, W → V r) (z : W) (last : Q → Prop) :
    Plan S Q M V → Q → (S → M) → Prop
  | [], q, _ => last q
  | h :: a, q, tape => q = h.src ∧
    ∃ u, h.step (π h.owner z) (tape h.strip) u ∧
      Executes π z last a h.dst (Function.update tape h.strip u)

/-- A private buffer cannot also be open on a second strip.
    This follows by fixing each record's strip. -/
def WellPlaced (site : R → S) (p : S → M ⊕ R) : Prop :=
  ∀ s r, p s = .inr r → s = site r

def materialize (p : S → M ⊕ R) (mem : R → M) : S → M :=
  fun s => Sum.elim id mem (p s)

theorem replay_runs [DecidableEq S] (π : ∀ r, W → V r) (z : W)
    (donor : R → W) (last : Q → Prop) (site : R → S)
    (a : Plan S Q M V) (q : Q) (p : S → M ⊕ R) (mem : R → M)
    (place : WellPlaced site p)
    (fixed : ∀ h ∈ a, h.strip = site h.owner)
    (link : Linked last a q p)
    (matchInput : ∀ h ∈ a, π h.owner z = π h.owner (donor h.owner))
    (ok : ∀ r, Private π (donor r) r a (mem r)) :
    Executes π z last a q (materialize p mem) := by
  classical
  induction a generalizing q p mem with
  | nil => exact link
  | cons h a ih =>
    obtain ⟨hq, he, tail⟩ := link
    have own := ok h.owner
    rw [Private, if_pos rfl] at own
    obtain ⟨u, step, save, rest⟩ := own
    have start : materialize p mem h.strip = h.enter.getD (mem h.owner) := by
      unfold materialize
      rw [he]
      cases h.enter <;> rfl
    refine ⟨hq, u, ?_, ?_⟩
    · rw [start, matchInput h (by simp)]
      exact step
    let p' := Function.update p h.strip (port h.owner h.leave)
    let m' := Function.update mem h.owner u
    have hs := fixed h (by simp)
    have place' : WellPlaced site p' := by
      intro s r hv
      by_cases eq : s = h.strip
      · subst s
        simp only [p', Function.update_self] at hv
        cases hx : h.leave with
        | some m => simp [hx, port] at hv
        | none =>
          simp [hx, port] at hv
          exact hv ▸ hs
      · rw [show p' s = p s by simp [p', eq]] at hv
        exact place s r hv
    have invariant : Function.update (materialize p mem) h.strip u =
        materialize p' m' := by
      funext s
      by_cases eq : s = h.strip
      · subst s
        cases hx : h.leave with
        | some m => simp [materialize, p', hx, port, save m hx]
        | none => simp [materialize, p', hx, port, m']
      · simp only [materialize, p', Function.update_of_ne eq]
        cases hz : p s with
        | inl m => rfl
        | inr r =>
          have hr : r ≠ h.owner := by
            intro e
            subst r
            exact eq ((place _ _ hz).trans hs.symm)
          simp [m', hr]
    rw [invariant]
    apply ih h.dst p' m' place' (fun j hj => fixed j (by simp [hj])) tail
      (fun j hj => matchInput j (by simp [hj]))
    intro r
    by_cases eq : r = h.owner
    · subst r
      simpa only [m', Function.update_self] using rest
    · have other := ok r
      rw [Private, if_neg (Ne.symm eq)] at other
      simpa only [m', Function.update_of_ne eq] using other

/-- Compose a publicly linked plan and independent donor paths.
    The only input interface is the ability to join the disjoint projections. -/
theorem splice [DecidableEq S] (π : ∀ r, W → V r) (vals : ∀ r, Finset (V r))
    (A : Finset W) (parts : Finset R) (blank : M) (q : Q)
    (last : Q → Prop) (site : R → S) (a : Plan S Q M V)
    (link : Linked last a q (fun _ => .inl blank))
    (fixed : ∀ h ∈ a, h.strip = site h.owner)
    (listed : ∀ h ∈ a, h.owner ∈ parts)
    (sound : ∀ z, Executes π z last a q (fun _ => blank) → z ∈ A)
    (join : ∀ v : (r : ↥parts) → ↥(vals r),
      ∃ z, ∀ r : ↥parts, π r z = (v r).val)
    (witness : ∀ r ∈ parts, ∀ y ∈ vals r,
      ∃ x, π r x = y ∧ Private π x r a blank)
    (v : (r : ↥parts) → ↥(vals r)) :
    ∃ z ∈ A, ∀ r : ↥parts, π r z = (v r).val := by
  classical
  obtain ⟨z, agree⟩ := join v
  have donors : ∀ r, ∃ x, π r z = π r x ∧ Private π x r a blank := by
    intro r
    by_cases member : r ∈ parts
    · obtain ⟨x, hx, run⟩ := witness r member _ (v ⟨r,member⟩).property
      exact ⟨x, (agree ⟨r,member⟩).trans hx.symm, run⟩
    · refine ⟨z, rfl, ?_⟩
      suffices ∀ b : Plan S Q M V, (∀ h ∈ b, h.owner ∈ parts) →
          Private π z r b blank from this a listed
      intro b
      induction b with
      | nil => exact fun _ => trivial
      | cons h b ih =>
        intro sub
        have ne : h.owner ≠ r := by
          intro e
          exact member (e ▸ sub h (by simp))
        rw [Private, if_neg ne]
        exact ih fun j hj => sub j (by simp [hj])
  let f := fun r => (donors r).choose
  refine ⟨z, sound z ?_, agree⟩
  exact replay_runs π z f last site a q (fun _ => .inl blank) (fun _ => blank)
    (by intro s r he; cases he) fixed link
    (fun h _ => (donors h.owner).choose_spec.1) (fun r => (donors r).choose_spec.2)

end MCSP
