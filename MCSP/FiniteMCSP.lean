import MCSP.Machine
import MCSP.Circuits
import MCSP.Selector
import MCSP.Code

/-! Concrete finite MCSP implication. Its two large construction obligations
    are explicit: compile accepting paths into records, and synthesize
    the polynomial source below the literal size threshold. -/
namespace MCSP
open Finset Machine
open scoped Classical
variable {B Q Γ R : Type} {b : ℕ}

/-- Per-seed input to the finite theorem. A run's transition relation
    must have genuine cell-by-cell paths, including the correct clock.
    The locator may vary with the selected seed and path. -/
structure TraceData (M : NTM Q Γ B) (idx : R → Finset (Fin b))
    (vals : ∀ r, Finset (Chunk idx B r)) (word : Fin b → B)
    (site lenRuns snaps : R → ℕ) (k w h : ℕ) where
  loc : ℕ → ℕ
  parts : Finset R
  plan : Schedule Q Γ B ℕ idx
  link : Linked (done M b h) plan (start M) (fun _ => .inl (fun _ : ℕ => M.blank))
  fixed : ∀ j ∈ plan, j.strip = site j.owner
  listed : ∀ j ∈ plan, j.owner ∈ parts
  paths : Physical M loc idx plan
  witness : ∀ r ∈ parts, ∀ y ∈ vals r, ∃ x : Fin b → B,
    proj idx r x = y ∧ Private (proj idx) x r plan (fun _ : ℕ => M.blank)
  occurs : ∀ r ∈ parts, proj idx r word ∈ vals r
  disjoint : ∀ r ∈ parts, ∀ s ∈ parts, ∀ j ∈ idx r, j ∈ idx s → r = s
  cover : b ≤ ∑ r ∈ parts, (idx r).card
  nonempty : ∀ r ∈ parts, 1 ≤ lenRuns r
  rbound : (∑ r ∈ parts, lenRuns r) ≤ 1 + h/w + b/k
  sbound : (∑ r ∈ parts, snaps r) ≤ 2*(b/k)

noncomputable def fast {F : Type} [Fintype F] (k : ℕ)
    (M : NTM Q Γ B) (h : ℕ) (src : (Fin k → F) → Fin b → B) :=
  univ.filter (fun i => Accepts M h (src i))

/-- Finite, certificate-conditional statement about exact MCSP.
    The numeric count is a bound on fast seeds; the second conjunct
    extracts an actual YES instance that accepts only after the horizon. -/
theorem finite_mcsp_tail {F K : Type} [Fintype R] [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra K F] (binary : Fintype.card K = 2)
    (n s k m g w h L t d : ℕ) (positive : 0 < t)
    (width : m * b = 2^n)
    (nodes : Fin b → F) (inj : Function.Injective nodes)
    (e : Fin m → F) (l : F →ₗ[K] K) (ind : LinearIndependent K e) (ne : l ≠ 0)
    (M : NTM Q Γ (Fin m → K))
    (pack : (Fin b → Fin m → K) ≃ Table n)
    (exactness : ∀ x, pack x ∈ yes n s ↔ ∃ H, Accepts M H x)
    (synthesis : ∀ i, pack (blocks k nodes (selector e l).toAddMonoidHom i) ∈ yes n s)
    (idx : R → Finset (Fin b)) (size : ∀ r, (idx r).card ≤ k)
    (vals : ∀ r, Finset (Chunk idx (Fin m → K) r))
    (site len runs snaps : R → ℕ) (bound : ∀ r, len r ≤ d)
    (code : ∀ r, Fin (len r) → Bool) (sep : Separated len code)
    (desc : ∀ r, len r ≤ 6*L + 8*L*runs r + g*w*snaps r)
    (compile : ∀ i, Accepts M h (blocks k nodes (selector e l).toAddMonoidHom i) →
       Nonempty (TraceData M idx vals (blocks k nodes (selector e l).toAddMonoidHom i)
         site runs snaps k w h))
    (sparse : (3 * ((n+s+2) * (n+s+2)))^s * (n+s+2) ≤ 2 ^ (2^n / 2))
    (small : 2 * budget g w b k h L t < 2^n) :
    (fast k M h (blocks k nodes (selector e l).toAddMonoidHom)).card * 2 ^ t ≤
        Fintype.card (Fin k → F) ∧
    ∃ x, pack x ∈ yes n s ∧ (∃ H, Accepts M H x) ∧ ¬Accepts M h x := by
  classical
  let src := blocks k nodes (selector e l).toAddMonoidHom
  let D := fast k M h src
  let A := (yes n s).image pack.symm
  obtain ⟨pad⟩ := padded_code len code d bound sep
  have count : D.card * 2 ^ t ≤ Fintype.card (Fin k → F) := by
    refine block_tail k m g w h L t d nodes (selector e l).toAddMonoidHom
      inj (selector_onto e l ind ne) (by rw [Fintype.card_fun, Fintype.card_fin, binary])
      idx size vals A D (fun _ : ℕ => M.blank) (start M) (done M b h) site len runs snaps
      bound pad desc ?_ ?_ ?_
    · intro i hi
      obtain ⟨c⟩ := compile i (mem_filter.mp hi).2
      refine ⟨⟨c.parts, c.plan, c.link, c.fixed, c.listed, ?_, c.witness, c.occurs,
        c.disjoint, ?_, c.nonempty, ?_, ?_⟩⟩
      · intro z exec
        have ok := accepts_of_executes c.loc idx c.plan z h c.paths exec
        exact mem_image.mpr ⟨pack z, (exactness z).mpr ⟨h,ok⟩, pack.symm_apply_apply z⟩
      · simpa only [Fintype.card_fin] using c.cover
      · simpa only [Fintype.card_fin] using c.rbound
      · simpa only [Fintype.card_fin] using c.sbound
    · rw [Fintype.card_fin, width]
      exact card_image_le.trans ((circuit_count n s).trans sparse)
    · rw [Fintype.card_fin, width]
      exact small
  refine ⟨count, ?_⟩
  have missing : ∃ i, ¬Accepts M h (src i) := by
    by_contra! allfast
    have allD : D = univ := by
      ext i
      simp [D, fast, allfast]
    rw [allD, card_univ] at count
    have hpow : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) positive.ne'
    exact (Nat.not_lt_of_le count) (by
      simpa using Nat.mul_lt_mul_of_pos_left hpow (Fintype.card_pos (α := Fin k → F)))
  obtain ⟨i, hi⟩ := missing
  exact ⟨src i, synthesis i, (exactness _).mp (synthesis i), hi⟩

end MCSP
