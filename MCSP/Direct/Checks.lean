import MCSP.Direct.Recursion
/-! Interfaces for reading the machine theorem and the asymptotic loss. -/
namespace Direct
open Filter Finset
open scoped Classical
noncomputable section
variable {N n m : ℕ}

-- The finite set used for exact recognition is exactly the set of tables
-- produced by an AND / OR / NOT wire construction of length at most m.
theorem yes_iff (A : Address N n) (x : Word N) :
    x ∈ yes A m ↔ ∃ j ≤ m, ∃ s, Build (init A) j s ∧ (fun i => bit (x i)) ∈ s := by
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hv
    refine ⟨m,le_rfl,s,reachable.mp hs,?_⟩
    simpa only [bit_read] using (show v ∈ s from h)
  · rintro ⟨j,le,s,g,h⟩
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨s,reachable.mpr (g.pad le),h⟩,
      funext fun i => read_bit (x i)⟩

theorem overhead_grows (b : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ r, b ≤ overhead r n := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N,h⟩ := ih
    refine ⟨max (b+1) (2^N),?_⟩
    intro n large r
    obtain ⟨l,k⟩ := max_le_iff.mp large
    have hn : n ≠ 0 := by omega
    cases r with
    | zero => exact l
    | succ r =>
      rw [overhead]
      have log := (Nat.le_log2 hn).mpr k
      have p : N ≤ inner n := by unfold inner; omega
      have q := h (inner n) p r
      have t := overhead_pos r (inner n) (by unfold inner; positivity)
      exact le_min l (by omega)

/-- This particular recursive loss really diverges. No fixed constant
    comparison can remove it from the inequality by itself. -/
theorem penalty_unbounded : Tendsto penalty atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,h⟩ := overhead_grows b
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold penalty
  exact (h n hn n).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem monotoneTail {S f t h : ℕ → ℕ} (base : ScaledTail S f t)
    {D : ℕ} (pos : 0 < D) (dom : ∀ᶠ n in atTop, 0 < f n ∧ f n ≤ D*h n) :
    ScaledTail S h t := by
  obtain ⟨c,hc,support,tail⟩ := base
  refine ⟨c,hc,support,?_⟩
  intro Q Γ _ _ M A
  obtain ⟨C,hC,low⟩ := tail M A
  refine ⟨C*D,Nat.mul_pos hC pos,?_⟩
  filter_upwards [low,dom] with n orig e
  intro sound
  have le : C*f n ≤ C*D*h n := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left C e.2
  have l : 2^n*S n/(C*D*h n) ≤ 2^n*S n/(C*f n) := Nat.div_le_div_left le (Nat.mul_pos hC e.1)
  apply le_trans _ (orig sound)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro a ha
  obtain ⟨p,j,lj,b⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨p,j,lj.trans l,b⟩

theorem iteratedTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) (j : ℕ) :
    ScaledTail (dyadic μ) (inner^[j]) speed := by
  apply monotoneTail (recursiveTail hp hu) (show 0 < 2*8^j by positivity)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop j] with n hn le
  have ub (r m : ℕ) : overhead r m ≤ 8^r * ((inner^[r]) m) := by
    induction r generalizing m with
    | zero => simp [overhead]
    | succ r ih =>
      rw [overhead,pow_succ,Function.iterate_succ_apply]
      exact (min_le_right _ _).trans
        ((Nat.mul_le_mul_left 8 (ih (inner m))).trans (le_of_eq (by ring)))
  unfold penalty
  rw [mul_assoc 2 (8^j)]
  exact ⟨Nat.mul_pos (by decide) (overhead_pos n n hn),
    Nat.mul_le_mul_left _ ((overhead_fixed le).trans (ub j n))⟩
end
end Direct
