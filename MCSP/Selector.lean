import MCSP.Source
namespace MCSP
open Finset
open scoped Classical
variable {K F J : Type} [Field K] [Field F] [Algebra K F]

noncomputable def selector (e : J → F) (l : F →ₗ[K] K) : F →ₗ[K] (J → K) where
  toFun y i := l (e i * y)
  map_add' := by intro u v; funext i; simp [mul_add]
  map_smul' := by intro c y; funext i; simp [mul_smul_comm]

/-- Every choice of linearly independent twist factors yields an onto
    block map. This avoids assuming the coordinate projection law. -/
theorem selector_onto [Fintype J] (e : J → F) (l : F →ₗ[K] K)
    (ind : LinearIndependent K e) (ne : l ≠ 0) :
    Function.Surjective (selector e l) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨f, nf, ann⟩ := (LinearMap.range (selector e l)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hn)
  let c := fun i => f (Pi.single i (1:K))
  have rep : ∀ y : J → K, f y = ∑ i, c i * y i := by
    intro y
    have p : y = ∑ i, y i • (Pi.single i (1:K) : J → K) := by
      funext j
      rw [sum_apply, sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    calc
      _ = f (∑ i, y i • (Pi.single i (1:K) : J → K)) := congrArg f p
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
  let t := ∑ i, c i • e i
  have nonzero : t ≠ 0 := by
    intro hz
    have hc := Fintype.linearIndependent_iff.mp ind c hz
    apply nf
    apply LinearMap.ext
    intro y
    rw [rep]
    simp [hc]
  apply ne
  ext z
  have hz : f (selector e l (z/t)) = 0 := ann (LinearMap.mem_range_self _ _)
  rw [rep] at hz
  calc
    l z = l (t * (z/t)) := by rw [mul_div_cancel₀ _ nonzero]
    _ = ∑ i, c i * selector e l (z/t) i := by
      unfold t
      rw [sum_mul, map_sum]
      apply sum_congr rfl
      intro i _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rfl
    _ = _ := hz

theorem twisted_block_fair {I : Type} [Fintype I] [Fintype F] [Fintype J]
    [Fintype K] (binary : Fintype.card K = 2)
    (e : J → F) (l : F →ₗ[K] K) (ind : LinearIndependent K e) (ne : l ≠ 0)
    (k : ℕ) (nodes : I → F) (inj : Function.Injective nodes)
    (size : Fintype.card I ≤ k) (y : I → J → K) :
    (univ.filter (fun x => blocks k nodes (selector e l).toAddMonoidHom x = y)).card *
      2 ^ (Fintype.card J * Fintype.card I) = Fintype.card (Fin k → F) := by
  classical
  have h := block_fair k (Fintype.card J) nodes (selector e l).toAddMonoidHom inj
    (selector_onto e l ind ne) size
    (by rw [Fintype.card_fun, binary]) y
  convert h using 2
  congr 2

end MCSP
