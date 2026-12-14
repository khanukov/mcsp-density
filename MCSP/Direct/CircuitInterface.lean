import MCSP.Direct.Circuit
/-! Interfaces for reading the machine theorem. -/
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

end
end Direct
