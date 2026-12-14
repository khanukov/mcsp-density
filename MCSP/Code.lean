import MCSP.Density

namespace MCSP
variable {R : Type}

/-- Two codes agreeing throughout their common prefix identify the
    same record. A fixed header that determines the length suffices. -/
def Separated (len : R → ℕ) (c : ∀ r, Fin (len r) → Bool) : Prop :=
  ∀ r s, (∀ j, ∀ h : j < len r, ∀ k : j < len s, c r ⟨j,h⟩ = c s ⟨j,k⟩) → r = s

theorem fixed_header (len : R → ℕ) (c : ∀ r, Fin (len r) → Bool)
    (b : ℕ) (short : ∀ r, b ≤ len r)
    (size : ∀ r s, (∀ j : Fin b,
      c r ⟨j,j.isLt.trans_le (short r)⟩ = c s ⟨j,j.isLt.trans_le (short s)⟩) →
       len r = len s)
    (unique : Function.Injective (fun r => (⟨len r, c r⟩ : Σ n, Fin n → Bool))) :
    Separated len c := by
  intro r s h
  have eq := size r s fun j => h _ _ _
  apply unique
  suffices ∀ (u v : ℕ) (f : Fin u → Bool) (g : Fin v → Bool),
      u = v → (∀ j, ∀ h : j < u, ∀ k : j < v, f ⟨j,h⟩ = g ⟨j,k⟩) →
      (⟨u,f⟩ : Σ n, Fin n → Bool) = ⟨v,g⟩ from this _ _ _ _ eq h
  intro u v f g e a
  subst v
  have he : f = g := funext fun i => a i i.isLt i.isLt
  rw [he]

/-- Construct the disjoint padding used by the integer density theorem. -/
theorem padded_code [Fintype R] (len : R → ℕ) (c : ∀ r, Fin (len r) → Bool)
    (d : ℕ) (bd : ∀ r, len r ≤ d) (sep : Separated len c) :
    Nonempty ((Σ r, Fin (2 ^ (d - len r))) ↪ Fin (2 ^ d)) := by
  classical
  let D := Σ r, Fin (d - len r) → Bool
  let pad : D → Fin d → Bool := fun z i =>
    if h : i.val < len z.1 then c z.1 ⟨i,h⟩
    else z.2 ⟨i.val - len z.1, by omega⟩
  have inj : Function.Injective pad := by
    rintro ⟨r,u⟩ ⟨s,v⟩ h
    have e : r = s := by
      apply sep
      intro j hr hs
      have a := congrFun h ⟨j,hr.trans_le (bd r)⟩
      simpa only [pad, dif_pos hr, dif_pos hs] using a
    subst s
    have uv : u = v := by
      funext i
      have bound := bd r
      have hlt : len r + i.val < d := by omega
      have hn : ¬len r + i.val < len r := by omega
      have a := congrFun h ⟨len r+i.val,hlt⟩
      simpa [pad, hn] using a
    rw [uv]
  have h := Fintype.card_le_of_injective pad inj
  apply Function.Embedding.nonempty_of_card_le
  simpa only [D, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

end MCSP
