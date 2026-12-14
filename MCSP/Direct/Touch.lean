import MCSP.Direct.Encoding
/-! Direct bit-input argument. Every partially covered aligned block
    either contains a cursor at a change of ownership, or contains EOF. -/
namespace Direct
variable {Γ : Type} {g : ℕ}
open Finset
open scoped Classical
noncomputable section
variable {Q : Type} {N T b k W m K : ℕ} {M : Machine Q Γ} {x : Word N} {a : Path Q Γ}

def indices (m : ℕ) (J : Finset (Fin N)) := J.image fun i => i.val / m
def Few (m K : ℕ) (J : Finset (Fin N)) := (indices m J).card ≤ K

theorem steady {Z : Type} (g : ℕ → Z) (z : Z) (r : Run M x T a) (j : ℕ)
    (clean : j ∉ (flips T g z).image (fun t => a.p (t+1) / m))
    {s t : ℕ} (h : s ≤ t) (ht : t ≤ T) (hs : a.p s / m = j) (hu : a.p t / m = j) :
    g s = z ↔ g t = z := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t le ih =>
    have he : a.p t / m = j := by
      have h₁ := Nat.div_le_div_right (c := m) (r.mono le (by omega))
      have h₂ := Nat.div_le_div_right (c := m) (r.inc ht).1
      omega
    apply (ih (by omega) he).trans
    by_contra h'
    exact clean (mem_image.mpr ⟨t,atFlip ht h',hu⟩)

theorem block_count {Z : Type} (c : Paint Z) (z : Z) (r : Full M x T a) (hm : 0 < m) :
    m * (indices m (part T N c a z)).card ≤ (part T N c a z).card +
      m * ((flips T (task c a) z).card + 1) := by
  let J := part T N c a z
  let g := task c a
  let E := insert (N/m) ((flips T g z).image (fun t => a.p (t+1) / m))
  let enc := fun i : Fin N => (i.val % m, i.val / m)
  have sub : range m ×ˢ indices m J ⊆ J.image enc ∪ (range m ×ˢ E) := by
    rintro ⟨l,j⟩ hp
    obtain ⟨hl,hj⟩ := mem_product.mp hp
    have lt : l < m := mem_range.mp hl
    by_cases bad : j ∈ E
    · exact mem_union_right _ (mem_product.mpr ⟨hl,bad⟩)
    simp only [E,mem_insert,not_or] at bad
    obtain ⟨i,hi,e⟩ := mem_image.mp hj
    change i.val / m = j at e
    have less : j < N / m := lt_of_le_of_ne
      (e ▸ Nat.div_le_div_right i.isLt.le) bad.1
    have nl : (j+1)*m ≤ N := (Nat.le_div_iff_mul_le hm).mp less
    let u : Fin N := ⟨l+j*m,by rw [add_mul,one_mul] at nl; omega⟩
    have div : u.val / m = j := Nat.div_eq_of_lt_le (by dsimp [u]; omega)
      (by dsimp [u]; rw [add_mul,one_mul]; omega)
    have md : u.val % m = l := by
      have eq := Nat.mod_add_div u.val m
      rw [div,Nat.mul_comm m] at eq
      dsimp [u] at eq ⊢
      omega
    obtain ⟨s,hs,tk,col⟩ := inPart.mp hi
    obtain ⟨t,ht,take⟩ := r.taken u
    have a₁ : a.p s / m = j := tk.1.symm ▸ e
    have a₂ : a.p t / m = j := take.1.symm ▸ div
    have eq : g s = z ↔ g t = z := by
      rcases le_total s t with st | ts
      · exact steady g z r.1 j bad.2 st ht.le a₁ a₂
      · exact (steady g z r.1 j bad.2 ts hs.le a₂ a₁).symm
    exact mem_union_left _ (mem_image.mpr ⟨u,inPart.mpr ⟨t,ht,take,eq.mp col⟩,Prod.ext md div⟩)
  have sz := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_product,card_product,card_range] at sz
  exact sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left m
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))) _)

theorem touches (o : Fin b) (hk : 0 < k) (r : Full M x T a) (z : Color T N)
    (hm : 0 < m) (mw : m ≤ W) (cap : 2*k ≤ m*K)
    (cheap : cost W g k o a z < (part T N (paint T N k o a) a z).card) :
    Few m K (part T N (paint T N k o a) a z) := by
  apply Nat.le_of_mul_le_mul_left _ hm
  apply (block_count _ z r hm).trans
  apply le_trans _ cap
  have h := narrow o hk r.1 z
  have price : m * ((ports k o a z).card + 1) ≤ cost W g k o a z := by
    apply le_trans (Nat.mul_le_mul_right _ mw)
    unfold cost
    rw [mul_add,mul_one, mul_assoc 5]
    omega
  change _ + m * ((ports k o a z).card + 1) ≤ _
  omega
end
end Direct
