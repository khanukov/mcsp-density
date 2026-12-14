import MCSP.Direct.Probability

/-! Hamming neighborhoods of small circuits and translations of the source.
All volume estimates are integer inequalities. -/
namespace Direct.Gap
open Finset
open scoped Classical
noncomputable section
variable {N n t r : ℕ}

def flip (e : Finset (Fin N)) (x : Word N) : Word N :=
  fun i => if i ∈ e then !(x i) else x i

def errors (x y : Word N) : Finset (Fin N) := univ.filter fun i => x i ≠ y i

theorem recover (x y : Word N) : flip (errors x y) x = y := by
  funext i
  simp only [flip,errors,mem_filter,mem_univ,true_and]
  cases x i <;> cases y i <;> decide

theorem flip_errors (e : Finset (Fin N)) (x : Word N) : errors x (flip e x) = e := by
  ext i
  by_cases h : i ∈ e <;> simp [flip,errors,h]

theorem spread {Z : Type} [Fintype Z] {X : Z → Word N}
    {P : Finset (Fin N) → Prop} {D : ℕ} (h : Spread X P D) (e : Finset (Fin N)) :
    Spread (fun a => flip e (X a)) P D := by
  intro J p w
  apply le_trans _ (h J p (mask J (flip e w)))
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro a ha
  obtain ⟨m,rfl⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨m,?_⟩
  funext i
  by_cases u : i ∈ J <;> by_cases v : i ∈ e <;> simp [mask,flip,u,v]

def masks (N r : ℕ) := (univ : Finset (Fin N)).powerset.filter fun e => e.card ≤ r

theorem weighted (N r : ℕ) : (masks N r).card * 4^(N-r) ≤ 5^N := by
  have h := sum_pow_mul_eq_add_pow (1 : ℕ) 4 (univ : Finset (Fin N))
  simp only [card_univ,Fintype.card_fin,one_pow,one_mul,show (1:ℕ)+4 = 5 by rfl] at h
  rw [← h,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (show masks N r ⊆
    (univ : Finset (Fin N)).powerset from filter_subset _ _))
  apply sum_le_sum
  intro e he
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_filter.mp he).2 N)

theorem volume (N : ℕ) : (masks N (N/4)).card^6 ≤ 2^(5*N) := by
  have z := Nat.pow_le_pow_left (weighted N (N/4)) 6
  rw [mul_pow,← pow_mul,← pow_mul 5 N 6,pow_mul' 5 N 6] at z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^((N-N/4)*6) by positivity)
  apply z.trans
  apply le_trans (Nat.pow_le_pow_left (by decide : 5^6 ≤ (2:ℕ)^14) N)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def close (n t r : ℕ) : Finset (Word (2^n)) :=
  ((yes (binaryAddress n) t) ×ˢ masks (2^n) r).image (fun z => flip z.2 z.1)

theorem mem_close (y : Word (2^n)) : y ∈ close n t r ↔
    ∃ x ∈ yes (binaryAddress n) t, (errors x y).card ≤ r := by
  constructor
  · intro h
    obtain ⟨⟨x,e⟩,p,rfl⟩ := mem_image.mp h
    obtain ⟨hx,he⟩ := mem_product.mp p
    exact ⟨x,hx,by rw [flip_errors]; exact (mem_filter.mp he).2⟩
  rintro ⟨x,hx,e⟩
  exact mem_image.mpr ⟨(x,errors x y),mem_product.mpr ⟨hx,mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),e⟩⟩,recover x y⟩

def ceiling (n : ℕ) := 2^n / (64*n)

theorem room (n : ℕ) : 64*n*ceiling n ≤ 2^n := Nat.mul_div_le _ _

theorem sparse (hn : 0 < n) (ht : 0 < t) (space : 64*n*t ≤ 2^n) :
    (close n t (2^n/4)).card ^ 96 ≤ 2^(89*2^n) := by
  have sz : n+t+2 ≤ 2^n := by
    linarith only [space,Nat.le_mul_of_pos_left t hn,Nat.le_mul_of_pos_right n ht,hn]
  have h := (yesSize (binaryAddress n) t).trans (description_bound hn ht sz)
  have u : (close n t (2^n/4)).card ≤ 2^(6*n*t) * (masks (2^n) (2^n/4)).card := by
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_right _ h
  apply (Nat.pow_le_pow_left u 96).trans
  rw [mul_pow,← pow_mul,show 96 = 6*16 by rfl,pow_mul _ 6 16]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (volume (2^n)) 16)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [space]

end
end Direct.Gap
