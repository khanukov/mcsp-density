import MCSP.Direct.LoadedCount
namespace Direct.Loaded
open Finset Filter
open scoped Classical
noncomputable section

variable {N m k b D H T g n S : ℕ}

theorem layout (hm : 0 < m) (cover : 4*b*D ≤ N) (dv : m ∣ D) (space : m*k ≤ D) :
    ∃ J : Fin b → Finset (Fin N), Fits D J ∧ ∀ j, (J j).card = m*k ∧ Few m k (J j) := by
  let a (j : Fin b) := 4*j.val*D
  have fit (j : Fin b) : a j + D ≤ N := by
    have e := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 j.isLt)
    rw [Nat.mul_succ,add_mul] at e
    unfold a
    omega
  let atPos (j : Fin b) (i : Fin (m*k)) : Fin N :=
    ⟨a j + i.val,by have := fit j; omega⟩
  refine ⟨fun j => univ.image (atPos j),⟨cover,?_⟩,?_⟩
  · intro j i p
    obtain ⟨l,_,rfl⟩ := mem_image.mp p
    change a j ≤ a j + l.val ∧ a j + l.val < a j + D
    omega
  intro j
  constructor
  · have inj : Function.Injective (atPos j) := by
      intro i l e
      exact Fin.ext (Nat.add_left_cancel (show a j + i.val = a j + l.val from congrArg Fin.val e))
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  obtain ⟨u,hu⟩ : m ∣ a j := dvd_mul_of_dvd_right dv _
  have sub : indices m (univ.image (atPos j)) ⊆ Ico u (u+k) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    rw [mem_Ico,Nat.le_div_iff_mul_le hm,Nat.div_lt_iff_lt_mul hm]
    simp only [atPos,hu,add_mul,mul_comm u m,mul_comm k m]
    omega
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

def factor (b g : ℕ) := 256*b^2*g
variable {Q Γ Z : Type} [Fintype Q] [Fintype Z] {M : TM Q Γ} {X : Z → Word (2^n)}

/-- No time information is charged per crossing. Every qualifying
distribution has exponentially small mass on the fast set. -/
theorem loadedTail (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hg : 0 < g)
    (alpha : Fintype.card Q + 1 ≤ 2^g)
    (large : 16*b*g*n ≤ m*k) (space : 4*b*(m*k) ≤ 2^n)
    {A : Finset (Word (2^n))} (few : A.card ≤ 2^(b*(m*k/8)))
    (sound : ∀ y, accepts M y → y ∈ A)
    (sp : Spread X (Few m k) (Fintype.card Z)) :
    #{s | fast M (2^n*(m*k)/factor b g) (X s)} * 2^((m*k+1)/2) ≤ Fintype.card Z := by
  let L := m*k
  let D := m*(2^n/(4*b*m))
  let H := L/(16*b*g)
  have lp : 0 < L := lt_of_lt_of_le (by positivity) large
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro e; unfold L at lp; simp [e] at lp)
  have cov : 4*b*D ≤ 2^n := by
    unfold D; rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have fit : m*k ≤ D := by
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*b*m)).mpr
    linarith only [space]
  have dp := lp.trans_le fit
  have dlarge : 2^n ≤ 8*b*D := by
    have z := Nat.lt_div_mul_add (a := 2^n) (by positivity : 0 < 4*b*m)
    have h := (Nat.le_mul_of_pos_right m kp).trans fit
    unfold D at *
    linarith only [z,Nat.mul_le_mul_left b h]
  have hlarge : L ≤ 32*b*g*H := by
    have z := Nat.lt_div_mul_add (a := L) (by positivity : 0 < 16*b*g)
    have e : n ≤ H := (Nat.le_div_iff_mul_le (by positivity : 0 < 16*b*g)).mpr
      (by rw [mul_comm]; exact large)
    have u := Nat.le_mul_of_pos_right (b*g) (hn.trans_le e)
    unfold H at *
    linarith only [z,u]
  have bd : 2^n*(m*k)/factor b g ≤ D*H := by
    apply Nat.div_le_of_le_mul
    unfold factor
    change 2^n * L ≤ _
    linarith only [Nat.mul_le_mul dlarge hlarge]
  have num : Fintype.card (Code Q (2^n) b H) ≤ 2^(L/8) := by
    simp only [Code,Fintype.card_fun,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^n) (Nat.pow_le_pow_left alpha H)) b).trans
    rw [← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    have x : 16*b*n ≤ L := by
      linarith only [large,Nat.le_mul_of_pos_right (b*n) hg,show L = m*k from rfl]
    have y : H*(16*b*g) ≤ L := Nat.div_mul_le_self _ _
    linarith only [x,y]
  obtain ⟨J,p,a⟩ := layout (k := k) hm cov (dvd_mul_right m _) fit
  have law (j : Fin b) (w : Word (2^n)) :
      #{s | mask (J j) (X s) = w} * 2^L ≤ Fintype.card Z := by
    have e := sp (J j) (a j).2 w
    rwa [(a j).1] at e
  exact count hb dp p law sound few bd num (by omega)
