import MCSP.Direct.LoadedRate
import MCSP.Direct.Full

namespace Direct.Loaded
open Filter Finset
open scoped Classical
noncomputable section

variable {Q Γ : Type} [Fintype Q] {n s d w : ℕ}

def loss (w : ℕ) := 2*(8192*w^3)
def bitsPerCore (n s d : ℕ) := 2^n.log2*Orbit.length n s d

theorem coreScale (h : Orbit.Ready n s d) (e : n ≤ w*d) :
    n*s ≤ loss w * bitsPerCore n s d ∧ bitsPerCore n s d ≤ n*s := by
  have hn := h.positive.trans_le h.width
  have l : n < 2^n.log2 * 2 := by simpa only [pow_succ] using (Nat.lt_log2_self (n := n))
  exact ⟨by unfold loss bitsPerCore; linarith only [Nat.mul_le_mul l.le (h.mass e)],
    Nat.mul_le_mul (Nat.log2_self_le hn.ne') h.le⟩

theorem finite (M : TM Q Γ) (h : Orbit.Ready n s d) (hw : 0 < w) (e : n ≤ w*d)
    {g : ℕ} (hg : 0 < g) (qa : Fintype.card Q + 1 ≤ 2^g)
    (big : 16*(96*loss w)*g*loss w ≤ s)
    (room : 4*(96*loss w)*n*s ≤ 2^n)
    (sound : ∀ y, accepts M y → y ∈ yes (binaryAddress n) s) :
    #{a | fast M (2^n*n*s/(loss w * factor (96*loss w) g)) (Orbit.samples n s d a)} *
      2^((bitsPerCore n s d + 1)/2) ≤ Fintype.card (Orbit.Seed n s d) := by
  let B := loss w
  let b := 96*B
  let L := bitsPerCore n s d
  have bp : 0 < B := by unfold B loss; positivity
  have pb : 0 < b := by unfold b; positivity
  have hn := h.positive.trans_le h.width
  have ps : 0 < s := lt_of_lt_of_le (by change 0 < 16*b*g*B; positivity) big
  obtain ⟨lo,hi⟩ : n*s ≤ B*L ∧ L ≤ n*s := coreScale h e
  have large : 16*b*g*n ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ bp
    change 16*b*g*B ≤ s at big
    linarith only [lo,Nat.mul_le_mul_left n big]
  have room' : 4*b*L ≤ 2^n := by
    rw [mul_assoc (4*_) n s] at room
    exact (Nat.mul_le_mul_left _ hi).trans room
  have few : (yes (binaryAddress n) s).card ≤ 2^(b*(L/8)) := by
    have sz : n+s+2 ≤ 2^n := by
      linarith only [h.sparse,Nat.le_mul_of_pos_left s hn,Nat.le_mul_of_pos_right n ps,hn]
    apply ((yesSize (binaryAddress n) s).trans (description_bound hn ps sz)).trans
    apply Nat.pow_le_pow_right (by decide)
    have ll : 16 ≤ L := le_trans (by
      exact ((Nat.le_mul_of_pos_right 16 pb).trans
        (Nat.le_mul_of_pos_right _ hg)).trans (Nat.le_mul_of_pos_right _ hn)) large
    have a : L ≤ 16*(L/8) := by omega
    unfold b
    linarith only [lo,Nat.mul_le_mul_left B a]
  have sp : Spread (Orbit.samples n s d) (Few (2^n.log2) (Orbit.length n s d))
      (Fintype.card (Orbit.Seed n s d)) := by
    rw [Orbit.samples,dif_pos h]
    exact (Orbit.source h).choose_spec.2.1
  have t : 2^n*n*s/(B * factor b g) ≤ 2^n*L/factor b g := by
    rw [← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    apply Nat.div_le_of_le_mul
    linarith only [Nat.mul_le_mul_left (2^n) lo]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (loadedTail (by positivity) hn pb hg qa large room' few sound sp)
  intro a ha
  obtain ⟨p,l,le,r⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨p,l,le.trans t,r⟩

/-- One and the same polynomial sample as in the streaming theorem.
The constant in the tail exponent is independent of the machine. -/
def Tail (S : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ {Q Γ : Type} [Fintype Q] (M : TM Q Γ), ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    (∀ y, accepts M y → y ∈ yes (binaryAddress n) (S n)) →
    #{a | fast M (2^n*n*S n/C) (Orbit.samples n (S n) (n/c) a)} *
      2^((bitsPerCore n (S n) (n/c) + 1)/2) ≤ Fintype.card (Orbit.Seed n (S n) (n/c))

theorem fromGrowth {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    {c : ℕ} (hc : 2/μ < (c : ℝ)) : Tail S c := by
  intro Q Γ _ M
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  have cp : 0 < c := by exact_mod_cast pc
  let w := 2*c
  let B := loss w
  let b := 96*B
  let g := Fintype.card Q + 1
  have pw : 0 < w := by unfold w; positivity
  have pb : 0 < B := by unfold B loss; positivity
  have p : 0 < b := by unfold b; positivity
  have pg : 0 < g := Nat.succ_pos _
  have h : 1 < (2:ℝ)^μ := Real.one_lt_rpow (by norm_num) hp
  have r : 1 < (2:ℝ)/(2:ℝ)^μ := by
    rw [one_lt_div (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hu
  refine ⟨B * factor b g, by unfold factor; positivity,?_⟩
  filter_upwards [Orbit.growthAt hp hu bounds hc,dominates (2*(16*b*g*B)) 0 h,
    dominates (4*b) 1 r] with n hn lo hi
  have big : 16*b*g*B ≤ S n := by
    push_cast at lo
    have a : (16:ℝ)*b*g*B ≤ S n := by linarith only [lo,(bounds n).1]
    exact_mod_cast a
  have room : 4*b*n*S n ≤ 2^n := by
    rw [div_pow,pow_one,le_div_iff₀ (by positivity)] at hi
    have z := (mul_le_mul_of_nonneg_left (bounds n).2
      (show 0 ≤ ((4*b:ℕ) : ℝ)*n by positivity)).trans hi
    exact_mod_cast z
  exact finite M hn.1 pw hn.2 pg Nat.lt_two_pow_self.le big room

theorem tail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {c : ℕ} (hc : 2/μ < (c : ℝ)) :
    Tail (dyadic μ) c := fromGrowth hp hu (bracket hp) hc

theorem roundedTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {c : ℕ} (hc : 2/μ < (c : ℝ)) :
    Tail (threshold μ) c := fromGrowth hp hu (roundedBracket hp) hc

def Hard (M : TM Q Γ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (S n)) →
    ∃ y ∈ yes (binaryAddress n) (S n), accepts M y ∧
      ∀ t l, run M y t l → 2^n*n*S n < C*t

theorem hard (M : TM Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {S : ℕ → ℕ}
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n) :
    Hard M S := by
  obtain ⟨c,hc⟩ := exists_nat_gt (2/μ)
  obtain ⟨C,hC,h⟩ := fromGrowth hp hu bounds hc M
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Orbit.growthAt hp hu bounds hc] with n hn hr
  intro correct
  have e := hn fun y => (correct y).mp
  let X := Orbit.samples n (S n) (n/c)
  have slow : ∃ a, ¬fast M (2^n*n*S n/C) (X a) := by
    by_contra! all
    have eq : (univ.filter fun a => fast M (2^n*n*S n/C) (X a)) = univ :=
      filter_true_of_mem (fun a _ => all a)
    unfold X at eq
    rw [eq,card_univ] at e
    have pos : 0 < bitsPerCore n (S n) (n/c) := by
      have := hr.1.heightPos
      have := hr.1.positive
      unfold bitsPerCore Orbit.length
      positivity
    exact (not_lt.mpr e) (lt_mul_of_one_lt_right Fintype.card_pos
      (Nat.one_lt_two_pow (by omega)))
  obtain ⟨a,ha⟩ := slow
  have yesX : X a ∈ yes (binaryAddress n) (S n) := Orbit.supported _ _ _ _
  refine ⟨X a,yesX,(correct _).mpr yesX,?_⟩
  intro t l r
  rw [mul_comm C,← Nat.div_lt_iff_lt_mul hC]
  exact lt_of_not_ge fun le => ha ⟨t,le,l,r⟩

theorem mcsp (M : TM Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    Hard M (dyadic μ) := hard M hp hu (bracket hp)

theorem roundedMCSP (M : TM Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    Hard M (threshold μ) := hard M hp hu (roundedBracket hp)

end
end Direct.Loaded
