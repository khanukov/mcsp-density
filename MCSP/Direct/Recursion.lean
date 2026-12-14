import MCSP.Direct.Interpolate
import MCSP.Direct.Strong
/-! Recursive elementary rank bound and its MCSP consequence. -/
namespace Direct
open Filter Finset
open scoped Classical
noncomputable section

def inner (n : ℕ) := 2*(n.log2+1)

def overhead : ℕ → ℕ → ℕ
  | 0, n => n
  | l+1, n => min n (8*overhead l (inner n))

theorem overhead_pos (l n : ℕ) (hn : 0 < n) : 0 < overhead l n := by
  induction l generalizing n with
  | zero => exact hn
  | succ l ih =>
    rw [overhead]
    exact lt_min hn (Nat.mul_pos (by decide) (ih _ (by unfold inner; positivity)))

theorem overhead_le (l n : ℕ) : overhead l n ≤ n := by
  cases l with
  | zero => exact le_rfl
  | succ l => exact min_le_left _ _

theorem overhead_step (l n : ℕ) : overhead (l+1) n ≤ overhead l n := by
  induction l generalizing n with
  | zero => exact min_le_left _ _
  | succ l ih =>
    rw [overhead,overhead]
    exact min_le_min le_rfl (Nat.mul_le_mul_left _ (ih _))

theorem overhead_fixed {l n : ℕ} (h : l ≤ n) : overhead n n ≤ overhead l n := by
  have p : Antitone (fun t => overhead t n) := antitone_nat_of_succ_le (fun t => overhead_step t n)
  exact p h

theorem pointsEnough (n : ℕ) :
    2*(n/(n.log2+1)+1) ≤ 2^inner n := by
  have p : 2 ≤ 2^(n.log2+1) := Nat.le_self_pow (by omega) _
  have b : n/(n.log2+1)+1 ≤ 2^(n.log2+1) :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_log2_self)
  unfold inner
  rw [two_mul (n.log2+1),pow_add]
  exact Nat.mul_le_mul p b

theorem elementaryRank (l n : ℕ) (hn : 0 < n) :
    ∃ D ≤ n*overhead l n, Nonempty (Decomp (GaloisField 2 n) D) := by
  have base (j : ℕ) (hj : 0 < j) :
      Nonempty (Decomp (GaloisField 2 j) (j*j)) := by
    obtain ⟨B,_,_⟩ := fieldBasis j hj
    exact schoolbook B
  induction l generalizing n with
  | zero => exact ⟨n*n,le_rfl,base n hn⟩
  | succ l ih =>
    rw [overhead]
    by_cases earlier : n ≤ 8*overhead l (inner n)
    · rw [min_eq_left earlier]
      exact ⟨n*n,le_rfl,base n hn⟩
    rw [min_eq_right (le_of_not_ge earlier)]
    let h := n.log2+1
    let s := 2*(n/h+1)
    have hp : 0 < h := by unfold h; omega
    have hn' : 0 < inner n := by unfold inner; positivity
    have le : h ≤ n := (Nat.log2_lt hn.ne').mpr Nat.lt_two_pow_self
    have bound : s * inner n ≤ 8*n := by
      change 2*(n/h+1)*(2*h) ≤ 8*n
      linarith only [Nat.div_mul_le_self n h,le]
    obtain ⟨D,rd,⟨P⟩⟩ := ih (inner n) hn'
    obtain ⟨B,w,hw⟩ := fieldBasis n hn
    obtain ⟨C,g,hg⟩ := fieldBasis (inner n) hn'
    have m : Fintype.card (Fin s) ≤ Fintype.card (GaloisField 2 (inner n)) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,GaloisField.card 2 (inner n) hn'.ne']
      exact pointsEnough n
    obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le m
    refine ⟨s*D,?_,chunkRank (h := h) B hw C hg P node node.injective hp le_rfl⟩
    linarith only [Nat.mul_le_mul_left s rd,Nat.mul_le_mul_right (overhead l (inner n)) bound]

def penalty (n : ℕ) := 2*overhead n n
def speed (n : ℕ) := n/overhead n n

theorem elementarySpeed (n : ℕ) (hn : 0 < n) :
    FastRank n (speed n) ∧ n ≤ penalty n * speed n := by
  have hp := overhead_pos n n hn
  have tp : 0 < speed n := (Nat.le_div_iff_mul_le hp).mpr (by simpa using overhead_le n n)
  obtain ⟨D,rd,P⟩ := elementaryRank n n hn
  refine ⟨⟨tp,Nat.div_le_self _ _,D,?_,P⟩,?_⟩
  · unfold speed
    linarith only [Nat.mul_le_mul_right (n/overhead n n) rd,
      Nat.mul_le_mul_left n (Nat.div_mul_le_self n (overhead n n)),Nat.zero_le (n^2)]
  · unfold penalty speed
    unfold speed at tp
    linarith only [Nat.lt_div_mul_add (a := n) hp,Nat.le_mul_of_pos_left (overhead n n) tp]

theorem recursiveTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ScaledTail (dyadic μ) penalty speed :=
  scaled hp hu (bracket hp) ((eventually_gt_atTop 0).mono elementarySpeed)

theorem recursiveRoundedTail {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ScaledTail (threshold μ) penalty speed :=
  scaled hp hu (roundedBracket hp) ((eventually_gt_atTop 0).mono elementarySpeed)

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem recursiveMCSP (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊)) →
      ∃ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊), accepts M y ∧
        ∀ l a, Run M y l a → 2^n * 2^⌊μ*n⌋₊ < C*penalty n*l :=
  scaledHard M (recursiveTail hp hu) ((eventually_gt_atTop 0).mono
    (fun n hn => Nat.mul_pos (by decide : 0 < 2) (overhead_pos n n hn)))

theorem iteratedMCSP (M : Machine Q Γ) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) (j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊)) →
      ∃ y ∈ yes (binaryAddress n) (2^⌊μ*n⌋₊), accepts M y ∧
        ∀ l a, Run M y l a → 2^n * 2^⌊μ*n⌋₊ < C*((inner^[j]) n)*l := by
  have ub (r m : ℕ) : overhead r m ≤ 8^r * ((inner^[r]) m) := by
    induction r generalizing m with
    | zero => simp [overhead]
    | succ r ih =>
      rw [overhead,pow_succ,Function.iterate_succ_apply]
      exact (min_le_right _ _).trans
        ((Nat.mul_le_mul_left 8 (ih (inner m))).trans (le_of_eq (by ring)))
  obtain ⟨C,hc,e⟩ := recursiveMCSP M hp hu
  refine ⟨C*2*8^j,by positivity,?_⟩
  filter_upwards [e,eventually_ge_atTop j] with n h le
  intro correct
  obtain ⟨y,hy,ha,f⟩ := h correct
  refine ⟨y,hy,ha,?_⟩
  intro l a r
  apply lt_of_lt_of_le (f l a r)
  unfold penalty
  linarith only [Nat.mul_le_mul_right (C*l) ((overhead_fixed le).trans (ub j n))]
end
end Direct
