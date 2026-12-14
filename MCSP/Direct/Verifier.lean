import MCSP.Direct.Sweeps

namespace Direct.Checker
open Finset Filter
open scoped Classical
noncomputable section
variable {n k d s : ℕ}

def width (n : ℕ) := 2^n.log2
def blocks (n : ℕ) := 2^n / width n

theorem cover (n : ℕ) : blocks n * width n = 2^n := by
  have e : n.log2 ≤ n := Nat.log2_le_self n
  exact Nat.div_mul_cancel (pow_dvd_pow 2 e)

def index (i : Fin (2^n)) : Fin (blocks n) :=
  ⟨i.val / width n,(Nat.div_lt_iff_lt_mul (by unfold width; positivity)).mpr
    (by rw [cover]; exact i.isLt)⟩

def tapeWidth (n k : ℕ) := (k+1)*n
def relocation (loaded : Bool) (n k : ℕ) :=
  if loaded then width n * (2*(tapeWidth n k + width n)) else 0

/-- The loaded array can be translated into consumed space. Here the
list is oriented from the right end of the array towards the input. -/
theorem relocate {A : Type} (blank : A) (array : List A)
    (h : array.length = tapeWidth n k) :
    slide blank (width n) (array ++ List.replicate (width n) blank) =
      List.replicate (width n) blank ++ array ∧
    width n * (2*(array ++ List.replicate (width n) blank).length) = relocation true n k :=
  ⟨translate _ _ _,by simp [relocation,h]⟩

theorem untouched (j : Fin (blocks n)) :
    (j.val+1)*width n ≤ 2^n ∧ (j.val+1)*width n - width n = j.val*width n :=
  ⟨(Nat.mul_le_mul_right _ j.isLt).trans_eq (cover n),by rw [add_mul,one_mul]; omega⟩

/-- Accounting for the block program. Charge a return across the array,
eight additional slot traversals per output bit, and array relocation.
This is a budget for the scan model, excluding setup and compilation. -/
def budget (loaded : Bool) (n k : ℕ) (t : Fin (blocks n) → ℕ) :=
  ∑ i, (t i + 2*tapeWidth n k + 8*n*width n + relocation loaded n k)

def Checks (loaded : Bool) (h : Orbit.Ready n s d) (y : Word (2^n)) (T : ℕ) :=
  ∃ (r : V n) (a : Fin (Orbit.length n s d) → V n)
    (z : Fin (blocks n) → V n) (t : Fin (blocks n) → ℕ),
    (∀ j, Eval r (bits n j.val) (List.ofFn a) (t j) (z j)) ∧
    (∀ i, y i = readBit (z (index i) (slot (Nat.log2_self_le
        (h.positive.trans_le h.width).ne') i))) ∧
    T = budget loaded n (Orbit.length n s d) t

def charge (loaded : Bool) (n k : ℕ) := budget loaded n k (fun _ => work n k)

theorem characterization {h : Orbit.Ready n s d} {loaded : Bool} {y : Word (2^n)} {T : ℕ} :
    Checks loaded h y T ↔ T = charge loaded n (Orbit.length n s d) ∧
      ∃ (r : V n) (a : Fin (Orbit.length n s d) → V n),
        y = output (Nat.log2_self_le (h.positive.trans_le h.width).ne') r a := by
  have hn := h.positive.trans_le h.width
  constructor
  · rintro ⟨r,a,z,t,he,hy,rfl⟩
    have eq (j : Fin (blocks n)) := (he j).unique (eval r (bits n j.val) a hn)
    refine ⟨congrArg _ (funext fun j => (eq j).2),r,a,?_⟩
    funext i
    rw [hy,(eq _).1]
    rfl
  · rintro ⟨rfl,r,a,rfl⟩
    exact ⟨r,a,_,_,fun j => eval r (bits n j.val) a hn,fun _ => rfl,rfl⟩

theorem charge_le (loaded : Bool) (hn : 0 < n) (hk : 0 < k) (ks : k ≤ s) :
    charge loaded n k ≤ 80*2^n*s*n := by
  have m : width n ≤ n := Nat.log2_self_le hn.ne'
  have m' : n ≤ width n * 2 := by
    simpa only [width,pow_succ] using (Nat.lt_log2_self (n := n)).le
  have w : tapeWidth n k ≤ 2*k*n := Nat.mul_le_mul_right n (by omega)
  have u : n ≤ k*n := Nat.le_mul_of_pos_left n hk
  have v : k*n ≤ k*n*n := Nat.le_mul_of_pos_right _ hn
  have j : n*n ≤ k*n*n := Nat.mul_le_mul_right n u
  have rel : relocation loaded n k ≤ 6*k*n*n := by
    cases loaded
    · simp [relocation]
    · change width n * (2*(tapeWidth n k + width n)) ≤ _
      have a : tapeWidth n k + width n ≤ 3*(k*n) := by linarith only [w,m,u]
      linarith only [Nat.mul_le_mul m a]
  have b : work n k + 2*tapeWidth n k + 8*n*width n + relocation loaded n k ≤
      40*k*n*n := by
    unfold work
    linarith only [u,v,j,w,rel,Nat.mul_le_mul_left n m,Nat.zero_le (k*n*n)]
  have c : 40*k*n*n ≤ width n * (80*s*n) := by
    linarith only [Nat.mul_le_mul_right n (Nat.mul_le_mul ks m')]
  unfold charge budget
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply (Nat.mul_le_mul_left (blocks n) (b.trans c)).trans
  rw [← mul_assoc,cover]
  exact le_of_eq (by ring)

theorem verified (loaded : Bool) (h : Orbit.Ready n s d) :
    (∀ y T, Checks loaded h y T → y ∈ yes (binaryAddress n) s ∧ T ≤ 80*2^n*s*n) ∧
    (∀ a, ∃ T ≤ 80*2^n*s*n, Checks loaded h (Orbit.samples n s d a) T) := by
  have hn := h.positive.trans_le h.width
  have hp : 0 < Orbit.length n s d := by
    have := h.positive
    have := h.heightPos
    unfold Orbit.length
    positivity
  have time := charge_le loaded hn hp h.le
  constructor
  · intro y T p
    obtain ⟨rfl,r,a,rfl⟩ := characterization.mp p
    exact ⟨sound h r a,time⟩
  intro a
  obtain ⟨r,enc,e⟩ := complete h
  exact ⟨_,time,characterization.mpr ⟨rfl,r,_,(e a).symm⟩⟩

def VerifiedAt (S : ℕ → ℕ) (c : ℕ) :=
  ∀ᶠ n in atTop, ∃ h : Orbit.Ready n (S n) (n/c), ∀ loaded : Bool,
    (∀ y T, Checks loaded h y T → y ∈ yes (binaryAddress n) (S n) ∧ T ≤ 80*2^n*S n*n) ∧
    (∀ a, ∃ T ≤ 80*2^n*S n*n, Checks loaded h (Orbit.samples n (S n) (n/c) a) T)

theorem both {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) {c : ℕ} (hc : 2/μ < (c : ℝ)) :
    VerifiedAt (dyadic μ) c ∧ VerifiedAt (threshold μ) c := by
  constructor
  · filter_upwards [Orbit.growthAt hp hu (bracket hp) hc] with n h
    exact ⟨h.1,fun loaded => verified loaded h.1⟩
  · filter_upwards [Orbit.growthAt hp hu (roundedBracket hp) hc] with n h
    exact ⟨h.1,fun loaded => verified loaded h.1⟩

end
end Direct.Checker
