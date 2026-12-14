import MCSP.Direct.ScanMachine
import MCSP.Direct.Verifier

/-! Block addressing with uniform finite control in both directions.
The register width is carried only by the tape delimiters. -/
namespace Direct.Checker
open List
noncomputable section
variable {w n i x : ℕ}

def digits (w x : ℕ) : List Bool := ofFn fun j : Fin w => x.testBit j.val

theorem low (w x : ℕ) :
    digits (w+1) x = decide (x % 2 = 1) :: digits w (x/2) := by
  rw [digits,ofFn_succ]
  simp only [Fin.val_zero,Nat.testBit_zero,Fin.val_succ,Nat.testBit_succ,digits]

def tick (down carry b : Bool) : Bool × Bool :=
  (carry && (b != down), xor carry b)

theorem noCarry (d : Bool) (l : List Bool) : scan (tick d) false l = (false,l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp [scan,tick] at *
    rw [ih]; exact ⟨rfl,rfl⟩

theorem reverseTick (l : List Bool) (b : Bool) :
    scan (tick true) b (scan (tick false) b l).2 = ((scan (tick false) b l).1,l) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    cases b
    · simp only [noCarry]
    cases a
    · change scan (tick true) true (true :: (scan (tick false) false l).2) =
        ((scan (tick false) false l).1,false::l)
      simp [noCarry,scan,tick]
    · change ((scan (tick true) true (scan (tick false) true l).2).1,
          true :: (scan (tick true) true (scan (tick false) true l).2).2) =
        ((scan (tick false) true l).1,true::l)
      rw [ih]

theorem increment (h : x < 2^w) :
    scan (tick false) true (digits w x) = (decide (x+1 = 2^w),digits w (x+1)) := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero] at h
    have : x = 0 := by omega
    simp [this,digits,scan]
  | succ w ih =>
    rw [pow_succ] at h
    rw [pow_succ,low,low]
    by_cases e : x%2 = 1
    · have a : (x+1)%2 ≠ 1 := by omega
      have b : (x+1)/2 = x/2+1 := by omega
      have c : x+1 = 2^w*2 ↔ x/2+1 = 2^w := by omega
      simp only [decide_eq_true e,decide_eq_false a,b,c]
      change ((scan (tick false) true (digits w (x/2))).1,
        false :: (scan (tick false) true (digits w (x/2))).2) = _
      rw [ih (by omega : x/2 < 2^w)]
    · have a : (x+1)%2 = 1 := by omega
      have b : (x+1)/2 = x/2 := by omega
      have c : x+1 ≠ 2^w*2 := by omega
      rw [decide_eq_false e,decide_eq_true a,b,decide_eq_false c]
      change ((scan (tick false) false (digits w (x/2))).1,
        true :: (scan (tick false) false (digits w (x/2))).2) = _
      rw [noCarry]

theorem decrement (h : x < 2^w) :
    scan (tick true) true (digits w (x+1)) = (decide (x+1 = 2^w),digits w x) := by
  simpa only [increment h] using reverseTick (digits w x) true

theorem wrap (w : ℕ) : digits w (2^w) = digits w 0 := by
  unfold digits
  apply congrArg ofFn
  funext j
  have e := Nat.testBit_mod_two_pow (2^w) w j.val
  simpa [j.isLt] using e.symm

def registerWidth (n : ℕ) := n - n.log2
theorem modulusBlocks (n : ℕ) : blocks n = 2^registerWidth n :=
  Nat.div_eq_of_eq_mul_left (by unfold width; positivity)
    (Nat.pow_sub_mul_pow 2 (Nat.log2_le_self n)).symm

/-- At iteration j, stream input addresses increase from zero. The loaded
input addresses decrease from the last block. The flag is true exactly
on the final iteration, when the register wraps. -/
def address (loaded : Bool) (n j : ℕ) :=
  if loaded then blocks n - 1 - j else j

theorem sequenceStep (loaded : Bool) (j : Fin (blocks n)) :
    scan (tick loaded) true (digits (registerWidth n) (address loaded n j.val)) =
      (decide (j.val+1 = blocks n),
       digits (registerWidth n) (address loaded n ((j.val+1) % blocks n))) := by
  have hj := j.isLt
  have e : j.val < 2^registerWidth n := hj.trans_eq (modulusBlocks n)
  by_cases top : j.val+1 = blocks n
  · rw [top,Nat.mod_self]
    cases loaded
    · simp only [address,Bool.false_eq_true,if_false,increment e,top,modulusBlocks,wrap]
    · have z := decrement e
      simp only [top,modulusBlocks,wrap] at z
      simp only [address,if_true,Nat.sub_zero,show blocks n - 1 = j.val by omega,
        Nat.sub_self,decide_eq_true (Eq.refl _)]
      simpa using z
  · rw [Nat.mod_eq_of_lt (by omega : j.val+1 < blocks n)]
    cases loaded
    · simp only [address,Bool.false_eq_true,if_false,increment e,modulusBlocks]
    · let a := blocks n - 1 - (j.val+1)
      have h : blocks n - 1 - j.val = a+1 := by unfold a; omega
      have t : a+1 < 2^registerWidth n := by rw [← modulusBlocks]; omega
      simp only [address,if_true,h,decrement (Nat.lt_of_succ_lt t),
        decide_eq_false top,decide_eq_false t.ne]
      rfl

theorem counterMachine (loaded : Bool) (j : Fin (blocks n)) (W : ℕ → Option Bool)
    (hi : 0 < i) (home : W (i-1) = none) (stop : W (i+registerWidth n) = none) :
    Segment (hardware (tick loaded) true) (some false,true) i
      (patch W i (digits (registerWidth n) (address loaded n j.val))) (2*registerWidth n+2)
      (none,decide (j.val+1 = blocks n)) (i-1)
      (patch W i (digits (registerWidth n) (address loaded n ((j.val+1) % blocks n)))) := by
  have len : (digits (registerWidth n) (address loaded n j.val)).length = registerWidth n :=
    length_ofFn
  have e := roundTrip (tick loaded) true W (digits (registerWidth n) (address loaded n j.val))
    hi home (by rwa [len])
  rw [len,sequenceStep] at e
  exact e


def visit (loaded : Bool) (n : ℕ) : Equiv.Perm (Fin (blocks n)) where
  toFun j := ⟨address loaded n j.val,by
    have := j.isLt
    cases loaded <;> simp [address]; omega⟩
  invFun j := ⟨address loaded n j.val,by
    have := j.isLt
    cases loaded <;> simp [address]; omega⟩
  left_inv j := by
    apply Fin.ext
    have := j.isLt
    cases loaded <;> simp [address]; omega
  right_inv j := by
    apply Fin.ext
    have := j.isLt
    cases loaded <;> simp [address]; omega

theorem zeroExtend (j : Fin (blocks n)) (a : Fin n) :
    bit ((digits (registerWidth n) j.val)[a.val]?.getD false) = bits n j.val a := by
  have e : j.val < 2^registerWidth n := j.isLt.trans_eq (modulusBlocks n)
  by_cases ha : a.val < registerWidth n
  · simp [digits,bits,List.getElem?_eq_getElem,ha]
  · have u := Nat.testBit_mod_two_pow j.val (registerWidth n) a.val
    simp [Nat.mod_eq_of_lt e,ha] at u
    rw [List.getElem?_eq_none (by simp [digits]; omega)]
    simp [bits,u]

open Finset in
theorem counterBudget (n : ℕ) (hn : 0 < n) :
    (∑ _j : Fin (blocks n), (2*registerWidth n+2)) ≤ 6*2^n := by
  have wm : n < width n * 2 := by
    simpa only [width,pow_succ] using (Nat.lt_log2_self (n := n))
  have e : 2*registerWidth n+2 ≤ 6*width n := by unfold registerWidth; omega
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply (Nat.mul_le_mul_left (blocks n) e).trans
  rw [mul_left_comm,cover]

end
end Direct.Checker
