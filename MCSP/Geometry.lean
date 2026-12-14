import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MCSP
open Finset

def strip (w a p : ℕ) := (p+a)/w
def cut (w a p q : ℕ) : ℕ := if strip w a p = strip w a q then 0 else 1

lemma crossing_sum (p w : ℕ) (hw : 0 < w) :
    (∑ a ∈ range w, cut w a p (p+1)) = 1 := by
  have telescopes : ∀ m : ℕ, (∑ a ∈ range m, cut w a p (p+1)) + p/w = (p+m)/w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have l : (p+m)/w ≤ (p+m+1)/w := Nat.div_le_div_right (Nat.le_succ (p+m))
      have u : (p+m+1)/w ≤ (p+m+w)/w := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hw] at u
      rw [sum_range_succ]
      unfold cut strip at ih ⊢
      rw [show p+1+m = p+m+1 by omega, show p+m.succ = p+m+1 by omega]
      split <;> omega
  have h := telescopes w
  rw [Nat.add_div_right _ hw] at h
  omega

theorem good_shift (p : ℕ → ℕ) (T w : ℕ) (hw : 0 < w)
    (unit : ∀ t < T, p t ≤ p (t+1) + 1 ∧ p (t+1) ≤ p t + 1) :
    ∃ a < w, (∑ t ∈ range T, cut w a (p t) (p (t+1))) ≤ T/w := by
  have point : ∀ t ∈ range T, (∑ a ∈ range w, cut w a (p t) (p (t+1))) ≤ 1 := by
    intro t ht
    obtain ⟨h,g⟩ := unit t (mem_range.mp ht)
    rcases (show p (t+1) = p t + 1 ∨ p t = p (t+1) + 1 ∨ p t = p (t+1) by omega)
      with up|down|stay
    · rw [up, crossing_sum _ _ hw]
    · have symm : ∀ a, cut w a (p t) (p (t+1)) = cut w a (p (t+1)) (p t) := by
        intro a
        simp only [cut, eq_comm]
      simp_rw [symm]
      rw [down, crossing_sum _ _ hw]
    · simp [stay, cut]
  have bound := sum_le_sum point
  rw [sum_comm] at bound
  simp only [sum_const, smul_eq_mul, mul_one, card_range] at bound
  classical
  by_contra! hn
  have hh := sum_le_sum (s := range w) (fun a ha =>
    show T / w + 1 ≤ ∑ t ∈ range T, cut w a (p t) (p (t+1)) from hn a (mem_range.mp ha))
  rw [sum_const, smul_eq_mul, card_range, Nat.mul_comm] at hh
  have := (Nat.le_div_iff_mul_le hw).mpr (hh.trans bound)
  omega

/-- Completed batches in disjoint local streams cost at least k reads each. -/
theorem epoch_bound {S : Type} [Fintype S] (reads : S → ℕ) (k : ℕ) (hk : 0 < k) :
    (∑ s, reads s / k) ≤ (∑ s, reads s) / k := by
  rw [Nat.le_div_iff_mul_le hk, sum_mul]
  exact sum_le_sum fun s _ => Nat.div_mul_le_self _ _

/-- Total cost from field counts. h is the ceiling on moves or time. -/
def budget (g w B k h L t : ℕ) :=
  2*g*w*(B/k) + (14*L+t)*(1+h/w+B/k)

theorem charge {R : Type} (a : Finset R) (len runs snaps : R → ℕ)
    (g w B k h L t : ℕ)
    (nonempty : ∀ r ∈ a, 1 ≤ runs r)
    (desc : ∀ r ∈ a, len r ≤ 6*L + 8*L*runs r + g*w*snaps r)
    (rbound : (∑ r ∈ a, runs r) ≤ 1+h/w+B/k)
    (sbound : (∑ r ∈ a, snaps r) ≤ 2*(B/k)) :
    (∑ r ∈ a, (len r + t)) ≤ budget g w B k h L t := by
  have pt : ∀ r ∈ a, len r + t ≤ (14*L+t)*runs r + g*w*snaps r := by
    intro r hr
    have hp := Nat.mul_le_mul_left (6*L+t) (nonempty r hr)
    nlinarith [desc r hr]
  have H := sum_le_sum pt
  rw [sum_add_distrib (f := fun r => (14*L+t)*runs r), ← mul_sum, ← mul_sum] at H
  refine H.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ rbound)
    (Nat.mul_le_mul_left _ sbound)).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

/-- A fully numerical regime for the block bound. All divisions are natural. -/
theorem budget_small (g w B k h L t N m : ℕ)
    (hw : 0 < w) (hk : 0 < k) (hn : 0 < N)
    (bits : m * B = N) (width : 16 * g * w ≤ m*k)
    (headers : 8*(14*L+t)*(1+B/k) ≤ N)
    (crossings : 8*(14*L+t)*h ≤ N*w) :
    2 * budget g w B k h L t < N := by
  have a : 8*(2*g*w*(B/k)) ≤ N := by
    calc
      _ = (16*g*w)*(B/k) := by ring
      _ ≤ (m*k)*(B/k) := Nat.mul_le_mul_right _ width
      _ = m*(k*(B/k)) := by ring
      _ ≤ m*B := Nat.mul_le_mul_left m (Nat.mul_div_le _ _)
      _ = N := bits
  have c : 8*(14*L+t)*(h/w) ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hw
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self h w)).trans crossings
  have pos : 0 < m * k := Nat.mul_pos (Nat.pos_of_ne_zero (by
    intro e; rw [e, zero_mul] at bits; omega)) hk
  unfold budget
  linarith

end MCSP
