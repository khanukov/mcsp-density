import MCSP.Direct.Counting
namespace Direct
variable {Γ : Type}
open Finset
open scoped Classical
noncomputable section
variable {Q : Type} {N T b k : ℕ} {M : Machine Q Γ} {x : Word N} {a : Path Q Γ}

abbrev Region (T : ℕ) := Fin (T+1)
abbrev Color (T N : ℕ) := Region T × Fin (N+1)
def reg (T : ℕ) (o : Fin b) (i : ℕ) : Region T :=
  ⟨min T ((i+o.val)/b),by omega⟩
def crosses (T : ℕ) (o : Fin b) (a : Path Q Γ) (t : ℕ) :=
  if reg T o (a.h t) = reg T o (a.h (t+1)) then 0 else 1

theorem off_unique (i : ℕ) (o : Fin b) (e : reg T o i ≠ reg T o (i+1)) :
    o.val = b - 1 - i%b := by
  have hb : 0 < b := Nat.zero_lt_of_lt o.isLt
  have r := Nat.mod_lt i hb
  have f := Nat.mod_add_div i b
  rw [mul_comm b] at f
  apply Classical.byContradiction
  intro h
  apply e
  apply Fin.ext
  simp only [reg]
  by_cases lt : i%b + o.val < b-1
  · have e₁ : (i+o.val)/b = i/b := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,one_mul]; omega)
    have e₂ : (i+1+o.val)/b = i/b := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,one_mul]; omega)
    rw [e₁,e₂]
  · have e₁ : (i+o.val)/b = i/b+1 := Nat.div_eq_of_lt_le
      (by rw [Nat.add_mul,one_mul]; omega) (by simp only [Nat.add_mul,one_mul]; omega)
    have e₂ : (i+1+o.val)/b = i/b+1 := Nat.div_eq_of_lt_le
      (by rw [Nat.add_mul,one_mul]; omega) (by simp only [Nat.add_mul,one_mul]; omega)
    rw [e₁,e₂]

theorem offset (hb : 0 < b) (r : Run M x T a) :
    ∃ o : Fin b, ∑ t ∈ range T, crosses T o a t ≤ T/b := by
  have one (t : ℕ) (ht : t < T) : (∑ o : Fin b, crosses T o a t) ≤ 1 := by
    obtain ⟨_,dir,_,e,_⟩ := r.next t ht
    let i := min (a.h t) (a.h (t+1))
    let p : Fin b := ⟨b-1-i%b,by omega⟩
    rw [sum_eq_single p]
    · unfold crosses; split <;> omega
    · intro o _ ho
      unfold crosses
      rw [if_pos]
      by_contra hn
      apply ho
      apply Fin.ext
      change o.val = b-1-i%b
      apply off_unique (T := T)
      unfold i
      rw [e] at hn ⊢
      cases dir with
      | none => exact (hn rfl).elim
      | some u =>
        cases u
        · simp only [move,min_eq_right (Nat.sub_le _ _)] at hn ⊢
          by_cases hz : a.h t = 0
          · simp [hz] at hn
          rw [show a.h t - 1 + 1 = a.h t by omega]
          exact Ne.symm hn
        · simpa [move] using hn
    · simp
  have all : (∑ o : Fin b, ∑ t ∈ range T, crosses T o a t) ≤ T := by
    rw [sum_comm]
    simpa using sum_le_sum (s := range T) (fun t ht => one t (mem_range.mp ht))
  let g := fun o : Fin b => ∑ t ∈ range T, crosses T o a t
  have hle : (∑ o, g o * b) ≤ ∑ _o : Fin b, T := by
    rw [← sum_mul]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right b all
  obtain ⟨o,_,h⟩ := exists_le_of_sum_le (⟨⟨0,hb⟩,mem_univ _⟩) hle
  exact ⟨o,(Nat.le_div_iff_mul_le hb).mpr h⟩

def count (o : Fin b) (a : Path Q Γ) (r : Region T) : ℕ → ℕ
  | 0 => 0
  | t+1 => count o a r t + if reg T o (a.h t) = r then a.p (t+1) - a.p t else 0

variable (o : Fin b)
theorem count_mono (a : Path Q Γ) (r : Region T) : Monotone (count o a r) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count]
  exact Nat.le_add_right _ _

theorem count_sum (r : Run M x T a) {t : ℕ} (ht : t ≤ T) :
    (∑ i : Region T, count o a i t) = a.p t := by
  induction t with
  | zero => simp [count, r.zero]
  | succ t ih =>
    simp only [count,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,ih (by omega)]
    have := r.inc (show t < T from ht)
    omega

theorem count_le (r : Run M x T a) (i : Region T) {t : ℕ} (ht : t ≤ T) :
    count o a i t ≤ N := by
  have e := single_le_sum (f := fun j : Region T => count o a j t)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [count_sum o r ht] at e
  exact e.trans (r.bound ht).1

def label (N k : ℕ) (o : Fin b) (a : Path Q Γ) (i : Region T) (t : ℕ) : Color T N :=
  (i,⟨min N (count o a i t / k),by omega⟩)
def paint (T N k : ℕ) (o : Fin b) (a : Path Q Γ) : Paint (Color T N) :=
  fun t i => if i ≤ T then label N k o a (reg T o i) t else (0,0)
theorem task_eq (r : Run M x T a) {t : ℕ} (ht : t ≤ T) :
    task (paint T N k o a) a t = label N k o a (reg T o (a.h t)) t := by
  simp only [task,paint,if_pos ((r.bound ht).2.trans ht)]

theorem label_val (r : Run M x T a) (i : Region T) {t : ℕ} (ht : t ≤ T) :
    (label N k o a i t).2.val = count o a i t / k :=
  min_eq_right ((Nat.div_le_self _ _).trans (count_le o r i ht))

theorem narrow (hk : 0 < k) (r : Run M x T a) (z : Color T N) :
    (part T N (paint T N k o a) a z).card ≤ k := by
  let P := part T N (paint T N k o a) a z
  have f : ∀ j : ↥P, ∃ t < T, Takes a t j.val ∧ task (paint T N k o a) a t = z :=
    fun j => inPart.mp j.property
  choose t ht take col using f
  have re (j : ↥P) : reg T o (a.h (t j)) = z.1 := by
    have e := col j
    rw [task_eq o r (ht j).le] at e
    exact congrArg Prod.fst e
  have l (j : ↥P) : count o a z.1 (t j) / k = z.2.val := by
    have e := col j
    rw [task_eq o r (ht j).le, re j] at e
    rw [← label_val o r z.1 (ht j).le,e]
  let g := fun j : ↥P => count o a z.1 (t j)
  have strict (j u : ↥P) (lt : t j < t u) : g j < g u := by
    have h := count_mono o a z.1 (show t j+1 ≤ t u from lt)
    rw [count,if_pos (re j),(take j).1,(take j).2] at h
    unfold g
    omega
  let h : ↥P → Fin k := fun j => ⟨g j % k,Nat.mod_lt _ hk⟩
  have inj : Function.Injective h := by
    intro j u e
    have em : g j % k = g u % k := congrArg Fin.val e
    have eq : g j = g u := by
      have ej := Nat.mod_add_div (g j) k
      have eu := Nat.mod_add_div (g u) k
      have ed : g j / k = g u / k := (l j).trans (l u).symm
      rw [em,ed,eu] at ej
      exact ej.symm
    have et : t j = t u := le_antisymm
      (le_of_not_gt fun he => (strict u j he).ne eq.symm)
      (le_of_not_gt fun he => (strict j u he).ne eq)
    apply Subtype.ext
    apply Fin.ext
    rw [← (take j).1,← (take u).1,et]
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective h inj

variable {Z : Type}
def flips (T : ℕ) (g : ℕ → Z) (z : Z) :=
  (range T).filter fun t => ¬(g t = z ↔ g (t+1) = z)
def delta (g : ℕ → Z) (t : ℕ) : ℕ := if g t = g (t+1) then 0 else 1

theorem all_flips [Fintype Z] (g : ℕ → Z) :
    ∑ z, (flips T g z).card ≤ 2 * ∑ t ∈ range T, delta g t := by
  simp only [flips,card_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro t _
  unfold delta
  split
  · rename_i e; simp [e]
  · calc
      _ ≤ ∑ z, ((if g t = z then 1 else 0 : ℕ) + (if g (t+1) = z then 1 else 0 : ℕ)) := by
        apply sum_le_sum
        intro z _
        by_cases h : g t = z <;> by_cases l : g (t+1) = z <;> simp [h,l]
      _ = _ := by simp [sum_add_distrib]

def marks (N k : ℕ) (o : Fin b) (a : Path Q Γ) (z : Color T N) :=
  flips T (label N k o a z.1) z
def ports (k : ℕ) (o : Fin b) (a : Path Q Γ) (z : Color T N) :=
  flips T (task (paint T N k o a) a) z

theorem change_budget (r : Full M x T a) (hk : 0 < k) :
    (∑ i : Region T, ∑ t ∈ range T, delta (label N k o a i) t) ≤ N/k := by
  have step (i : Region T) (s : ℕ) (hs : s ≤ T) :
      (∑ t ∈ range s, delta (label N k o a i) t) ≤ count o a i s / k := by
    induction s with
    | zero => simp
    | succ s ih =>
      have le := ih (by omega)
      have mn := Nat.div_le_div_right (c := k) (count_mono o a i (Nat.le_succ s))
      rw [Nat.succ_eq_add_one] at mn
      rw [sum_range_succ, delta]
      split
      · omega
      · rename_i ne
        have h : count o a i s / k ≠ count o a i (s+1) / k := by
          intro e
          apply ne
          apply Prod.ext
          · rfl
          apply Fin.ext
          exact (label_val o r.1 i (show s ≤ T by omega)).trans
            (e.trans (label_val o r.1 i hs).symm)
        omega
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [sum_mul]
  apply le_trans _ (le_of_eq ((count_sum o r.1 le_rfl).trans r.2))
  exact sum_le_sum fun i _ => (Nat.le_div_iff_mul_le hk).mp (step i T le_rfl)

theorem marks_budget (r : Full M x T a) (hk : 0 < k) :
    (∑ z : Color T N, (marks N k o a z).card) ≤ 2*(N/k) := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Nat.mul_le_mul_left 2 (change_budget o r hk))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let g := fun t => (label N k o a i t).2
  have he (j : Fin (N+1)) : marks N k o a (i,j) = flips T g j := by
    ext t
    simp [marks,flips,g,label]
  simp_rw [he]
  exact (all_flips g).trans (Nat.mul_le_mul_left _ (sum_le_sum fun t _ => by
    simp [delta,g,label]))

theorem ports_budget (r : Full M x T a) (hk : 0 < k)
    (h : ∑ t ∈ range T, crosses T o a t ≤ T/b) :
    (∑ z : Color T N, (ports k o a z).card) ≤ 2*(T/b+N/k) := by
  apply le_trans (all_flips _)
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.add_le_add h (change_budget o r hk))
  rw [sum_comm (s := (univ : Finset (Region T))),← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hT := mem_range.mp ht
  apply le_trans _ (Nat.add_le_add_left
    (single_le_sum (f := fun i : Region T => delta (label N k o a i) t)
      (fun _ _ => Nat.zero_le _) (mem_univ (reg T o (a.h t)))) _)
  unfold crosses delta
  rw [task_eq o r.1 hT.le,task_eq o r.1 (show t+1 ≤ T from hT)]
  by_cases e : reg T o (a.h t) = reg T o (a.h (t+1))
  · rw [e]; simp
  · rw [if_neg e]; split <;> omega

theorem stable {g : ℕ → Z} {z : Z} (h : (flips T g z).card = 0)
    {t : ℕ} (ht : t ≤ T) : g t = z ↔ g 0 = z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : g t = z ↔ g (t+1) = z := by
      apply Classical.byContradiction
      intro n
      have p : t ∈ flips T g z := mem_filter.mpr ⟨mem_range.mpr ht,n⟩
      simp [card_eq_zero.mp h] at p
    exact e.symm.trans (ih (by omega))

end
end Direct
