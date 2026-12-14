import MCSP.Direct.Machine

/-! A single semi-infinite tape with the word initially on it. Histories
record the destination states on each edge. They are outputs of a run. -/
namespace Direct.Loaded
open Finset
open scoped Classical
noncomputable section

structure TM (Q Γ : Type) where
  init : Option Bool → Γ
  start : Q
  final : Q → Prop
  step : Q → Γ → Q → Γ → Option Bool → Prop

variable {Q Γ : Type} {N : ℕ} {M : TM Q Γ}
abbrev Log (Q : Type) := ℕ → List Q

def record (i j : ℕ) (q : Q) (l : Log Q) : Log Q :=
  fun k => if (i < k ↔ j < k) then l k else q :: l k

/-- A big-step presentation with one local transition per constructor. -/
inductive Exec (M : TM Q Γ) : Q → ℕ → (ℕ → Γ) → ℕ → Log Q → Prop where
  | stop {q i X} : M.final q → Exec M q i X 0 (fun _ => [])
  | next {q i X r a dir t l} : M.step q (X i) r a dir →
      Exec M r (move i dir) (Function.update X i a) t l →
      Exec M q i X (t+1) (record i (move i dir) r l)

def tape (M : TM Q Γ) (x : Word N) (j : ℕ) := M.init (symbol x j)
def run (M : TM Q Γ) (x : Word N) (t : ℕ) (l : Log Q) :=
  Exec M M.start 0 (tape M x) t l
def accepts (M : TM Q Γ) (x : Word N) := ∃ t l, run M x t l
def fast (M : TM Q Γ) (T : ℕ) (x : Word N) := ∃ t ≤ T, ∃ l, run M x t l

def mix {α : Type} (k : ℕ) (X Y : ℕ → α) := fun i => if i < k then X i else Y i

theorem unitMove (i : ℕ) (d : Option Bool) : move i d ≤ i+1 ∧ i ≤ move i d+1 := by
  cases d with
  | none => simp [move]
  | some b => cases b <;> simp [move] <;> omega

theorem charge {q : Q} {i t : ℕ} {X : ℕ → Γ} {l : Log Q} (h : Exec M q i X t l)
    (G : Finset ℕ) : ∑ k ∈ G, (l k).length ≤ t := by
  induction h with
  | stop => simp
  | @next q i X r a dir t l step tail ih =>
    let e := max i (move i dir)
    have one (k : ℕ) (_ : k ∈ G) :
        (record i (move i dir) r l k).length ≤ (l k).length + if k = e then 1 else 0 := by
      unfold record
      have := unitMove i dir
      unfold e
      split_ifs <;> simp; omega
    apply (sum_le_sum one).trans
    rw [sum_add_distrib]
    apply Nat.add_le_add ih
    simp only [sum_ite_eq',ite_true]
    split <;> omega

private theorem leftUpdate {i k : ℕ} (X Y : ℕ → Γ) (a : Γ) (h : i < k) :
    mix k (Function.update X i a) Y = Function.update (mix k X Y) i a ∧
    mix k X (Function.update Y i a) = mix k X Y := by
  constructor <;> funext j <;> by_cases e : j = i
  all_goals first | subst j; simp [mix,h] | simp [mix,e]

private theorem rightUpdate {i k : ℕ} (X Y : ℕ → Γ) (a : Γ) (h : ¬i < k) :
    mix k X (Function.update Y i a) = Function.update (mix k X Y) i a ∧
    mix k (Function.update X i a) Y = mix k X Y := by
  constructor <;> funext j <;> by_cases e : j = i
  all_goals first | subst j; simp [mix,h] | simp [mix,e]

private theorem recLeft {i j k : ℕ} {q : Q} {l r : Log Q} (hi : i < k) (hj : j ≤ k) :
    mix (k+1) (record i j q l) r = record i j q (mix (k+1) l r) ∧
    mix (k+1) l (record i j q r) = mix (k+1) l r := by
  constructor <;> funext p <;> simp only [mix,record] <;> split_ifs <;> first | rfl | omega

private theorem recRight {i j k : ℕ} {q : Q} {l r : Log Q} (hi : ¬i < k) (hj : k ≤ j) :
    mix (k+1) l (record i j q r) = record i j q (mix (k+1) l r) ∧
    mix (k+1) (record i j q l) r = mix (k+1) l r := by
  constructor <;> funext p <;> simp only [mix,record] <;> split_ifs <;> first | rfl | omega

private theorem recCross {i j k : ℕ} {q : Q} {l r : Log Q}
    :
    mix (k+1) (record i j q l) (record i j q r) = record i j q (mix (k+1) l r) := by
  funext p; simp only [mix,record]; split_ifs <;> rfl

/-- To synchronize at a cut, either take a local step, discard a local
step of the inactive donor, or consume one matched crossing on both sides.
The merged trace keeps the donor lists at every other edge. -/
theorem weave (k : ℕ) {p q : Q} {i j t u : ℕ} {X Y : ℕ → Γ} {l r : Log Q}
    (a : Exec M p i X t l) (b : Exec M q j Y u r)
    (side : i < k ↔ j < k) (e : l k = r k) :
    ∃ s, Exec M (if i < k then p else q) (if i < k then i else j)
      (mix k X Y) s (mix (k+1) l r) := by
  induction hz : t+u using Nat.strong_induction_on generalizing p q i j t u X Y l r with
  | h z ih =>
    by_cases hi : i < k
    · have hj := side.mp hi
      rw [if_pos hi,if_pos hi]
      cases b with
      | stop =>
        cases a with
        | stop => exact ⟨0,by unfold mix; simp only [ite_self]; exact .stop (by assumption)⟩
        | @next p i X p' x d t l f g =>
          have stay : move i d < k := by apply Classical.byContradiction; intro h; simp [record,hi,h] at e
          simp [record,hi,stay] at e
          obtain ⟨s,h⟩ := ih _ (by omega : t+0 < z) g
            (Exec.stop (M := M) (i := j) (X := Y) ‹M.final q›) (iff_of_true stay hj) e rfl
          rw [if_pos stay,if_pos stay,(leftUpdate X Y x hi).1] at h
          rw [(recLeft hi stay.le).1]
          exact ⟨_,.next (by simpa [mix,hi] using f) h⟩
      | @next q j Y q' y d' u r f' g' =>
        by_cases stay' : move j d' < k
        · simp [record,hj,stay'] at e
          obtain ⟨s,h⟩ := ih _ (by omega : t+u < z) a g' (iff_of_true hi stay') e rfl
          rw [if_pos hi,if_pos hi,(leftUpdate X Y y hj).2] at h
          rw [(recLeft hj stay'.le).2]
          exact ⟨s,h⟩
        cases a with
        | stop => simp [record,hj,stay'] at e
        | @next p i X p' x d t l f g =>
          by_cases stay : move i d < k
          · have eq : l k = record j (move j d') q' r k := by simpa only [record,hi,stay,iff_self,if_true] using e
            obtain ⟨s,h⟩ := ih _ (by omega : t+(u+1) < z) g (.next f' g')
              (iff_of_true stay hj) eq rfl
            rw [if_pos stay,if_pos stay,(leftUpdate X Y x hi).1] at h
            rw [(recLeft hi stay.le).1]
            exact ⟨_,.next (by simpa [mix,hi] using f) h⟩
          simp [record,hi,hj,stay,stay'] at e
          obtain ⟨rfl,eq⟩ := e
          have a' := unitMove i d
          have b' := unitMove j d'
          have ij : i = j := by omega
          have mv : move j d' = move i d := by omega
          obtain ⟨s,h⟩ := ih _ (by omega : t+u < z) g g' (iff_of_false stay stay') eq rfl
          rw [if_neg stay,if_neg stay,mv,(leftUpdate _ Y y hj).2,(leftUpdate X Y x hi).1] at h
          rw [← ij] at mv
          subst j
          rw [mv,recCross]
          exact ⟨_,.next (by simpa [mix,hi] using f) h⟩
    · have hj := mt side.mpr hi
      rw [if_neg hi,if_neg hi]
      cases a with
      | stop =>
        cases b with
        | stop => exact ⟨0,by unfold mix; simp only [ite_self]; exact .stop (by assumption)⟩
        | @next q j Y q' y d' u r f' g' =>
          have stay' : ¬move j d' < k := by intro h; simp [record,hj,h] at e
          simp [record,hj,stay'] at e
          obtain ⟨s,h⟩ := ih _ (by omega : 0+u < z)
            (Exec.stop (M := M) (i := i) (X := X) ‹M.final p›) g' (iff_of_false hi stay') e.symm rfl
          rw [if_neg hi,if_neg hi,(rightUpdate X Y y hj).1] at h
          rw [(recRight hj (le_of_not_gt stay')).1]
          exact ⟨_,.next (by simpa [mix,hj] using f') h⟩
      | @next p i X p' x d t l f g =>
        by_cases stay : ¬move i d < k
        · simp [record,hi,stay] at e
          obtain ⟨s,h⟩ := ih _ (by omega : t+u < z) g b (iff_of_false stay hj) e rfl
          rw [if_neg stay,if_neg stay,(rightUpdate X Y x hi).2] at h
          rw [(recRight hi (le_of_not_gt stay)).2]
          exact ⟨s,h⟩
        push_neg at stay
        cases b with
        | stop => simp [record,hi,stay] at e
        | @next q j Y q' y d' u r f' g' =>
          by_cases stay' : ¬move j d' < k
          · have eq : record i (move i d) p' l k = r k := by simpa [record,hj,stay'] using e
            obtain ⟨s,h⟩ := ih _ (by omega : t+1+u < z) (.next f g) g'
              (iff_of_false hi stay') eq rfl
            rw [if_neg hi,if_neg hi,(rightUpdate X Y y hj).1] at h
            rw [(recRight hj (le_of_not_gt stay')).1]
            exact ⟨_,.next (by simpa [mix,hj] using f') h⟩
          push_neg at stay'
          simp [record,hi,hj,stay,stay'] at e
          obtain ⟨rfl,eq⟩ := e
          have a' := unitMove i d
          have b' := unitMove j d'
          have ij : i = j := by omega
          have mv : move i d = move j d' := by omega
          obtain ⟨s,h⟩ := ih _ (by omega : t+u < z) g g' (iff_of_true stay stay') eq rfl
          rw [if_pos stay,if_pos stay,mv,(rightUpdate X _ x hi).2,(rightUpdate X Y y hj).1] at h
          subst i
          rw [mv,recCross]
          exact ⟨_,.next (by simpa [mix,hj] using f') h⟩

def splice (k : ℕ) (x y : Word N) : Word N := fun i => if i.val < k then x i else y i

theorem paste {x y : Word N} {t u k : ℕ} {l r : Log Q}
    (a : run M x t l) (b : run M y u r) (e : l k = r k) :
    ∃ s, run M (splice k x y) s (mix (k+1) l r) := by
  have h : tape M (splice k x y) = mix k (tape M x) (tape M y) := by
    funext i
    simp only [tape,splice,symbol,mix]
    split_ifs <;> rfl
  unfold run
  rw [h]
  simpa only [ite_self] using weave k a b Iff.rfl e

end
end Direct.Loaded
