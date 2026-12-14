import MCSP.Direct.Partition
namespace Direct
variable {Γ : Type} {g : ℕ}
open Finset
open scoped Classical
noncomputable section

variable {α Q : Type} [Fintype α] [Fintype Q] {T N b k W : ℕ}
    {x y : Word N} {M : Machine Q Γ} {a a' : Path Q Γ} {o o' : Fin b}

def digit (base low high : ℕ) := low + base * high

theorem digit_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    digit m i j < m*n := by
  have h := Nat.mul_le_mul_left m (show j+1 ≤ n from hj)
  unfold digit
  rw [Nat.mul_add,mul_one] at h
  omega

theorem unpair {m i i' j j' : ℕ} (hi : i < m) (hi' : i' < m)
    (e : digit m i j = digit m i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with h|h|h
  · have := digit_lt hi h
    unfold digit at *
    omega
  · subst j'; unfold digit at e; exact ⟨by omega,rfl⟩
  · have := digit_lt hi' h
    unfold digit at *
    omega

def clip (T i : ℕ) : Fin (T+1) := ⟨min T i,by omega⟩

def stream (T : ℕ) (s : Finset ℕ) (f : ℕ → α) : Fin s.card → Fin (T+1) × α :=
  fun j => let i := (s.equivFin.symm j).val; (clip T i, f i)
def number (T : ℕ) (s : Finset ℕ) (f : ℕ → α) : ℕ :=
  ((Fintype.equivFin _) (stream T s f)).val

theorem num_lt (T : ℕ) (s : Finset ℕ) (f : ℕ → α) :
    number T s f < ((T+1)*Fintype.card α)^s.card := by
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
    ((Fintype.equivFin _) (stream T s f)).isLt

theorem decode {s u : Finset ℕ} {f g : ℕ → α}
    (ls : ∀ i ∈ s, i < T) (lu : ∀ i ∈ u, i < T)
    (size : s.card = u.card) (e : number T s f = number T u g) :
    s = u ∧ ∀ i ∈ s, f i = g i := by
  have aux (n : ℕ) (es : Fin n → Fin (T+1) × α) (eu : Fin n → Fin (T+1) × α)
      (h : ((Fintype.equivFin _) es).val = ((Fintype.equivFin _) eu).val) :
      Set.range es = Set.range eu := by
    rw [(Fintype.equivFin _).injective (Fin.ext h : (Fintype.equivFin _) es = _)]
  have rang : Set.range (stream T s f) = Set.range (stream T u g) := by
    generalize hs : stream T s f = fs at *
    generalize hu : stream T u g = fu at *
    unfold number at e
    rw [hs,hu] at e
    clear hs hu
    generalize s.card = n at fs size e ⊢
    subst n
    exact aux _ _ _ e
  have spec (v : Finset ℕ) (p : ℕ → α) (l : ∀ i ∈ v, i < T)
      (i : ℕ) (hi : i < T) (w : α) :
      (clip T i,w) ∈ Set.range (stream T v p) ↔ i ∈ v ∧ p i = w := by
    constructor
    · rintro ⟨j,h⟩
      let q := v.equivFin.symm j
      have e₁ : clip T q.val = clip T i := congrArg Prod.fst h
      have e₂ : p q.val = w := congrArg Prod.snd h
      have eq : q.val = i := by
        have z := congrArg Fin.val e₁
        simpa [clip,min_eq_right (l q.val q.property).le,min_eq_right hi.le] using z
      rw [← eq]
      exact ⟨q.property,e₂⟩
    · rintro ⟨h,rfl⟩
      exact ⟨v.equivFin ⟨i,h⟩,by simp [stream]⟩
  have eq i hi w := (spec s f ls i hi w).symm.trans
    ((iff_of_eq (congrArg (fun v => (clip T i,w) ∈ v) rang)).trans (spec u g lu i hi w))
  exact ⟨Finset.ext fun i => ⟨fun h => ((eq i (ls i h) _).mp ⟨h,rfl⟩).1,
    fun h => ((eq i (lu i h) _).mpr ⟨h,rfl⟩).1⟩,
    fun i h => ((eq i (ls i h) _).mp ⟨h,rfl⟩).2.symm⟩

abbrev Public (Q : Type) (T N : ℕ) := Q × Fin (T+1) × Fin (N+1) × Option Bool
def info (T : ℕ) (x : Word N) (a : Path Q Γ) (t : ℕ) : Public Q T N :=
  (a.q (t+1),clip T (a.h (t+1)),clip N (a.p (t+1)),symbol x (a.p (t+1)))

def snapshot (o : Fin b) (a : Path Q Γ) (r : Region T) (t : ℕ) : Fin b → Γ :=
  fun j => a.tape (t+1) (r.val*b + j.val - o.val)

def portBase (Q : Type) [Fintype Q] (T N : ℕ) :=
  (T+1)*Fintype.card (Public Q T N)

variable [Fintype Γ]

def serial (k : ℕ) (o : Fin b) (x : Word N) (a : Path Q Γ) (z : Color T N) :=
  let u := ports k o a z
  let v := marks N k o a z
  digit b o.val (digit (T+1) u.card (digit (T+1) v.card
    (digit (portBase Q T N ^ u.card) (number T u (info T x a))
      (number T v (snapshot o a z.1)))))

theorem flip_lt {Z : Type} (g : ℕ → Z) (z : Z) :
    ∀ i ∈ flips T g z, i < T := fun _ h => mem_range.mp (mem_filter.mp h).1

theorem flip_size {Z : Type} (g : ℕ → Z) (z : Z) :
    (flips T g z).card < T+1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (le_of_eq (card_range _)))

theorem same {Z : Type} {f g : ℕ → Z} {z : Z} (init : f 0 = g 0)
    (eq : flips T f z = flips T g z) :
    ∀ t ≤ T, f t = z ↔ g t = z := by
  intro t
  induction t with
  | zero => simp [init]
  | succ t ih =>
    intro ht
    have hh := ih (by omega)
    have e := Finset.ext_iff.mp eq t
    simp only [flips,mem_filter,mem_range,show t < T from ht,true_and] at e
    by_cases h : f t = z
    · have he : (¬f (t+1) = z ↔ ¬g (t+1) = z) := by simpa [h,hh.mp h] using e
      simpa using not_congr he
    · simpa [h,mt hh.mpr h] using e

theorem atFlip {Z : Type} {g : ℕ → Z} {z : Z} {t : ℕ} (ht : t < T)
    (he : ¬(g t = z ↔ g (t+1) = z)) : t ∈ flips T g z := mem_filter.mpr ⟨mem_range.mpr ht,he⟩


theorem serial_sound {z : Color T N} (r : Run M x T a) (r' : Run M y T a')
    (h : serial k o x a z = serial k o' y a' z) :
    Match T z (paint T N k o a) (paint T N k o' a') x y a a' := by
  obtain ⟨he,e⟩ := unpair o.isLt o'.isLt h
  have ofe := Fin.ext he
  subst o'
  obtain ⟨hs,e⟩ := unpair (flip_size _ _) (flip_size _ _) e
  obtain ⟨hu,e⟩ := unpair (flip_size _ _) (flip_size _ _) e
  change (ports k o a z).card = (ports k o a' z).card at hs
  change (marks N k o a z).card = (marks N k o a' z).card at hu
  change digit (portBase Q T N ^ (ports k o a z).card) _ _ =
    digit (portBase Q T N ^ (ports k o a' z).card) _ _ at e
  have hl := num_lt T (ports k o a z) (info T x a)
  change _ < portBase Q T N ^ (ports k o a z).card at hl
  rw [hs] at e hl
  obtain ⟨ep,em⟩ := unpair hl (num_lt T (ports k o a' z) (info T y a')) e
  obtain ⟨ps,pv⟩ := decode (flip_lt _ _) (flip_lt _ _) hs ep
  obtain ⟨ms,mv⟩ := decode (flip_lt _ _) (flip_lt _ _) hu em
  have ini : label N k o a z.1 0 = label N k o a' z.1 0 := by simp [label,count]
  have sameMark := same ini ms
  have ini' : task (paint T N k o a) a 0 = task (paint T N k o a') a' 0 := by
    simp [task,paint,r.home,r'.home,label,count]
  refine ⟨?_,same ini' ps,?_,?_⟩
  · intro t ht i
    by_cases hi : i ≤ T
    · by_cases eq : reg T o i = z.1
      · simpa only [paint,if_pos hi,eq] using
          (show (if i ≤ T then label N k o a z.1 t else (0,0)) = z ↔
            (if i ≤ T then label N k o a' z.1 t else (0,0)) = z by
              simp only [if_pos hi]; exact sameMark t ht)
      · simp only [paint,if_pos hi]
        exact iff_of_false (fun e => eq (congrArg Prod.fst e)) (fun e => eq (congrArg Prod.fst e))
    · simp [paint,hi]
  · intro t ht he
    have v := pv t (atFlip ht he)
    have l := r.bound (show t+1 ≤ T from ht)
    have l' := r'.bound (show t+1 ≤ T from ht)
    simp only [info,Prod.mk.injEq] at v
    have h₁ := congrArg Fin.val v.2.1
    have h₂ := congrArg Fin.val v.2.2.1
    simp only [clip,min_eq_right (l.2.trans ht),min_eq_right (l'.2.trans ht),
      min_eq_right l.1,min_eq_right l'.1] at h₁ h₂
    exact Prod.ext v.1 (Prod.ext h₁ (Prod.ext h₂ v.2.2.2))
  · intro t ht i ne
    by_cases hi : i ≤ T
    · simp only [paint,if_pos hi] at ne
      have eq : reg T o i = z.1 := by
        apply Classical.byContradiction
        intro hn
        exact ne (iff_of_false (fun e => hn (congrArg Prod.fst e)) (fun e => hn (congrArg Prod.fst e)))
      rw [eq] at ne
      have ob := o.isLt
      have hb : 0 < b := Nat.zero_lt_of_lt ob
      have bd : (i+o.val)/b ≤ T := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hb).mpr
        rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        have := Nat.le_mul_of_pos_right T hb
        omega
      have er : z.1.val = (i+o.val)/b := by
        rw [← eq]
        exact min_eq_right bd
      have v := congrFun (mv t (atFlip ht ne))
        (⟨(i+o.val)%b,Nat.mod_lt _ hb⟩ : Fin b)
      have ev : z.1.val*b + (i+o.val)%b - o.val = i := by
        rw [er,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div,Nat.add_sub_cancel]
      simpa only [snapshot,ev] using v
    · simp [paint,hi] at ne

def cost (W g k : ℕ) (o : Fin b) (a : Path Q Γ) (z : Color T N) :=
  3*W + 5*W*(ports k o a z).card + (W+b*g)*(marks N k o a z).card

structure Width (Q Γ : Type) [Fintype Q] [Fintype Γ] (T N b W g : ℕ) : Prop where
  symbols : Fintype.card Γ ≤ 2^g
  state : Fintype.card Q ≤ 2^W
  time : T+1 ≤ 2^W
  input : N+1 ≤ 2^W
  region : b ≤ 2^W
  alphabet : 3 ≤ 2^W

theorem serial_bound (h : Width Q Γ T N b W g) (z : Color T N) :
    serial k o x a z < 2^(cost W g k o a z) := by
  have pb : portBase Q T N ≤ 2^(5*W) := by
    simp only [portBase,Public,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool]
    have hl := Nat.mul_le_mul h.time (Nat.mul_le_mul h.state
      (Nat.mul_le_mul h.time (Nat.mul_le_mul h.input h.alphabet)))
    apply hl.trans
    simp only [← pow_add]; exact le_of_eq (by congr 1; omega)
  have wb : (T+1)*Fintype.card (Fin b → Γ) ≤ 2^(W+b*g) := by
    simp only [Fintype.card_fun,Fintype.card_fin,pow_add]
    rw [Nat.mul_comm b, pow_mul]
    exact Nat.mul_le_mul h.time (Nat.pow_le_pow_left h.symbols b)
  have hp := num_lt T (ports k o a z) (info T x a)
  have hv := num_lt T (marks N k o a z) (snapshot o a z.1)
  -- Explicit sizes for the two headers.
  unfold serial
  dsimp only
  apply lt_of_lt_of_le (digit_lt o.isLt (digit_lt (flip_size _ _) (digit_lt
    (flip_size _ _) (digit_lt hp hv))))
  apply le_trans (Nat.mul_le_mul h.region (Nat.mul_le_mul h.time (Nat.mul_le_mul h.time
    (Nat.mul_le_mul (Nat.pow_le_pow_left pb _) (Nat.pow_le_pow_left wb _)))))
  simp only [← pow_mul,← pow_add,cost]
  exact le_of_eq (by congr 1; omega)
end
end Direct
