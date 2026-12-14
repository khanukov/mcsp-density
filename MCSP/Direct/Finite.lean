import MCSP.Direct.Touch

namespace Direct
variable {Γ : Type} {g : ℕ}
open Finset
open scoped Classical
noncomputable section
variable {Q S : Type} {N T b k W L d D : ℕ} {M : Machine Q Γ}
    {x : Word N} {a : Path Q Γ} {o : Fin b}

def loss (T N b k W g d : ℕ) :=
  (6*W+d) + (11*W+d)*(2*(T/b+N/k)) + (W+b*g)*(2*(N/k))

theorem total_cost (r : Full M x T a) (hk : 0 < k)
    (h : ∑ t ∈ range T, crosses T o a t ≤ T/b) :
    ∑ z, fee (3*W+d) (part T N (paint T N k o a) a z).card (cost W g k o a z)
    ≤ loss T N b k W g d := by
  let owner := task (paint T N k o a) a
  let u := fun z : Color T N => (ports k o a z).card
  let v := fun z : Color T N => (marks N k o a z).card
  have point (z : Color T N) :
      fee (3*W+d) (part T N (paint T N k o a) a z).card (cost W g k o a z) ≤
        (if owner 0 = z then 6*W+d else 0) + (11*W+d)*u z + (W+b*g)*v z := by
    unfold fee
    split
    · exact Nat.zero_le _
    · rename_i nz
      obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
      obtain ⟨t,ht,_,eq⟩ := inPart.mp hj
      change owner t = z at eq
      change 3*W + 5*W*u z + (W+b*g)*v z + (3*W+d) ≤ _
      by_cases he : owner 0 = z
      · rw [if_pos he]
        have e := Nat.mul_le_mul_right (u z) (show 5*W ≤ 11*W+d by omega)
        omega
      · rw [if_neg he]
        have hu : 1 ≤ u z := Nat.pos_of_ne_zero (fun e => he ((stable e ht.le).mp eq))
        have hl := Nat.mul_le_mul_left (6*W+d) hu
        rw [show 11*W+d = 5*W+(6*W+d) by omega,add_mul (5*W) (6*W+d) (u z)]
        omega
  apply le_trans (sum_le_sum fun z _ => point z)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (ports_budget o r hk h)) _) (Nat.mul_le_mul_left _ (marks_budget o r hk))

def accepts (M : Machine Q Γ) (x : Word N) := ∃ t a, Run M x t a
def fast (M : Machine Q Γ) (L : ℕ) (x : Word N) := ∃ t ≤ L, ∃ a, Run M x t a

def drain (M : Machine Q Γ) : Machine Q Γ where
  blankSymbol := M.blankSymbol
  start := M.start
  final := M.final
  step q i old q' new adv dir := M.step q i old q' new adv dir ∨
    (M.final q ∧ q' = q ∧ new = old ∧ adv = true ∧ dir = none)

theorem originalBy (r : Run (drain M) x T a) : fast M T x := by
  let t := Nat.find (show ∃ t, M.final (a.q t) from ⟨T,r.accept⟩)
  have le : t ≤ T := Nat.find_min' _ r.accept
  have fin : M.final (a.q t) := Nat.find_spec (show ∃ t, M.final (a.q t) from ⟨T,r.accept⟩)
  refine ⟨t,le,a,r.start,r.zero,r.home,r.blank,?_,
    fun i hi => r.idle i (lt_of_lt_of_le hi le),fin⟩
  intro i hi
  obtain ⟨u,v,h,g,f⟩ := r.next i (lt_of_lt_of_le hi le)
  refine ⟨u,v,?_,g,f⟩
  rcases h with h|h
  · exact h
  · exact (Nat.find_min _ hi h.1).elim

theorem original (r : Run (drain M) x T a) : accepts M x := by
  obtain ⟨l,_,p⟩ := originalBy r
  exact ⟨l,p⟩

def extend (N t : ℕ) (a : Path Q Γ) : Path Q Γ where
  q i := a.q (min t i)
  h i := a.h (min t i)
  tape i := a.tape (min t i)
  p i := if i ≤ t then a.p i else min N (a.p t + (i-t))

theorem padded (f : fast M L x) : ∃ a, Full (drain M) x (L+N) a := by
  obtain ⟨t,le,a,r⟩ := f
  have ht : t ≤ L+N := by omega
  refine ⟨extend N t a,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [extend,drain] using r.start
  · simp [extend,r.zero]
  · simp [extend,r.home]
  · simp [extend,r.blank,drain]
  · intro i _
    by_cases h : i < t
    · obtain ⟨u,v,s,g,p⟩ := r.next i h
      refine ⟨u,v,?_⟩
      simp only [extend,min_eq_right h.le,min_eq_right (show i+1 ≤ t from h),
        if_pos h.le,if_pos (show i+1 ≤ t from h)]
      exact ⟨Or.inl s,g,p⟩
    · have l : t ≤ i := by omega
      refine ⟨true,none,?_⟩
      simp only [extend,min_eq_left l,min_eq_left (show t ≤ i+1 by omega)]
      refine ⟨Or.inr ⟨r.accept,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
      simp only [ite_true]
      split_ifs <;> first | omega | (rw [show i = t by omega]; omega)
  · intro i _ j hj
    by_cases h : i < t
    · simp only [extend,min_eq_right h.le,min_eq_right (show i+1 ≤ t from h)] at hj ⊢
      exact r.idle i h j hj
    simp [extend,min_eq_left (show t ≤ i by omega),min_eq_left (show t ≤ i+1 by omega)]
  · simpa [drain,extend,min_eq_left ht] using r.accept
  · simp only [extend]
    split
    · have e : N = 0 := by omega
      have := (r.bound (show L+N ≤ t by omega)).1
      omega
    · omega

variable [Fintype Γ] {m K : ℕ} [Fintype Q] [Fintype S] {A : Finset (Word N)} {X : S → Word N}

theorem finiteBy (width : Width Q Γ (L+N) N b W g) (hb : 0 < b) (hk : 0 < k)
    (hm : 0 < m) (mw : m ≤ W) (cap : 2*k ≤ m*K)
    (run : ∀ s, fast M L (X s))
    (sound : ∀ y, fast M (L+N) y → y ∈ A)
    (sp : Spread X (Few m K) D)
    (sparse : A.card * 2^loss (L+N) N b k W g d < 2^N) :
    Fintype.card S * 2^d ≤ D := by
  choose p hp using fun s => padded (run s)
  choose off ho using fun s => offset hb (hp s).1
  have wid : Width Q Γ (L+N) N b W g := width
  apply codedTail (c := fun s => paint (L+N) N k (off s) (p s)) hp
    (fun y a r => sound y (originalBy r.1)) sp
    (fun z s => (cost W g k (off s) (p s) z,serial k (off s) (X s) (p s) z))
    (fun z s h => touches _ hk (hp s) z hm mw cap h)
    (fun z _ => serial_bound wid z) (fun z s u e =>
       serial_sound (hp s).1 (hp u).1 (congrArg Prod.snd e.symm)) _
    (fun s => total_cost (hp s) hk (ho s)) sparse
  simp only [Color,Region,Fintype.card_prod,Fintype.card_fin,pow_add]
  have h := Nat.mul_le_mul (Nat.mul_le_mul width.time width.input)
    (le_trans (Nat.le_succ N) width.input)
  apply Nat.mul_le_mul_right
  apply h.trans
  simp only [← pow_add]
  exact le_of_eq (by congr 1; omega)

-- The sample space here contains *all* seeds. Multiplicities are retained.
theorem lowerBy (width : Width Q Γ (L+N) N b W g) (hb : 0 < b) (hk : 0 < k)
    (hm : 0 < m) (mw : m ≤ W) (cap : 2*k ≤ m*K)
    (sound : ∀ y, fast M (L+N) y → y ∈ A)
    (sp : Spread X (Few m K) (Fintype.card S))
    (sparse : A.card * 2^loss (L+N) N b k W g d < 2^N) :
    #{s | fast M L (X s)} * 2^d ≤ Fintype.card S := by
  let F := univ.filter fun s => fast M L (X s)
  let Y := fun s : ↥F => X s.val
  have sub : Spread Y (Few m K) (Fintype.card S) := by
    intro J hj v
    apply le_trans _ (sp J hj v)
    apply Nat.mul_le_mul_right
    apply card_le_card_of_injOn Subtype.val
    · exact fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
    exact fun _ _ _ _ e => Subtype.ext e
  have h := finiteBy width hb hk hm mw cap (fun s : ↥F => (mem_filter.mp s.property).2)
    sound sub sparse
  rw [Fintype.card_coe] at h
  exact h
omit [Fintype Γ] [Fintype Q] in
theorem fast.accepts {x : Word N} (h : fast M L x) : accepts M x := by
  obtain ⟨l,_,e⟩ := h
  exact ⟨l,e⟩

theorem finiteTail (width : Width Q Γ (L+N) N b W g) (hb : 0 < b) (hk : 0 < k)
    (hm : 0 < m) (mw : m ≤ W) (cap : 2*k ≤ m*K)
    (run : ∀ s, fast M L (X s))
    (sound : ∀ y, accepts M y → y ∈ A)
    (sp : Spread X (Few m K) D)
    (sparse : A.card * 2^loss (L+N) N b k W g d < 2^N) :
    Fintype.card S * 2^d ≤ D :=
  finiteBy width hb hk hm mw cap run (fun y h => sound y h.accepts) sp sparse

theorem lowerTail (width : Width Q Γ (L+N) N b W g) (hb : 0 < b) (hk : 0 < k)
    (hm : 0 < m) (mw : m ≤ W) (cap : 2*k ≤ m*K)
    (sound : ∀ y, accepts M y → y ∈ A)
    (sp : Spread X (Few m K) (Fintype.card S))
    (sparse : A.card * 2^loss (L+N) N b k W g d < 2^N) :
    #{s | fast M L (X s)} * 2^d ≤ Fintype.card S :=
  lowerBy width hb hk hm mw cap (fun y h => sound y h.accepts) sp sparse

end
end Direct
