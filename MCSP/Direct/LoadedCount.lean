import MCSP.Direct.Loaded
import MCSP.Direct.Probability

namespace Direct.Loaded
open Finset
open scoped Classical
noncomputable section
variable {Q Γ S : Type} {N m k b D H T L g n : ℕ} {M : TM Q Γ}
    {X : S → Word N} {J : Fin b → Finset (Fin N)}

def Fits (D : ℕ) (J : Fin b → Finset (Fin N)) : Prop :=
  4*b*D ≤ N ∧ ∀ j, ∀ i ∈ J j, 4*j.val*D ≤ i.val ∧ i.val < 4*j.val*D+D

abbrev Code (Q : Type) (N b H : ℕ) := Fin b → Fin N × (Fin H → Option Q)
def Good (D : ℕ) (l : Log Q) (z : Code Q N b H) :=
  ∀ j, 4*j.val*D+D ≤ (z j).1.val ∧ (z j).1.val < 4*j.val*D+2*D ∧
    (l (z j).1.val).length ≤ H ∧ ∀ i : Fin H, (l (z j).1.val)[i.val]? = (z j).2 i

theorem pick {x : Word N} (h : fast M T x) (hd : 0 < D) (span : 4*b*D ≤ N)
    (budget : T ≤ D*H) : ∃ z : Code Q N b H, ∃ t l, run M x t l ∧ Good D l z := by
  obtain ⟨t,ht,l,a⟩ := h
  have each (j : Fin b) : ∃ p : Fin N, 4*j.val*D+D ≤ p.val ∧ p.val < 4*j.val*D+2*D ∧
      (l p.val).length ≤ H := by
    let G := Ico (4*j.val*D+D) (4*j.val*D+2*D)
    have sz : G.card = D := by unfold G; rw [Nat.card_Ico]; omega
    have sumle : ∑ i ∈ G, (l i).length ≤ ∑ _i ∈ G, H := by
      rw [sum_const,sz,smul_eq_mul]
      exact (charge a G).trans (ht.trans budget)
    obtain ⟨i,hi,small⟩ := exists_le_of_sum_le (card_pos.mp (sz.symm ▸ hd : 0 < G.card)) sumle
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have ub := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 j.isLt)
    rw [Nat.mul_succ,add_mul] at ub
    exact ⟨⟨i,by omega⟩,lo,up,small⟩
  choose p hp using each
  exact ⟨fun j => (p j,fun i => (l (p j).val)[i.val]?), t,l,a,
    fun j => ⟨(hp j).1,(hp j).2.1,(hp j).2.2,fun _ => rfl⟩⟩

theorem assemble {z : Code Q N b H} (hd : 0 < D) (fit : Fits D J)
    (x : Fin b → Word N) (runs : ∀ j, ∃ t l, run M (x j) t l ∧ Good D l z)
    (hb : 0 < b) :
    ∃ y, accepts M y ∧ ∀ j, mask (J j) y = mask (J j) (x j) := by
  choose t l a p using runs
  let c (i : Fin b) := (z i).1.val
  have span (i : Fin b) := (p i i).1
  have up (i : Fin b) := (p i i).2.1
  have before (i j : Fin b) (lt : i < j) : c i < 4*j.val*D := by
    have w := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 (show i.val+1 ≤ j.val from lt))
    rw [Nat.mul_succ,add_mul] at w
    unfold c
    have := up i
    omega
  have same (i j : Fin b) : l i (c i) = l j (c i) := by
    apply List.ext_getElem?
    intro r
    by_cases hr : r < H
    · exact ((p i i).2.2.2 ⟨r,hr⟩).trans ((p j i).2.2.2 ⟨r,hr⟩).symm
    have le := Nat.le_of_not_lt hr
    exact (List.getElem?_eq_none ((p i i).2.2.1.trans le)).trans
      (List.getElem?_eq_none ((p j i).2.2.1.trans le)).symm
  have chain (r : ℕ) (hr : r < b) :
      ∃ y t' l', run M y t' l' ∧
        (∀ j : Fin b, j.val ≤ r → mask (J j) y = mask (J j) (x j)) ∧
        l' (c ⟨r,hr⟩) = l ⟨r,hr⟩ (c ⟨r,hr⟩) := by
    induction r with
    | zero =>
      refine ⟨_,_,_,a ⟨0,hr⟩,?_,rfl⟩
      intro j hj
      rw [show j = ⟨0,hr⟩ by apply Fin.ext; simp only; omega]
    | succ r ih =>
      let i : Fin b := ⟨r,by omega⟩
      let j : Fin b := ⟨r+1,hr⟩
      obtain ⟨y,t',l',run',ok,eq⟩ := ih i.isLt
      obtain ⟨u,built⟩ := paste run' (a j) (eq.trans (same i j))
      have cut : c i < c j := (before i j (by exact Nat.lt_succ_self r)).trans_le
        ((Nat.le_add_right _ D).trans (span j))
      refine ⟨_,u,_,built,?_,?_⟩
      · intro q hq
        change mask (J q) (splice (c i) y (x j)) = _
        by_cases old : q.val ≤ r
        · rw [← ok q old]
          funext f
          by_cases hf : f ∈ J q
          · have m := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 old)
            have start : 4*r*D+D ≤ c i := span i
            have e := (fit.2 q f hf).2
            simp [mask,hf,splice,show f.val < c i by omega]
          simp [mask,hf]
        · have e : q = j := Fin.ext (show q.val = r+1 by omega)
          subst q
          funext f
          by_cases hf : f ∈ J j
          · have stop := (before i j (by exact Nat.lt_succ_self r)).trans_le (fit.2 j f hf).1
            simp [mask,hf,splice,not_lt.mpr stop.le]
          simp [mask,hf]
      · exact if_neg (show ¬c j < c i + 1 by omega)
  obtain ⟨y,t',l',a',ok,_⟩ := chain (b-1) (by omega)
  exact ⟨y,⟨t',l',a'⟩,fun j => ok j (by omega)⟩

variable [Fintype S] {A : Finset (Word N)} {R : ℕ}

theorem projection (U : Finset S) (I : Finset (Fin N))
    (law : ∀ w, #{s | mask I (X s) = w} * 2^L ≤ Fintype.card S) :
    U.card * 2^L ≤ (U.image (fun s => mask I (X s))).card * Fintype.card S := by
  let f := fun s => mask I (X s)
  have sub : U ⊆ univ.filter fun s => f s ∈ U.image f :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem f hi⟩
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [← sum_card_fiberwise_eq_card_filter, sum_mul]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := U.image f) (fun i _ => law i)

theorem smallClass (U : Finset S) (hb : 0 < b) (hd : 0 < D) (fit : Fits D J)
    (law : ∀ j w, #{s | mask (J j) (X s) = w} * 2^L ≤ Fintype.card S)
    (sound : ∀ y, accepts M y → y ∈ A) (few : A.card ≤ 2^(b*R))
    {z : Code Q N b H} (h : ∀ s ∈ U, ∃ t l, run M (X s) t l ∧ Good D l z) :
    U.card * 2^L ≤ 2^R * Fintype.card S := by
  let W := fun j => U.image (fun s => mask (J j) (X s))
  have upper : (∏ j, (W j).card) ≤ A.card := by
    have all (f : ∀ j, ↥(W j)) : ∃ y : ↥A, ∀ j, mask (J j) y.val = (f j).val := by
      choose s hs eq using fun j => mem_image.mp (show (f j).val ∈
        U.image (fun s => mask (J j) (X s)) from (f j).property)
      obtain ⟨y,acc,agree⟩ := assemble hd fit (fun j => X (s j)) (fun j => h _ (hs j)) hb
      exact ⟨⟨y,sound y acc⟩,fun j => (agree j).trans (eq j)⟩
    choose y hy using all
    have inj : Function.Injective y := by
      intro f g eq
      funext j
      apply Subtype.ext
      rw [← hy f j,← hy g j,eq]
    simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective y inj
  by_contra! bad
  have lower (j : Fin b) : 2^R < (W j).card := by
    by_contra! no
    exact not_le.mpr bad ((projection U _ (law j)).trans (Nat.mul_le_mul_right _ no))
  have ub := (nat_prod_mono (f := fun _ => 2^R+1) univ lower).trans (upper.trans few)
  rw [prod_const,card_univ,Fintype.card_fin,mul_comm b R,pow_mul] at ub
  exact not_le.mpr (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hb.ne') ub

theorem count [Fintype Q] (hb : 0 < b) (hd : 0 < D) (fit : Fits D J)
    (law : ∀ j w, #{s | mask (J j) (X s) = w} * 2^L ≤ Fintype.card S)
    (sound : ∀ y, accepts M y → y ∈ A) (few : A.card ≤ 2^(b*R))
    (budget : T ≤ D*H) (num : Fintype.card (Code Q N b H) ≤ 2^R)
    (loss : 2*R + (L+1)/2 ≤ L) :
    #{s | fast M T (X s)} * 2^((L+1)/2) ≤ Fintype.card S := by
  let U := fun z : Code Q N b H => univ.filter fun s =>
    ∃ t l, run M (X s) t l ∧ Good D l z
  have sub : univ.filter (fun s => fast M T (X s)) ⊆ univ.biUnion U := by
    intro s hs
    obtain ⟨z,p⟩ := pick (mem_filter.mp hs).2 hd fit.1 budget
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have big : #{s | fast M T (X s)} * 2^L ≤ 2^(2*R) * Fintype.card S := by
    apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
    rw [sum_mul]
    apply (sum_le_sum (fun z _ => smallClass (U z) hb hd fit law sound few
      (z := z) (fun _ p => (mem_filter.mp p).2))).trans
    rw [sum_const,card_univ,smul_eq_mul,two_mul,pow_add,mul_assoc]
    exact Nat.mul_le_mul_right _ num
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(2*R))
  rw [mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) loss)).trans big

end
end Direct.Loaded
