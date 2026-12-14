import MCSP.Direct.Machine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
namespace Direct
variable {Γ : Type}
open Finset
open scoped Classical
noncomputable section
variable {Z S Q : Type} {N T : ℕ}

def mask (J : Finset (Fin N)) (x : Word N) : Word N :=
  fun i => if i ∈ J then x i else false

-- S indexes fast seeds only, D counts the original sample space.
def Spread [Fintype S] (X : S → Word N) (P : Finset (Fin N) → Prop) (D : ℕ) :=
  ∀ J : Finset (Fin N), P J → ∀ w : Word N,
    #{s | mask J (X s) = w} * 2^J.card ≤ D

variable [Fintype S] [Fintype Z]
    {X : S → Word N} {a : S → Path Q Γ} {c : S → Paint Z}
    {M : Machine Q Γ} {A : Finset (Word N)} {D w d B : ℕ} {P : Finset (Fin N) → Prop}

def fiber (f : S → ℕ × ℕ) (s : S) := univ.filter (fun u => f u = f s)
def blocks (X : S → Word N) (f : S → ℕ × ℕ) (s : S) (J : Finset (Fin N)) :=
  (fiber f s).image (fun u => mask J (X u))

theorem fiber_count (sp : Spread X P D) (f : S → ℕ × ℕ) (s : S)
    {J : Finset (Fin N)} (hj : P J) :
    (fiber f s).card * 2^J.card ≤ (blocks X f s J).card * D := by
  let g := fun u => mask J (X u)
  have sub : fiber f s ⊆ univ.filter (fun u => g u ∈ blocks X f s J) :=
    fun u hu => mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨u,hu,rfl⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [← sum_card_fiberwise_eq_card_filter, sum_mul]
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := blocks X f s J) (fun i _ => sp J hj i))

def fee (w : ℕ) (n m : ℕ) := if n = 0 then 0 else m + w

theorem rare (sp : Spread X P D) (f : S → ℕ × ℕ) (s : S)
    {J : Finset (Fin N)} (hj : (f s).1 < J.card → P J)
    (bad : (blocks X f s J).card * 2^(fee w J.card (f s).1) < 2^J.card) :
    (f s).1 < N ∧ (fiber f s).card * 2^(f s).1 * 2^w ≤ D := by
  have pos : 0 < (blocks X f s J).card := by
    apply card_pos.mpr
    exact ⟨_,mem_image.mpr ⟨s,by simp [fiber],rfl⟩⟩
  have hj' : J.card ≠ 0 := by
    intro e
    simp only [fee,e,ite_true,pow_zero,mul_one] at bad
    exact (Nat.not_lt.mpr pos) bad
  rw [fee, if_neg hj', pow_add] at bad
  have lt : (f s).1 < J.card := by
    apply lt_of_not_ge
    intro hle
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact not_le.mpr bad (g.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^w)).trans
      (Nat.le_mul_of_pos_left _ pos)))
  refine ⟨lt_of_lt_of_le lt (by simpa using J.card_le_univ),?_⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (fiber f s).card * ((blocks X f s J).card * (2^(f s).1 * 2^w)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ bad.le).trans
      ((fiber_count sp f s (hj lt)).trans (le_of_eq (Nat.mul_comm _ _)))

-- Count bad fibers separately by their price. No entropy axioms or real logarithms.
theorem choose_good (sp : Spread X P D)
    (f : Z → S → ℕ × ℕ) (J : Z → S → Finset (Fin N))
    (small : ∀ z s, (f z s).1 < (J z s).card → P (J z s))
    (code : ∀ z s, (f z s).2 < 2^(f z s).1)
    (over : Fintype.card Z * N * 2^d ≤ 2^w)
    (many : D < Fintype.card S * 2^d) :
    ∃ s, ∀ z, 2^(J z s).card ≤
      (blocks X (f z) s (J z s)).card * 2^fee w (J z s).card (f z s).1 := by
  let U (z : Z) (m v : ℕ) := univ.filter fun s => f z s = (m,v)
  let L (z : Z) (m : ℕ) := (range (2^m)).filter fun v => (U z m v).card * 2^m * 2^w ≤ D
  let F (z : Z) (m : ℕ) := (L z m).biUnion (U z m)
  have bound (z : Z) (m : ℕ) : (F z m).card * 2^w ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^m by positivity)
    rw [mul_right_comm]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le))
    rw [sum_mul, sum_mul]
    have l : (L z m).card ≤ 2^m := (card_filter_le _ _).trans (le_of_eq (card_range _))
    calc
      _ ≤ ∑ _v ∈ L z m, D := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = _ := sum_const_nat (fun _ _ => rfl)
      _ ≤ D * 2^m := (Nat.mul_le_mul_right _ l).trans (le_of_eq (Nat.mul_comm _ _))
  by_contra! no
  have sub : (univ : Finset S) ⊆ univ.biUnion (fun z => (range N).biUnion (F z)) := by
    intro s _
    obtain ⟨z,hz⟩ := no s
    obtain ⟨lt,low⟩ := rare sp (f z) s (small z s) hz
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_biUnion.mpr ⟨_,mem_range.mpr lt,
      mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (code z s),low⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩⟩
  have ub : Fintype.card S * 2^w ≤ Fintype.card Z * (N * D) := by
    rw [← card_univ]
    apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
    rw [sum_mul]
    have goal : (∑ _z : Z, N * D) = Fintype.card Z * (N * D) := by simp
    rw [← goal]
    apply sum_le_sum
    intro z _
    apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    simpa only [sum_const,nsmul_eq_mul,card_range] using
      (sum_le_sum (s := range N) (fun m _ => bound z m))
  have impossible : Fintype.card S * 2^d * 2^w ≤ D * 2^w := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ ub).trans
      ((le_of_eq (by ring : Fintype.card Z * (N * D) * 2^d = D * (Fintype.card Z * N * 2^d))).trans
      (Nat.mul_le_mul_left _ over))
  exact (not_le.mpr many) (Nat.le_of_mul_le_mul_right impossible (by positivity))

theorem productBound {J : Z → Finset (Fin N)} (cover : ∀ j, ∃! z, j ∈ J z)
    (U : Z → Finset (Word N))
    (closure : ∀ y : Word N, (∀ z, mask (J z) y ∈ U z) → y ∈ A)
    (supported : ∀ z, ∀ b ∈ U z, mask (J z) b = b) :
    (∏ z, (U z).card) ≤ A.card := by
  choose p hp using fun j => (cover j).exists
  let Y (v : ∀ z, ↥(U z)) : Word N := fun j => (v (p j)).val j
  have proj (v : ∀ z, ↥(U z)) (z : Z) : mask (J z) (Y v) = (v z).val := by
    conv_rhs => rw [← supported z _ (v z).property]
    funext j
    by_cases h : j ∈ J z
    · have e := (cover j).unique (hp j) h
      simp only [Y,mask,h,if_true]
      exact congrArg (fun i => (v i).val j) e
    · simp [mask,h]
  let g : (∀ z, ↥(U z)) → ↥A :=
    fun v => ⟨Y v, closure _ fun z => (proj v z).symm ▸ (v z).property⟩
  have inj : Function.Injective g := by
    intro u v eq
    have h : Y u = Y v := congrArg Subtype.val eq
    funext z
    apply Subtype.ext
    rw [← proj,← proj,h]
  simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective g inj

omit [Fintype Z] in
theorem nat_prod_mono {f g : Z → ℕ} (s : Finset Z)
    (h : ∀ z, f z ≤ g z) : (∏ z ∈ s, f z) ≤ ∏ z ∈ s, g z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    rw [prod_insert hz, prod_insert hz]
    exact Nat.mul_le_mul (h _) ih

omit [Fintype S] [Fintype Z] in
theorem fullPartition {s : S} (r : Full M (X s) T (a s)) (c : S → Paint Z) :
    ∀ j, ∃! z, j ∈ part T N (c s) (a s) z := by
  intro j
  obtain ⟨t,ht,hj⟩ := r.taken j
  refine ⟨_,inPart.mpr ⟨t,ht,hj,rfl⟩,?_⟩
  intro z hz
  obtain ⟨u,hu,uj,e⟩ := inPart.mp hz
  have eq := r.1.unique ht hu hj uj
  subst u
  exact e.symm

theorem partitionSum (J : Z → Finset (Fin N))
    (h : ∀ j, ∃! z, j ∈ J z) : ∑ z, (J z).card = N := by
  choose p hp using fun j => (h j).exists
  have e (z : Z) : J z = univ.filter fun j => p j = z := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hj => (h j).unique (hp j) hj,fun hz => hz ▸ hp j⟩
  simp_rw [e]
  exact (sum_card_fiberwise_eq_card_filter univ univ p).trans (by simp)

-- Concrete machine theorem for arbitrary coded space-time partitions.
theorem codedTail (r : ∀ s, Full M (X s) T (a s))
    (sound : ∀ y b, Full M y T b → y ∈ A)
    (sp : Spread X P D) (f : Z → S → ℕ × ℕ)
    (small : ∀ z s, (f z s).1 < (part T N (c s) (a s) z).card → P (part T N (c s) (a s) z))
    (code : ∀ z s, (f z s).2 < 2^(f z s).1)
    (matchCode : ∀ z s u, f z u = f z s →
      Match T z (c s) (c u) (X s) (X u) (a s) (a u))
    (over : Fintype.card Z * N * 2^d ≤ 2^w)
    (budget : ∀ s, ∑ z, fee w (part T N (c s) (a s) z).card (f z s).1 ≤ B)
    (sparse : A.card * 2^B < 2^N) :
    Fintype.card S * 2^d ≤ D := by
  apply le_of_not_gt
  intro many
  obtain ⟨s,good⟩ := choose_good sp f (fun z u => part T N (c u) (a u) z) small code over many
  let J := part T N (c s) (a s)
  let U := fun z => blocks X (f z) s (J z)
  have cover : ∀ j, ∃! z, j ∈ J z := fullPartition (r s) c
  have vol : (∏ z, (U z).card) ≤ A.card := by
    apply productBound cover
    · intro y hy
      have h (z : Z) : ∃ u, f z u = f z s ∧ mask (J z) (X u) = mask (J z) y := by
        obtain ⟨u,hu,h⟩ := mem_image.mp (hy z)
        exact ⟨u,(mem_filter.mp hu).2,h⟩
      choose u hu eq using h
      apply sound
      apply splice (fun z => r (u z)) (fun z => matchCode z s _ (hu z)) (r s)
      intro z j hj
      have he := congrFun (eq z) j
      change j ∈ J z at hj
      simpa [mask,hj] using he.symm
    · intro z b hb
      obtain ⟨u,_,rfl⟩ := mem_image.mp hb
      funext j
      simp [mask]
  let price := fun z => fee w (J z).card (f z s).1
  have pv : (∏ z, 2^(J z).card) ≤ ∏ z, ((U z).card * 2^(price z)) :=
    nat_prod_mono univ good
  rw [prod_pow_eq_pow_sum,partitionSum J cover,prod_mul_distrib,prod_pow_eq_pow_sum] at pv
  exact (not_le.mpr sparse) (pv.trans
    (Nat.mul_le_mul vol (Nat.pow_le_pow_right (by decide) (budget s))))
end
end Direct
