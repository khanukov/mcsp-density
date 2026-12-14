import MCSP.Direct.Mux

/-! Compiling arbitrary binary multiplication decompositions to Boolean gates.
    No multiplication rank estimate is postulated in this module. -/
namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {N n u v d D : ℕ} {s : Store N} {F : Type} [Field F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F} {x : Fin N → F}

structure Decomp (F : Type) [Field F] [Algebra Bit F] (D : ℕ) where
  L : Fin D → F →ₗ[Bit] Bit
  R : Fin D → F →ₗ[Bit] Bit
  basis : Fin D → F
  mul : ∀ a b : F, a*b = ∑ r, (L r a * R r b) • basis r

theorem linearWire {I : Type} [Fintype I] (X : I → Wire N) (c : I → Bit)
    (z : (0 : Wire N) ∈ s) (hx : ∀ i, X i ∈ s) :
    ∃ w, Build s (4*Fintype.card I) w ∧ lin X c ∈ w := by
  let f := fun i : I => fun a => X i a * c i
  have mem (i : I) (_ : i ∈ univ) : f i ∈ s := by
    rcases binary (c i) with e|e
    · simp only [f,e,mul_zero]; exact z
    · simp only [f,e,mul_one]; exact hx i
  simpa only [card_univ] using wireSum univ f z mem

theorem formWire (L : F →ₗ[Bit] Bit) (z : (0 : Wire N) ∈ s) (hx : Has B s x) :
    ∃ w, Build s (4*n) w ∧ (fun a => L (x a)) ∈ w := by
  have e : (fun a => L (x a)) = lin (coordWire B x) (fun j => L (B j)) := by
    funext i
    have eq : x i = ∑ j, B.coord j (x i) • B j := by simp [Basis.coord_apply,B.sum_repr]
    conv_lhs => rw [eq,map_sum]
    simp [lin,coordWire,sum_apply]
  rw [e]
  simpa using linearWire (coordWire B x) (fun j => L (B j)) z hx

theorem parallel {I J : Type} (T : Finset I) (f : I → J → Wire N) (p : ℕ)
    (one : ∀ i, ∀ t : Store N, s ⊆ t → ∃ w, Build t p w ∧ ∀ j, f i j ∈ w) :
    ∃ t, Build s (T.card*p) t ∧ ∀ i ∈ T, ∀ j, f i j ∈ t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨s,by simp; exact .zero,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨t,b,h⟩ := ih
    obtain ⟨w,c,q⟩ := one i t b.sub
    rw [card_insert_of_not_mem hi,Nat.succ_mul]
    refine ⟨w,b.thenDo c,?_⟩
    intro j hj a
    rcases mem_insert.mp hj with rfl|hj
    · exact q a
    exact c.sub (h j hj a)

def rankCost (n D d u v : ℕ) :=
  D*((u*d)*(4*n)+(u*2^d*(4*d)+v*(4*u)))+v*n*(4*D)

theorem rankMatrix (P : Decomp F D) (X : Fin (u*d) → Fin N → F)
    (a : Fin v → Fin (u*d) → F) (z : (0 : Wire N) ∈ s) (hx : ∀ i, Has B s (X i)) :
    ∃ t, Build s (rankCost n D d u v) t ∧ ∀ j, Has B t (rows X a j) := by
  let Y := fun (r : Fin D) (b : Fin u) (l : Fin d) (i : Fin N) =>
    P.L r (X (finProdFinEquiv (b,l)) i)
  let C := fun (r : Fin D) (j : Fin v) (b : Fin u) (l : Fin d) =>
    P.R r (a j (finProdFinEquiv (b,l)))
  let f := fun (r : Fin D) (j : Fin v) => ∑ b, lin (Y r b) (C r j b)
  have one (r : Fin D) (t : Store N) (le : s ⊆ t) :
      ∃ w, Build t ((u*d)*(4*n)+(u*2^d*(4*d)+v*(4*u))) w ∧ ∀ j, f r j ∈ w := by
    obtain ⟨p,h,vv⟩ := batch univ (fun j => fun i => P.L r (X j i)) (fun _ => 4*n)
      (s := t) (fun j _ _ hs => formWire _ (hs (le z)) ((hx j).lift (le.trans hs)))
    obtain ⟨w,q,e⟩ := tabulate (Y r) (C r) (h.sub (le z))
      (fun b l => vv (finProdFinEquiv (b,l)) (mem_univ _))
    have b := h.thenDo q
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at b
    exact ⟨w,b,e⟩
  obtain ⟨t,h,p⟩ := parallel univ f _ one
  let out := fun q : Fin v × Fin n => coordWire B (rows X a q.1) q.2
  have each (q : Fin v × Fin n) (_ : q ∈ univ) (w : Store N) (le : t ⊆ w) :
      ∃ z', Build w (4*D) z' ∧ out q ∈ z' := by
    have eq : out q = lin (fun r => f r q.1) (fun r => B.coord q.2 (P.basis r)) := by
      funext i
      change B.coord q.2 (∑ k, X k i * a q.1 k) = _
      simp_rw [P.mul]
      rw [sum_comm,map_sum,lin,sum_apply]
      apply sum_congr rfl
      intro r _
      rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
      simp only [map_sum,map_smul,smul_eq_mul,f,lin,Y,C,sum_apply,sum_mul]
    rw [eq]
    simpa only [Fintype.card_fin] using linearWire _ (fun r => B.coord q.2 (P.basis r))
      (le (h.sub z)) (fun r => le (p r (mem_univ _) q.1))
  obtain ⟨w,g,b⟩ := batch univ out (fun _ => 4*D) each
  have e := h.thenDo g
  simp only [card_univ,Fintype.card_fin,sum_const,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id] at e
  exact ⟨w,e,fun j r => b (j,r) (mem_univ _)⟩

def rankEvalCost (n D d u v : ℕ) :=
  (u*d)*(13*n^2)+rankCost n D d u v+v*(13*n^2+4*n)

theorem ranked (P : Decomp F D) (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (z : (0 : Wire N) ∈ s) (one : (1 : Wire N) ∈ s) (hx : Has B s x)
    (a : Fin (v*(u*d)) → F) :
    ∃ t, Build s (rankEvalCost n D d u v) t ∧ Has B t (evaluate a x) := by
  let X := fun j : Fin (u*d) => fun i => x i ^ j.val
  let A := fun j : Fin v => fun k : Fin (u*d) => a (finProdFinEquiv (j,k))
  obtain ⟨t,h,p⟩ := powers hg z one hx (u*d)
  obtain ⟨w,g,y⟩ := rankMatrix P X A (h.sub z) (fun j => p j.val j.isLt.le)
  have f := h.thenDo g
  obtain ⟨r,b,q⟩ := combineBuild hg (f.sub z) (f.sub one)
    ((p _ le_rfl).lift g.sub) (rows X A) y
  have e : evaluate a x = combine (rows X A) (fun i => x i ^ (u*d)) := by
    funext i
    unfold evaluate combine
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    unfold rows
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    change A j l * x i ^ (l.val + u*d*j.val) = x i ^ l.val * A j l * (x i ^ (u*d)) ^ j.val
    rw [pow_add,pow_mul]
    ring
  rw [e]
  exact ⟨_,f.thenDo b,q⟩

variable {l : ℕ}
theorem rankedTable (P : Decomp F D) (hg : ∀ j, B j = gen ^ (j : Fin n).val) (h : 2^l ≤ n)
    {S : ℕ} (size : rankEvalCost n D d u v + muxCost l ≤ S)
    (a : Fin (v*(u*d)) → F) : blockTable B h a ∈ yes (binaryAddress n) S := by
  obtain ⟨t,p,q⟩ := ranked P hg (by simp [init]) (by simp [init]) (hasNodes B l) a
  obtain ⟨w,b,c⟩ := mux p.sub h q
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨w,reachable.mpr ((p.thenDo b).pad size),c⟩,rfl⟩
end
end Direct
