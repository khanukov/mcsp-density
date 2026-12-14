import MCSP.Direct.Source

/-! Binary matrix synthesis by tabulation. Arbitrary families of coefficient
    vectors share one table of parities of each group of d inputs. -/
namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {N n d u v : ℕ} {s : Store N} {F : Type} [CommRing F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F} {x : Fin N → F}

def lin {I : Type} [Fintype I] (X : I → Wire N) (c : I → Bit) : Wire N :=
  ∑ i, fun a => X i a * c i

theorem tabulate {I O : Type} [Fintype I] [Fintype O]
    (X : I → Fin d → Wire N) (C : O → I → Fin d → Bit)
    (z : (0 : Wire N) ∈ s) (hx : ∀ i j, X i j ∈ s) :
    ∃ t, Build s ((Fintype.card I * 2^d)*(4*d) + Fintype.card O*(4*Fintype.card I)) t ∧
      ∀ o, (∑ i, lin (X i) (C o i)) ∈ t := by
  let tab := fun p : I × (Fin d → Bit) => lin (X p.1) p.2
  have one (p : I × (Fin d → Bit)) (_ : p ∈ univ) (t : Store N) (le : s ⊆ t) :
      ∃ w, Build t (4*d) w ∧ tab p ∈ w := by
    let f := fun j : Fin d => fun a => X p.1 j a * p.2 j
    have mem (j : Fin d) (_ : j ∈ univ) : f j ∈ t := by
      rcases binary (p.2 j) with e|e
      · simp only [f,e,mul_zero]; exact le z
      · simp only [f,e,mul_one]; exact le (hx _ _)
    simpa only [card_univ,Fintype.card_fin] using wireSum univ f (le z) mem
  obtain ⟨t,h,ready⟩ := batch univ tab (fun _ => 4*d) one
  obtain ⟨w,g,out⟩ := batch univ (fun o => ∑ i, lin (X i) (C o i)) (fun _ => 4*Fintype.card I)
    (s := t) (fun o _ _ le => by
      simpa only [card_univ] using wireSum univ (fun i => lin (X i) (C o i)) (le (h.sub z))
        (fun i _ => le (ready (i,C o i) (mem_univ _))))
  have b := h.thenDo g
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card] at b
  exact ⟨w,b,fun o => out _ (mem_univ o)⟩

theorem powers (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (z : (0 : Wire N) ∈ s) (one : (1 : Wire N) ∈ s) (hx : Has B s x)
    (l : ℕ) :
    ∃ t, Build s (l*(13*n^2)) t ∧ ∀ j ≤ l, Has B t (fun i => x i ^ j) := by
  induction l with
  | zero =>
    refine ⟨s,by rw [zero_mul]; exact .zero,?_⟩
    intro j hj
    simpa only [Nat.eq_zero_of_le_zero hj,pow_zero] using constHas B 1 z one
  | succ l ih =>
    obtain ⟨t,h,a⟩ := ih
    obtain ⟨w,b,g⟩ := fieldTimes hg (h.sub z) (a l le_rfl) (hx.lift h.sub)
    rw [Nat.succ_mul]
    refine ⟨w,h.thenDo b,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · simpa only [pow_succ] using g
    · exact (a j (by omega)).lift b.sub

def rows (X : Fin (u*d) → Fin N → F) (a : Fin v → Fin (u*d) → F)
    (j : Fin v) (i : Fin N) : F := ∑ k, X k i * a j k

theorem fieldMatrix (X : Fin (u*d) → Fin N → F) (a : Fin v → Fin (u*d) → F)
    (z : (0 : Wire N) ∈ s) (hx : ∀ i, Has B s (X i)) :
    ∃ t, Build s (u*n*2^d*(4*d)+v*n*(4*(u*n))) t ∧ ∀ j, Has B t (rows X a j) := by
  let Y := fun p : Fin u × Fin n => fun l : Fin d =>
    coordWire B (X (finProdFinEquiv (p.1,l))) p.2
  let C := fun q : Fin v × Fin n => fun p : Fin u × Fin n => fun l : Fin d =>
    B.coord q.2 (B p.2 * a q.1 (finProdFinEquiv (p.1,l)))
  obtain ⟨t,h,out⟩ := tabulate Y C z (fun p l => hx _ _)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  refine ⟨t,h,?_⟩
  intro j r
  have e : coordWire B (rows X a j) r = ∑ p, lin (Y p) (C (j,r) p) := by
    funext i
    change B.coord r (∑ k, X k i * a j k) = _
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type,
      map_sum,sum_apply]
    apply sum_congr rfl
    intro b _
    simp only [lin,map_sum,sum_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    let k := finProdFinEquiv (b,l)
    have ex : X k i * a j k = ∑ w, B.coord w (X k i) • (B w * a j k) := by
      simp only [← smul_mul_assoc,← sum_mul,Basis.coord_apply,B.sum_repr]
    change B.coord r (X k i * a j k) = _
    rw [ex,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  rw [e]
  exact out _

def combine {k : ℕ} (a : Fin k → Fin N → F) (x : Fin N → F) : Fin N → F :=
  fun i => ∑ j, a j i * x i ^ j.val

theorem combineBuild {k : ℕ} (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hz : (0 : Wire N) ∈ s) (hu : (1 : Wire N) ∈ s) (hx : Has B s x)
    (a : Fin k → Fin N → F) (ha : ∀ j, Has B s (a j)) :
    ∃ t, Build s (k*(13*n^2+4*n)) t ∧ Has B t (combine a x) := by
  induction k with
  | zero =>
    have eq : combine a x = fun _ => 0 := by funext i; simp [combine]
    rw [eq,zero_mul]
    exact ⟨_,.zero,constHas B _ hz hu⟩
  | succ k ih =>
    let rest : Fin k → Fin N → F := fun j => a j.succ
    obtain ⟨t,h,p⟩ := ih rest (fun j => ha j.succ)
    obtain ⟨u,g,q⟩ := fieldTimes hg (h.sub hz) p (hx.lift h.sub)
    obtain ⟨v,l,r⟩ := fieldPlus ((ha 0).lift (h.thenDo g).sub) q
    have eq : combine a x = fun i => a 0 i + combine rest x i * x i := by
      funext i
      unfold combine
      rw [Fin.sum_univ_succ,sum_mul]
      simp [rest,pow_succ,mul_assoc]
    rw [eq,Nat.succ_mul]
    exact ⟨_,h.thenDo (g.thenDo l),r⟩

def evalCost (n d u v : ℕ) :=
  (u*d)*(13*n^2)+(u*n*2^d*(4*d)+v*n*(4*(u*n)))+v*(13*n^2+4*n)

theorem packed (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (z : (0 : Wire N) ∈ s) (one : (1 : Wire N) ∈ s) (hx : Has B s x)
    (a : Fin (v*(u*d)) → F) :
    ∃ t, Build s (evalCost n d u v) t ∧ Has B t (evaluate a x) := by
  let X := fun j : Fin (u*d) => fun i => x i ^ j.val
  let A := fun j : Fin v => fun k : Fin (u*d) => a (finProdFinEquiv (j,k))
  obtain ⟨t,h,p⟩ := powers hg z one hx (u*d)
  obtain ⟨w,g,y⟩ := fieldMatrix X A (h.sub z) (fun j => p j.val j.isLt.le)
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
end
end Direct
