import MCSP.Direct.OrbitMatrix
import MCSP.Direct.Bound

namespace Direct
namespace Orbit
open Finset
open scoped Classical
noncomputable section
variable {N n d v S : ℕ} {F : Type} [CommRing F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {s : Store N} {x : Fin N → F} {gen : F}

theorem dot (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (z : (0 : Wire N) ∈ s) (one : (1 : Wire N) ∈ s)
    (X : Row v → Fin N → F) (hx : ∀ j, Has B s (X j))
    (low : ∀ p ≤ v, Has B s (fun a => x a ^ p))
    (high : ∀ p ≤ v, Has B s (fun a => (x a ^ stride d) ^ p))
    (hv : 3 ≤ v) (I : Finset (Row v)) :
    ∃ t, Build s (I.card*(26*n^2+4*n)) t ∧
      Has B t (fun a => ∑ j ∈ I, X j a * x a ^ shift d j) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,sum_empty]
    exact ⟨_,.zero,constHas B _ z one⟩
  | @insert j I hj ih =>
    obtain ⟨t,b,h⟩ := ih
    obtain ⟨u,g,p⟩ : ∃ u, Build t (13*n^2) u ∧ Has B u (fun a => x a ^ shift d j) := by
      unfold shift
      split
      · exact ⟨_,Build.zero.pad (Nat.zero_le _),(low _ j.2.isLt.le).lift b.sub⟩
      simp only [pow_add,pow_mul]
      exact fieldTimes hg (b.sub z) ((high _ j.2.isLt.le).lift b.sub)
        ((low _ ((Nat.le_of_lt_succ j.1.isLt).trans hv)).lift b.sub)
    obtain ⟨w,l,q⟩ := fieldTimes hg (g.sub (b.sub z)) ((hx j).lift (b.thenDo g).sub) p
    obtain ⟨r,c,m⟩ := fieldPlus q (h.lift (g.thenDo l).sub)
    simp only [card_insert_of_not_mem hj,sum_insert hj]
    rw [Nat.succ_mul]
    refine ⟨r,?_,m⟩
    convert b.thenDo ((g.thenDo l).thenDo c) using 1
    ring

def cost (n d v : ℕ) :=
  v*(13*n^2)+v*(13*n^2)+matrixCost n d v+4*v*(26*n^2+4*n)

theorem evaluateBuild [ExpChar F 2] (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hd : 0 < d) (wide : stride d * 4^d + 3 ≤ v)
    (z : (0 : Wire N) ∈ s) (one : (1 : Wire N) ∈ s) (hx : Has B s x)
    (a : Fin (v*d^3) → F) :
    ∃ t, Build s (cost n d v) t ∧ Has B t (evaluate a x) := by
  obtain ⟨L,e⟩ := factor hd wide a
  have le : stride d ≤ v := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 4^d)).trans
    (by omega)
  obtain ⟨t,b,p⟩ := powers hg z one hx v
  obtain ⟨u,g,q⟩ := powers hg (b.sub z) (b.sub one) (p _ le) v
  obtain ⟨w,c,h⟩ := matrix (B := B) (x := x) L (g.sub (b.sub z))
    (fun i => (p _ ((baseBound d i).le.trans le)).lift g.sub)
  have b' := (b.thenDo g).thenDo c
  obtain ⟨r,l,m⟩ := dot (d := d) (x := x) hg (b'.sub z) (b'.sub one) _ h
    (fun i hi => (p i hi).lift (g.thenDo c).sub) (fun i hi => (q i hi).lift c.sub)
    (by omega) univ
  simp only [card_univ,Row,Fintype.card_prod,Fintype.card_fin] at l
  have eq : evaluate a x = fun i => ∑ j, L j (inputs d (x i)) * x i ^ shift d j :=
    funext fun i => e (x i)
  rw [eq]
  exact ⟨_,b'.thenDo l,m⟩

theorem budget (hd : 0 < d) (dn : d ≤ n) (wide : stride d * 4^d + 3 ≤ v) :
    cost n d v + muxCost n.log2 ≤ 4096*n^3*v := by
  have hn := hd.trans_le dn
  have hv : 0 < v := by omega
  have h : 2^d ≤ v := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) d).trans
    ((Nat.le_mul_of_pos_left _ (stridePos d)).trans (by omega))
  have lo := Nat.log2_self_le hn.ne'
  have l : n.log2*2+1 ≤ 3*n := by have := Nat.log2_le_self n; omega
  have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have n3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  unfold cost matrixCost muxCost
  linarith only [lo,Nat.mul_le_mul lo l,n2,n3,Nat.le_mul_of_pos_right (n^3) hv,
    Nat.mul_le_mul_right v n2,Nat.mul_le_mul_right v n3,
    Nat.mul_le_mul_right (n^2*v) dn,Nat.mul_le_mul_right n (Nat.mul_le_mul
      (Nat.pow_le_pow_left dn 2) h),Nat.zero_le (n^3*v)]

theorem small [ExpChar F 2] (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hd : 0 < d) (dn : d ≤ n) (wide : stride d * 4^d + 3 ≤ v)
    (size : 4096*n^3*v ≤ S) (a : Fin (v*d^3) → F) :
    blockTable B (Nat.log2_self_le (hd.trans_le dn).ne') a ∈ yes (binaryAddress n) S := by
  obtain ⟨t,p,q⟩ := evaluateBuild hg hd wide (by simp [init]) (by simp [init])
    (hasNodes B n.log2) a
  obtain ⟨w,b,c⟩ := mux p.sub (Nat.log2_self_le (hd.trans_le dn).ne') q
  exact mem_image.mpr ⟨_,mem_biUnion.mpr
    ⟨w,reachable.mpr ((p.thenDo b).pad ((budget hd dn wide).trans size)),c⟩,rfl⟩
end
end Orbit
end Direct
