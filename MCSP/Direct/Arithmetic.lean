import MCSP.Direct.Circuit

namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {N n k : ℕ} {s : Store N} {F : Type} [CommRing F] [Algebra Bit F]

def coordWire (B : Basis (Fin n) Bit F) (x : Fin N → F) (j : Fin n) : Wire N :=
  fun i => B.coord j (x i)
def Has (B : Basis (Fin n) Bit F) (s : Store N) (x : Fin N → F) :=
  ∀ j, coordWire B x j ∈ s

variable {B : Basis (Fin n) Bit F} {x y : Fin N → F} {gen : F}

theorem Has.lift {t : Store N} (h : Has B s x) (sub : s ⊆ t) : Has B t x :=
  fun i => sub (h i)

theorem constHas (B : Basis (Fin n) Bit F) (a : F) (z : (0 : Wire N) ∈ s)
    (u : (1 : Wire N) ∈ s) : Has B s (fun _ => a) := by
  intro j
  unfold coordWire
  rcases binary (B.coord j a) with e|e
  · simp only [e]; exact z
  · simp only [e]; exact u

theorem fieldPlus (hx : Has B s x) (hy : Has B s y) :
    ∃ t, Build s (4*n) t ∧ Has B t (fun i => x i + y i) := by
  have doOne (j : Fin n) (_ : j ∈ univ) (t : Store N) (le : s ⊆ t) :
      ∃ u, Build t 4 u ∧ coordWire B (fun i => x i + y i) j ∈ u := by
    have eq : coordWire B (fun i => x i + y i) j = coordWire B x j + coordWire B y j := by
      funext i; simp [coordWire]
    rw [eq]
    exact plusGate (le (hx j)) (le (hy j))
  obtain ⟨t,h,q⟩ := batch univ _ (fun _ => 4) doOne
  exact ⟨t,by simpa [mul_comm] using h,fun j => q j (mem_univ _)⟩

def diag (p : Fin n × Fin n) : Fin (2*n) := ⟨p.1.val+p.2.val,by omega⟩
def terms (B : Basis (Fin n) Bit F) (x y : Fin N → F) (p : Fin n × Fin n) : Wire N :=
  coordWire B x p.1 * coordWire B y p.2
def convolution (B : Basis (Fin n) Bit F) (x y : Fin N → F) (d : Fin (2*n)) : Wire N :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => diag p = d), terms B x y p

theorem expansion (hg : ∀ j, B j = gen ^ (j : Fin n).val) (i : Fin N) :
    x i * y i = ∑ d : Fin (2*n), convolution B x y d i • gen^d.val := by
  have raw : x i * y i = ∑ p : Fin n × Fin n, terms B x y p i • gen^(diag p).val := by
    calc
      _ = (∑ j, B.coord j (x i) • B j) * (∑ j, B.coord j (y i) • B j) := by
        simp only [Basis.coord_apply,B.sum_repr]
      _ = _ := by
        rw [Fintype.sum_prod_type,sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp only [terms,coordWire,Pi.mul_apply,diag,pow_add,hg,smul_mul_assoc,
          mul_smul_comm,mul_smul]
        exact smul_comm _ _ _
  rw [raw,← sum_fiberwise univ diag]
  apply sum_congr rfl
  intro d _
  simp only [convolution,Finset.sum_apply,sum_smul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

theorem fieldTimes (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hz : (0 : Wire N) ∈ s) (hx : Has B s x) (hy : Has B s y) :
    ∃ t, Build s (13*n^2) t ∧ Has B t (fun i => x i * y i) := by
  obtain ⟨t,b₁,h₁⟩ := batch univ (terms B x y) (fun _ => 1)
    (fun p _ _ le => timesGate (le (hx p.1)) (le (hy p.2)))
  let D := fun d : Fin (2*n) => univ.filter fun p : Fin n × Fin n => diag p = d
  obtain ⟨u,b₂,h₂⟩ := batch univ (convolution B x y) (fun d => 4*(D d).card)
    (fun d _ _ le => wireSum (D d) (terms B x y) (le (b₁.sub hz))
      (fun p _ => le (h₁ p (mem_univ _))))
  have doOne (j : Fin n) (_ : j ∈ univ) (v : Store N) (le : u ⊆ v) :
      ∃ w, Build v (4*(2*n)) w ∧ coordWire B (fun i => x i * y i) j ∈ w := by
    let f : Fin (2*n) → Wire N := fun d i => convolution B x y d i * B.coord j (gen^d.val)
    have eq : coordWire B (fun i => x i * y i) j = ∑ d, f d := by
      funext i
      change B.coord j (x i * y i) = _
      rw [expansion (x := x) (y := y) hg i,map_sum,sum_apply]
      simp [f]
    rw [eq]
    have zero := le (b₂.sub (b₁.sub hz))
    have mem (d : Fin (2*n)) (_ : d ∈ univ) : f d ∈ v := by
      rcases binary (B.coord j (gen^d.val)) with e|e
      · simp only [f,e,mul_zero]; exact zero
      · simp only [f,e,mul_one]; exact le (h₂ d (mem_univ _))
    simpa using wireSum univ f zero mem
  obtain ⟨w,b₃,h₃⟩ := batch univ _ (fun _ => 4*(2*n)) doOne
  have ds : ∑ d, (D d).card = n*n := by
    exact (sum_card_fiberwise_eq_card_filter univ univ diag).trans (by simp)
  have g := (b₁.thenDo b₂).thenDo b₃
  rw [← mul_sum,ds] at g
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_one] at g
  exact ⟨w,by convert g using 1; ring,fun j => h₃ j (mem_univ _)⟩

def evaluate (a : Fin k → F) (x : Fin N → F) : Fin N → F :=
  fun i => ∑ j, a j * x i ^ j.val

end
end Direct
