import MCSP.Direct.Rank
import MCSP.Direct.Theorem

/-! Rank-sensitive strengthening. A speedup t with D*t ≤ 68*n²
    is obtained from multiplication of binary rank D. -/
namespace Direct
open Finset Filter
open scoped Classical
noncomputable section
variable {n d v S g A w t D : ℕ}

structure Large (n S d : ℕ) : Prop extends Window n (S/64) d where
  manyRows : n^2 ≤ rowsAt n (S/64)
  manyParity : n * 2^d ≤ rowsAt n (S/64)
  sparseFull : 64*n*S ≤ 2^n

def FastRank (n t : ℕ) := 0 < t ∧ t ≤ n ∧
  ∃ D, D*t ≤ 68*n^2 ∧ Nonempty (Decomp (GaloisField 2 n) D)

theorem rankBudget (hn : 0 < n) (hd : d ≤ n) (nv : n^2 ≤ v) (hv : n*2^d ≤ v)
    (tp : 0 < t) (tn : t ≤ n) (rank : D*t ≤ 68*n^2) :
    rankEvalCost n D d (n*t) v + muxCost n.log2 ≤ 4096*n^3*v := by
  have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have n3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have vp : 0 < v := hn.trans_le (n2.trans nv)
  have mul : n^3 ≤ n^3*v := Nat.le_mul_of_pos_right _ vp
  have a : n.log2*2+1 ≤ 3*n := by have := Nat.log2_le_self n; omega
  have m := Nat.log2_self_le hn.ne'
  have nd := Nat.mul_le_mul tn hd
  have de := (Nat.le_mul_of_pos_right _ tp).trans rank
  have p : n^2*d ≤ v*n := Nat.mul_le_mul nv hd
  have e : 2^d*d ≤ v := (Nat.mul_le_mul_left _ hd).trans ((le_of_eq (mul_comm _ _)).trans hv)
  unfold rankEvalCost rankCost muxCost
  linarith only [n2,n3,mul,m,Nat.mul_le_mul m a, Nat.mul_le_mul_right (n^3) (nd.trans (by simpa only [sq] using nv)),
    Nat.mul_le_mul rank p, Nat.mul_le_mul rank e, Nat.mul_le_mul_right v rank,
    Nat.mul_le_mul_right (v*n) de, Nat.mul_le_mul_right v n2, Nat.mul_le_mul_right v n3,
    Nat.zero_le (n^3*v),Nat.mul_le_mul_right n (Nat.mul_le_mul rank e),
    Nat.mul_le_mul_right n (Nat.mul_le_mul_right v rank)]

def bigger (n S d t : ℕ) := rowsAt n (S/64) * (n*t*d)
abbrev BigSeed (n S d t : ℕ) := Fin (bigger n S d t) → GaloisField 2 n

theorem bigger_eq : bigger n S d t = t * order n (S/64) d := by
  unfold bigger order
  ring

theorem Large.order_le (h : Large n S d) (tn : t ≤ n) : bigger n S d t ≤ S := by
  have e : n*t*d ≤ 64*n^3 := by
    linarith only [Nat.mul_le_mul_left n (Nat.mul_le_mul tn h.width),Nat.zero_le (n^3)]
  exact (Nat.mul_le_mul_left _ e).trans ((Nat.div_mul_le_self _ _).trans (Nat.div_le_self _ _))

theorem rankSource (h : Large n S d) (rank : FastRank n t) :
    ∃ X : BigSeed n S d t → Word (2^n),
      (∀ a, X a ∈ yes (binaryAddress n) S) ∧
      Spread X (Few (2^n.log2) (bigger n S d t)) (Fintype.card (BigSeed n S d t)) := by
  obtain ⟨tp,tn,D,rd,⟨P⟩⟩ := rank
  have hn := h.toWindow.hn
  obtain ⟨B,gen,hg⟩ := fieldBasis n hn
  have l := Nat.log2_self_le hn.ne'
  have cost := rankBudget hn h.width h.manyRows h.manyParity tp tn rd
  have size : 4096*n^3*rowsAt n (S/64) ≤ S := by
    have e : 64*n^3*rowsAt n (S/64) ≤ S/64 := Nat.mul_div_le _ _
    linarith only [Nat.mul_le_mul_left 64 e, Nat.mul_div_le S 64]
  exact ⟨blockTable B l,rankedTable P hg l (cost.trans size),independent B l _⟩

def bigSamples (n S d t : ℕ) : BigSeed n S d t → Word (2^n) :=
  if h : Large n S d ∧ FastRank n t then (rankSource h.1 h.2).choose else fun _ _ => false

theorem bigSupported (n S d t : ℕ) (a : BigSeed n S d t) :
    bigSamples n S d t a ∈ yes (binaryAddress n) S := by
  unfold bigSamples
  split
  · rename_i h
    exact (rankSource h.1 h.2).choose_spec.1 a
  · refine mem_image.mpr ⟨(0 : Wire (2^n)),mem_biUnion.mpr
      ⟨init (binaryAddress n),reachable.mpr (Build.zero.pad (Nat.zero_le S)),by simp [init]⟩,?_⟩
    funext i
    simp [readBit]

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem rankTail (h : Large n S d) (rank : FastRank n t)
    (M : Machine Q Γ) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alphabet : Fintype.card Γ ≤ 2^g)
    (a : scale A ≤ reps n (S/64) d g) (rate : n ≤ w*d)
    {f : ℕ} (ft : n ≤ f*t)
    (sound : ∀ y, accepts M y → y ∈ yes (binaryAddress n) S) :
    #{s | fast M (2^n*S/(128*denominator w g A*f)) (bigSamples n S d t s)} * (2^n)^A ≤
      Fintype.card (BigSeed n S d t) := by
  let r := reps n (S/64) d g
  have rp : 0 < r := by change scale A ≤ r at a; unfold scale at a; omega
  have hn := h.toWindow.hn
  have tp := rank.1
  have law : Spread (bigSamples n S d t) (Few (2^n.log2) (bigger n S d t))
      (Fintype.card (BigSeed n S d t)) := by
    rw [bigSamples,dif_pos (And.intro h rank)]
    exact (rankSource h rank).choose_spec.2
  have cap : 64*g*(t*r) ≤ bigger n S d t := by
    rw [bigger_eq,mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have rs : t*r ≤ S := le_trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 64*g))
    cap) (h.order_le rank.2.1)
  have tail := blockTail M _ hn q hg alphabet (a.trans (Nat.le_mul_of_pos_left r tp))
    cap rs h.sparseFull sound law
  have small : S ≤ 128*(S/64) := by
    have x := h.many
    have y : rowsAt n (S/64) ≤ S/64 := Nat.div_le_self _ _
    omega
  have factor : S ≤ 128*(16384*w*g)*(f*(t*r)) := by
    have e : S/64 ≤ 16384*w*g*n*r := ratio h.toWindow hg a rate
    linarith only [small,e,Nat.mul_le_mul_left (16384*w*g*r) ft]
  have lt : 2^n*S/(128*denominator w g A*f) ≤ horizon (2^n) A (t*r) := by
    have wp : 0 < w := Nat.pos_of_ne_zero (by
      intro e; rw [e,zero_mul] at rate; omega)
    have fp : 0 < f := Nat.pos_of_ne_zero (by
      intro e; rw [e,zero_mul] at ft; omega)
    apply (Nat.le_div_iff_mul_le (by unfold scale; positivity)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 128*(16384*w*g)*f by positivity)
    have j := Nat.div_mul_le_self (2^n*S) (128*denominator w g A*f)
    unfold denominator at j ⊢
    linarith only [j,Nat.mul_le_mul_left (2^n) factor]
  apply le_trans _ tail
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro s hs
  obtain ⟨p,t',le,b⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨p,t',le.trans lt,b⟩
end
end Direct
