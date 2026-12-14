import MCSP.Direct.Rate
import MCSP.Direct.Mux

namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {n d v S g A w : ℕ}

def rowsAt (n S : ℕ) := S / (64*n^3)
def order (n S d : ℕ) := rowsAt n S * (n*d)
def Seeds (n S d : ℕ) := Fin (order n S d) → GaloisField 2 n
instance seedsFintype (n S d : ℕ) : Fintype (Seeds n S d) :=
  inferInstanceAs (Fintype (Fin (order n S d) → GaloisField 2 n))
instance seedsNonempty (n S d : ℕ) : Nonempty (Seeds n S d) :=
  ⟨fun _ => 0⟩

/-- A window of integer parameters. The table lookup width d can vary
    with the size regime, including subexponential thresholds. -/
structure Window (n S d : ℕ) : Prop where
  positive : 0 < d
  width : d ≤ n
  many : n ≤ rowsAt n S
  lookup : 2^d ≤ rowsAt n S
  sparse : 64*n*S ≤ 2^n

theorem gateBound (hn : 0 < n) (hd : d ≤ n) (nv : n ≤ v) (hv : 2^d ≤ v) :
    evalCost n d n v + muxCost n.log2 ≤ 64*n^3*v := by
  have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have n3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have x : n^3 ≤ n^3*v := Nat.le_mul_of_pos_right _ (hn.trans_le nv)
  have a : n.log2*2+1 ≤ 3*n := by have := Nat.log2_le_self n; omega
  have m := Nat.log2_self_le hn.ne'
  unfold evalCost muxCost
  linarith only [n2,n3,x,m,Nat.mul_le_mul m a,
    Nat.mul_le_mul_right (n^3) (hd.trans nv),
    Nat.mul_le_mul (Nat.mul_le_mul_right (n^2) hv) hd,
    Nat.mul_le_mul_right v n2,Nat.mul_le_mul_right v n3,Nat.zero_le (n^3*v)]

theorem Window.hn (h : Window n S d) : 0 < n := h.positive.trans_le h.width
theorem Window.budget (h : Window n S d) :
    evalCost n d n (rowsAt n S) + muxCost n.log2 ≤ S := by
  exact (gateBound h.hn h.width h.many h.lookup).trans (Nat.mul_div_le _ _)

theorem Window.order_le (h : Window n S d) : order n S d ≤ S := by
  have e : n*d ≤ 64*n^3 := by
    linarith only [Nat.mul_le_mul_left n h.width,
      Nat.pow_le_pow_right h.hn (show 2 ≤ 3 by decide), Nat.zero_le (n^3)]
  exact (Nat.mul_le_mul_left _ e).trans (Nat.div_mul_le_self _ _)

theorem source (h : Window n S d) :
    ∃ X : Seeds n S d → Word (2^n),
      (∀ a, X a ∈ yes (binaryAddress n) S) ∧
      Spread X (Few (2^n.log2) (order n S d)) (Fintype.card (Seeds n S d)) := by
  obtain ⟨B,gen,hg⟩ := fieldBasis n h.hn
  have l := Nat.log2_self_le h.hn.ne'
  exact ⟨blockTable B l,smallTable hg l h.budget,independent B l _⟩

def reps (n S d g : ℕ) := order n S d / (64*g)

theorem ratio (h : Window n S d) (hg : 0 < g) (a : scale A ≤ reps n S d g)
    (rate : n ≤ w*d) :
    S ≤ 16384*w*g*n*reps n S d g := by
  let v := rowsAt n S
  let r := reps n S d g
  have hn := h.hn
  have hv : 1 ≤ v := hn.trans_le h.many
  have hr : 1 ≤ r := by unfold scale at a; change _ ≤ r at a; omega
  have fi : S ≤ 128*n^3*v := by
    have z := Nat.lt_div_mul_add (a := S) (show 0 < 64*n^3 by positivity)
    change S < v*(64*n^3)+64*n^3 at z
    linarith only [z,Nat.mul_le_mul_left (n^3) hv]
  have se : v*(n*d) ≤ 128*g*r := by
    have z := Nat.lt_div_mul_add (a := order n S d) (show 0 < 64*g by positivity)
    change v*(n*d) < r*(64*g)+64*g at z
    linarith only [z,Nat.mul_le_mul_left g hr]
  apply fi.trans
  change _ ≤ 16384*w*g*n*r
  linarith only [Nat.mul_le_mul_left (n^2*v) rate,Nat.mul_le_mul_left (w*n) se]

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

def Predicted (n S den : ℕ) := (2^n*S)/(den*n)
def denominator (w g A : ℕ) := 16384*w*g*scale A

theorem fastTail (h : Window n S d) {X : Seeds n S d → Word (2^n)}
    (dist : Spread X (Few (2^n.log2) (order n S d)) (Fintype.card (Seeds n S d)))
    (M : Machine Q Γ) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alphabet : Fintype.card Γ ≤ 2^g)
    (a : scale A ≤ reps n S d g) (rate : n ≤ w*d)
    (sound : ∀ y, accepts M y → y ∈ yes (binaryAddress n) S) :
    #{s | fast M (Predicted n S (denominator w g A)) (X s)} * (2^n)^A ≤
      Fintype.card (Seeds n S d) := by
  have r : reps n S d g ≤ S := (Nat.div_le_self _ _).trans h.order_le
  have tail := blockTail M X h.hn q hg alphabet a (Nat.mul_div_le _ _) r h.sparse sound dist
  have wp : 0 < w := Nat.pos_of_ne_zero (by
    intro e; rw [e,zero_mul] at rate; exact not_le.mpr h.hn rate)
  have npos := h.hn
  have lt : Predicted n S (denominator w g A) ≤ horizon (2^n) A (reps n S d g) := by
    apply (Nat.le_div_iff_mul_le (by unfold scale; positivity)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 16384*w*g*n by positivity)
    have j : Predicted n S (denominator w g A) * (denominator w g A * n) ≤ 2^n*S :=
      Nat.div_mul_le_self _ _
    unfold denominator at j ⊢
    linarith only [j,Nat.mul_le_mul_left (2^n) (ratio h hg a rate)]
  apply le_trans _ tail
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro s hs
  obtain ⟨p,t,le,b⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨p,t,le.trans lt,b⟩

/-- The source and its support are chosen before the machine and the tail
    exponent. No compiler, independence, rank or synthesis premises. -/
theorem finiteMCSP (h : Window n S d) :
    ∃ X : Seeds n S d → Word (2^n),
    (∀ a, X a ∈ yes (binaryAddress n) S) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) {g A w : ℕ},
      Fintype.card Q ≤ 2^n → 0 < g → Fintype.card Γ ≤ 2^g →
      scale A ≤ reps n S d g → n ≤ w*d →
      (∀ y, accepts M y → y ∈ yes (binaryAddress n) S) →
      #{s | fast M (Predicted n S (denominator w g A)) (X s)} * (2^n)^A ≤
        Fintype.card (Seeds n S d) := by
  obtain ⟨X,hx,dist⟩ := source h
  refine ⟨X,hx,?_⟩
  intro Q₁ Γ₁ _ _ M g A w q hg alph a rate sound
  exact fastTail h dist M q hg alph a rate sound
end
end Direct
