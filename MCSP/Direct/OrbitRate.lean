import MCSP.Direct.OrbitCircuit
import MCSP.Direct.Theorem

namespace Direct
namespace Orbit
open Finset Filter
open scoped Classical
noncomputable section

def height (n S : ℕ) := S/(4096*n^3)
def length (n S d : ℕ) := height n S * d^3
abbrev Seed (n S d : ℕ) := Fin (length n S d) → GaloisField 2 n

structure Ready (n S d : ℕ) : Prop where
  positive : 0 < d
  width : d ≤ n
  wide : stride d * 4^d + 3 ≤ height n S
  sparse : 64*n*S ≤ 2^n

variable {n S d A g w : ℕ}

theorem Ready.heightPos (h : Ready n S d) : 0 < height n S :=
  lt_of_lt_of_le (by positivity) h.wide

theorem Ready.mass (h : Ready n S d) (rate : n ≤ w*d) :
    S ≤ 8192*w^3*length n S d := by
  have hn := h.positive.trans_le h.width
  have e := Nat.lt_div_mul_add (a := S) (show 0 < 4096*n^3 by positivity)
  change S < height n S*(4096*n^3) + 4096*n^3 at e
  unfold length
  linarith only [e,Nat.le_mul_of_pos_right (n^3) h.heightPos,
    Nat.mul_le_mul_left (height n S) (Nat.pow_le_pow_left rate 3)]

theorem Ready.le (h : Ready n S d) : length n S d ≤ S := by
  have e := Nat.pow_le_pow_left h.width 3
  exact (Nat.mul_le_mul_left (height n S)
    (e.trans (Nat.le_mul_of_pos_left _ (show 0 < 4096 by decide)))).trans (Nat.div_mul_le_self _ _)

theorem source (h : Ready n S d) :
    ∃ X : Seed n S d → Word (2^n),
      (∀ a, X a ∈ yes (binaryAddress n) S) ∧
      Spread X (Few (2^n.log2) (length n S d)) (Fintype.card (Seed n S d)) ∧
      ∃ (B : Basis (Fin n) Bit (GaloisField 2 n)) (g : GaloisField 2 n),
        (∀ i, B i = g^i.val) ∧
        X = blockTable B (Nat.log2_self_le (h.positive.trans_le h.width).ne') := by
  have hn := h.positive.trans_le h.width
  obtain ⟨B,gen,hg⟩ := fieldBasis n hn
  have l := Nat.log2_self_le hn.ne'
  exact ⟨blockTable B l,small hg h.positive h.width h.wide (Nat.mul_div_le _ _),independent B l _,B,gen,hg,rfl⟩

def samples (n S d : ℕ) : Seed n S d → Word (2^n) :=
  if h : Ready n S d then (source h).choose else fun _ _ => false

theorem supported (n S d : ℕ) (a : Seed n S d) :
    samples n S d a ∈ yes (binaryAddress n) S := by
  unfold samples
  split
  · rename_i h
    exact (source h).choose_spec.1 a
  · refine mem_image.mpr ⟨(0 : Wire (2^n)),mem_biUnion.mpr
      ⟨init (binaryAddress n),reachable.mpr (Build.zero.pad (Nat.zero_le S)),by simp [init]⟩,?_⟩
    funext i
    simp [readBit]

def den (w g A : ℕ) := 8192*w^3*(128*g)*scale A

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

theorem finiteTail (h : Ready n S d) (rate : n ≤ w*d)
    (M : Machine Q Γ) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alpha : Fintype.card Γ ≤ 2^g)
    (many : scale A ≤ length n S d / (64*g))
    (sound : ∀ y, accepts M y → y ∈ yes (binaryAddress n) S) :
    #{s | fast M (2^n*S/den w g A) (samples n S d s)} * (2^n)^A ≤
      Fintype.card (Seed n S d) := by
  let r := length n S d / (64*g)
  have hn := h.positive.trans_le h.width
  have rp : 0 < r := lt_of_lt_of_le (by unfold scale; positivity) many
  have wp : 0 < w := Nat.pos_of_ne_zero (by
    intro e; rw [e,zero_mul] at rate; omega)
  have law : Spread (samples n S d) (Few (2^n.log2) (length n S d))
      (Fintype.card (Seed n S d)) := by
    rw [samples,dif_pos h]
    exact (source h).choose_spec.2.1
  have tail := blockTail M _ hn q hg alpha many (Nat.mul_div_le _ _)
    ((Nat.div_le_self _ _).trans h.le) h.sparse sound law
  have cap : length n S d ≤ 128*g*r := by
    have z := Nat.lt_div_mul_add (a := length n S d) (show 0 < 64*g by positivity)
    change length n S d < r*(64*g)+64*g at z
    linarith only [z,Nat.le_mul_of_pos_right g rp]
  have factor := (h.mass rate).trans (Nat.mul_le_mul_left _ cap)
  have bound : 2^n*S/den w g A ≤ horizon (2^n) A r := by
    apply (Nat.le_div_iff_mul_le (by unfold scale; positivity)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 8192*w^3*(128*g) by positivity)
    have z := Nat.div_mul_le_self (2^n*S) (den w g A)
    unfold den at z ⊢
    linarith only [z,Nat.mul_le_mul_left (2^n) factor]
  apply le_trans _ tail
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro s hs
  obtain ⟨p,t,le,b⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨p,t,le.trans bound,b⟩

end
end Orbit
end Direct
