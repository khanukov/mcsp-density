import MCSP.Direct.Noise

/-! A time-local inequality. The set from which hybrids are counted may
be larger than the YES set and the procedure may depend on input length. -/
namespace Direct.Gap
open Finset Filter
open scoped Classical
noncomputable section
variable {u A g n r k N L w d s : ℕ}

/-- Density at most 2^(-N/u), written without logarithms or rounding. -/
def Thin (u : ℕ) (B : Finset (Word N)) := B.card^u * 2^N ≤ 2^(u*N)

theorem margin {B : Finset (Word N)} (small : Thin u B)
    {l : ℕ} (h : u*l < N) : B.card * 2^l < 2^N := by
  by_contra! bad
  have z := Nat.pow_le_pow_left bad u
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm N u,mul_comm l u] at z
  have pos : 0 < B.card^u := by
    have bp : 0 < B.card := Nat.pos_of_ne_zero (by
      intro e
      rw [e,zero_mul] at bad
      exact (not_lt.mpr bad) (by positivity))
    positivity
  exact (not_lt.mpr (show B.card^u * 2^N ≤ _ from le_trans small z))
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) pos)

def price (u A : ℕ) := u * scale A

theorem deficit (hn : 0 < n) (hg : 0 < g) (hu : 0 < u) (many : price u A ≤ r)
    (large : price u A*n ≤ N) (time : L * price u A ≤ N*r) :
    u * loss (L+N) N (n*r) (16*(n*r)*(g*u)) (3*n) g (A*n) < N := by
  let U := (L+N)/(n*r)
  let V := N/(16*(n*r)*(g*u))
  have a : U*(n*r) ≤ L+N := Nat.div_mul_le_self _ _
  have b : V*(16*(n*r)*(g*u)) ≤ N := Nat.div_mul_le_self _ _
  have rp : 0 < r := lt_of_lt_of_le (by unfold price scale; positivity) many
  have ub : price u A*n*U ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ rp
    linarith only [time,Nat.mul_le_mul_left (price u A) a,Nat.mul_le_mul_left N many]
  have vb : price u A*n*V ≤ N := by
    have t := Nat.le_mul_of_pos_right (r*n*V) (Nat.mul_pos hg hu)
    linarith only [b,t,Nat.mul_le_mul_right (n*V) many,Nat.zero_le (r*n*V)]
  change u*((6*(3*n)+A*n)+(11*(3*n)+A*n)*(2*(U+V))+(3*n+n*r*g)*(2*V)) < N
  unfold price scale at ub vb large
  linarith only [ub,vb,b,large,Nat.mul_pos hu hn,Nat.zero_le (u*A*n),
    Nat.zero_le (u*A*n*U),Nat.zero_le (u*A*n*V)]

variable {Q Γ Z : Type} [Fintype Q] [Fintype Γ] [Fintype Z]

theorem finite (M : Machine Q Γ) (X : Z → Word (2^n))
    (hn : 0 < n) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alphabet : Fintype.card Γ ≤ 2^g)
    (hu : 0 < u) (many : price u A ≤ r) (cap : 64*(g*u)*r ≤ k)
    (space : 64*n*r ≤ 2^n) (time : L * price u A ≤ 2^n*r)
    {B : Finset (Word (2^n))} (small : Thin u B)
    (sound : ∀ y, fast M (L+2^n) y → y ∈ B)
    (dist : Spread X (Few (2^n.log2) k) (Fintype.card Z)) :
    #{a | fast M L (X a)} * (2^n)^A ≤ Fintype.card Z := by
  let R := 2^n
  have rp : 0 < r := lt_of_lt_of_le (by unfold price scale; positivity) many
  have large : price u A * n ≤ 2^n := by
    linarith only [space,Nat.mul_le_mul_right n many,Nat.zero_le (n*r)]
  have rle : n*r ≤ R := by unfold R; linarith only [space,Nat.zero_le (n*r)]
  have rR : r ≤ R := by
    unfold R
    linarith only [space,Nat.le_mul_of_pos_left r hn,Nat.zero_le r]
  have three : 3 ≤ R := by
    have p : 3 ≤ price u A := by
      have := Nat.le_mul_of_pos_left (scale A) hu
      unfold price scale
      unfold scale at this
      omega
    exact p.trans ((Nat.le_mul_of_pos_right _ hn).trans large)
  have t : L + R + 1 ≤ 2^(3*n) := by
    have pp : 0 < price u A := by unfold price scale; positivity
    have le : L ≤ R*R :=
      ((Nat.le_mul_of_pos_right L pp).trans time).trans (Nat.mul_le_mul_left _ rR)
    rw [pow_mul']
    change _ ≤ R^3
    linarith only [le,Nat.mul_le_mul_left R three,Nat.mul_le_mul_left (R^2) three,three]
  have width : Width Q Γ (L+R) R (n*r) (3*n) g :=
    ⟨alphabet,q.trans (by unfold R at *; omega),t,by omega,by omega,by omega⟩
  have hlog : n < 2^n.log2 * 2 := by
    simpa only [pow_succ] using (Nat.lt_log2_self (n := n))
  have capacity : 2*(16*(n*r)*(g*u)) ≤ 2^n.log2*k := by
    apply le_trans _ (Nat.mul_le_mul_left _ cap)
    linarith only [Nat.mul_le_mul_right (r*(g*u)) hlog.le]
  rw [← pow_mul,Nat.mul_comm n A]
  exact lowerBy width (by positivity) (by positivity)
    (by positivity) ((Nat.log2_self_le hn.ne').trans (by omega)) capacity sound dist
    (margin small (deficit hn hg hu many large time))

def den (w g u A : ℕ) := 8192*w^3*(128*(g*u))*price u A

theorem withSource (h : Orbit.Ready n s d) (rate : n ≤ w*d)
    (M : Machine Q Γ) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alpha : Fintype.card Γ ≤ 2^g) (hu : 0 < u)
    (many : price u A ≤ Orbit.length n s d / (64*(g*u)))
    {B : Finset (Word (2^n))} (small : Thin u B)
    (sound : ∀ y, fast M (2^n*s/den w g u A+2^n) y → y ∈ B)
    (e : Finset (Fin (2^n))) :
    #{a | fast M (2^n*s/den w g u A) (flip e (Orbit.samples n s d a))} * (2^n)^A ≤
      Fintype.card (Orbit.Seed n s d) := by
  let r := Orbit.length n s d / (64*(g*u))
  have hn := h.positive.trans_le h.width
  have rp : 0 < r := lt_of_lt_of_le (by unfold price scale; positivity) many
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro a; rw [a,zero_mul] at rate; omega)
  have law : Spread (Orbit.samples n s d) (Few (2^n.log2) (Orbit.length n s d))
      (Fintype.card (Orbit.Seed n s d)) := by
    rw [Orbit.samples,dif_pos h]
    exact (Orbit.source h).choose_spec.2.1
  have cap : Orbit.length n s d ≤ 128*(g*u)*r := by
    have z := Nat.lt_div_mul_add (a := Orbit.length n s d) (show 0 < 64*(g*u) by positivity)
    change Orbit.length n s d < r*(64*(g*u))+64*(g*u) at z
    linarith only [z,Nat.le_mul_of_pos_right (g*u) rp]
  have fac := (h.mass rate).trans (Nat.mul_le_mul_left _ cap)
  have time : 2^n*s/den w g u A * price u A ≤ 2^n*r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 8192*w^3*(128*(g*u)) by positivity)
    have z := Nat.div_mul_le_self (2^n*s) (den w g u A)
    unfold den at z ⊢
    linarith only [z,Nat.mul_le_mul_left (2^n) fac]
  exact finite M _ hn q hg alpha hu many (Nat.mul_div_le _ _)
    ((Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans h.le)).trans h.sparse)
    time small sound (spread law e)

end
end Direct.Gap
