import MCSP.Direct.Main
import MCSP.Direct.Address

/-! From the finite coding inequality to a bound for any source with
    uniform projections on K aligned blocks of about n bits each. -/
namespace Direct
open Finset
open scoped Classical
noncomputable section
variable {Q Γ Seed : Type} [Fintype Q] [Fintype Γ] [Fintype Seed]
    {N n S K g A r : ℕ}

def scale (A : ℕ) := 4096*(A+1)
def horizon (N A r : ℕ) := N*r / scale A

theorem smallLoss (hn : 0 < n) (hg : 0 < g) (hr : scale A ≤ r)
    (large : scale A * n ≤ N) :
    2 * loss (horizon N A r + N) N (n*r) (16*(n*r)*g) (3*n) g (A*n) < N := by
  let U := (horizon N A r + N)/(n*r)
  let V := N/(16*(n*r)*g)
  have L : horizon N A r * scale A ≤ N*r := Nat.div_mul_le_self _ _
  have u : U * (n*r) ≤ horizon N A r + N := Nat.div_mul_le_self _ _
  have v : V * (16*(n*r)*g) ≤ N := Nat.div_mul_le_self _ _
  have ub : scale A*n*U ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by unfold scale at hr; omega)
    linarith only [L,Nat.mul_le_mul_left (scale A) u,Nat.mul_le_mul_left N hr]
  have vb : scale A*n*V ≤ N := by
    linarith only [v,Nat.mul_le_mul_right (n*V) hr,
      Nat.le_mul_of_pos_right (r*n*V) hg,Nat.zero_le (r*n*V)]
  change 2*((6*(3*n)+A*n)+(11*(3*n)+A*n)*(2*(U+V))+(3*n+n*r*g)*(2*V)) < N
  unfold scale at ub vb large
  linarith only [ub,vb,v,large,hn,Nat.zero_le (A*n),Nat.zero_le (A*n*U),
    Nat.zero_le (A*n*V)]

theorem blockTail (M : Machine Q Γ) (X : Seed → Word (2^n))
    (hn : 0 < n) (q : Fintype.card Q ≤ 2^n)
    (hg : 0 < g) (alphabet : Fintype.card Γ ≤ 2^g)
    (hr : scale A ≤ r) (cap : 64*g*r ≤ K) (rs : r ≤ S)
    (sparse : 64*n*S ≤ 2^n)
    (sound : ∀ y, accepts M y → y ∈ yes (binaryAddress n) S)
    (dist : Spread X (Few (2^n.log2) K) (Fintype.card Seed)) :
    #{s | fast M (horizon (2^n) A r) (X s)} * (2^n)^A ≤ Fintype.card Seed := by
  let R := 2^n
  have rp : 0 < r := by unfold scale at hr; omega
  have large : scale A*n ≤ 2^n := by
    linarith only [sparse,Nat.mul_le_mul_right n (hr.trans rs),Nat.zero_le (n*S)]
  have rle : n*r ≤ R := by
    unfold R
    linarith only [sparse,Nat.mul_le_mul_left n rs,Nat.zero_le (n*S)]
  have rR : r ≤ R := (Nat.le_mul_of_pos_left r hn).trans rle
  have three : 3 ≤ R := by
    unfold R
    have := Nat.le_mul_of_pos_right (scale A) hn
    unfold scale at *
    omega
  have time : horizon R A r + R + 1 ≤ 2^(3*n) := by
    have ub : horizon R A r ≤ R*R := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ rR)
    rw [pow_mul']
    change _ ≤ R^3
    linarith only [ub,Nat.mul_le_mul_left R three,Nat.mul_le_mul_left (R^2) three,three]
  have width : Width Q Γ (horizon R A r + R) R (n*r) (3*n) g :=
    ⟨alphabet, q.trans (by unfold R at *; omega),time,by omega,by omega,by omega⟩
  have hlog : n < 2^n.log2 * 2 := by
    simpa only [pow_succ] using (Nat.lt_log2_self (n := n))
  have capacity : 2*(16*(n*r)*g) ≤ 2^n.log2*K := by
    apply le_trans _ (Nat.mul_le_mul_left _ cap)
    linarith only [Nat.mul_le_mul_right (r*g) hlog.le]
  rw [← pow_mul,Nat.mul_comm n A]
  apply lowerTail width (by positivity) (by positivity)
    (by positivity) ((Nat.log2_self_le hn.ne').trans (by omega)) capacity sound dist
  have sz : n+S+2 ≤ 2^n := by
    linarith only [sparse,Nat.le_mul_of_pos_left S hn,Nat.le_mul_of_pos_right n (rp.trans_le rs),hn]
  have ub := (yesSize (binaryAddress n) S).trans (description_bound hn (rp.trans_le rs) sz)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ub)
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold R
  linarith only [smallLoss hn hg hr large,sparse,Nat.zero_le (n*S)]

omit [Fintype Q] [Fintype Γ] in
theorem witness [Nonempty Seed] (M : Machine Q Γ) {X : Seed → Word (2^n)}
    (hn : 0 < n) (hA : 0 < A)
    (correct : ∀ y, accepts M y ↔ y ∈ yes (binaryAddress n) S)
    (support : ∀ s, X s ∈ yes (binaryAddress n) S)
    {L : ℕ} (tail : #{s | fast M L (X s)} * (2^n)^A ≤ Fintype.card Seed) :
    ∃ y ∈ yes (binaryAddress n) S, accepts M y ∧ ∀ t a, Run M y t a → L < t := by
  have slow : ∃ s, ¬fast M L (X s) := by
    by_contra! h
    have e : (univ.filter fun s => fast M L (X s)) = univ := filter_true_of_mem (fun s _ => h s)
    rw [e,card_univ,← pow_mul] at tail
    exact (not_lt.mpr tail) (lt_mul_of_one_lt_right Fintype.card_pos
      (Nat.one_lt_two_pow (by positivity)))
  obtain ⟨s,hs⟩ := slow
  exact ⟨X s,support s,(correct _).mpr (support s),fun t a r =>
    lt_of_not_ge fun le => hs ⟨t,le,a,r⟩⟩
end
end Direct
