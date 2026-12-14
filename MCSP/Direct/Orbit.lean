import MCSP.Direct.Mux

/-! A covering of consecutive exponents by short segments of Frobenius
orbits and a small set of translates. All equalities of exponents used by
the circuit are in the natural numbers, including at the field element 0. -/
namespace Direct
namespace Orbit

theorem cubeStep (r : ℕ) :
    ∃ a : ℕ, 4^(3^r) = 1 + 3^(r+1)*(1+3*a) := by
  induction r with
  | zero => exact ⟨0,by decide⟩
  | succ r ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨a + 3^r*(1+3*a)^2 + 3^(2*r)*(1+3*a)^3,?_⟩
    rw [pow_succ 3 r,pow_mul,h,pow_succ 3 (r+1),pow_succ 3 r,pow_mul' 3 2 r]
    ring

theorem advance (r z : ℕ) :
    4^(z+3^r) ≡ 4^z + 3^(r+1) [MOD 3^(r+1)*3] := by
  obtain ⟨a,h⟩ := cubeStep r
  have p : 4^z ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow z
  have q : (1+3*a) ≡ 1 [MOD 3] := by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
  have s := ((p.mul q).mul_left' (3^(r+1))).add_left (4^z)
  rw [pow_add 4 z,h,show 4^z * (1+3^(r+1)*(1+3*a)) =
    4^z + 3^(r+1)*(4^z*(1+3*a)) by ring]
  simpa only [mul_one] using s

theorem nextDigit {a b m : ℕ} (h : a ≡ b [MOD m]) :
    ∃ k < 3, a + m*k ≡ b [MOD m*3] := by
  obtain ⟨k,lt,p⟩ : ∃ k < 3, a/m + k ≡ b/m [MOD 3] := by
    unfold Nat.ModEq
    by_cases e : (a/m)%3 = (b/m)%3
    · exact ⟨0,by decide,by omega⟩
    by_cases f : (a/m+1)%3 = (b/m)%3
    · exact ⟨1,by decide,f⟩
    exact ⟨2,by decide,by omega⟩
  refine ⟨k,lt,?_⟩
  have u := (p.mul_left' m).add_left (a%m)
  rw [mul_add,← add_assoc,Nat.mod_add_div] at u
  unfold Nat.ModEq at h
  rwa [h,Nat.mod_add_div] at u

/-- Powers of four run through the entire class 1 modulo 3. -/
theorem coverResidue (r y : ℕ) :
    ∃ z < 3^r, 4^z ≡ 1+3*y [MOD 3^(r+1)] := by
  induction r with
  | zero =>
    refine ⟨0,by decide,?_⟩
    simp only [Nat.zero_add,pow_zero,pow_one,Nat.ModEq,Nat.add_mul_mod_self_left]
  | succ r ih =>
    obtain ⟨z,lt,h⟩ := ih
    obtain ⟨k,hk,cong⟩ := nextDigit h
    have move (j : ℕ) :
        4^(z+3^r*j) ≡ 4^z + 3^(r+1)*j [MOD 3^(r+1)*3] := by
      induction j with
      | zero => simp [Nat.ModEq]
      | succ j ih =>
        rw [Nat.mul_succ _ j,← add_assoc,Nat.mul_succ _ j,← add_assoc]
        exact (advance r _).trans (ih.add_right _)
    refine ⟨z+3^r*k,?_,?_⟩
    · rw [pow_succ]
      have := Nat.mul_le_mul_left (3^r) (show k ≤ 2 by omega)
      omega
    rw [pow_succ 3 (r+1)]
    exact (move k).trans cong

def level (d : ℕ) := Nat.log 3 (d^3)
def stride (d : ℕ) := 3^(level d+1)
def cols (d : ℕ) := (4*d)*d
abbrev Row (v : ℕ) := Fin 4 × Fin v

def base (d : ℕ) (i : Fin (cols d)) : ℕ :=
  if i.val = 0 then 0 else 4^((i.val-1)*d) % stride d

def shift {v : ℕ} (d : ℕ) (j : Row v) : ℕ :=
  if j.1.val = 3 then j.2.val else stride d * j.2.val + j.1.val

variable {d v : ℕ}
theorem stridePos (d : ℕ) : 0 < stride d := by unfold stride; positivity
theorem strideLow (d : ℕ) : d^3 < stride d := Nat.lt_pow_succ_log_self (by decide) _
theorem levelBound (hd : 0 < d) : 3^level d ≤ d^3 :=
  Nat.pow_log_le_self _ (by positivity)
theorem strideHigh (hd : 0 < d) : stride d ≤ 3*d^3 := by
  unfold stride
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (levelBound hd)

theorem baseBound (d : ℕ) (i : Fin (cols d)) : base d i < stride d := by
  unfold base
  split
  · exact stridePos _
  exact Nat.mod_lt _ (stridePos _)

/-- Split a residue exponent into a stored column and a Frobenius iterate. -/
theorem segment (hd : 0 < d) (y : ℕ) :
    ∃ (i : Fin (cols d)) (t : ℕ), t < d ∧
      base d i * 4^t ≡ 1+3*y [MOD stride d] := by
  obtain ⟨z,hz,p⟩ := coverResidue (level d) y
  have h : z/d < d*d := (Nat.div_lt_iff_lt_mul hd).mpr
    ((hz.trans_le (levelBound hd)).trans_eq (by ring))
  have e : z/d+1 < cols d := by
    unfold cols
    rw [mul_assoc]
    have := Nat.mul_pos hd hd
    omega
  refine ⟨⟨z/d+1,e⟩,z%d,Nat.mod_lt _ hd,?_⟩
  simp only [base, Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  apply ((Nat.mod_modEq _ _).mul_right _).trans
  rw [← pow_add,mul_comm (z/d),Nat.div_add_mod]
  exact p

theorem coverBounded (hd : 0 < d) (wide : stride d * 4^d + 3 ≤ v)
    {e : ℕ} (he : e < v*d^3) :
    ∃ (j : Row v) (i : Fin (cols d)) (t : ℕ),
      t < d ∧ e = base d i * 4^t + shift d j := by
  by_cases low : e < v
  · have c : 0 < cols d := by unfold cols; positivity
    exact ⟨(3,⟨e,low⟩),⟨0,c⟩,0,hd,by simp [base,shift,show (3 : Fin 4).val = 3 by decide]⟩
  obtain ⟨i,t,ht,p⟩ := segment hd ((e-1)/3)
  let b := (e-1)%3
  have hb : b < 3 := Nat.mod_lt _ (by decide)
  have eq : 1 + 3 * ((e-1)/3) + b = e := by
    unfold b
    have := Nat.mod_add_div (e-1) 3
    omega
  have rel := p.add_right b
  rw [eq] at rel
  have le : base d i * 4^t + b ≤ e := by
    have := Nat.mul_le_mul (baseBound d i).le (Nat.pow_le_pow_right (by decide : 0 < 4) ht.le)
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp rel
  have bound : q < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := stride d)
    rw [← hq,mul_comm _ v]
    exact (Nat.sub_le _ _).trans_lt (he.trans_le (Nat.mul_le_mul_left v (strideLow d).le))
  refine ⟨(⟨b,by omega⟩,⟨q,bound⟩),i,t,ht,?_⟩
  simp only [shift,if_neg (show b ≠ 3 by omega)]
  omega

theorem cover (hd : 0 < d) (wide : stride d * 4^d + 3 ≤ v)
    {e : ℕ} (he : e < v*d^3) :
    ∃ (j : Row v) (i : Fin (cols d)) (t : ℕ),
      e = base d i * 4^t + shift d j := by
  obtain ⟨j,i,t,_,p⟩ := coverBounded hd wide he
  exact ⟨j,i,t,p⟩

end Orbit
end Direct
