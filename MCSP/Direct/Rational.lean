import MCSP.Direct.Verifier

namespace Direct.Checker
open Finset Filter
open scoped Classical
noncomputable section
variable {p q n s d c : ℕ}

def guard (rounded : Bool) (p q n s : ℕ) : Prop :=
  if rounded then s^q ≤ 2^(p*n) ∧ 2^(p*n) < (s+1)^q else s = 2^(p*n/q)

def target (rounded : Bool) (p q : ℕ) : ℕ → ℕ :=
  if rounded then threshold ((p : ℝ)/q) else dyadic ((p : ℝ)/q)

/-- The guesses are checked using integers, including the non-dyadic rounding. -/
theorem guard_iff (rounded : Bool) (hq : 0 < q) :
    guard rounded p q n s ↔ s = target rounded p q n := by
  cases rounded
  · simp only [guard,target,dyadic,Bool.false_eq_true,if_false,div_mul_eq_mul_div,
      ← Nat.cast_mul,Nat.floor_div_eq_div]
  simp only [guard,target,if_true,threshold]
  have eq : ((2 : ℝ)^((p : ℝ)/q*n))^q = (2:ℝ)^(p*n) := by
    rw [← Real.rpow_mul_natCast (by norm_num),div_mul_eq_mul_div,
      div_mul_cancel₀ _ (show (q:ℝ) ≠ 0 by positivity),← Nat.cast_mul,Real.rpow_natCast]
  rw [eq_comm,Nat.floor_eq_iff (by positivity),
    ← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ s) (by positivity) hq.ne',
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity : (0:ℝ) ≤ s+1) hq.ne',eq]
  norm_cast

/-- Two finite certificate formats, without an assertion about the time
needed to enumerate the general circuit witnesses on a Turing machine. -/
def certificates (rounded loaded : Bool) (p q c : ℕ) (y : Word (2^n)) : Prop :=
  ∃ s, guard rounded p q n s ∧
    ((∃ (t : Store (2^n)) (w : Wire (2^n)), Build (init (binaryAddress n)) s t ∧
       w ∈ t ∧ (fun i => readBit (w i)) = y) ∨
      ∃ (h : Orbit.Ready n s (n/c)) (T : ℕ), Checks loaded h y T)

theorem exactCertificates (rounded loaded : Bool) (hq : 0 < q) (y : Word (2^n)) :
    certificates rounded loaded p q c y ↔ y ∈ yes (binaryAddress n) (target rounded p q n) := by
  constructor
  · rintro ⟨s,hg,e⟩
    rw [← (guard_iff rounded hq).mp hg]
    rcases e with ⟨t,w,b,hw,rfl⟩|⟨h,T,b⟩
    · exact mem_image.mpr ⟨w,mem_biUnion.mpr ⟨t,reachable.mpr b,hw⟩,rfl⟩
    · exact ((verified loaded h).1 _ _ b).1
  intro e
  obtain ⟨w,hw,he⟩ := mem_image.mp e
  obtain ⟨t,ht,htw⟩ := mem_biUnion.mp hw
  exact ⟨_,(guard_iff rounded hq).mpr rfl,Or.inl ⟨t,w,reachable.mp ht,htw,he⟩⟩

def family (h : Orbit.Ready n s d) : Finset (Word (2^n)) :=
  univ.image fun z : V n × (Fin (Orbit.length n s d) → V n) =>
    output (Nat.log2_self_le (h.positive.trans_le h.width).ne') z.1 z.2

theorem family_size (h : Orbit.Ready n s d) :
    (family h).card ≤ 2^(n + n*Orbit.length n s d) := by
  apply card_image_le.trans
  simp only [card_univ,Fintype.card_prod,Fintype.card_fun,V,Fintype.card_fin,Bit,
    ZMod.card,pow_add,pow_mul,le_refl]

theorem family_iff (loaded : Bool) (h : Orbit.Ready n s d) (y : Word (2^n)) :
    y ∈ family h ↔ ∃ T ≤ 80*2^n*s*n, Checks loaded h y T := by
  constructor
  · intro hy
    obtain ⟨⟨r,a⟩,_,e⟩ := mem_image.mp hy
    have run : Checks loaded h y (charge loaded n (Orbit.length n s d)) :=
      characterization.mpr ⟨rfl,r,a,e.symm⟩
    exact ⟨_,((verified loaded h).1 _ _ run).2,run⟩
  rintro ⟨T,_,run⟩
  obtain ⟨_,r,a,e⟩ := characterization.mp run
  exact mem_image.mpr ⟨(r,a),mem_univ _,e.symm⟩

end
end Direct.Checker
