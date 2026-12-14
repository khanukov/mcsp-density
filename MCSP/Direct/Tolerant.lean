import MCSP.Direct.Thin

/-! A promise problem with two circuit budgets and two Hamming radii.
Constants are uniform over the finite control and all error masks at
each sufficiently large length. -/
namespace Direct.Gap
open Finset Filter
open scoped Classical
noncomputable section
variable {S : ℕ → ℕ} {μ : ℝ} {c n t s d : ℕ}

theorem mono (e : s ≤ t) : yes (binaryAddress n) s ⊆ yes (binaryAddress n) t := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,a⟩ := mem_biUnion.mp hw
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨v,reachable.mpr ((reachable.mp hv).pad e),a⟩,rfl⟩

theorem inclusion (e : s ≤ t) {p q : ℕ} (f : p ≤ q) : close n s p ⊆ close n t q := by
  intro y hy
  obtain ⟨x,hx,h⟩ := (mem_close _).mp hy
  exact (mem_close _).mpr ⟨x,mono e hx,h.trans f⟩

def outer (n : ℕ) := close n (ceiling n) (2^n/4)

theorem nontrivial (h : Orbit.Ready n s d) :
    s ≤ ceiling n ∧ Thin 16 (outer n) ∧ ∃ y : Word (2^n), y ∉ outer n := by
  have hn := h.positive.trans_le h.width
  have hs : s ≤ ceiling n :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 64*n)).mpr (by rw [mul_comm]; exact h.sparse)
  have pos : 0 < Orbit.length n s d := Nat.mul_pos h.heightPos (by exact pow_pos h.positive _)
  have bound := sparse hn ((pos.trans_le h.le).trans_le hs) (room n)
  have small : Thin 16 (outer n) := by
    unfold Thin
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
    apply (Nat.mul_le_mul_right _ bound).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  refine ⟨hs,small,?_⟩
  by_contra! all
  have eq : outer n = univ := eq_univ_of_forall all
  have z := margin small (l := 0) (by simp)
  rw [eq,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_zero,mul_one] at z
  exact lt_irrefl _ z

/-- The time constant and minimum length are chosen before the machine
and mask. Only fast acceptance through T+N has to be confined to B. -/
def Density (S : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ (g u A : ℕ), 0 < g → 0 < u → ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ),
      Fintype.card Q ≤ 2^n → Fintype.card Γ ≤ 2^g →
      ∀ B : Finset (Word (2^n)), Thin u B →
      (∀ y, fast M (2^n*S n/C+2^n) y → y ∈ B) →
      ∀ e : Finset (Fin (2^n)),
      #{a | fast M (2^n*S n/C) (flip e (Orbit.samples n (S n) (n/c) a))} * (2^n)^A ≤
        Fintype.card (Orbit.Seed n (S n) (n/c))

theorem density (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    (hc : 2/μ < (c : ℝ)) : Density S c := by
  intro g u A hg pu
  have pc : (0 : ℝ) < c := lt_trans (by positivity) hc
  have cp : 0 < c := by exact_mod_cast pc
  refine ⟨den (2*c) g u A,by unfold den price scale; positivity,?_⟩
  filter_upwards [Orbit.growthAt hp hu bounds hc,eventually_ge_atTop (price u A*(64*(g*u))*c)]
    with n hn num
  have big : price u A ≤ Orbit.length n (S n) (n/c) / (64*(g*u)) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*(g*u))).mpr
    exact ((Nat.le_div_iff_mul_le cp).mpr num).trans
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hn.1.heightPos))
  intro Q Γ _ _ M q a B small sound
  exact withSource hn.1 hn.2 M q hg a pu big small sound

/-- The NO side is the complement of the outer Hamming neighborhood.
No correctness constraint is imposed on the intervening inputs. -/
def Solves {Q Γ : Type} (M : Machine Q Γ) (n s r : ℕ) : Prop :=
  (∀ y ∈ close n s r, accepts M y) ∧ (∀ y, accepts M y → y ∈ outer n)

def Result (S : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ g A : ℕ, 0 < g → ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    S n ≤ ceiling n ∧ (∃ y : Word (2^n), y ∉ outer n) ∧
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ),
      Fintype.card Q ≤ 2^n → Fintype.card Γ ≤ 2^g →
      (∀ y, fast M (2^n*S n/C+2^n) y → y ∈ outer n) →
      ∀ e : Finset (Fin (2^n)),
        (∀ a, flip e (Orbit.samples n (S n) (n/c) a) ∈ close n (S n) e.card) ∧
        #{a | fast M (2^n*S n/C) (flip e (Orbit.samples n (S n) (n/c) a))} * (2^n)^A ≤
          Fintype.card (Orbit.Seed n (S n) (n/c))

theorem result (hp : 0 < μ) (hu : μ < 1)
    (bounds : ∀ n : ℕ, ((2 : ℝ)^μ)^n ≤ 2 * (S n : ℝ) ∧ (S n : ℝ) ≤ ((2 : ℝ)^μ)^n)
    (hc : 2/μ < (c : ℝ)) : Result S c := by
  intro g A hg
  obtain ⟨C,hC,h⟩ := density hp hu bounds hc g 16 A hg (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [Orbit.growthAt hp hu bounds hc,h] with n hn p
  obtain ⟨sub,thin,no⟩ := nontrivial hn.1
  refine ⟨sub,no,?_⟩
  intro Q Γ _ _ M hq ha hs e
  refine ⟨?_,p M hq ha _ thin hs e⟩
  intro a
  exact (mem_close _).mpr ⟨_,Orbit.supported _ _ _ a,(congrArg Finset.card (flip_errors _ _)).le⟩

def Hard (S : ℕ → ℕ) :=
  ∀ g : ℕ, 0 < g → ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ),
      Fintype.card Q ≤ 2^n → Fintype.card Γ ≤ 2^g →
      ∀ r ≤ 2^n/4, Solves M n (S n) r →
      ∀ e : Finset (Fin (2^n)), e.card ≤ r →
      ∃ x ∈ yes (binaryAddress n) (S n), accepts M (flip e x) ∧
        ∀ t a, Run M (flip e x) t a → 2^n*S n < C*t

theorem Result.hard (h : Result S c) : Hard S := by
  intro g hg
  obtain ⟨C,hC,p⟩ := h g 1 hg
  refine ⟨C,hC,?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n q hn
  intro Q Γ _ _ M hq ha r _ sol e he
  obtain ⟨support,tail⟩ := q.2.2 M hq ha (fun y f => sol.2 y f.accepts) e
  let X := fun a => flip e (Orbit.samples n (S n) (n/c) a)
  have slow : ∃ a, ¬fast M (2^n*S n/C) (X a) := by
    by_contra! all
    have eq : (univ.filter fun a => fast M (2^n*S n/C) (X a)) = univ :=
      filter_true_of_mem (fun a _ => all a)
    unfold X at eq
    rw [eq,card_univ,pow_one] at tail
    exact (not_lt.mpr tail) (lt_mul_of_one_lt_right Fintype.card_pos (Nat.one_lt_two_pow hn.ne'))
  obtain ⟨a,none⟩ := slow
  refine ⟨_,Orbit.supported _ _ _ a,sol.1 _ (inclusion le_rfl he (support a)),?_⟩
  intro t b run
  rw [mul_comm C,← Nat.div_lt_iff_lt_mul hC]
  exact lt_of_not_ge fun le => none ⟨t,le,b,run⟩

theorem both (hp : 0 < μ) (hu : μ < 1) (hc : 2/μ < (c : ℝ)) :
    Result (dyadic μ) c ∧ Result (threshold μ) c :=
  ⟨result hp hu (bracket hp) hc,result hp hu (roundedBracket hp) hc⟩

theorem hardest (hp : 0 < μ) (hu : μ < 1) : Hard (dyadic μ) ∧ Hard (threshold μ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (2/μ)
  obtain ⟨h,k⟩ := both hp hu hc
  exact ⟨h.hard,k.hard⟩

end
end Direct.Gap
