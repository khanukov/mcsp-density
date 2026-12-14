import MCSP.Direct.Rank

/-! Elementary multiplication-rank reduction via polynomial interpolation.
    The inner field only needs enough capacity for each product of two chunks.
    There is no extension relation required between the two fields. -/
namespace Direct
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra Bit F] [Algebra Bit E]
    {n s h D : ℕ}

theorem pairRank {a b : ℕ} (L R : Fin a → Fin b → F →ₗ[Bit] Bit)
    (c : Fin a → Fin b → F)
    (mul : ∀ x y : F, x*y = ∑ i, ∑ j, (L i j x * R i j y) • c i j) :
    Nonempty (Decomp F (a*b)) := by
  let p := (@finProdFinEquiv a b).symm
  refine ⟨⟨fun z => L (p z).1 (p z).2,fun z => R (p z).1 (p z).2,
    fun z => c (p z).1 (p z).2,?_⟩⟩
  intro x y
  rw [mul,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [p,Equiv.symm_apply_apply]

theorem schoolbook (B : Basis (Fin n) Bit F) : Nonempty (Decomp F (n*n)) := by
  apply pairRank (fun i _ => B.coord i) (fun _ j => B.coord j) (fun i j => B i * B j)
  intro x y
  calc
    _ = (∑ i, B.coord i x • B i) * (∑ j, B.coord j y • B j) := by
      simp only [Basis.coord_apply,B.sum_repr]
    _ = _ := by
      rw [sum_mul]
      simp only [mul_sum,smul_mul_assoc,mul_smul_comm,mul_smul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem liftRank (P : Decomp E D) (enc : Fin s → F →ₗ[Bit] E)
    (dec : (Fin s → E) →ₗ[Bit] F)
    (ok : ∀ x y : F, dec (fun i => enc i x * enc i y) = x*y) :
    Nonempty (Decomp F (s*D)) := by
  apply pairRank (fun i r => (P.L r).comp (enc i)) (fun i r => (P.R r).comp (enc i))
    (fun i r => dec (Pi.single i (P.basis r)))
  intro x y
  have e : (fun i => enc i x * enc i y) = ∑ i, ∑ r,
      (P.L r (enc i x) * P.R r (enc i y)) • (Pi.single i (P.basis r) : Fin s → E) := by
    funext j
    rw [sum_apply,sum_eq_single j]
    · simp only [sum_apply,Pi.smul_apply,Pi.single_eq_same]
      exact P.mul _ _
    · intro i _ ne
      simp [sum_apply,Pi.single_apply,Ne.symm ne]
    · simp
  rw [← ok x y,e,map_sum]
  simp only [map_sum,map_smul,LinearMap.comp_apply]

theorem basisMul (B : Basis (Fin n) Bit F) (enc : Fin s → F →ₗ[Bit] E)
    (dec : (Fin s → E) →ₗ[Bit] F)
    (ok : ∀ i j, dec (fun a => enc a (B i) * enc a (B j)) = B i * B j) :
    ∀ x y : F, dec (fun a => enc a x * enc a y) = x*y := by
  intro x y
  have hx : x = ∑ i, B.coord i x • B i := by simp only [Basis.coord_apply,B.sum_repr]
  have hy : y = ∑ j, B.coord j y • B j := by simp only [Basis.coord_apply,B.sum_repr]
  have e : (fun a => enc a x * enc a y) = ∑ i, ∑ j,
      (B.coord i x * B.coord j y) • (fun a => enc a (B i) * enc a (B j)) := by
    funext a
    conv_lhs => rw [hx,hy,map_sum,map_sum,sum_mul]
    simp only [map_sum,map_smul,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,
      sum_apply,Pi.smul_apply,mul_smul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [e]
  conv_rhs => rw [hx,hy,sum_mul]
  simp only [map_sum,map_smul,ok,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,mul_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

def unpack (C : Basis (Fin (2*h)) Bit E) (w : F) (nodes : Fin s → E) :
    (Fin s → E) →ₗ[Bit] F where
  toFun y := ∑ j : Fin s, (C.constr Bit (fun r => w ^ r.val))
    ((Lagrange.interpolate univ nodes y).coeff j.val) * w ^ (h*j.val)
  map_add' := by
    intro x y
    simp only [map_add,coeff_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c x
    rcases binary c with rfl|rfl <;> simp

theorem unpackMono (C : Basis (Fin (2*h)) Bit E) (w : F) (nodes : Fin s → E)
    (inj : Function.Injective nodes) {a b : ℕ} (ha : a < 2*h) (hb : b < s) :
    unpack C w nodes (fun i => C ⟨a,ha⟩ * nodes i ^ b) = w ^ a * w ^ (h*b) := by
  let r := (⟨a,ha⟩ : Fin (2*h))
  have low : (monomial b (C r)).degree < (univ : Finset (Fin s)).card := by
    apply lt_of_le_of_lt (degree_monomial_le _ _)
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast hb
  have e : monomial b (C r) =
      Lagrange.interpolate univ nodes (fun i => C r * nodes i ^ b) :=
    Lagrange.eq_interpolate_of_eval_eq _ inj.injOn low (fun _ _ => eval_monomial)
  change (∑ j : Fin s, (C.constr Bit (fun i => w ^ i.val))
    ((Lagrange.interpolate univ nodes (fun i => C r * nodes i ^ b)).coeff j.val) *
    w ^ (h*j.val)) = _
  rw [← e,sum_eq_single (⟨b,hb⟩ : Fin s)]
  · simp [coeff_monomial,r]
  · intro j _ ne
    have en : b ≠ j.val := fun a => ne (Fin.ext a.symm)
    simp [coeff_monomial,en]
  · simp

theorem chunkRank (B : Basis (Fin n) Bit F) {w : F} (hw : ∀ j, B j = w^j.val)
    (C : Basis (Fin (2*h)) Bit E) {g : E} (hg : ∀ j, C j = g^j.val)
    (P : Decomp E D) (nodes : Fin s → E) (inj : Function.Injective nodes)
    (hh : 0 < h) (hs : 2*(n/h+1) ≤ s) :
    Nonempty (Decomp F (s*D)) := by
  let enc := fun z : Fin s => B.constr Bit (fun i => g^(i.val%h) * nodes z^(i.val/h))
  apply liftRank P enc (unpack C w nodes)
  apply basisMul B
  intro i j
  have ha : i.val%h+j.val%h < 2*h := by
    have := Nat.mod_lt i.val hh
    have := Nat.mod_lt j.val hh
    omega
  have hb : i.val/h+j.val/h < s := by
    have := Nat.div_le_div_right (c := h) i.isLt.le
    have := Nat.div_le_div_right (c := h) j.isLt.le
    omega
  have e : (fun z => enc z (B i) * enc z (B j)) =
      fun z => C ⟨i.val%h+j.val%h,ha⟩ * nodes z ^ (i.val/h+j.val/h) := by
    funext z
    simp only [enc,Basis.constr_basis,hg,pow_add]
    ring
  rw [e,unpackMono C w nodes inj ha hb,hw,hw,← pow_add,← pow_add]
  congr 1
  rw [mul_add]
  have := Nat.mod_add_div i.val h
  have := Nat.mod_add_div j.val h
  omega
end
end Direct
