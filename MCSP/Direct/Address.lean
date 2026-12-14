import MCSP.Direct.Source

namespace Direct
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n l k : ℕ}
section
variable {F : Type} [CommRing F] [Algebra Bit F]

def bits (n x : ℕ) : Fin n → Bit := fun j => bit (x.testBit j.val)

theorem bits_inj {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (e : bits n x = bits n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · simpa only [bits,read_bit] using congrArg readBit (congrFun e ⟨i,h⟩)
  · have z := Nat.testBit_mod_two_pow x n i
    have w := Nat.testBit_mod_two_pow y n i
    simp [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,h] at z w
    exact z.trans w.symm

def binaryAddress (n : ℕ) : Address (2^n) n :=
  Equiv.ofBijective (fun i => bits n i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun {i j} h => Fin.ext (bits_inj i.isLt j.isLt h), by simp [Bit,ZMod.card]⟩)

def node (B : Basis (Fin n) Bit F) (x : ℕ) := B.equivFun.symm (bits n x)
def nodes (B : Basis (Fin n) Bit F) (l : ℕ) (i : Fin (2^n)) := node B (i.val / 2^l)
def slot (h : 2^l ≤ n) (i : Fin (2^n)) : Fin n :=
  ⟨i.val % 2^l, lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h⟩

theorem hasNodes (B : Basis (Fin n) Bit F) (l : ℕ) :
    Has B (init (binaryAddress n)) (nodes B l) := by
  intro j
  have val (i : Fin (2^n)) : coordWire B (nodes B l) j i = bit (i.val.testBit (j.val+l)) := by
    change B.equivFun (B.equivFun.symm (bits n (i.val / 2^l))) j = _
    rw [B.equivFun.apply_symm_apply]
    simp [bits,Nat.testBit_div_two_pow]
  by_cases hj : j.val + l < n
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨⟨_,hj⟩,mem_univ _,funext fun i => (val i).symm⟩))
  · have eq : coordWire B (nodes B l) j = 0 := by
      funext i
      have z := Nat.testBit_mod_two_pow i.val n (j.val+l)
      simp [Nat.mod_eq_of_lt i.isLt,hj] at z
      simp [val,z,bit]
    rw [eq]
    exact mem_insert_self _ _

def blockTable (B : Basis (Fin n) Bit F) (h : 2^l ≤ n) (a : Fin k → F) : Word (2^n) :=
  fun i => readBit (B.coord (slot h i) (evaluate a (nodes B l) i))

end
variable {F : Type} [Field F] [Algebra Bit F]

theorem interpolate (B : Basis (Fin n) Bit F) (h : 2^l ≤ n)
    {J : Finset (Fin (2^n))} (hj : Few (2^l) k J) (vals : ↥J → Bit) :
    ∃ a : Fin k → F, ∀ i : ↥J,
      B.coord (slot h i.val) (evaluate a (nodes B l) i.val) = vals i := by
  let I := indices (2^l) J
  let enc := fun i : ↥J => (i.val.val / 2^l, slot h i.val)
  have inj : Function.Injective enc := by
    intro i j e
    have hd : i.val.val / 2^l = j.val.val / 2^l := congrArg Prod.fst e
    have hr : i.val.val % 2^l = j.val.val % 2^l := congrArg Fin.val (congrArg Prod.snd e)
    apply Subtype.ext
    apply Fin.ext
    have f := Nat.mod_add_div i.val.val (2^l)
    rw [hr,hd,Nat.mod_add_div] at f
    exact f.symm
  let val := Function.extend enc vals (fun _ => (0 : Bit))
  let target := fun j : ↥I => B.equivFun.symm (fun t => val (j.val,t))
  let p := fun j : ↥I => node B j.val
  have small (j : ↥I) : j.val < 2^n := by
    obtain ⟨i,_,e⟩ := mem_image.mp j.property
    exact e ▸ lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt
  have ip : Function.Injective p := fun i j e => Subtype.ext
    (bits_inj (small i) (small j) (B.equivFun.symm.injective e))
  let q := Lagrange.interpolate univ p target
  have deg : q ∈ degreeLT F k := by
    apply mem_degreeLT.mpr
    apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt target (ip.injOn (s := ↑(univ : Finset ↥I))))
    have e : (univ : Finset ↥I).card ≤ k := by simpa only [card_univ,Fintype.card_coe] using hj
    exact_mod_cast e
  refine ⟨degreeLTEquiv F k ⟨q,deg⟩,?_⟩
  intro i
  let j : ↥I := ⟨i.val.val / 2^l, mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  have eq : q.eval (p j) = target j := Lagrange.eval_interpolate_at_node target ip.injOn (mem_univ j)
  change B.equivFun (∑ r, degreeLTEquiv F k ⟨q,deg⟩ r * p j ^ r.val) (slot h i.val) = _
  rw [← eval_eq_sum_degreeLTEquiv deg,eq]
  unfold target
  rw [B.equivFun.apply_symm_apply]
  exact inj.extend_apply vals _ i

theorem independent [Fintype F] (B : Basis (Fin n) Bit F) (h : 2^l ≤ n) (k : ℕ) :
    Spread (blockTable (k := k) B h) (Few (2^l) k) (Fintype.card (Fin k → F)) := by
  intro J hj w
  let U := univ.filter fun a : Fin k → F => mask J (blockTable B h a) = w
  have base (a : ↥U) (i : ↥J) : B.coord (slot h i.val) (evaluate a.val (nodes B l) i.val) = bit (w i.val) := by
    have eq := congrFun (mem_filter.mp a.property).2 i.val
    simpa only [mask,if_pos i.property,blockTable,bit_read] using congrArg bit eq
  choose shift sh using fun v : ↥J → Bit => interpolate B h hj v
  let f := fun z : ↥U × (↥J → Bit) => z.1.val + shift z.2
  have inj : Function.Injective f := by
    rintro ⟨a,v⟩ ⟨b,u⟩ e
    change a.val + shift v = b.val + shift u at e
    have vu : v = u := by
      funext i
      have eq := congrArg (fun t => B.coord (slot h i.val) (evaluate t (nodes B l) i.val)) e
      simp only [evalPlus,map_add,base a i,base b i,sh v i,sh u i,add_right_inj] at eq
      exact eq
    subst u
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Bit,ZMod.card] using
    Fintype.card_le_of_injective f inj

end
end Direct
