import MCSP.Direct.Arithmetic
namespace Direct
open Finset Polynomial
open scoped Classical
noncomputable section
variable {N n k m : ℕ} {F : Type} [Field F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F}

omit [Algebra Bit F] in
theorem evalPlus (a b : Fin k → F) (p : Fin N → F) (i : Fin N) :
    evaluate (a+b) p i = evaluate a p i + evaluate b p i := by
  simp only [evaluate, Pi.add_apply,add_mul,sum_add_distrib]

theorem fieldBasis (n : ℕ) (hn : 0 < n) :
    ∃ B : Basis (Fin n) Bit (GaloisField 2 n), ∃ g : GaloisField 2 n,
      ∀ i, B i = g ^ (i : Fin n).val := by
  let F := GaloisField 2 n
  let pb := Field.powerBasisOfFiniteOfSeparable Bit F
  have e : pb.dim = n := pb.finrank.symm.trans (GaloisField.finrank 2 hn.ne')
  have gen (r : ℕ) (he : pb.dim = r) :
      ∃ B : Basis (Fin r) Bit F, ∃ g : F, ∀ i, B i = g ^ (i : Fin r).val := by
    subst r
    exact ⟨pb.basis,pb.gen,pb.basis_eq_pow⟩
  exact gen n e

instance binaryFieldFinite (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _
end
end Direct
