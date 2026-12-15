import Porc.Abelian
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
A tuple in a commutative group specifies a homomorphism from the free
abelian group on its coordinates. A system of monomial equations says
that this homomorphism factors through the quotient by the exponent rows.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Monomial

variable {ι κ : Type} [Fintype ι] {U : Type} [CommGroup U]

private def freeEquiv : (ι → U) ≃ ((ι → ℤ) →ₗ[ℤ] Additive U) :=
  (Equiv.piCongrRight fun _ : ι => Additive.ofMul).trans
    ((Pi.basisFun ℤ ι).constr ℤ).toEquiv

private theorem freeEquiv_apply (v : ι → U) (x : ι → ℤ) :
    freeEquiv v x = Additive.ofMul (∏ i, v i ^ x i) := by
  change ((Pi.basisFun ℤ ι).constr ℤ (fun i => Additive.ofMul (v i))) x = _
  simp only [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
    LinearEquiv.refl_apply, ofMul_prod, ofMul_zpow]

private def quotientEquiv (N : Submodule ℤ (ι → ℤ)) :
    (((ι → ℤ) ⧸ N) →ₗ[ℤ] Additive U) ≃
      {f : (ι → ℤ) →ₗ[ℤ] Additive U // N ≤ LinearMap.ker f} where
  toFun f := ⟨f.comp N.mkQ, by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]⟩
  invFun f := N.liftQ f.val f.property
  left_inv f := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rfl
  right_inv f := Subtype.ext (N.liftQ_mkQ f.val f.property)

/-- Monomial solutions correspond to characters of the abelian group
presented by the rows of the exponent matrix. -/
def solutionsEquiv (D : κ → ι → ℤ) (U : Type) [CommGroup U] :
    {v : ι → U // ∀ k : κ, (∏ i, v i ^ D k i) = 1} ≃
      (((ι → ℤ) ⧸ Submodule.span ℤ (Set.range D)) →+ Additive U) := by
  refine Equiv.trans ?_ ((quotientEquiv (U := U) (Submodule.span ℤ (Set.range D))).symm.trans
    (addMonoidHomLequivInt ℤ).symm.toEquiv)
  refine Equiv.subtypeEquiv freeEquiv (fun v => ?_)
  rw [Submodule.span_le, Set.range_subset_iff]
  change _ ↔ ∀ k, D k ∈ LinearMap.ker (freeEquiv v)
  simp only [LinearMap.mem_ker, freeEquiv_apply, ofMul_eq_zero]

/-- A fixed system of monomial equations has an admissible solution count
in the units of the prime field. -/
theorem admissible [Fintype κ] (D : κ → ι → ℤ) :
    Admissible (fun p =>
      (Nat.card {v : ι → (ZMod p)ˣ // ∀ k : κ, (∏ i, v i ^ D k i) = 1} : ℚ)) := by
  apply (hom_admissible ((ι → ℤ) ⧸ Submodule.span ℤ (Set.range D))).congr
  refine Filter.Eventually.of_forall (fun p => ?_)
  exact congrArg (fun n : ℕ => (n : ℚ)) (Nat.card_congr (solutionsEquiv D (ZMod p)ˣ)).symm

end Porc.Monomial

#print axioms Porc.Monomial.solutionsEquiv
#print axioms Porc.Monomial.admissible
