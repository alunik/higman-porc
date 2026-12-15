import Porc.ModelMass
import Porc.Reduction
import Porc.Support

/-! This is a reduction. Its three inputs are mathematical propositions
that remain to be proved. No theorem below asserts an unconditional disproof. -/
namespace Porc

theorem failure_of_enumeration (single : Extraction.Enumeration)
    (multiple : MatrixIdentities) (models : Surjections.Classification) :
    EventualFailure :=
  failure_of_measurement single multiple Measurement.supportBound
    (Surjections.mass_obstruction models)

theorem finite_of_enumeration (single : Extraction.Enumeration)
    (multiple : MatrixIdentities) (models : Surjections.Classification) :
    {n | PolynomialOnResidues n}.Finite :=
  (failure_of_enumeration single multiple models).finite

theorem disproof_of_enumeration (single : Extraction.Enumeration)
    (multiple : MatrixIdentities) (models : Surjections.Classification) :
    ¬ Conjecture :=
  (failure_of_enumeration single multiple models).disproof

#print axioms failure_of_enumeration
#print axioms finite_of_enumeration
#print axioms disproof_of_enumeration
end Porc
