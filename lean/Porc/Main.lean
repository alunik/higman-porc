import Porc.Classify
import Porc.Inputs
import Porc.RowAssembly

/-! The single-mark count and recognition of the projective models are
unconditional. Two inputs remain, for excluded groups and for multiple marks. -/
namespace Porc
open Filter

theorem single_count : Inputs.Single := by
  intro js
  have hv := RowCatalogue.valid js
  have hf := OneFiber.fibers js
  exact ⟨RowCatalogue.family js, hv, hf.marked hv, hf.totals hv⟩

theorem all_histograms (ht : Excluded.TailInput)
    (hi : ∃ᶠ n in atTop, Admissible (counts n)) :
    ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v) :=
  Extraction.recover_histogram (Inputs.enumeration single_count ht) hi

theorem failure_of_tail_and_matrix (ht : Excluded.TailInput) (hm : MatrixIdentities) :
    EventualFailure :=
  Inputs.failure single_count ht hm Surjections.rawClassification

theorem finite_of_tail_and_matrix (ht : Excluded.TailInput) (hm : MatrixIdentities) :
    {n | PolynomialOnResidues n}.Finite :=
  (failure_of_tail_and_matrix ht hm).finite

theorem disproof_of_tail_and_matrix (ht : Excluded.TailInput) (hm : MatrixIdentities) :
    ¬ Conjecture :=
  (failure_of_tail_and_matrix ht hm).disproof

#print axioms single_count
#print axioms all_histograms
#print axioms Measurement.mass_formula
#print axioms Measurement.not_admissible
#print axioms failure_of_tail_and_matrix
#print axioms finite_of_tail_and_matrix
#print axioms disproof_of_tail_and_matrix
end Porc
