import Porc.Extraction
import Porc.Measurement
import Porc.MatrixSum

/-! The reduction explicitly separates the group enumeration inputs from
the numerical extraction and the arithmetic obstruction. -/
noncomputable section
namespace Porc
open Filter Measurement

/-- The matrix selected in §6 records one natural number per class of
formally equal label products. -/
def selected (v : Measurement.Target → ℕ) (i j : Measurement.I) : ℕ :=
  v (Measurement.π (i,j))

/-- Expansion of normalized ordered masses in §6, with the selected
matrix contribution computed by the raw extension sum (10). -/
def MatrixIdentities : Prop :=
  ∀ r ≤ 45, ∀ v : Measurement.Target → ℕ, Function.Injective v → (∀ i, r < v i) →
    MatrixSum.Realized (r + ∑ i, v i) (selected v) Measurement.mult (Measurement.raw r v)

theorem measured_of_frequent (rows : Extraction.Enumeration) (mat : MatrixIdentities)
    (bd : Measurement.SupportBound) (hi : ∃ᶠ n in atTop, Admissible (counts n)) :
    Admissible Measurement.mass := by
  apply Measurement.admissible bd
  intro r hr v hv hlarge
  exact MatrixSum.admissible (Extraction.recover_histogram rows hi) (mat r hr v hv hlarge)

theorem failure_of_measurement (rows : Extraction.Enumeration) (mat : MatrixIdentities)
    (bd : Measurement.SupportBound) (hn : ¬ Admissible Measurement.mass) : EventualFailure := by
  apply failure_iff_finite.mpr
  by_contra hinf
  apply hn
  apply measured_of_frequent rows mat bd
  rw [frequently_atTop]
  intro b
  by_contra! ht
  exact hinf ((Set.finite_Iio b).subset (fun n hn => show n < b from
    lt_of_not_ge fun h => ht n h hn))

#print axioms measured_of_frequent
#print axioms failure_of_measurement
end Porc
