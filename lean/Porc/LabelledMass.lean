import Porc.IncidenceMass
import Porc.LabelCount

/-! The explicit end of the extraction, with the ratio count included. -/
noncomputable section
namespace Porc
open Weights

/-- One distinguished letter, followed by a letter for each point and line. -/
abbrev Alphabet := Option (Fin 15 ⊕ Fin 15)

def labelledMass (p : ℕ) : ℚ :=
  (Nat.card {L : Slot Alphabet → (ZMod p)ˣ // ExactTable L ∧ L base = 1} : ℚ) * frameMass p

theorem labelledMass_eq (p : ℕ) :
    labelledMass p = labelCount Alphabet p * frameMass p := by rw [labelCount.normalized]; rfl

theorem labelledMass_formula {p : ℕ} (hp : p.Prime) :
    labelledMass p = labelCount Alphabet p / ((p : ℚ)-1)^31 * rootCount p := by
  rw [labelledMass_eq, frameMass_spec hp]
  ring

theorem labelled_obstruction : ¬ Admissible labelledMass := by
  intro h
  apply incidence_obstruction (labelCount.admissible Alphabet) (labelCount.eventually_nonzero Alphabet)
  exact h.congr (Filter.Eventually.of_forall labelledMass_eq)

#print axioms labelledMass_formula
#print axioms labelled_obstruction
end Porc
