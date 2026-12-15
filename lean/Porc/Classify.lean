import Porc.Identity
import Porc.RawCoordinates
import Porc.Saturation

/-!
Recognition of the marked groups selected by the measurement. The first
incidence in the projective frame provides a positive cubic eigenspace.
After exhaustion this forces the identity slot. The diagonal coordinates
then give the model, and the mixed cubic dimensions test its dual images.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Surjections

open Porc.Weights
open Porc.Measurement (Item chooseTop vector tests)

variable {p : ℕ} [Fact p.Prime]

/-- The first labelled point is incident with the first labelled line.
This identifies an explicit nonzero extension eigenspace before identifying
the slot of the unit scalar. -/
theorem positive_cubic (z : Item p) (he : ExactTable z.labels) (hv : tests (vector p z)) :
    0 < @Measurement.eigendim p _ _ z.obj.out.val.2 (GroupHistogram.automorphism z.obj.out)
      (probe z.labels none (some (.inl 0)) (some (.inr 0))) := by
  let q : Measurement.Entry := (Measurement.x, pair (some (.inl 0)) (some (.inr 0)))
  have h : vector p z (Measurement.π q) = 1 := hv.2.2.ou.1
  rw [Measurement.vector_at he q] at h
  exact lt_of_lt_of_eq zero_lt_one h.symm

/-- The chosen model and label data are unique at the level of orbits. -/
theorem realizes_iff_unique (z : Item p) :
    realizes z ↔ ∃! u : ModelIndex p, itemOf u = z := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := itemOf_surjective z h
    exact ⟨u,hu,fun _ hv => itemOf_injective (hv.trans hu.symm)⟩
  · rintro ⟨u,rfl,_⟩
    exact itemOf_realizes u

#print axioms Porc.Surjections.positive_cubic
#print axioms Porc.Surjections.realizes_iff_unique


/-- Existence of a model with a given normalized label table is equivalent
to the single cubic equation. Neither direction uses a counting argument. -/
theorem exists_realized_iff (L : Labels (ZMod p)) :
    (∃ z : Item p, z.r.val = 45 ∧ z.labels = L.val ∧ realizes z) ↔
      ∃ t : ZMod p, t ^ 3 = 2 := by
  let e := (Incidence.spaceConfigEquiv (ZMod p)).trans (Incidence.allEquiv (ZMod p))
  constructor
  · rintro ⟨z,_,_,_,_,s,_⟩
    let u := (e ((testedEquiv (ZMod p) s).1)).2
    exact ⟨u.val,u.property⟩
  · rintro ⟨t,ht⟩
    let f := ((Incidence.frameEquiv (ZMod p)).symm 1).1
    let s := (testedEquiv (ZMod p)).symm (e.symm (f,⟨t,ht⟩),1)
    let u : ModelIndex p := (L,Quotient.mk _ s)
    exact ⟨itemOf u,rfl,rfl,itemOf_realizes u⟩

#print axioms Porc.Surjections.exists_realized_iff


/-- Simultaneous losses at the thirty quadratic weights account for the
entire kernel. The positive cubic probe now identifies the unit, so the
recognized model has precisely the supplied normalized label table. -/
theorem raw_at (hp : 2 < p) (z : Item p) (hr : z.r.val = 45)
    (ht : chooseTop z) (he : ExactTable z.labels) (hv : tests (vector p z)) :
    ∃ L : Labels (ZMod p), z.labels = L.val ∧
      ∃ s : Families (ZMod p), Nonempty (RawRealization L s z.obj.out) := by
  have hD := Saturation.card_D z hr ht
  obtain ⟨hs,hd⟩ := Saturation.exhaustion hp z hr ht he hv
  have hi := Identity.identity hp z ht he hD hs hd 0 0 (positive_cubic z he hv)
  exact ⟨⟨z.labels,he,hi⟩,rfl,raw_of_diagonal z ht he hi hD hs hd⟩

theorem rawClassification : RawClassification := by
  refine ⟨3,?_⟩
  intro p hp hprime
  exact raw_at hp

theorem classification : Classification := classification_of_raw rawClassification

/-- The classification holds for each odd prime, including primes too
small to support any table. -/
theorem selected_iff (hp : 2 < p) (z : Item p) (hr : z.r.val = 45) :
    (chooseTop z ∧ ExactTable z.labels ∧ tests (vector p z)) ↔ realizes z := by
  constructor
  · rintro ⟨ht,he,hv⟩
    obtain ⟨L,hl,s,⟨e⟩⟩ := raw_at hp z hr ht he hv
    exact realizes_of_raw (z := z) e hl hv
  · intro h
    exact ⟨realizes_chooseTop h, realizes_exact h, realizes_tests h⟩

theorem selected_iff_unique (hp : 2 < p) (z : Item p) (hr : z.r.val = 45) :
    (chooseTop z ∧ ExactTable z.labels ∧ tests (vector p z)) ↔
      ∃! u : ModelIndex p, itemOf u = z :=
  (selected_iff hp z hr).trans (realizes_iff_unique z)

/-- A direct existence criterion for the measurement at a fixed table. -/
theorem exists_selected_iff (hp : 2 < p) (L : Labels (ZMod p)) :
    (∃ z : Item p, z.r.val = 45 ∧ z.labels = L.val ∧
      chooseTop z ∧ ExactTable z.labels ∧ tests (vector p z)) ↔
      ∃ t : ZMod p, t ^ 3 = 2 := by
  rw [← exists_realized_iff L]
  constructor
  · rintro ⟨z,hr,hl,h⟩
    exact ⟨z,hr,hl,(selected_iff hp z hr).mp h⟩
  · rintro ⟨z,hr,hl,h⟩
    exact ⟨z,hr,hl,(selected_iff hp z hr).mpr h⟩

#print axioms Porc.Surjections.exists_selected_iff
#print axioms Porc.Surjections.rawClassification
#print axioms Porc.Surjections.classification
#print axioms Porc.Surjections.selected_iff_unique

end Porc.Surjections

namespace Porc.Measurement

open Surjections Weights

/-- The measurement on actual marked groups is the labelled incidence mass. -/
theorem mass_eq_labelled {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    mass p = labelledMass p :=
  (mass_eq_of_classification (selected_iff hp)).trans
    ((objectMass_eq p).trans (modelMass_eq p))

theorem mass_formula {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    mass p = labelCount Alphabet p / ((p : ℚ) - 1)^31 * rootCount p :=
  (mass_eq_labelled hp).trans (labelledMass_formula Fact.out)

/-- The measured statistic fails to be a rational function on every
progression of sufficiently large primes congruent to one. -/
theorem not_admissible : ¬ Admissible mass :=
  mass_obstruction classification

#print axioms Porc.Measurement.mass_formula
#print axioms Porc.Measurement.not_admissible

end Porc.Measurement

