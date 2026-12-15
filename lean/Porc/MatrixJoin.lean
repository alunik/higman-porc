import Porc.RegroupJoin
import Porc.Main

/-! The selected matrix identity and the remaining tail estimate. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameJoin
open Finset Filter Measurement CoreFormula PaddedSum TestItem
open scoped Classical
variable {p B r : ℕ} [Fact p.Prime] {v : Target → ℕ}
  (hr : r ≤ 45) (hv : Function.Injective v) (hl : ∀ i, r < v i)
  (A : Base I p B)

include hr hv hl in
theorem budget_bound (x : (A.Out → ℕ) × (A.Out → ℕ))
    (h : x ∈ choices (budget r v) A (selected v)) : A.residual ≤ 45 := by
  obtain ⟨hm, he⟩ := mem_choices.mp h
  have heq := (Product.isolate (Ω := A.Out) (σ := fun x : Entry => A.prod x.1 x.2) Measurement.onto
    (Set.rangeFactorization_surjective (f := A.prodLabel)) hv hl
      (b := x.1) (j := x.2) (fun x => hm x.1 x.2) (by unfold budget at he; omega)).2.2.1
  unfold budget at he
  omega

include hr hv hl in
theorem by_item (ha : A ∈ bases p B mult) :
    (∑ Y : Tests A, perTest r v A Y) =
    ∑ z ∈ items p, assigned r v A z := by
  obtain ⟨hs,hm⟩ := mem_bases.mp ha
  unfold assigned
  rw [sum_comm (s := items p)]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : A.residual ≤ 45
  · obtain ⟨z,⟨hz,he⟩,hu⟩ := TestItem.unique A hs hm Y h
    rw [sum_eq_single_of_mem z hz, ite_eq_left he]
    exact fun b hb hne => ite_eq_right fun heb => hne (hu b ⟨hb,heb⟩)
  · have hz : perTest r v A Y = 0 :=
      sum_eq_zero fun x hx => (h (budget_bound hr hv hl A x hx)).elim
    simp [hz]

theorem by_base (r : ℕ) (v : Target → ℕ) (z : Item p) (hz : z ∈ items p)
    (hB : budget r v + 33 ≤ B) :
    (∑ A ∈ bases p B mult, assigned r v A z) =
      ∑ t ∈ triples r v z, Regroup.frameTerm z t.1 t.2.1 t.2.2 := by
  let s := (bases p B mult).filter (fun A => A.labels = z.labels)
  trans ∑ A ∈ s, assigned r v A z
  · symm
    apply sum_subset (filter_subset _ _)
    intro A ha hn
    have hne : A.labels ≠ z.labels := fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    exact sum_eq_zero fun Y _ => ite_eq_right fun h => hne h.1
  trans ∑ A ∈ s, ∑ t ∈ triples r v z, portion A z t
  · refine sum_congr rfl fun A ha => ?_
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact assigned_eq r v A (mem_bases.mp ha).1 (mem_bases.mp ha).2 z he
  rw [sum_comm]
  exact sum_congr rfl fun t ht => (frame_eq r v z hz t ht hB).symm

theorem regrouping : Regrouping := by
  intro r hr v hv hl
  filter_upwards [onePrimes_le (eventually_gt_atTop 2)] with p hp
  intro hp'
  have hB : budget r v + 33 ≤ cutoff (budget r v) mult := by
    rw [cutoff,LabelDimensions.sum_mult]
    omega
  rw [PaddedSum.selectedSum_eq hp]
  trans ∑ A ∈ bases p (cutoff (budget r v) mult) mult, ∑ z ∈ items p, assigned r v A z
  · exact sum_congr rfl fun A ha => by_item hr hv hl A ha
  rw [sum_comm]
  exact sum_congr rfl fun z hz => by_base r v z hz hB

#print axioms regrouping
end Porc.FrameJoin

namespace Porc
theorem simultaneous_count : MatrixIdentities :=
  CoreFormula.matrixIdentities FrameJoin.decomposition FrameJoin.regrouping

theorem failure_of_tail (ht : Excluded.TailInput) : EventualFailure :=
  failure_of_tail_and_matrix ht simultaneous_count

theorem finite_of_tail (ht : Excluded.TailInput) : {n | PolynomialOnResidues n}.Finite :=
  (failure_of_tail ht).finite

theorem disproof_of_tail (ht : Excluded.TailInput) : ¬ Conjecture :=
  (failure_of_tail ht).disproof

#print axioms simultaneous_count
#print axioms failure_of_tail
#print axioms finite_of_tail
#print axioms disproof_of_tail
end Porc
