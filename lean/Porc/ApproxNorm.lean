import Porc.RowAssembly
import Porc.Denominator

/-! Normalization of the first layer from the trivial group. -/
noncomputable section
set_option autoImplicit false
namespace Porc.Approx
open Finset SingleMark Cutoff.Family GroupHistogram

private theorem trivial_fiber (p : ℕ) [Fact p.Prime] : fiber 0 p 0 1 1 [] = 1 := by
  have h₀ : counts 0 p = 1 := by simp [counts, Denominator.groupCount_one]
  rw [← h₀, ← sum_weight]
  apply sum_congr rfl
  intro o _
  have hd : Excluded.d 0 p o 1 = 0 :=
    Nat.eq_zero_of_le_zero (@Top.e_le (Fin (p^0)) o.out.val.2 p _
      (automorphism o.out) 1 _ (Nat.card_fin _))
  have hs : (((labels p).filter (fun a => multiplicity 0 p o a = 1)).filter
      (fun a => Excluded.defect 0 p o a = 0 ∧ unitShift a = 1)) = {1} := by
    ext a
    by_cases ha : a = 1
    · subst a
      simp [labels_eq_univ, multiplicity_eq, Excluded.defect, hd, unitShift]
    · simp [unitShift, ha]
  rw [hs, sum_singleton]
  simp [powerWeight]

theorem zero_norm (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    kernel p 1 0 * ((RowCatalogue.family []).tables []).value 0 p 1 1 = 1 := by
  let f := RowCatalogue.family []
  have hlabel : fiber 0 p 0 1 1 [] = f.rowFiber 0 p 0 1 1 := by
    unfold f
    rw [OneFiber.sum_labels, RowCatalogue.rowFiber_eq, sum_comm]
    exact sum_congr rfl (fun a _ => OneFiber.fixed_sum hp a [] (by decide) 0)
  have hs := specialize (by omega : 2 ≤ p) (f.ids 0 p) (f.rows p) 1 0
  simp [D] at hs
  conv_rhs => rw [← trivial_fiber p, hlabel]
  change kernel p 1 0 * C (f.ids 0 p) (f.rows p) p 0 1 1 = _
  rw [← hs]
  unfold rowFiber
  apply Eq.symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have hρ : ¬ (f.rows p i).ρ ≤ 0 := by
    intro h
    apply hn
    apply mem_filter.mpr
    have := (f.rows p i).δ_le
    unfold Row.ρ at h
    exact ⟨hi,by omega⟩
  simp [direct, hρ]

#print axioms zero_norm
end Porc.Approx
