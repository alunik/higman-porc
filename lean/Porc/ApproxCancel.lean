import Porc.ApproxDefs
import Porc.RowCatalogue

/-! Cancellation of the final Euler factor in the contribution at defect zero. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open SingleMark Finset

private theorem cancel_factor (p b m : ℕ) (hp : 2 ≤ p) :
    kernel p (m+1) b * (1 - (p : ℚ)⁻¹ * (p : ℚ)^(-D (m+1))) =
      (p : ℚ)^(kernelExp (m+1) b) / (Φ p b * Φ p m) := by
  have hΦ : Φ p (m+1) = Φ p m * (1 - (p : ℚ)^(-((m : ℤ)+1))) := by
    rw [Φ, prod_range_succ, Φ]
  have hne : 1 - (p : ℚ)^(-((m : ℤ)+1)) ≠ 0 :=
    (sub_pos.mpr (zpow_lt_one_of_neg₀ (q_gt_one hp) (by omega))).ne'
  have he : (p : ℚ)⁻¹ * (p : ℚ)^(-D (m+1)) = (p : ℚ)^(-((m : ℤ)+1)) := by
    rw [← zpow_neg_one, ← zpow_add₀ (q_ne hp)]
    congr 1
    unfold D
    omega
  rw [kernel, hΦ, he, ← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hne]

theorem zero_contribution (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hz : ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      ((RowCatalogue.family []).tables []).value 0 p X V = 1 - (p:ℚ)⁻¹ * V) :
    ((RowCatalogue.family []).tables []).contribute 0 (n+1) p =
      ∑ b ∈ Finset.range (n+1), (p:ℚ)^(kernelExp (n+1-b) b) / (Φ p b * Φ p (n-b)) := by
  have h := q_ne hp.le
  rw [Extraction.Tables.contribute, sum_range_succ, Nat.sub_self,
    hz _ _ (pow_ne_zero _ h) (zpow_ne_zero _ h)]
  have hlast : 1 - (p:ℚ)⁻¹ * (p:ℚ)^(-D 0) = 0 := by simp [D,h]
  rw [hlast, mul_zero, add_zero]
  apply sum_congr rfl
  intro b hb
  rw [hz _ _ (pow_ne_zero _ h) (zpow_ne_zero _ h)]
  have hbn := mem_range.mp hb
  rw [show n+1-b = n-b+1 by omega]
  exact cancel_factor p b (n-b) hp.le

#print axioms zero_contribution
end Porc.Approx
