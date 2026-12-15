import Porc.ApproxDefs
import Porc.ApproxNorm

/-! The coefficient at defect zero for the empty list of marks. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open SingleMark Finset GroupHistogram
open scoped Classical

private theorem trivial_height {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    [Subsingleton G] (g : MulAut G) (a : (ZMod p)ˣ) (Y : OneFiber.Output g a) :
    OneFiber.height g a Y = 0 := by
  have : Subsingleton (Cocycle.Z (ZMod p) G) := by
    refine ⟨fun f h => Subtype.ext (funext fun x => funext fun y => ?_)⟩
    rw [Subsingleton.elim x 1]
    exact (f.property.1 y).trans (h.property.1 y).symm
  have : Subsingleton (Cocycle.E (ZMod p) G) :=
    (LinearMap.range (Cocycle.boundary (ZMod p) G)).mkQ_surjective.subsingleton
  unfold OneFiber.height
  apply Nat.eq_zero_of_le_zero
  refine (Submodule.finrank_le _).trans ?_
  rw [Cocycle.finrank_H_eq, Cocycle.finrank_ker_changes]
  have hG : Nat.card G = p^0 := by
    rw [pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  exact Nat.add_le_add ((Submodule.finrank_le _).trans
    (le_of_eq Module.finrank_zero_of_subsingleton)) (Top.e_le p g (a^2) hG)

private theorem index_zero (v : Row) (p : ℕ) (X V : ℚ)
    (ht : v.t = 0) (hz : v.z = 0) (he : v.e₀ = 0) (hh : v.h₀ = 0)
    (hm : v.marks = []) (hρ : v.ρ ≤ 0) :
    atIndex v p 0 X V = v.scalar * (1 - (p : ℚ)⁻¹ * V) := by
  have hd : v.δ = 1 := by
    unfold Row.ρ at hρ
    have := v.δ_le
    omega
  simp [atIndex, hρ, coefficient, Row.α, Row.γ, Row.offset, Row.τ, Row.a,
    D, B, ht, hz, he, hh, hm, hd, Φ, P, weightEval]

private theorem shape_row {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (g : MulAut G) (a : (ZMod p)ˣ) (Y : OneFiber.Output g a) (hG : Nat.card G = p^0)
    (hp : 2 ≤ p) (X V : ℚ) :
    atIndex (RowRecord.row g a Y []) p 0 X V =
      kernel p 1 0 * atIndex (RowRecord.row g a Y []) p 0 1 1 * (1 - (p : ℚ)⁻¹ * V) := by
  by_cases hρ : (RowRecord.row g a Y []).ρ ≤ 0
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (hG.trans (pow_zero _))).1
    have hz := Nat.log_mono_right (b := p) (Top.Z p g a).card_le_card_group
    rw [hG, Nat.log_pow (Fact.out : p.Prime).one_lt] at hz
    have hi := fun X V => index_zero (RowRecord.row g a Y []) p X V
      (Nat.eq_zero_of_le_zero (Top.e_le p g a hG)) (Nat.eq_zero_of_le_zero hz)
      (Nat.eq_zero_of_le_zero (Top.e_le p g (a^2) hG)) (trivial_height g a Y) rfl hρ
    rw [hi, hi, mul_one]
    have hn := (Φ_pos hp 1).ne'
    simp [Φ] at hn
    simp [kernel, kernelExp, B, D, Φ]
    left
    rw [mul_comm _ (1 - (p : ℚ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp [atIndex, hρ]

theorem zero_shape (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p) (X V : ℚ) :
    ((RowCatalogue.family []).tables []).value 0 p X V =
      kernel p 1 0 * ((RowCatalogue.family []).tables []).value 0 p 1 1 *
        (1 - (p : ℚ)⁻¹ * V) := by
  simp only [Extraction.Tables.value, Cutoff.Family.tables, C, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [RowCatalogue.ids_eq] at hi
  obtain ⟨⟨d,o,a,Y⟩,hx,rfl⟩ := mem_map.mp hi
  rw [RowCatalogue.rows_eq]
  have hd : d ≤ RowCatalogue.limit 0 := (RowCatalogue.mem_full _ _).mp (mem_filter.mp hx).1
  have : d = 0 := Nat.eq_zero_of_le_zero hd
  subst d
  let _ : Group (Fin (p^0)) := o.out.val.2
  exact shape_row (automorphism o.out) a Y (Nat.card_fin _) hp X V

theorem zero_value (p : ℕ) [Fact p.Prime] (hp : 2 < p) (X V : ℚ)
    (_hX : X ≠ 0) (_hV : V ≠ 0) :
    ((RowCatalogue.family []).tables []).value 0 p X V = 1 - (p : ℚ)⁻¹ * V := by
  rw [zero_shape p hp.le, zero_norm p hp, one_mul]

#print axioms zero_shape
#print axioms zero_value
end Porc.Approx
