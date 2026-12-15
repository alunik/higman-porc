import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.IntervalCases

/-!
A finite Galois extension in which the action on the cube roots of two
is nontrivial even after all the prescribed roots of unity are fixed.
-/

set_option autoImplicit false

namespace Porc

namespace CubicField

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  have h₂ : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.pow, h₂] at hv
  norm_num at hv
  omega

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- An automorphism moving a primitive cube root squares every cube root of one. -/
private theorem exists_inverting {ω : L} (hω : IsPrimitiveRoot ω 3) :
    ∃ c : Gal(L/ℚ), ∀ u : L, u ^ 3 = 1 → c u = u ^ 2 := by
  have hm : ∃ c : Gal(L/ℚ), c ω ≠ ω := by
    by_contra! hf
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ω).mpr hf
    have he : q ^ 3 = (1 : ℚ) ^ 3 := by
      apply (algebraMap ℚ L).injective
      rw [map_pow, map_pow, hq, hω.pow_eq_one, map_one, one_pow]
    have hq1 := (Odd.pow_inj (by decide : Odd 3)).mp he
    exact hω.ne_one (by decide) (by rw [← hq, hq1, map_one])
  obtain ⟨c, hc⟩ := hm
  have hcω : c ω = ω ^ 2 := by
    obtain ⟨i, hi, hiω⟩ := hω.eq_pow_of_pow_eq_one
      (show (c ω) ^ 3 = 1 by rw [← map_pow, hω.pow_eq_one, map_one])
    interval_cases i
    · rw [pow_zero] at hiω
      exact (hω.ne_one (by decide) (c.injective (hiω.symm.trans (map_one c).symm))).elim
    · rw [pow_one] at hiω
      exact (hc hiω.symm).elim
    · exact hiω.symm
  refine ⟨c, fun u hu ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := hω.eq_pow_of_pow_eq_one hu
  rw [map_pow, hcω, ← pow_mul, Nat.mul_comm, pow_mul]

omit [IsGalois ℚ L] in
private theorem cube_ratio {r : L} (hr : r ^ 3 = 2) (c : Gal(L/ℚ)) :
    (c r / r) ^ 3 = 1 := by
  rw [div_pow, ← map_pow, hr, map_ofNat, div_self (by norm_num : (2 : L) ≠ 0)]

omit [IsGalois ℚ L] in
private theorem cube_ne_zero {r : L} (hr : r ^ 3 = 2) : r ≠ 0 := by
  rintro rfl
  norm_num at hr

omit [IsGalois ℚ L] in
/-- Choose a cube root fixed by the automorphism inverting the third roots of unity. -/
private theorem exists_fixed_cube {r : L} (hr : r ^ 3 = 2) (c : Gal(L/ℚ))
    (hc : ∀ u : L, u ^ 3 = 1 → c u = u ^ 2) :
    ∃ α : L, α ^ 3 = 2 ∧ c α = α := by
  let u := c r / r
  have hu : u ^ 3 = 1 := cube_ratio hr c
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hcr : c r = u * r := (div_mul_cancel₀ _ (cube_ne_zero hr)).symm
  refine ⟨r / u, by rw [div_pow, hu, hr, div_one], ?_⟩
  rw [map_div₀, hc u hu, hcr, div_eq_div_iff (pow_ne_zero _ hu0) hu0]
  ring

private theorem exists_moving {α : L} (hα : α ^ 3 = 2) :
    ∃ ρ : Gal(L/ℚ), ρ α ≠ α := by
  by_contra! hf
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed α).mpr hf
  apply rat_cube_ne_two q
  apply (algebraMap ℚ L).injective
  rw [map_pow, hq, hα, map_ofNat]

private theorem exists_commutator {n : ℕ} [NeZero n] {ζ ω r : L}
    (hζ : IsPrimitiveRoot ζ n) (hω : IsPrimitiveRoot ω 3) (hr : r ^ 3 = 2) :
    ∃ (α : L) (σ : Gal(L/ℚ)), α ^ 3 = 2 ∧ σ ζ = ζ ∧ σ α ≠ α := by
  obtain ⟨c, hc⟩ := exists_inverting hω
  obtain ⟨α, hα, hcα⟩ := exists_fixed_cube hr c hc
  obtain ⟨ρ, hρ⟩ := exists_moving hα
  refine ⟨α, (ρ.trans c).trans (c.trans ρ).symm, hα, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    rw [← hζ.autToPow_spec ℚ ρ, ← hζ.autToPow_spec ℚ c, map_pow, map_pow,
      ← hζ.autToPow_spec ℚ ρ, ← hζ.autToPow_spec ℚ c, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [AlgEquiv.trans_apply, Ne, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      AlgEquiv.trans_apply, hcα]
    intro he
    have hv := hc _ (cube_ratio hα ρ)
    rw [map_div₀, he, hcα, sq] at hv
    have hα0 := cube_ne_zero hα
    have hv0 : ρ α / α ≠ 0 := div_ne_zero ((map_ne_zero_iff ρ ρ.injective).mpr hα0) hα0
    exact hρ ((div_eq_one_iff_eq hα0).mp
      (mul_left_cancel₀ hv0 (hv.symm.trans (mul_one _).symm)))

end CubicField

open IntermediateField in
/-- The cyclotomic congruence and a nontrivial permutation of the cube roots of two
can be imposed simultaneously in one finite Galois extension of the rationals. -/
theorem exists_cubicField (M : ℕ) (hM : 0 < M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (ζ α : L) (σ : Gal(L/ℚ)),
      IsPrimitiveRoot ζ (3 * M) ∧ α ^ 3 = 2 ∧ σ ζ = ζ ∧ σ α ≠ α := by
  have hn : 0 < 3 * M := by omega
  have : NeZero (3 * M) := ⟨hn.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (3 * M)
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (by decide : 0 < 3)
  let K := IntermediateField.adjoin ℚ ({ζ₀, r₀} : Set (AlgebraicClosure ℚ))
  let L := normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : IsGalois ℚ L := ⟨⟩
  let ζ : L := ⟨ζ₀, le_normalClosure K (subset_adjoin ℚ _ (by simp))⟩
  let r : L := ⟨r₀, le_normalClosure K (subset_adjoin ℚ _ (by simp))⟩
  have hζ : IsPrimitiveRoot ζ (3 * M) :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ₀ L.val.injective
  have hr : r ^ 3 = 2 := by
    apply L.val.injective
    rw [map_pow, map_ofNat]
    exact hr₀
  have hω : IsPrimitiveRoot (ζ ^ M) 3 := hζ.pow hn (Nat.mul_comm 3 M)
  obtain ⟨α, σ, hα, hσ, ha⟩ := CubicField.exists_commutator hζ hω hr
  exact ⟨L, inferInstance, inferInstance, inferInstance, ζ, α, σ, hζ, hα, hσ, ha⟩

end Porc

#print axioms Porc.exists_cubicField
