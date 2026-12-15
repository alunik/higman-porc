import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Ring

/-!
For p > 3 and p ≡ 1 mod 3, the three roots of X³ − 2 in a number field
remain distinct after reduction. A chosen root reduces into the prime field
exactly when arithmetic Frobenius fixes it.
-/

namespace Porc

open NumberField
open scoped Pointwise

private theorem two_ne_zero_of_three_lt {p : ℕ} (hp : 3 < p)
    (F : Type*) [Field F] [CharP F p] : (2 : F) ≠ 0 := by
  have h := CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two (by omega : p ≠ 2)
  simpa using h

/-- Over any field of characteristic p, one cubic root of two over the
prime field makes every such root fixed by the p-power map. -/
theorem cubicRoot_iff_pow_fixed {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hp3 : p ≡ 1 [MOD 3]) {F : Type*} [Field F] [CharP F p]
    (x : F) (hx : x ^ 3 = 2) :
    (∃ z : ZMod p, z ^ 3 = 2) ↔ x ^ p = x := by
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  constructor
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      intro he
      apply two_ne_zero_of_three_lt hp (ZMod p)
      rw [← hz, he, zero_pow (by decide : 3 ≠ 0)]
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hp3.symm
    have hpow : (2 : ZMod p) ^ m = 1 := by
      rw [← hz, ← pow_mul, ← hm]
      exact ZMod.pow_card_sub_one_eq_one hz0
    have hF : (2 : F) ^ m = 1 := by
      simpa only [map_pow, map_ofNat, map_one] using congrArg f hpow
    have hxp : x ^ (p - 1) = 1 := by rw [hm, pow_mul, hx, hF]
    calc
      x ^ p = x ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = x := by rw [pow_succ, hxp, one_mul]
  · intro he
    have hmem := (Subfield.mem_bot_iff_pow_eq_self F p).mpr he
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hmem
    obtain ⟨z, hz⟩ : ∃ z, f z = x := hmem
    refine ⟨z, f.injective ?_⟩
    rw [map_pow, hz, hx, map_ofNat]

/-- Reduction at a prime of characteristic above three separates cubic roots
of two, by the elementary difference of cubes factorization. -/
private theorem cubicRoot_reduction_inj {p : ℕ} (hp : 3 < p)
    {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F] [CharP F p]
    (f : R →+* F) (x y : R) (hx : x ^ 3 = 2) (hy : y ^ 3 = 2)
    (he : f x = f y) : x = y := by
  have hxy : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
    calc
      _ = x ^ 3 - y ^ 3 := by ring
      _ = 0 := by rw [hx, hy, sub_self]
  rcases mul_eq_zero.mp hxy with heq | heq
  · exact sub_eq_zero.mp heq
  have h3 : (3 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three (by omega : p ≠ 3)
  have hy' : f y ≠ 0 := by
    intro hy0
    apply two_ne_zero_of_three_lt hp F
    rw [← map_ofNat f 2, ← hy, map_pow, hy0, zero_pow (by decide : 3 ≠ 0)]
  have hzero : (3 : F) * f y ^ 2 = 0 := by
    calc
      _ = f (x ^ 2 + x * y + y ^ 2) := by
        rw [map_add, map_add, map_mul, map_pow, map_pow, he]
        ring
      _ = 0 := by rw [heq, map_zero]
  exact False.elim (mul_ne_zero h3 (pow_ne_zero _ hy') hzero)

/-- The residue criterion at a rational prime. The Frobenius hypothesis
already specifies its action on the residue field. -/
theorem cubicRoot_iff_frob_fix {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (α : L) (hα : α ^ 3 = 2) (σ : Gal(L/ℚ)) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hp3 : p ≡ 1 [MOD 3])
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : 𝓞 ℚ)})]
    (hfrob : IsArithFrobAt (𝓞 ℚ) σ P) :
    (∃ z : ZMod p, z ^ 3 = 2) ↔ σ α = α := by
  have hmem : (p : 𝓞 L) ∈ P := by
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver P (Ideal.span {(p : 𝓞 ℚ)}) (p : 𝓞 ℚ)).mp
        (Ideal.mem_span_singleton_self _)
  have hP : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hmem
  have : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hP
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  let f := Ideal.Quotient.mk P
  have : CharP (𝓞 L ⧸ P) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast f p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have : Infinite (𝓞 ℚ) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 ℚ) Nat.cast_injective
  have hcard : Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = p := by
    rw [← Ideal.absNorm_eq_natCard, ← Ideal.over_def P (Ideal.span {(p : 𝓞 ℚ)}),
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hInt : IsIntegral ℤ α := by
    apply IsIntegral.of_pow (n := 3) (by decide)
    rw [hα]
    simpa using (isIntegral_natCast (R := ℤ) (B := L) 2)
  let a : 𝓞 L := ⟨α, hInt⟩
  let b : 𝓞 L := σ • a
  have ha : a ^ 3 = 2 := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap (𝓞 L) L (a ^ 3) = algebraMap (𝓞 L) L 2
    rw [map_pow, map_ofNat]
    exact hα
  have hb : b ^ 3 = 2 := by
    change (MulSemiringAction.toAlgHom (𝓞 ℚ) (𝓞 L) σ a) ^ 3 = 2
    rw [← map_pow, ha, map_ofNat]
  have hres : f b = f a ^ p := by
    have h := hfrob.mk_apply a
    rw [hcard] at h
    exact h
  have ha' : f a ^ 3 = 2 := by rw [← map_pow, ha, map_ofNat]
  rw [cubicRoot_iff_pow_fixed hp hp3 (f a) ha', ← hres]
  change f b = f a ↔ (b : L) = (a : L)
  rw [NumberField.RingOfIntegers.eq_iff]
  exact ⟨cubicRoot_reduction_inj hp f b a hb ha, congrArg f⟩

#print axioms Porc.cubicRoot_iff_pow_fixed
#print axioms Porc.cubicRoot_iff_frob_fix

end Porc
