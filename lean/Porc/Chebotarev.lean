import CebotarevDensity.Main
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.NatInt

/-!
Rational primes in a fixed Frobenius class with a prescribed cyclotomic congruence.
The rational ideal argument adapts Chris Birkbeck's private lemmas in
`CebotarevDensity.Main` (Apache 2.0). The action on roots of unity is taken
directly from mathlib, since the ambient Galois extension need not be cyclotomic.
-/

open NumberField Chebotarev
open scoped Pointwise

namespace Porc

private theorem rational_prime_span (I : Ideal (𝓞 ℚ)) (hI : I.IsPrime) (hI0 : I ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ I = Ideal.span {(p : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  have hprime : (I.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hback : Ideal.comap e (I.map e) = I := Ideal.comap_map_of_bijective e e.bijective
  rcases Ideal.isPrime_int_iff.mp hprime with h | ⟨p, hp, h⟩
  · exact (hI0 (by rw [← hback, h, Ideal.comap_bot_of_injective e e.injective])).elim
  refine ⟨p, hp, ?_⟩
  rw [← hback, h, ← Ideal.map_symm e, Ideal.map_span, Set.image_singleton, map_natCast]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Conjugating the prime above the base makes its Frobenius the specified element. -/
private theorem realize_frob (σ : Gal(L/ℚ)) (I : Ideal (𝓞 ℚ)) [I.IsPrime]
    (hunr : UnramifiedIn ℚ L I) (hclass : frobeniusClass ℚ L I = ConjClasses.mk σ) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver I ∧ IsArithFrobAt (𝓞 ℚ) σ P := by
  obtain ⟨P, hP, ho, _⟩ := exists_prime_liesOver ℚ L I hunr.1
  have := hP
  have := ho
  have := UnramifiedIn.finite_quotient ℚ L hunr P ho
  let φ := arithFrobAt (𝓞 ℚ) Gal(L/ℚ) P
  have hf : IsArithFrobAt (𝓞 ℚ) φ P := IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(L/ℚ) P
  have hc := frobeniusClass_eq_mk_of_isArithFrobAt ℚ L I hunr φ P hf ho
  obtain ⟨c, he⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hc.symm.trans hclass))
  exact ⟨c • P, inferInstance, inferInstance, he ▸ hf.conj c⟩

private theorem fixed_root_frob_congruence
    (M : ℕ) (hM : 0 < M) (ζ : L) (hζ : IsPrimitiveRoot ζ M)
    (σ : Gal(L/ℚ)) (hσ : σ ζ = ζ) (p : ℕ) (hp : M < p) (P : Ideal (𝓞 L))
    (ho : P.LiesOver (Ideal.span {(p : 𝓞 ℚ)})) (hf : IsArithFrobAt (𝓞 ℚ) σ P) :
    p ≡ 1 [MOD M] := by
  have : NeZero M := ⟨hM.ne'⟩
  have hn : (M : 𝓞 L) ∉ P := by
    intro hm
    have hmem : (M : 𝓞 ℚ) ∈ Ideal.span {(p : 𝓞 ℚ)} := by
      rw [ho.over, Ideal.mem_under, map_natCast]
      exact hm
    have hd := map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp hmem)
    have hd' : p ∣ M := Int.natCast_dvd_natCast.mp (by simpa only [map_natCast] using hd)
    exact hp.not_ge (Nat.le_of_dvd hM hd')
  have hcard : p = Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) := by
    have hnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
    refine hnorm.symm.trans ?_
    rw [← ho.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hz := hf.apply_of_pow_eq_one hζ.toInteger_isPrimitiveRoot.pow_eq_one hn
  rw [← hcard] at hz
  have hz' := congrArg (algebraMap (𝓞 L) L) hz
  have he : ζ ^ p = ζ ^ 1 := by
    rw [map_pow] at hz'
    change σ ζ = ζ ^ p at hz'
    rw [pow_one, ← hz', hσ]
  exact hζ.eq_orderOf ▸ (hζ.isOfFinOrder hM.ne').pow_eq_pow_iff_modEq.mp he

/-- Extract a large rational prime and an exact Frobenius from an infinite class. -/
theorem exists_frob_prime_of_infinite
    (M : ℕ) (hM : 0 < M) (ζ : L) (hζ : IsPrimitiveRoot ζ M)
    (σ : Gal(L/ℚ)) (hσ : σ ζ = ζ) (B : ℕ)
    (hinf : Set.Infinite {I : Ideal (𝓞 ℚ) | I.IsPrime ∧ UnramifiedIn ℚ L I ∧
      frobeniusClass ℚ L I = ConjClasses.mk σ}) :
    ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ p ≡ 1 [MOD M] ∧ ∃ P : Ideal (𝓞 L),
      P.IsPrime ∧ P.LiesOver (Ideal.span {(p : 𝓞 ℚ)}) ∧ IsArithFrobAt (𝓞 ℚ) σ P := by
  obtain ⟨I, ⟨hI, hu, hc⟩, hlarge⟩ := hinf.exists_notMem_finite
    ((Set.finite_Iic (max B M)).image (fun n : ℕ ↦ Ideal.span {(n : 𝓞 ℚ)}))
  obtain ⟨p, hp, rfl⟩ := rational_prime_span I hI hu.1
  have hbound : max B M < p := lt_of_not_ge (fun h ↦ hlarge ⟨p, h, rfl⟩)
  have := hI
  obtain ⟨P, hP, ho, hf⟩ := realize_frob σ _ hu hc
  have hmod := fixed_root_frob_congruence M hM ζ hζ σ hσ p (max_lt_iff.mp hbound).2 P ho hf
  exact ⟨p, hp, (max_lt_iff.mp hbound).1.le, hmod, P, hP, ho, hf⟩

/-- If an automorphism fixes a primitive `M`th root of unity, then it occurs
as arithmetic Frobenius at primes above arbitrarily large rational primes
congruent to one modulo `M`. -/
theorem exists_frob_prime
    (M : ℕ) (hM : 0 < M) (ζ : L) (hζ : IsPrimitiveRoot ζ M)
    (σ : Gal(L/ℚ)) (hσ : σ ζ = ζ) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ p ≡ 1 [MOD M] ∧ ∃ P : Ideal (𝓞 L),
      P.IsPrime ∧ P.LiesOver (Ideal.span {(p : 𝓞 ℚ)}) ∧ IsArithFrobAt (𝓞 ℚ) σ P :=
  exists_frob_prime_of_infinite M hM ζ hζ σ hσ B
    (Chebotarev.infinite_setOf_frobenius_class (ConjClasses.mk σ))

#print axioms exists_frob_prime_of_infinite
#print axioms exists_frob_prime

end Porc
