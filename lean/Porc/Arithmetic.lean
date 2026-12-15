import Porc.Obstruction
import Porc.CubicField
import Porc.CubicResidue
import Porc.Chebotarev
import CebotarevDensity.Main

/-! Arithmetic obstruction to agreement on primes congruent to one. -/
namespace Porc
open NumberField

private theorem root_sample {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {M : ℕ} (hM : 0 < M) {ζ α : L} (hζ : IsPrimitiveRoot ζ (3 * M))
    (hα : α ^ 3 = 2) (σ : Gal(L/ℚ)) (hσ : σ ζ = ζ) (B : ℕ) :
    ∃ p ≥ B, Nat.Prime p ∧ p ≡ 1 [MOD M] ∧ (rootCount p ≠ 0 ↔ σ α = α) := by
  obtain ⟨p,hp,hB,hm,P,hP,ho,hf⟩ :=
    exists_frob_prime_of_infinite (3 * M) (by omega) ζ hζ σ hσ (max B 4)
      (Chebotarev.infinite_setOf_frobenius_class (ConjClasses.mk σ))
  letI : Fact p.Prime := ⟨hp⟩
  haveI := hP
  haveI := ho
  exact ⟨p,(max_le_iff.mp hB).1,hp,hm.of_dvd (dvd_mul_left _ _),
    (rootCount_ne_zero hp).trans
      (cubicRoot_iff_frob_fix α hα σ p (by omega) (hm.of_dvd (dvd_mul_right _ _)) P hf)⟩

theorem cubic_obstruction : ¬ Admissible rootCount := by
  apply oscillation
  · intro M hM N
    obtain ⟨L,hl,hn,hg,ζ,α,σ,hζ,hα,hs,hm⟩ := exists_cubicField M hM
    obtain ⟨p,hp,hpr,he,hr⟩ := root_sample hM hζ hα σ hs N
    exact ⟨p,hp,hpr,he,by_contra fun h => hm (hr.mp h)⟩
  · intro M hM N
    obtain ⟨L,hl,hn,hg,ζ,α,_,hζ,hα,_⟩ := exists_cubicField M hM
    obtain ⟨p,hp,hpr,he,hr⟩ := root_sample hM hζ hα 1 rfl N
    exact ⟨p,hp,hpr,he,hr.mpr rfl⟩

#print axioms cubic_obstruction
end Porc
