import Porc.Arithmetic
import Porc.Incidence

/-! The thirty prescribed projective subspaces determine a non-admissible
weighted count. The additional multiplicity counts assignments of labels. -/
noncomputable section
namespace Porc
open Filter Incidence

def frameMass (p : ℕ) : ℚ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (Nat.card (SpaceConfigurations (ZMod p)) : ℚ) /
      ((Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) : ℚ) * ((p : ℚ) - 1)^30)
  else 0

theorem frameMass_spec {p : ℕ} (hp : p.Prime) :
    frameMass p = rootCount p / ((p : ℚ) - 1)^31 := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold frameMass
  rw [dif_pos hp]
  simpa only [ZMod.card, rootCount] using spaceConfigurations_mass (ZMod p)

theorem incidence_obstruction {N : ℕ → ℚ} (hN : Admissible N)
    (hn : ∀ᶠ p in onePrimes, N p ≠ 0) :
    ¬ Admissible (fun p => N p * frameMass p) := by
  intro h
  apply cubic_obstruction
  apply recover_rootCount (hN.div ((Admissible.arg.sub (Admissible.const 1)).pow 31)) h
  filter_upwards [hn, show ∀ᶠ p in onePrimes, Nat.Prime p from
    eventually_iff.mpr ⟨1, by decide, 0, fun _ _ hp _ => hp⟩] with p hp hpr
  have hq : (p : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hpr.one_lt))
  refine ⟨div_ne_zero hp (pow_ne_zero _ hq), ?_⟩
  rw [frameMass_spec hpr]
  ring

theorem frameMass_obstruction : ¬ Admissible frameMass := by
  simpa using incidence_obstruction (Admissible.const 1) (Eventually.of_forall (fun _ => one_ne_zero))

#print axioms incidence_obstruction
#print axioms frameMass_obstruction
end Porc
