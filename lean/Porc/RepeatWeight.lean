import Porc.Repeat
import Porc.SplitWeight

/-! The reciprocal automorphism order for the repeated scalar summand of §5. -/

set_option autoImplicit false

namespace Porc.Repeat

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

theorem weight (g : MulAut G) (a : (ZMod p)ˣ) (s : ℕ) (hr : Top.Z p g a ≤ Top.K p g a) :
    (1 : ℚ) / Nat.card (ExactMass.QuotientAut (mark g a s)) =
      (1 : ℚ) / Nat.card (ExactMass.QuotientAut g) *
        ((p : ℚ) ^ (-((s : ℤ) * ((Top.e p g a : ℤ) + (Nat.log p (Nat.card (Top.Z p g a)) : ℤ)))) /
          Gaussian.G p s) :=
  SplitWeight.weight_single g a s hr

#print axioms weight

end Porc.Repeat
