import Porc.LiftCriterion
import Porc.ModelTests
import Porc.Realization

/-!
Transport the simultaneous lift dimension to any chosen representative
of the marked quotient. The pullback equivalence on cocycle kernels is
contravariant. The top is unchanged by this central quotient.
-/

set_option autoImplicit false

namespace Porc.DimensionIso

open ExactMass LiftCriterion Module

variable {p : ℕ} [Fact p.Prime] {G L : Type} [Group G] [Group L]
  {g : MulAut G} {h : MulAut L}

theorem eigendim (e : Endpoint.MarkedIso g h) (a : (ZMod p)ˣ) :
    Measurement.eigendim p g a = Measurement.eigendim p h a :=
  Measurement.eigendim_equiv g h e.val e.property a

theorem top_iso (e : Endpoint.MarkedIso g h) (a : (ZMod p)ˣ) :
    Top.e p g a = Top.e p h a :=
  Nat.add_right_cancel (GroupHistogram.shifted_of_equiv p g h e.val e.property a)

variable [Finite G] {ι : Type*} [Fintype ι] (g : MulAut G)
  (w : ι → (ZMod p)ˣ) (Y : ∀ i, Submodule (ZMod p) (Central p g (w i)))

theorem corrected (hw : Function.Injective w)
    (e : Endpoint.MarkedIso h (quotientAction g w Y)) (j : ι) :
    (finrank (ZMod p) (simultaneous g w Y j) : ℤ) - Top.e p g (w j) =
      Measurement.eigendim p h (w j) - finrank (ZMod p) (Y j) := by
  rw [eigendim e]
  exact corrected_quotient g w Y hw j

omit [Fintype ι] in
theorem top (e : Endpoint.MarkedIso h (quotientAction g w Y)) (a : (ZMod p)ˣ) :
    Top.e p g a = Top.e p h a :=
  (quotient_e g w Y a).symm.trans (top_iso e a).symm

end Porc.DimensionIso

#print axioms Porc.DimensionIso.eigendim
#print axioms Porc.DimensionIso.top_iso
#print axioms Porc.DimensionIso.corrected
#print axioms Porc.DimensionIso.top
