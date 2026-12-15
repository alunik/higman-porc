import Porc.Variation

/-! Admissible data on a fixed Frattini group in the last stage of DirectTail. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameBase
open Defect Variation

/-- The inclusion, basis and transversal are chosen once for the entire
fiber over a multiplication law. Realizability enforces the compatibility
of the stored actions with the images of the generators. -/
structure Good {p d c v : ℕ} [Fact p.Prime] {W : Type*} [Group W]
    (incl : Multiplicative (Vec p c) →* W) (T : Fin (p^v) → W)
    (F : Frame (ZMod p) (Vec p d) (Vec p c) W p d) : Prop where
  basis : F.basis = Pi.basisFun (ZMod p) (Fin d)
  inclusion : F.incl = incl
  residue : ∀ j, F.residue j ∈ Set.range T
  real : ∃ (G : Type) (_ : Group G) (g : MulAut G), ∃ u, Nonempty (Realizes F g u)

end Porc.FrameBase
