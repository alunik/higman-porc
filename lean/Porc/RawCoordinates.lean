import Porc.CoordinateBridge
import Porc.DiagonalTop

/-!
The measured multiplicities identify the top and the kernel up to diagonal
coordinates. Once the identity label has been located, these data recognize
a model with surjective commutator maps.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Surjections

open Weights GroupHistogram
open Measurement (Item chooseTop)
variable {p : ℕ} [Fact p.Prime]

theorem raw_of_multiplicities {G : Type*} [Group G] [Finite G]
    (L : Labels (ZMod p)) (g : MulAut G)
    (ht : ∀ i, shifted p g (L.val i) = Measurement.mult i)
    (hz : ∀ a, a ∉ Set.range L.val → shifted p g a = 0)
    (hD : Nat.card (Top.D p g) = p ^ 45)
    (hs : Cocycle.Exhausted p (QuotientGroup.mk' (Top.D p g)))
    (hd : ∀ i, dim i ≤ Top.e p (Commutator.subgroupAction g (Top.stable_D p g))
      (xWeight L * yWeight L i)) :
    ∃ s : Families (ZMod p),
      Nonempty {e : Model (rawMaps s) ≃* G // ∀ a, e (rawMarked L s a) = g (e a)} := by
  let k := Commutator.subgroupAction g (Top.stable_D p g)
  have hc : Nat.card (Top.D p g) = p ^ Fintype.card OutputIndex := by
    rw [output_card, hD]
  have hq := top_fibers L g ht hz
  have hw := output_fibers L k hd
  exact raw_of_splittings L g (Top.topCoordinates p g (topWeight L) hq)
    (Top.weightCoordinates p k (outputWeight L) hc hw)
    (Top.topCoordinates_apply p g (topWeight L) hq)
    (Top.weightCoordinates_apply p k (outputWeight L) hc hw) hs

/-- Apply recognition to the actual finite group and automorphism of an item. -/
theorem raw_of_diagonal (z : Item p) (ht : chooseTop z) (he : ExactTable z.labels)
    (h1 : z.labels base = 1)
    (hD : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          Nat.card (Top.D p g) = p ^ 45)
    (hs : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          Cocycle.Exhausted p (QuotientGroup.mk' (Top.D p g)))
    (hd : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          ∀ i : Index, dim i ≤ Top.e p (Commutator.subgroupAction g (Top.stable_D p g))
            (z.labels Measurement.x * z.labels (Measurement.y i))) :
    ∃ s : Families (ZMod p), Nonempty (RawRealization ⟨z.labels,he,h1⟩ s z.obj.out) := by
  letI := z.obj.out.val.2
  let g := automorphism z.obj.out
  exact raw_of_multiplicities ⟨z.labels,he,h1⟩ g ht.2.1 ht.2.2 hD hs hd

end Porc.Surjections

#print axioms Porc.Surjections.raw_of_multiplicities
#print axioms Porc.Surjections.raw_of_diagonal
