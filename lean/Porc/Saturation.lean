import Porc.Exhaustion
import Porc.ModelTests
import Porc.Commutator
import Porc.LabelDimensions
import Porc.DiagonalTop

/-!
# Saturation for a tested measurement

Apply the inflation bound to the actual marked group of an item. The
identity slot is not assumed to have been identified.
-/

set_option autoImplicit false

namespace Porc.Saturation
noncomputable section

open Measurement Weights Module GroupHistogram
open Surjections (Index dim)

variable {p : ℕ} [Fact p.Prime]

/-- The restriction of the automorphism to D agrees with its action on
the kernel of the canonical quotient, under the canonical identification. -/
theorem kernel_e {G : Type*} [Group G] (g : MulAut G) (D : Subgroup G) [D.Normal]
    (hs : D.map g.toMonoidHom = D) (a : (ZMod p)ˣ) :
    Top.e p (Cocycle.kernelAut (QuotientGroup.mk' D) (g := g)
      (h := QuotientGroup.congr D D g hs) (fun _ => rfl)) a =
      Top.e p (Commutator.subgroupAction g hs) a := by
  let e := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' D)
  have hk : e.toMonoidHom.ker ≤ Top.D p
      (Cocycle.kernelAut (QuotientGroup.mk' D) (g := g)
        (h := QuotientGroup.congr D D g hs) (fun _ => rfl)) := by
    intro d hd
    have h1 : d = 1 := e.injective ((MonoidHom.mem_ker.mp hd).trans e.map_one.symm)
    rw [h1]
    exact Subgroup.one_mem _
  exact Top.e_eq a (f := e.toMonoidHom) e.surjective (fun _ => rfl) hk

theorem conditions_of_exhausted {G : Type*} [Group G] {D : Subgroup G} [D.Normal]
    (he : Cocycle.Exhausted p (QuotientGroup.mk' D)) :
    Commutator.Conditions p D := by
  let f := QuotientGroup.mk' D
  have h : Commutator.Conditions p f.ker := by
    refine ⟨he.central p f, he.exponent p f, ?_⟩
    intro χ hχ d
    exact (Top.mem_K p (MulEquiv.refl G) 1).mp (he.ker_le_frattini p f d.property)
      χ ⟨hχ, fun _ => by simp⟩
  change Commutator.Conditions p (QuotientGroup.mk' D).ker at h
  rwa [QuotientGroup.ker_mk'] at h

theorem dim_sum : ∑ i : Index, dim i = 45 := by
  simp [Index, dim, Fintype.sum_sum_type]

omit [Fact p.Prime] in
theorem weight_injective (z : Item p) (he : ExactTable z.labels) :
    Function.Injective (fun i : Index => z.labels x * z.labels (y i)) :=
  LabelDimensions.quadratic_injective z he

/-- The missing 45 powers of p are all in the kernel of the split quotient. -/
theorem card_D (z : Item p) (hr : z.r.val = 45) (ht : chooseTop z) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    Nat.card (Top.D p g) = p ^ 45 := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  have hc := Top.card_D p g (Nat.card_fin (p ^ (z.r.val + 33)))
  have hs : ∑ a, Top.e p g a = 33 := LabelDimensions.sum_e z ht
  rw [hs, Nat.add_sub_cancel] at hc
  exact hc.trans (congrArg (fun n : ℕ => p ^ n) hr)

/-- The tests prescribe the measured geometric multiplicity in the actual group. -/
theorem observed (z : Item p) (he : ExactTable z.labels) (hv : tests (vector p z)) (i : Index) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    finrank (ZMod p) (LinearMap.ker
      (Cocycle.pull (ZMod p) g - ((z.labels x * z.labels (y i) : (ZMod p)ˣ) : ZMod p) •
        LinearMap.id)) + dim i = 3 := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  have h : eigendim p g (z.labels x * z.labels (y i)) + dim i = 3 := by
    have hq := vector_at he (x, y i)
    change vector p z (π (x, y i)) = eigendim p g (z.labels x * z.labels (y i)) at hq
    rw [← hq]
    cases i with
    | inl i => rw [hv.1]; rfl
    | inr i => rw [hv.2.1]; rfl
  unfold eigendim at h
  exact_mod_cast h

/-- The geometric dimension drop at each distinct queried weight exhausts
the whole kernel. -/
theorem exhaustion_of_dimensions (z : Item p) (he : ExactTable z.labels)
    (hv : tests (vector p z))
    (hc : letI := z.obj.out.val.2
          Nat.card (Top.D p (automorphism z.obj.out)) = p ^ 45)
    (hQ : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          let D := Top.D p g
          let h := QuotientGroup.congr D D g (Top.stable_D p g)
          ∀ i : Index, finrank (ZMod p) (LinearMap.ker
            (Cocycle.pull (ZMod p) h - ((z.labels x * z.labels (y i) : (ZMod p)ˣ) : ZMod p) •
              LinearMap.id)) = 3) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    Cocycle.Exhausted p (QuotientGroup.mk' (Top.D p g)) ∧
      ∀ i : Index, dim i ≤ Top.e p (Commutator.subgroupAction g (Top.stable_D p g))
        (z.labels x * z.labels (y i)) := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  let D := Top.D p g
  let h := QuotientGroup.congr D D g (Top.stable_D p g)
  let f := QuotientGroup.mk' D
  have comm : ∀ u, f (g u) = h (f u) := fun _ => rfl
  have hk : Nat.card f.ker = p ^ (∑ i : Index, dim i) := by
    unfold f
    rw [QuotientGroup.ker_mk', dim_sum]
    exact hc
  have heq := Cocycle.exhaustion p f comm (QuotientGroup.mk'_surjective D) _
    (weight_injective z he) dim hk (fun i =>
      le_of_eq ((observed z he hv i).trans (hQ i).symm))
  refine ⟨heq.1, fun i => ?_⟩
  exact (heq.2 i).trans_eq (kernel_e g D (Top.stable_D p g) _)

/-- The shifted label table gives the actual cohomology of the quotient,
including the power contribution wherever the unit occurs. -/
theorem quotient_dimension (hp : 2 < p) (z : Item p) (ht : chooseTop z) (a : (ZMod p)ˣ) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    let D := Top.D p g
    let h := QuotientGroup.congr D D g (Top.stable_D p g)
    finrank (ZMod p) (LinearMap.ker (Cocycle.pull (ZMod p) h - (a : ZMod p) • LinearMap.id)) =
      Elementary.M z.labels a mult := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  have hm : (fun i => Top.e p g (z.labels i) + if z.labels i = 1 then 1 else 0) = mult :=
    funext (LabelDimensions.e_add_extra z ht)
  exact (Top.finrank_quotient hp g z.labels ht.1 (LabelDimensions.one_in_range z ht)
    (LabelDimensions.e_outside z ht) a).trans (congrArg (Elementary.M z.labels a) hm)

/-- At all thirty distinct quadratic weights the lost dimensions sum to 45.
Thus the entire normal subgroup is central elementary abelian, every
ordinary character kills it, and each specified multiplicity occurs. -/
theorem exhaustion (hp : 2 < p) (z : Item p) (hr : z.r.val = 45) (ht : chooseTop z)
    (he : ExactTable z.labels) (hv : tests (vector p z)) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    Cocycle.Exhausted p (QuotientGroup.mk' (Top.D p g)) ∧
      ∀ i : Index, dim i ≤ Top.e p (Commutator.subgroupAction g (Top.stable_D p g))
        (z.labels x * z.labels (y i)) :=
  exhaustion_of_dimensions z he hv (card_D z hr ht) (fun i =>
    (quotient_dimension hp z ht _).trans (LabelDimensions.quadratic z he i))

/-- The commutator and power tests of (D) now apply to this group. -/
theorem conditions (hp : 2 < p) (z : Item p) (hr : z.r.val = 45) (ht : chooseTop z)
    (he : ExactTable z.labels) (hv : tests (vector p z)) :
    letI := z.obj.out.val.2
    let g := automorphism z.obj.out
    Commutator.Conditions p (Top.D p g) := by
  let _ := z.obj.out.val.2
  exact conditions_of_exhausted (exhaustion hp z hr ht he hv).1

end
end Porc.Saturation

#print axioms Porc.Saturation.card_D
#print axioms Porc.Saturation.quotient_dimension
#print axioms Porc.Saturation.exhaustion
#print axioms Porc.Saturation.conditions
