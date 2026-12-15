import Porc.Measurement
import Porc.Denominator

/-!
A uniform bound on the cohomological coordinates.

Each ordinary scalar two-cocycle determines a central extension. Its group
isomorphism class together with the inclusion and projection determines the
cohomology class. This gives a counting bound with a fixed exponent in p.
-/

noncomputable section
namespace Porc.Support
open Cocycle GroupCount

/-- Give the carrier of each chosen group representative its own type. -/
private def Model {X : Type} (_ : Classes X) := X

private instance {X : Type} (o : Classes X) : Group (Model o) := o.out
private instance {X : Type} [Finite X] (o : Classes X) : Finite (Model o) :=
  inferInstanceAs (Finite X)

local instance {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y] :
    Finite (X →* Y) := Finite.of_injective _ DFunLike.coe_injective

private theorem model_exists {X Y : Type} [Group Y] (e : Y ≃ X) :
    ∃ o : Classes X, Nonempty (Y ≃* Model o) := by
  let U := (inferInstance : Group Y)
  let S := transport e U
  let o : Classes X := Quotient.mk _ S
  have h : MulAction.orbitRel (Equiv.Perm X) (Group X) S o.out :=
    Quotient.exact (Quotient.out_eq o).symm
  obtain ⟨f⟩ := (orbitRel_iff_iso _ _).mp h
  exact ⟨o, ⟨composeIso U S o.out (transportIso e U) f⟩⟩

private abbrev Diagram (p : ℕ) (G : Type) [Group G] :=
  Σ o : Classes (G × ZMod p),
    (Multiplicative (ZMod p) →* Model o) × (Model o →* G)

variable {p n : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- Mark the extension by identity automorphisms and zero correction. -/
private def trivialMark (z : Z (ZMod p) G) :
    ScalarPair (MulEquiv.refl G) (1 : (ZMod p)ˣ) where
  z := z.val
  t _ := 0
  z_one_left := z.property.1
  z_one_right := z.property.2.1
  cocycle := z.property.2.2
  t_one := rfl
  lift_eq x y := by simp

private theorem trivial_lift (z : Z (ZMod p) G) (t : (trivialMark z).Total) :
    (trivialMark z).lift t = t := by
  apply Pair.Total.ext
  · rfl
  · rw [Pair.fiber_lift]
    change scalar (1 : (ZMod p)ˣ) t.fiber + 0 = t.fiber
    simp

private def Encodes (d : Diagram p G) (u : E (ZMod p) G) : Prop :=
  ∃ (z : Z (ZMod p) G) (e : (trivialMark z).Total ≃* Model d.1),
    Submodule.Quotient.mk z = u ∧
    (∀ x, e ((trivialMark z).incl x) = d.2.1 x) ∧
    (∀ t, d.2.2 (e t) = t.base)

private theorem diagram_exists (u : E (ZMod p) G) : ∃ d : Diagram p G, Encodes d u := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary (ZMod p) G)).mkQ_surjective u
  obtain ⟨o, ⟨e⟩⟩ := model_exists (trivialMark z).coords
  refine ⟨⟨o, e.toMonoidHom.comp (trivialMark z).incl,
    (trivialMark z).proj.comp e.symm.toMonoidHom⟩, z, e, rfl, fun _ => rfl, ?_⟩
  intro t
  change (trivialMark z).proj (e.symm (e t)) = _
  rw [e.symm_apply_apply]
  rfl

private theorem diagram_unique {u v : E (ZMod p) G} (d : Diagram p G)
    (hu : Encodes d u) (hv : Encodes d v) : u = v := by
  obtain ⟨z,e,rfl,hi,hπ⟩ := hu
  obtain ⟨w,f,rfl,hj,hρ⟩ := hv
  have h : Nonempty (Pair.Iso (trivialMark z) (trivialMark w)) := by
    refine ⟨e.trans f.symm, ?_, ?_, ?_⟩
    · intro t
      change (f.symm (e t)).base = t.base
      rw [← hρ, f.apply_symm_apply, hπ]
    · intro x
      change f.symm (e ((trivialMark z).incl x)) = _
      apply f.injective
      rw [f.apply_symm_apply, hi, hj]
    · intro t
      rw [trivial_lift, trivial_lift]
  exact congrArg (forget (MulEquiv.refl G) (1 : (ZMod p)ˣ))
    ((class_eq_iff_iso _ _).mpr h).symm

private theorem card_le_diagrams [Finite G] :
    Nat.card (E (ZMod p) G) ≤ Nat.card (Diagram p G) := by
  choose d hd using (diagram_exists (G := G) (p := p))
  apply Nat.card_le_card_of_injective d
  intro u v he
  exact diagram_unique (d v) (he ▸ hd u) (hd v)

/-- One group of length n + 1 and the maps from and to the two endpoints. -/
def degree (n : ℕ) := (n+1)^3 + ((n+1) + n*(n+1))

theorem degree_mono : Monotone degree := by
  intro m n h
  have hs := Nat.add_le_add_right h 1
  exact Nat.add_le_add (Nat.pow_le_pow_left hs 3)
    (Nat.add_le_add hs (Nat.mul_le_mul h hs))

variable [Finite G]

theorem card_E_le (hG : Nat.card G = p^n) :
    Nat.card (E (ZMod p) G) ≤ p^(degree n) := by
  have hX : Nat.card (G × ZMod p) = p^(n+1) := by
    rw [Nat.card_prod, hG, Nat.card_zmod, pow_succ]
  have hA : Nat.card (Multiplicative (ZMod p)) = p^1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  let _ : Fintype (Classes (G × ZMod p)) := Fintype.ofFinite _
  apply card_le_diagrams.trans
  unfold Diagram degree
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Classes (G × ZMod p), p^((n+1) + n*(n+1)) := by
      apply Finset.sum_le_sum
      intro o _
      have hM : Nat.card (Model o) = p^(n+1) := hX
      rw [Nat.card_prod]
      apply (Nat.mul_le_mul (Denominator.card_hom_le hA)
        (Denominator.card_hom_le hM)).trans
      rw [hM, hG, pow_one, ← pow_mul, ← pow_add]
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_classes, hX, pow_add p ((n+1)^3)]
      exact Nat.mul_le_mul_right _ (Denominator.groupCount_le p (n+1))

theorem finrank_E_le (hG : Nat.card G = p^n) :
    Module.finrank (ZMod p) (E (ZMod p) G) ≤ degree n := by
  have h := card_E_le hG
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

#print axioms card_E_le
#print axioms finrank_E_le

end Porc.Support

namespace Porc.Measurement

open Support

theorem eigendim_mem {p n : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = p^n) (g : MulAut G) (a : (ZMod p)ˣ) :
    eigendim p g a ∈ Set.Icc (0 : ℤ) (degree n) := by
  unfold eigendim
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ((Submodule.finrank_le _).trans
    (finrank_E_le hG))⟩

theorem vector_mem {p : ℕ} [Fact p.Prime] (z : Item p) (i : Target) :
    vector p z i ∈ Set.Icc (0 : ℤ) (degree 78) := by
  unfold vector Product.coordinates θ
  rw [dite_eq_left (Fact.out : p.Prime)]
  let _ := z.obj.out.val.2
  have hn : z.r.val + 33 ≤ 78 := by omega
  exact Set.Icc_subset_Icc le_rfl (Int.ofNat_le.mpr (degree_mono hn))
    (eigendim_mem (Nat.card_fin _) _ _)

/-- One finite family works for all primes, all residual lengths and even
items that fail the top or product pattern tests. -/
theorem supportBound : SupportBound := by
  classical
  let J := Set.Icc (0 : ℤ) (degree 78)
  let _ : Fintype J := (Set.finite_Icc _ _).fintype
  let f : (Target → J) → Target → ℤ := fun u i => (u i).val
  refine ⟨Finset.univ.image f, Porc.eventually_iff.mpr ⟨1, by decide, 0, ?_⟩⟩
  intro p _ hp _ z _ _
  let _ : Fact p.Prime := ⟨hp⟩
  exact Finset.mem_image.mpr ⟨fun i => ⟨vector p z i, vector_mem z i⟩, Finset.mem_univ _, rfl⟩

#print axioms eigendim_mem
#print axioms supportBound

end Porc.Measurement

