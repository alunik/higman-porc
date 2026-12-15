import Porc.Statement

/-!
On any fixed finite carrier a multiplication table determines all the fields
of a Lean group structure. We transport these structures by bijections and
identify the resulting orbits with the quotient in the PORC statement.
-/

set_option autoImplicit false

noncomputable section

namespace Porc.GroupCount

open OMA.S_higman_porc_conjecture

variable {X Y : Type*}

/-- The multiplication table of an explicit group structure. -/
def table (G : Group X) : X → X → X := @Mul.mul X G.toMul

theorem table_injective (X : Type*) : Function.Injective (table (X := X)) :=
  fun _ _ h => Group.ext h

instance finiteGroupStructures (X : Type*) [Finite X] : Finite (Group X) :=
  Finite.of_injective table (table_injective X)

theorem finiteGroupClasses (m : ℕ) : Finite (Quotient (groupIso m)) :=
  Quotient.finite _

/-- Transport the entire structure along a change of the underlying carrier. -/
abbrev transport (e : X ≃ Y) (G : Group X) : Group Y := @Equiv.group Y X e.symm G

theorem table_transport (e : X ≃ Y) (G : Group X) (x y : Y) :
    table (transport e G) x y = e (table G (e.symm x) (e.symm y)) := rfl

/-- Bijection of structures induced by a bijection of carriers. -/
def transportEquiv (e : X ≃ Y) : Group X ≃ Group Y where
  toFun := transport e
  invFun := transport e.symm
  left_inv G := by
    apply table_injective
    funext x y
    simp only [table_transport, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv G := by
    apply table_injective
    funext x y
    simp only [table_transport, Equiv.symm_symm, Equiv.apply_symm_apply]

scoped instance relabel (X : Type*) : MulAction (Equiv.Perm X) (Group X) where
  smul := transport
  one_smul _ := Group.ext rfl
  mul_smul _ _ _ := Group.ext rfl

/-- An isomorphism with both group structures explicit. -/
abbrev Iso (G : Group X) (H : Group Y) :=
  @MulEquiv X Y G.toMul H.toMul

theorem relabel_eq_iff (σ : Equiv.Perm X) (G H : Group X) :
    σ • G = H ↔ ∀ x y, σ (table G x y) = table H (σ x) (σ y) := by
  change transport σ G = H ↔ _
  constructor
  · rintro rfl x y
    rw [table_transport, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro h
    apply table_injective
    funext x y
    rw [table_transport, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Inversion, composition and underlying map with all structures explicit. -/
def inverseIso (G : Group X) (H : Group Y) (f : Iso G H) : Iso H G :=
  @MulEquiv.symm _ _ G.toMul H.toMul f

def composeIso {Z : Type*} (G : Group X) (H : Group Y) (K : Group Z)
    (f : Iso G H) (g : Iso H K) : Iso G K :=
  @MulEquiv.trans _ _ _ G.toMul H.toMul K.toMul f g

def underlying (G : Group X) (H : Group Y) (f : Iso G H) : X ≃ Y :=
  @MulEquiv.toEquiv _ _ G.toMul H.toMul f

def isoOfRelabel (G H : Group X) (σ : Equiv.Perm X) (h : σ • G = H) : Iso G H :=
  @MulEquiv.mk X X G.toMul H.toMul σ ((relabel_eq_iff σ G H).mp h)

theorem relabel_of_iso (G H : Group X) (f : Iso G H) :
    (underlying G H f : Equiv.Perm X) • G = H :=
  (relabel_eq_iff _ G H).mpr (@MulEquiv.map_mul' X X G.toMul H.toMul f)

theorem orbitRel_iff_iso (G H : Group X) :
    MulAction.orbitRel (Equiv.Perm X) (Group X) G H ↔ Nonempty (Iso G H) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨inverseIso H G (isoOfRelabel H G σ hσ)⟩
  · rintro ⟨f⟩
    exact ⟨underlying H G (inverseIso G H f), relabel_of_iso H G (inverseIso G H f)⟩

/-- This is the precise setoid used by the target, on the same carrier. -/
theorem orbitRel_eq_groupIso (m : ℕ) :
    MulAction.orbitRel (Equiv.Perm (Fin m)) (Group (Fin m)) = groupIso m := by
  apply Setoid.ext
  exact fun G H => orbitRel_iff_iso G H

/-- The transporting bijection preserves the given group structure. -/
def transportIso (e : X ≃ Y) (G : Group X) : Iso G (transport e G) :=
  @MulEquiv.mk _ _ G.toMul (transport e G).toMul e (by
    intro x y
    change e (table G x y) = table (transport e G) (e x) (e y)
    rw [table_transport, Equiv.symm_apply_apply, Equiv.symm_apply_apply])

abbrev Classes (X : Type*) :=
  Quotient (MulAction.orbitRel (Equiv.Perm X) (Group X))

/-- Group isomorphism classes do not depend on a labelling of the carrier. -/
def classesEquiv (e : X ≃ Y) : Classes X ≃ Classes Y :=
  Quotient.congr (transportEquiv e) fun G H => by
    rw [orbitRel_iff_iso, orbitRel_iff_iso]
    constructor
    · rintro ⟨f⟩
      exact ⟨composeIso (transport e G) H (transport e H)
        (composeIso (transport e G) G H (inverseIso G _ (transportIso e G)) f)
        (transportIso e H)⟩
    · rintro ⟨f⟩
      exact ⟨composeIso G (transport e H) H
        (composeIso G (transport e G) (transport e H) (transportIso e G) f)
        (inverseIso H _ (transportIso e H))⟩

theorem card_classes (X : Type*) [Finite X] :
    Nat.card (Classes X) = groupCount (Nat.card X) := by
  rw [Nat.card_congr (classesEquiv (Finite.equivFin X))]
  unfold Classes
  rw [orbitRel_eq_groupIso]
  rfl

/-- Transport the count through a classification on a second type. Only the
induced map of isomorphism classes is required to be bijective. -/
theorem groupCount_of_classification (X : Type*) [Finite X] {S : Type*} (r : Setoid S)
    (f : Group X → S) (hf : ∀ G H, r (f G) (f H) ↔ Nonempty (Iso G H))
    (hs : ∀ s, ∃ G, r (f G) s) :
    groupCount (Nat.card X) = Nat.card (Quotient r) := by
  let g : Classes X → Quotient r := Quotient.map f
    (fun {G H} h => (hf G H).mpr ((orbitRel_iff_iso G H).mp h))
  rw [← card_classes X]
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro c d
    induction c using Quotient.inductionOn with
    | h G =>
      induction d using Quotient.inductionOn with
      | h H =>
        intro h
        change Quotient.mk r (f G) = Quotient.mk r (f H) at h
        exact Quotient.sound ((orbitRel_iff_iso G H).mpr ((hf G H).mp (Quotient.exact h)))
  · intro c
    induction c using Quotient.inductionOn with
    | h s =>
      obtain ⟨G,hG⟩ := hs s
      exact ⟨Quotient.mk _ G, Quotient.sound hG⟩

/-- Labelled group structures equipped with a specified automorphism. -/
abbrev FixedPairs (X : Type*) :=
  {z : Equiv.Perm X × Group X // z.1 • z.2 = z.2}

def fixedPairsEquiv (X : Type*) : FixedPairs X ≃ Classes X × Equiv.Perm X :=
  (Equiv.subtypeProdEquivSigmaSubtype (fun (σ : Equiv.Perm X) (G : Group X) =>
    σ • G = G)).trans (MulAction.sigmaFixedByEquivOrbitsProdGroup (Equiv.Perm X) (Group X))

theorem card_fixedPairs (X : Type*) [Finite X] :
    Nat.card (FixedPairs X) = groupCount (Nat.card X) * (Nat.card X).factorial := by
  rw [Nat.card_congr (fixedPairsEquiv X), Nat.card_prod, card_classes, Nat.card_perm]

theorem card_fixedPairs_fin (m : ℕ) :
    Nat.card (FixedPairs (Fin m)) = groupCount m * m.factorial := by
  simpa using card_fixedPairs (Fin m)

/-- The automorphism type of a group is precisely its stabilizer under relabelling. -/
def autEquivStabilizer (G : Group X) :
    Iso G G ≃ MulAction.stabilizer (Equiv.Perm X) G where
  toFun f := ⟨underlying G G f, relabel_of_iso G G f⟩
  invFun σ := isoOfRelabel G G σ.val σ.property
  left_inv _ := @MulEquiv.toEquiv_injective _ _ G.toMul G.toMul _ _ rfl
  right_inv _ := rfl

/-- Rewrite a labelled fixed pair as a group together with a multiplicative equivalence. -/
def groupsWithAutEquiv (X : Type*) :
    (Σ G : Group X, Iso G G) ≃ FixedPairs X :=
  calc
    _ ≃ Σ G : Group X, MulAction.stabilizer (Equiv.Perm X) G :=
      Equiv.sigmaCongrRight (fun G => autEquivStabilizer G)
    _ ≃ {z : Group X × Equiv.Perm X // z.2 • z.1 = z.1} :=
      (Equiv.subtypeProdEquivSigmaSubtype (fun (G : Group X) (σ : Equiv.Perm X) =>
        σ • G = G)).symm
    _ ≃ FixedPairs X := (Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl

/-- A denominator-free version of Burnside for actual automorphisms. -/
theorem card_groupsWithAut (X : Type*) [Finite X] :
    Nat.card (Σ G : Group X, Iso G G) =
      groupCount (Nat.card X) * (Nat.card X).factorial := by
  rw [Nat.card_congr (groupsWithAutEquiv X), card_fixedPairs]

/-- Conjugating an automorphism and transporting its group relabels the pair. -/
def actPair (σ : Equiv.Perm X) (z : FixedPairs X) : FixedPairs X :=
  ⟨(σ * z.val.1 * σ⁻¹, σ • z.val.2), by
    change (σ * z.val.1 * σ⁻¹) • (σ • z.val.2) = σ • z.val.2
    rw [mul_smul, inv_smul_smul, mul_smul, z.property]⟩

scoped instance pairAction (X : Type*) : MulAction (Equiv.Perm X) (FixedPairs X) where
  smul := actPair
  one_smul z := by
    apply Subtype.ext
    change ((1 : Equiv.Perm X) * z.val.1 * 1⁻¹, (1 : Equiv.Perm X) • z.val.2) = z.val
    simp
  mul_smul σ τ z := by
    apply Subtype.ext
    change (σ * τ * z.val.1 * (σ * τ)⁻¹, (σ * τ) • z.val.2) =
      (σ * (τ * z.val.1 * τ⁻¹) * σ⁻¹, σ • τ • z.val.2)
    simp only [mul_smul, mul_inv_rev, mul_assoc]

theorem relabel_pair_iff (σ : Equiv.Perm X) (z z' : FixedPairs X) :
    σ • z = z' ↔ σ • z.val.2 = z'.val.2 ∧ σ * z.val.1 = z'.val.1 * σ := by
  rw [Subtype.ext_iff]
  change (σ * z.val.1 * σ⁻¹, σ • z.val.2) = (z'.val.1, z'.val.2) ↔ _
  rw [Prod.mk.injEq, mul_inv_eq_iff_eq_mul]
  exact and_comm

/-- Actual group isomorphisms that commute with the two marked automorphisms. -/
abbrev PairIso (z z' : FixedPairs X) :=
  {f : Iso z.val.2 z'.val.2 //
    (underlying z.val.2 z'.val.2 f : Equiv.Perm X) * z.val.1 =
    z'.val.1 * (underlying z.val.2 z'.val.2 f : Equiv.Perm X)}

def pairIsoEquiv (z z' : FixedPairs X) :
    PairIso z z' ≃ {σ : Equiv.Perm X // σ • z = z'} where
  toFun f := ⟨underlying z.val.2 z'.val.2 f.val, (relabel_pair_iff _ z z').mpr
    ⟨relabel_of_iso z.val.2 z'.val.2 f.val, f.property⟩⟩
  invFun σ := ⟨isoOfRelabel z.val.2 z'.val.2 σ.val ((relabel_pair_iff _ z z').mp σ.property).1,
    ((relabel_pair_iff _ z z').mp σ.property).2⟩
  left_inv f := by
    apply Subtype.ext
    exact @MulEquiv.toEquiv_injective _ _ z.val.2.toMul z'.val.2.toMul _ _ rfl
  right_inv _ := rfl

theorem pair_orbit_iff (z z' : FixedPairs X) :
    MulAction.orbitRel (Equiv.Perm X) (FixedPairs X) z z' ↔ Nonempty (PairIso z' z) := by
  rw [(pairIsoEquiv z' z).nonempty_congr]
  exact (nonempty_subtype).symm

theorem pairAut_card_pos [Finite X] (z : FixedPairs X) :
    0 < Nat.card (PairIso z z) := by
  rw [Nat.card_congr (pairIsoEquiv z z)]
  change 0 < Nat.card (MulAction.stabilizer (Equiv.Perm X) z)
  exact Nat.card_pos

/-- Mass of an arbitrary action of a finite group on a finite type. -/
theorem sum_inv_stabilizer (K Z : Type*) [Group K] [MulAction K Z] [Finite K] [Finite Z]
    [Fintype (Quotient (MulAction.orbitRel K Z))] :
    ∑ o : Quotient (MulAction.orbitRel K Z),
      (1 : ℚ) / Nat.card (MulAction.stabilizer K o.out) =
      (Nat.card Z : ℚ) / Nat.card K := by
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits K Z), Nat.card_sigma, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro o _
  apply (div_eq_div_iff ?_ ?_).mpr
  · rw [one_mul, ← Nat.cast_mul, ← Nat.card_prod,
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup K o.out)]
  · exact_mod_cast Nat.card_pos.ne'
  · exact_mod_cast Nat.card_pos.ne'

abbrev PairClasses (X : Type*) :=
  Quotient (MulAction.orbitRel (Equiv.Perm X) (FixedPairs X))

/-- Each isomorphism class of a group with a marked automorphism contributes
the reciprocal of the number of its automorphisms. -/
theorem groupCount_eq_pairMass (X : Type*) [Finite X] [Fintype (PairClasses X)] :
    (groupCount (Nat.card X) : ℚ) =
      ∑ o : PairClasses X, (1 : ℚ) / Nat.card (PairIso o.out o.out) := by
  have ht := sum_inv_stabilizer (Equiv.Perm X) (FixedPairs X)
  calc
    _ = (Nat.card (FixedPairs X) : ℚ) / Nat.card (Equiv.Perm X) := by
      rw [card_fixedPairs, Nat.card_perm, Nat.cast_mul, mul_div_cancel_right₀]
      exact_mod_cast (Nat.factorial_pos (Nat.card X)).ne'
    _ = _ := by
      rw [← ht]
      refine Finset.sum_congr rfl ?_
      intro o _
      rw [Nat.card_congr (pairIsoEquiv o.out o.out)]
      rfl

/-- Groupoid cardinality of groups with a specified automorphism, for any finite carrier. -/
def pairMass (X : Type*) [Finite X] : ℚ :=
  let _ : Fintype (PairClasses X) := Fintype.ofFinite _
  ∑ o : PairClasses X, (1 : ℚ) / Nat.card (PairIso o.out o.out)

theorem pairMass_eq_groupCount (X : Type*) [Finite X] :
    pairMass X = (groupCount (Nat.card X) : ℚ) := by
  let _ : Fintype (PairClasses X) := Fintype.ofFinite _
  exact (groupCount_eq_pairMass X).symm

theorem pairMass_fin (m : ℕ) : pairMass (Fin m) = (groupCount m : ℚ) := by
  rw [pairMass_eq_groupCount, Nat.card_fin]

/-- Any complete list of inequivalent marked groups gives the same mass.
There is no dependence on the choice of representatives by the quotient. -/
theorem groupCount_eq_repMass (X : Type*) [Finite X] {ι : Type*} [Fintype ι]
    (z : ι → FixedPairs X)
    (unique : ∀ i j, Nonempty (PairIso (z i) (z j)) → i = j)
    (exhaustive : ∀ x, ∃ i, Nonempty (PairIso x (z i))) :
    (groupCount (Nat.card X) : ℚ) =
      ∑ i, (1 : ℚ) / Nat.card (PairIso (z i) (z i)) := by
  let _ : Fintype (PairClasses X) := Fintype.ofFinite _
  let f : ι → PairClasses X := fun i => Quotient.mk _ (z i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact unique i j ((pair_orbit_iff (z j) (z i)).mp (Quotient.exact h.symm))
    · intro c
      induction c using Quotient.inductionOn with
      | h x =>
        obtain ⟨i,hi⟩ := exhaustive x
        exact ⟨i, Quotient.sound ((pair_orbit_iff (z i) x).mpr hi)⟩
  rw [groupCount_eq_pairMass X]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ ?_
  intro i
  let o := f i
  change (1 : ℚ) / Nat.card (PairIso (z i) (z i)) =
    1 / Nat.card (PairIso o.out o.out)
  have h : MulAction.orbitRel (Equiv.Perm X) (FixedPairs X) (z i) o.out :=
    Quotient.exact (Quotient.out_eq o).symm
  have e : PairIso (z i) (z i) ≃ PairIso o.out o.out :=
    ((pairIsoEquiv (z i) (z i)).trans
      (MulAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv).trans
        (pairIsoEquiv o.out o.out).symm
  rw [Nat.card_congr e]

#print axioms finiteGroupClasses
#print axioms orbitRel_eq_groupIso
#print axioms card_classes
#print axioms groupCount_of_classification
#print axioms card_fixedPairs_fin
#print axioms card_groupsWithAut
#print axioms pairAut_card_pos
#print axioms pair_orbit_iff
#print axioms groupCount_eq_pairMass
#print axioms pairMass_fin
#print axioms groupCount_eq_repMass

end Porc.GroupCount
