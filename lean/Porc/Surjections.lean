import Porc.Incidence
import Porc.GroupCount
import Porc.LabelledMass
import Porc.Model
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
The thirty commutator maps of §7.5 are surjections. Prescribing the image of
each dual map leaves precisely a choice of coordinates on each target.
We compute the normalized count and the action on the surjections explicitly.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Surjections

open Porc.Incidence Module

abbrev Target (K : Type*) (r : ℕ) := Fin r → K
abbrev BasisChange (K : Type*) [Field K] (r : ℕ) := Target K r ≃ₗ[K] Target K r
abbrev Onto (K : Type*) [Field K] (r : ℕ) :=
  {f : V3 K →ₗ[K] Target K r // Function.Surjective f}

variable {K : Type*} [Field K] {r : ℕ}

/-- The image of the dual of a surjection has dimension the target dimension. -/
def dualImage (f : Onto K r) : DualSpace K r :=
  ⟨LinearMap.range f.val.dualMap, by
    rw [LinearMap.finrank_range_of_inj (LinearMap.dualMap_injective_of_surjective f.property),
      Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]⟩

abbrev Fiber (W : DualSpace K r) := {f : Onto K r // dualImage f = W}

def dualCoordinates (W : DualSpace K r) (f : Fiber W) :
    Dual K (Target K r) ≃ₗ[K] W.val :=
  (LinearEquiv.ofInjective f.val.val.dualMap
    (LinearMap.dualMap_injective_of_surjective f.val.property)).trans
    (LinearEquiv.ofEq _ W.val (congrArg Subtype.val f.property))

theorem dualCoordinates_apply (W : DualSpace K r) (f : Fiber W) (φ : Dual K (Target K r)) :
    (dualCoordinates W f φ).val = f.val.val.dualMap φ := rfl

/-- Realize any chosen system of dual coordinates as the transpose of a
surjection. Evaluation gives a concrete inverse to dualization. -/
theorem exists_dualCoordinates (W : DualSpace K r)
    (e : Dual K (Target K r) ≃ₗ[K] W.val) : ∃ f : Fiber W, dualCoordinates W f = e := by
  let t := W.val.subtype.comp e.toLinearMap
  let f : V3 K →ₗ[K] Target K r :=
    (evalEquiv K (Target K r)).symm.toLinearMap.comp (t.dualMap.comp (Dual.eval K (V3 K)))
  have hf : f.dualMap = t := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    exact apply_evalEquiv_symm_apply K _ φ (t.dualMap (Dual.eval K _ x))
  have hs : Function.Surjective f := by
    rw [← LinearMap.dualMap_injective_iff, hf]
    exact W.val.injective_subtype.comp e.injective
  have hr : dualImage (⟨f,hs⟩ : Onto K r) = W := by
    apply Subtype.ext
    change LinearMap.range f.dualMap = W.val
    rw [hf, show t = _ from rfl, LinearMap.range_comp_of_range_eq_top _ e.range,
      Submodule.range_subtype]
  refine ⟨⟨⟨f,hs⟩,hr⟩, LinearEquiv.ext fun φ => Subtype.ext ?_⟩
  exact DFunLike.congr_fun hf φ

def fiberCoordinates (W : DualSpace K r) :
    Fiber W ≃ (Dual K (Target K r) ≃ₗ[K] W.val) := by
  refine Equiv.ofBijective (dualCoordinates W) ⟨?_, exists_dualCoordinates W⟩
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  apply (dualMap_dualMap_eq_iff K (V3 K)).mp
  apply congrArg LinearMap.dualMap
  exact LinearMap.ext fun φ => congrArg Subtype.val (DFunLike.congr_fun h φ)

/-- A fiber is in bijection with the general linear group of the target.
This uses a choice of one isomorphism to the prescribed image. -/
def fiberEquiv (W : DualSpace K r) : Fiber W ≃ BasisChange K r := by
  let d := dotProductEquiv K (Fin r)
  letI : Module.Free K ↥W.val := Module.Free.of_divisionRing K ↥W.val
  let b : Target K r ≃ₗ[K] W.val := LinearEquiv.ofFinrankEq (R := K) (Target K r) ↥W.val (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin, W.property])
  refine (fiberCoordinates W).trans {
    toFun := fun e => (d.trans e).trans b.symm
    invFun := fun a => (d.symm.trans a).trans b
    left_inv := fun e => LinearEquiv.ext fun φ => by simp
    right_inv := fun a => LinearEquiv.ext fun x => by simp }

def matrixEquiv (K : Type*) [Field K] (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) K ≃ BasisChange K r :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Target K r))).toEquiv

theorem card_fiber (W : DualSpace K r) :
    Nat.card (Fiber W) = Nat.card (Matrix.GeneralLinearGroup (Fin r) K) :=
  Nat.card_congr ((fiberEquiv W).trans (matrixEquiv K r).symm)

def ontoEquiv (K : Type*) [Field K] (r : ℕ) :
    Onto K r ≃ DualSpace K r × BasisChange K r :=
  (Equiv.sigmaFiberEquiv dualImage).symm.trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaEquivProd _ _))

theorem ontoEquiv_fst (f : Onto K r) : (ontoEquiv K r f).1 = dualImage f := rfl

abbrev Index := Fin 15 ⊕ Fin 15
abbrev dim : Index → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
abbrev Families (K : Type*) [Field K] := ∀ i : Index, Onto K (dim i)
abbrev Targets (K : Type*) [Field K] := ∀ i : Index, BasisChange K (dim i)

def images (s : Families K) : Spaces K :=
  (fun i => dualImage (s (.inl i)), fun j => dualImage (s (.inr j)))

def familyEquiv (K : Type*) [Field K] : Families K ≃ Spaces K × Targets K :=
  (Equiv.piCongrRight (fun i : Index => ontoEquiv K (dim i))).trans <|
  Equiv.trans {
    toFun := fun s => (fun i => (s i).1, fun i => (s i).2)
    invFun := fun s i => (s.1 i, s.2 i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  (Equiv.prodCongr (Equiv.sumPiEquivProdPi (fun i : Index => DualSpace K (dim i)))
    (Equiv.refl (Targets K)))

theorem familyEquiv_fst (s : Families K) : (familyEquiv K s).1 = images s := rfl

abbrev incidence (x : Spaces K) (i j : Fin 15) : Prop :=
  finrank K ((x.1 i).val ⊓ (x.2 j).val : Submodule K (Dual K (V3 K))) = 1

abbrev Tested (K : Type*) [Field K] := {s : Families K // Tests (incidence (images s))}

set_option maxHeartbeats 800000 in
/-- The image projection is a product with all target changes of basis,
including after imposing the incidence and nonincidence tests. -/
def testedEquiv (K : Type*) [Field K] : Tested K ≃ SpaceConfigurations K × Targets K :=
  ((familyEquiv K).subtypeEquiv (p := fun s => Tests (incidence (images s)))
    (q := fun x => Tests (incidence x.1)) (by intro s; rw [familyEquiv_fst])).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := Spaces K) (β := Targets K)
        (p := fun x => Tests (incidence x)))

theorem testedEquiv_fst (s : Tested K) : (testedEquiv K s).1.val = images s.val :=
  familyEquiv_fst s.val

theorem card_targets (K : Type*) [Field K] :
    Nat.card (Targets K) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 1) K)^15 *
        Nat.card (Matrix.GeneralLinearGroup (Fin 2) K)^15 := by
  rw [Nat.card_congr (Equiv.sumPiEquivProdPi (fun i : Index => BasisChange K (dim i)))]
  change Nat.card ((Fin 15 → BasisChange K 1) × (Fin 15 → BasisChange K 2)) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin,
    Nat.card_congr (matrixEquiv K 1), Nat.card_congr (matrixEquiv K 2)]

theorem card_tested (K : Type*) [Field K] :
    Nat.card (Tested K) = Nat.card (SpaceConfigurations K) *
      (Nat.card (Matrix.GeneralLinearGroup (Fin 1) K)^15 *
        Nat.card (Matrix.GeneralLinearGroup (Fin 2) K)^15) := by
  rw [Nat.card_congr (testedEquiv K), Nat.card_prod, card_targets]

#print axioms Porc.Surjections.card_fiber
#print axioms Porc.Surjections.card_tested

/-- The weight-preserving changes of coordinates on the three sorts of
summands. The middle factor acts on the thirty one-dimensional generators. -/
abbrev Changes (K : Type*) [Field K] := Change K × (Index → Kˣ) × Targets K

theorem card_changes (K : Type*) [Field K] [Fintype K] :
    Nat.card (Changes K) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) * (Fintype.card K - 1)^30 *
        Nat.card (Targets K) := by
  have hi : Nat.card Index = 30 := by rw [Nat.card_sum, Nat.card_fin]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, hi, Nat.card_units,
    Nat.card_eq_fintype_card (α := K), Nat.card_congr (matrixEquiv K 3), mul_assoc]

theorem tested_mass (K : Type*) [Field K] [Fintype K] :
    (Nat.card (Tested K) : ℚ) / Nat.card (Changes K) =
      (Nat.card (SpaceConfigurations K) : ℚ) /
        ((Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) : ℚ) * ((Fintype.card K : ℚ) - 1)^30) := by
  have ht : (Nat.card (Targets K) : ℚ) ≠ 0 := by
    rw [card_targets]
    exact Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero 15 Nat.card_pos.ne')
      (pow_ne_zero 15 Nat.card_pos.ne'))
  rw [Nat.card_congr (testedEquiv K), Nat.card_prod, card_changes, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub Fintype.one_lt_card.le,
    Nat.cast_one]

theorem tested_mass_cubic (K : Type*) [Field K] [Fintype K] :
    (Nat.card (Tested K) : ℚ) / Nat.card (Changes K) =
      (Nat.card {z : K // z^3 = 2} : ℚ) / ((Fintype.card K : ℚ) - 1)^31 :=
  (tested_mass K).trans (spaceConfigurations_mass K)

#print axioms Porc.Surjections.tested_mass_cubic

/-- Change coordinates in one summand of the commutator map. -/
def transform (g : Change K) (u : Kˣ) (h : BasisChange K r) (f : Onto K r) : Onto K r :=
  let k := h.trans (LinearEquiv.smulOfUnit u⁻¹)
  ⟨k.toLinearMap.comp (f.val.comp g.symm.toLinearMap),
    k.surjective.comp (f.property.comp g.symm.surjective)⟩

theorem transform_apply (g : Change K) (u : Kˣ) (h : BasisChange K r) (f : Onto K r)
    (x : V3 K) :
    (transform g u h f).val x = (↑u⁻¹ : K) • h (f.val (g.symm x)) := rfl

theorem dualImage_transform (g : Change K) (u : Kˣ) (h : BasisChange K r) (f : Onto K r) :
    (dualImage (transform g u h f)).val =
      (dualImage f).val.map g.symm.dualMap.toLinearMap := by
  let k := h.trans (LinearEquiv.smulOfUnit u⁻¹)
  change LinearMap.range ((g.symm.dualMap.toLinearMap.comp f.val.dualMap).comp
            k.dualMap.toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _ k.dualMap.range, LinearMap.range_comp]
  rfl

def transformAll (a : Changes K) (s : Families K) : Families K :=
  fun i => transform a.1 (a.2.1 i) (a.2.2 i) (s i)

theorem finrank_pair_transform {r' : ℕ} (g : Change K) (u v : Kˣ)
    (h : BasisChange K r) (k : BasisChange K r') (f : Onto K r) (t : Onto K r') :
    finrank K ((dualImage (transform g u h f)).val ⊓ (dualImage (transform g v k t)).val :
      Submodule K (Dual K (V3 K))) =
    finrank K ((dualImage f).val ⊓ (dualImage t).val : Submodule K (Dual K (V3 K))) := by
  rw [dualImage_transform, dualImage_transform,
    ← Submodule.map_inf _ g.symm.dualMap.injective, LinearEquiv.finrank_map_eq]

theorem incidence_transformAll (a : Changes K) (s : Families K) :
    incidence (images (transformAll a s)) = incidence (images s) := by
  funext i j
  exact congrArg (fun n : ℕ => n = 1) (finrank_pair_transform a.1
    (a.2.1 (.inl i)) (a.2.1 (.inr j)) (a.2.2 (.inl i)) (a.2.2 (.inr j))
    (s (.inl i)) (s (.inr j)))

def act (a : Changes K) (s : Tested K) : Tested K :=
  ⟨transformAll a s.val, by rw [incidence_transformAll]; exact s.property⟩

instance : MulAction (Changes K) (Tested K) where
  smul := act
  one_smul s := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (transform 1 1 1 (s.val i)).val x = _
    rw [transform_apply]
    simp
    rfl
  mul_smul a b s := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (transform (a.1 * b.1) (a.2.1 i * b.2.1 i) (a.2.2 i * b.2.2 i) (s.val i)).val x =
      (transform a.1 (a.2.1 i) (a.2.2 i)
        (transform b.1 (b.2.1 i) (b.2.2 i) (s.val i))).val x
    rw [transform_apply, transform_apply, transform_apply, LinearEquiv.mul_apply,
      map_smul, smul_smul, mul_inv_rev, Units.val_mul, mul_comm]
    rfl

/-- The exact compatibility equation for the three maps induced on the
generators and the commutator subgroup, in the notation of the model law. -/
theorem smul_eq_iff (a : Changes K) (s t : Tested K) :
    a • s = t ↔ ∀ i x, (a.2.1 i : K) • (t.val i).val (a.1 x) = a.2.2 i ((s.val i).val x) := by
  constructor
  · rintro rfl i x
    change (a.2.1 i : K) • (transform _ _ _ _).val _ = _
    rw [transform_apply, LinearEquiv.symm_apply_apply, smul_smul, Units.mul_inv, one_smul]
  · intro h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (transform a.1 (a.2.1 i) (a.2.2 i) (s.val i)).val x = _
    rw [transform_apply, ← h, LinearEquiv.apply_symm_apply, smul_smul, Units.inv_mul, one_smul]

#print axioms Porc.Surjections.smul_eq_iff

instance finiteTested [Finite K] : Finite (Tested K) := by
  have ho (r : ℕ) : Finite (Onto K r) := by
    apply Finite.of_injective (fun f : Onto K r => (f.val : V3 K → Target K r))
    exact fun _ _ h => Subtype.ext (LinearMap.ext fun x => congrFun h x)
  have : ∀ i : Index, Finite (Onto K (dim i)) := fun i => ho (dim i)
  exact Subtype.finite

instance finiteChanges [Finite K] : Finite (Changes K) := by
  have hb (r : ℕ) : Finite (BasisChange K r) := by
    apply Finite.of_injective (fun a : BasisChange K r => (a : Target K r → Target K r))
    exact fun _ _ h => LinearEquiv.ext fun x => congrFun h x
  have : Finite (Change K) := hb 3
  have : ∀ i : Index, Finite (BasisChange K (dim i)) := fun i => hb (dim i)
  exact inferInstanceAs (Finite (Change K × (Index → Kˣ) × Targets K))

abbrev Compatible (s t : Tested K) := {a : Changes K //
  ∀ i x, (a.2.1 i : K) • (t.val i).val (a.1 x) = a.2.2 i ((s.val i).val x)}

def stabilizerEquiv (s : Tested K) :
    MulAction.stabilizer (Changes K) s ≃ Compatible s s :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun a => smul_eq_iff a s s)

theorem orbit_iff (s t : Tested K) :
    MulAction.orbitRel (Changes K) (Tested K) t s ↔ Nonempty (Compatible s t) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨⟨a, (smul_eq_iff a s t).mp h⟩⟩
  · rintro ⟨⟨a,h⟩⟩
    exact ⟨a, (smul_eq_iff a s t).mpr h⟩

abbrev Classes (K : Type*) [Field K] := Quotient (MulAction.orbitRel (Changes K) (Tested K))

/-- The orbit sum uses the full compatibility stabilizer. No freeness
assumption on the action is made. -/
theorem classes_mass (K : Type*) [Field K] [Fintype K] [Fintype (Classes K)] :
    ∑ o : Classes K, (1 : ℚ) / Nat.card (Compatible o.out o.out) =
      (Nat.card (SpaceConfigurations K) : ℚ) /
        ((Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) : ℚ) * ((Fintype.card K : ℚ) - 1)^30) := by
  rw [← tested_mass, ← Porc.GroupCount.sum_inv_stabilizer (Changes K) (Tested K)]
  exact Finset.sum_congr rfl fun o _ => by rw [Nat.card_congr (stabilizerEquiv o.out)]

#print axioms Porc.Surjections.orbit_iff
#print axioms Porc.Surjections.classes_mass

/-! The marked model corresponding to each orbit. -/

open Porc.Weights

abbrev Labels (K : Type*) [Field K] :=
  {L : Slot Alphabet → Kˣ // ExactTable L ∧ L base = 1}

def xWeight (L : Labels K) : Kˣ := L.val Kind.x.slot

def yWeight (L : Labels K) (i : Index) : Kˣ := L.val (Kind.y i).slot

theorem weight_injective (L : Labels K) :
    Function.Injective (fun t : Kind Index => (L.val t.slot : K)) :=
  fun _ _ h => L.property.1.kind_injective (Units.ext h)

theorem xyWeight (L : Labels K) (i : Index) :
    (xWeight L : K) * (yWeight L i : K) = (L.val (Kind.z i).slot : K) :=
  congrArg Units.val (L.property.1.central_label L.property.2 i).symm

def maps (s : Tested K) (i : Index) : V3 K →ₗ[K] Target K (dim i) := (s.val i).val

theorem maps_surjective (s : Tested K) (i : Index) : Function.Surjective (maps s i) :=
  (s.val i).property

theorem model_card (s : Tested K) : Nat.card (Model (maps s)) = Nat.card K ^ 78 := by
  rw [Model.card_eq_pow]
  refine congrArg (fun n : ℕ => Nat.card K ^ n) ?_
  simp [Index, dim, V3, Target, Fintype.sum_sum_type, finrank_fintype_fun_eq_card]

def marked (L : Labels K) (s : Tested K) : MulAut (Model (maps s)) :=
  Model.diag (maps s) (xWeight L) (yWeight L)

abbrev MarkedIso (L : Labels K) (s t : Tested K) :=
  {e : Model (maps s) ≃* Model (maps t) // ∀ a, e (marked L s a) = marked L t (e a)}

/-- At a fixed prime each class of marked models contributes the reciprocal
of its own equivariant automorphism count. We count the labels as ordered
data. -/
def modelMass (p : ℕ) : ℚ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite (Labels (ZMod p))
    letI := Fintype.ofFinite (Classes (ZMod p))
    ∑ L : Labels (ZMod p), ∑ o : Classes (ZMod p),
      (1 : ℚ) / Nat.card (MarkedIso L o.out o.out)
  else 0

#print axioms Porc.Surjections.model_card

theorem separated (L : Labels K) : Model.Separated (xWeight L) (yWeight L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (weight_injective L).ne (show Kind.x ≠ Kind.y i by simp)
  · intro i j h
    exact (weight_injective L).ne (show Kind.y i ≠ Kind.y j by simpa using h)
  · intro i
    rw [xyWeight]
    exact (weight_injective L).ne (show Kind.z i ≠ Kind.x by simp)
  · intro i j
    rw [xyWeight]
    exact (weight_injective L).ne (show Kind.z i ≠ Kind.y j by simp)

section Prime

variable {p : ℕ} [Fact p.Prime]

def isoEquiv (L : Labels (ZMod p)) (s t : Tested (ZMod p)) :
    Compatible s t ≃ MarkedIso L s t :=
  Model.isoEquiv (maps s) (maps t) (xWeight L) (yWeight L)
    (Model.primeScalars p) (separated L) (maps_surjective s)

/-- At fixed normalized labels the orbit relation coincides with existence
of an isomorphism commuting with the marked automorphisms. -/
theorem orbit_iff_iso (L : Labels (ZMod p)) (s t : Tested (ZMod p)) :
    MulAction.orbitRel (Changes (ZMod p)) (Tested (ZMod p)) t s ↔
      Nonempty (MarkedIso L s t) :=
  (orbit_iff s t).trans (isoEquiv L s t).nonempty_congr

def automorphismEquiv (L : Labels (ZMod p)) (s : Tested (ZMod p)) :
    MulAction.stabilizer (Changes (ZMod p)) s ≃ MarkedIso L s s :=
  (stabilizerEquiv s).trans (isoEquiv L s s)

theorem marked_mass [Fintype (Classes (ZMod p))] (L : Labels (ZMod p)) :
    ∑ o : Classes (ZMod p), (1 : ℚ) / Nat.card (MarkedIso L o.out o.out) = frameMass p := by
  rw [frameMass_spec (Fact.out : p.Prime)]
  have h := (classes_mass (ZMod p)).trans (spaceConfigurations_mass (ZMod p))
  rw [ZMod.card] at h
  unfold rootCount
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun o _ => by rw [Nat.card_congr (isoEquiv L o.out o.out)]

end Prime

theorem modelMass_eq (p : ℕ) : modelMass p = labelledMass p := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    unfold modelMass labelledMass
    rw [dite_eq_left hp]
    let _ := Fintype.ofFinite (Labels (ZMod p))
    let _ := Fintype.ofFinite (Classes (ZMod p))
    change (∑ L : Labels (ZMod p), ∑ o : Classes (ZMod p),
      (1 : ℚ) / Nat.card (MarkedIso L o.out o.out)) =
      (Nat.card (Labels (ZMod p)) : ℚ) * frameMass p
    simp_rw [marked_mass]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · simp [modelMass, labelledMass, frameMass, hp]

theorem modelMass_formula {p : ℕ} (hp : p.Prime) :
    modelMass p = labelCount Alphabet p / ((p : ℚ)-1)^31 * rootCount p :=
  (modelMass_eq p).trans (labelledMass_formula hp)

theorem modelMass_obstruction : ¬ Admissible modelMass := by
  rw [show modelMass = labelledMass from funext modelMass_eq]
  exact labelled_obstruction

#print axioms Porc.Surjections.orbit_iff_iso
#print axioms Porc.Surjections.automorphismEquiv
#print axioms Porc.Surjections.marked_mass
#print axioms Porc.Surjections.modelMass_formula
#print axioms Porc.Surjections.modelMass_obstruction

end Porc.Surjections

