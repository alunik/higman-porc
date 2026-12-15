import Porc.ExactMass
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
Vector kernels with diagonal action. Coordinate pairs classify extensions with
fixed endpoints, and their shears also separate into coordinates. On the
kernel of the split top the coordinate classes are independent at each weight.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Cocycle

variable {G ι k : Type*} [Group G] [Field k] {g : MulAut G} {b : ι → kˣ}

/-- The action on the kernel with one weight per coordinate. -/
def diagonal (b : ι → kˣ) : (ι → k) ≃+ (ι → k) :=
  AddEquiv.piCongrRight fun i => scalar (b i)

@[simp] theorem diagonal_apply (b : ι → kˣ) (v : ι → k) (i : ι) :
    diagonal b v i = (b i : k) * v i := rfl

abbrev VectorPair (g : MulAut G) (b : ι → kˣ) := Pair g (diagonal b)

private def evalCoord (i : ι) : (ι → k) →+ k where
  toFun v := v i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Push out along one coordinate, leaving the marked quotient unchanged. -/
def coordPair (c : VectorPair g b) (i : ι) : ScalarPair g (b i) :=
  c.mapKernel (evalCoord i) (fun _ => rfl)

@[simp] theorem coordPair_z (c : VectorPair g b) (i : ι) (x y : G) :
    (coordPair c i).z x y = c.z x y i := rfl

@[simp] theorem coordPair_t (c : VectorPair g b) (i : ι) (x : G) :
    (coordPair c i).t x = c.t x i := rfl

/-- Assemble one scalar pair at every coordinate. -/
def pairEquivCoordinates (g : MulAut G) (b : ι → kˣ) :
    VectorPair g b ≃ ((i : ι) → ScalarPair g (b i)) where
  toFun := coordPair
  invFun f := {
    z := fun x y i => (f i).z x y
    t := fun x i => (f i).t x
    z_one_left := fun x => funext fun i => (f i).z_one_left x
    z_one_right := fun x => funext fun i => (f i).z_one_right x
    t_one := funext fun i => (f i).t_one
    cocycle := fun x y w => funext fun i => (f i).cocycle x y w
    lift_eq := fun x y => funext fun i => (f i).lift_eq x y }
  left_inv _ := rfl
  right_inv _ := rfl

def vectorClass (c : VectorPair g b) : (i : ι) → H g (b i) :=
  fun i => classOf (coordPair c i)

theorem vectorClass_surjective (g : MulAut G) (b : ι → kˣ) :
    Function.Surjective (vectorClass (g := g) (b := b)) := by
  intro v
  choose f hf using fun i => class_surjective g (b i) (v i)
  exact ⟨(pairEquivCoordinates g b).symm f, funext hf⟩

private def changeEquivCoordinates (c d : VectorPair g b) :
    {r : G → ι → k // Pair.IsChange c d r} ≃
      ((i : ι) → {r : G → k // Pair.IsChange (coordPair c i) (coordPair d i) r}) where
  toFun r i := ⟨fun x => r.val x i, congrFun r.property.1 i,
    fun x y => congrFun (r.property.2.1 x y) i,
    fun x => congrFun (r.property.2.2 x) i⟩
  invFun r := ⟨fun x i => (r i).val x, funext fun i => (r i).property.1,
    fun x y => funext fun i => (r i).property.2.1 x y,
    fun x => funext fun i => (r i).property.2.2 x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Isomorphisms preserving both endpoints are independent coordinate shifts. -/
def isoEquivCoordinates (c d : VectorPair g b) :
    Pair.Iso c d ≃ ((i : ι) → Pair.Iso (coordPair c i) (coordPair d i)) :=
  (Pair.isoEquivChange c d).trans <| (changeEquivCoordinates c d).trans <|
    Equiv.piCongrRight fun _ => (Pair.isoEquivChange _ _).symm

theorem vectorClass_eq_iff_iso (c d : VectorPair g b) :
    vectorClass d = vectorClass c ↔ Nonempty (Pair.Iso c d) := by
  constructor
  · intro h
    have he (i : ι) : Nonempty (Pair.Iso (coordPair c i) (coordPair d i)) :=
      (class_eq_iff_iso _ _).mp (congrFun h i)
    exact ⟨(isoEquivCoordinates c d).symm fun i => Classical.choice (he i)⟩
  · rintro ⟨e⟩
    exact funext fun i => (class_eq_iff_iso _ _).mpr ⟨isoEquivCoordinates c d e i⟩

theorem card_auto_vector {p : ℕ} [Fact p.Prime] [Finite G] [Fintype ι]
    {b : ι → (ZMod p)ˣ} (c : VectorPair g b) :
    Nat.card (Pair.Iso c c) = p ^ ∑ i, Top.e p g (b i) := by
  rw [Nat.card_congr (isoEquivCoordinates c c), Nat.card_pi]
  simp only [card_auto_zmod, Finset.prod_pow_eq_pow_sum]

/-- Restrict a family of classes to the coordinates of one weight. -/
def weightClass (v : (i : ι) → H g (b i)) (a : kˣ) (i : {i // b i = a}) : H g a :=
  cast (congrArg (fun w : kˣ => H g w) i.property) (v i.val)

private def weightPair (c : VectorPair g b) (a : kˣ) (i : {i // b i = a}) :
    ScalarPair g a :=
  c.mapKernel (evalCoord i.val) (by
    intro u
    change (b i.val : k) * u i.val = (a : k) * u i.val
    rw [i.property])

private theorem weightClass_eq (c : VectorPair g b) (a : kˣ) (i : {i // b i = a}) :
    weightClass (vectorClass c) a i = classOf (weightPair c a i) := by
  obtain ⟨i, rfl⟩ := i
  rfl

section Functionals

variable [Fintype ι] [DecidableEq k]

/-- The functional with coefficients r on the coordinates at a, zero elsewhere. -/
def weightFunctional (b : ι → kˣ) (a : kˣ) (r : {i // b i = a} → k) :
    (ι → k) →+ k where
  toFun u := ∑ i, r i * u i.val
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem weightFunctional_comm (b : ι → kˣ) (a : kˣ) (r : {i // b i = a} → k)
    (u : ι → k) :
    weightFunctional b a r (diagonal b u) = scalar a (weightFunctional b a r u) := by
  change ∑ i, r i * ((b i.val : k) * u i.val) = (a : k) * ∑ i, r i * u i.val
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [i.property, mul_left_comm]

private theorem weightFunctional_single (b : ι → kˣ) (a : kˣ) (r : {i // b i = a} → k)
    (i : {i // b i = a}) [DecidableEq ι] :
    weightFunctional b a r (Pi.single i.val 1) = r i := by
  change ∑ j, r j * (Pi.single i.val (1 : k) : ι → k) j.val = r i
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [Pi.single_eq_of_ne (show j.val ≠ i.val from fun h => hj (Subtype.ext h)), mul_zero]

private def zEval (g : MulAut G) (a : kˣ) (x y : G) : Marked g a →ₗ[k] k where
  toFun m := m.val.1.val x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tEval (g : MulAut G) (a : kˣ) (x : G) : Marked g a →ₗ[k] k where
  toFun m := m.val.2.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pushout by a linear functional forms the same linear combination of
coordinate classes in the marked cohomology space. -/
theorem classOf_weightFunctional (c : VectorPair g b) (a : kˣ)
    (r : {i // b i = a} → k) :
    classOf (c.mapKernel (weightFunctional b a r) (weightFunctional_comm b a r)) =
      ∑ i, r i • weightClass (vectorClass c) a i := by
  simp only [weightClass_eq, classOf, ← map_smul, ← map_sum]
  apply congrArg (LinearMap.range (changes g a)).mkQ
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext x y
    change (∑ i, r i * c.z x y i.val) =
      zEval g a x y (∑ i, r i • (markedEquiv g a).symm (weightPair c a i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
  · apply Subtype.ext
    funext x
    change (∑ i, r i * c.t x i.val) =
      tEval g a x (∑ i, r i • (markedEquiv g a).symm (weightPair c a i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

end Functionals

section PrimeField

variable [Fintype ι] {p : ℕ} [Fact p.Prime] {b : ι → (ZMod p)ˣ}

/-- Every equivariant functional on a diagonal prime-field module has
coefficients supported on its target weight. -/
theorem exists_weightFunctional (a : (ZMod p)ˣ) (l : (ι → ZMod p) →+ ZMod p)
    (hl : ∀ u, l (diagonal b u) = scalar a (l u)) :
    ∃ r, weightFunctional b a r = l := by
  classical
  let e (i : ι) : ι → ZMod p := Pi.single i 1
  have he (i : ι) : diagonal b (e i) = (b i : ZMod p) • e i := by
    funext j
    by_cases h : j = i
    · subst j
      rfl
    · simp [e, Pi.single_eq_of_ne h]
  have hz (i : ι) (hne : b i ≠ a) : l (e i) = 0 := by
    have hi := hl (e i)
    rw [he, ZMod.map_smul, smul_eq_mul, scalar_apply] at hi
    have hne' : (b i : ZMod p) - (a : ZMod p) ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (Units.ext h)
    exact (mul_eq_zero.mp (by rw [sub_mul, hi, sub_self] :
      ((b i : ZMod p) - (a : ZMod p)) * l (e i) = 0)).resolve_left hne'
  refine ⟨fun i => l (e i.val), AddMonoidHom.ext fun u => ?_⟩
  calc
    _ = ∑ i, l (e i) * u i := by
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective
        (fun i : {i // b i = a} => l (e i.val) * u i.val) _ ?_ (fun _ => rfl)
      intro i hi
      rw [hz i (fun h => hi ⟨⟨i, h⟩, rfl⟩), zero_mul]
    _ = l (∑ i, u i • e i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ZMod.map_smul, smul_eq_mul, mul_comm]
    _ = l u := congrArg l (pi_eq_sum_univ' u).symm

/-- The whole vector kernel lies in the kernel of the split top exactly
when its coordinate classes are linearly independent within each weight. -/
theorem vector_ker_le_D_iff (c : VectorPair g b) :
    c.proj.ker ≤ Top.D p c.lift ↔
      ∀ a : (ZMod p)ˣ, LinearIndependent (ZMod p) (weightClass (vectorClass c) a) := by
  classical
  rw [ker_le_D_iff]
  constructor
  · intro h a
    apply Fintype.linearIndependent_iff.mpr
    intro r hr i
    have hzero := h a (weightFunctional b a r) (weightFunctional_comm b a r)
      ((classOf_weightFunctional c a r).trans hr)
    rw [← weightFunctional_single b a r i, hzero]
    rfl
  · intro h a l hl hzero
    obtain ⟨r, rfl⟩ := exists_weightFunctional a l hl
    rw [classOf_weightFunctional] at hzero
    have hr := Fintype.linearIndependent_iff.mp (h a) r hzero
    ext u
    simp [weightFunctional, hr]

end PrimeField

/-- The map to each scalar extension keeps the whole quotient coordinate. -/
def coordHom (c : VectorPair g b) (i : ι) : c.Total →* (coordPair c i).Total where
  toFun v := ⟨v.base, v.fiber i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordHom_surjective (c : VectorPair g b) (i : ι) :
    Function.Surjective (coordHom c i) :=
  fun v => ⟨⟨v.base, fun _ => v.fiber⟩, rfl⟩

private theorem total_ext_coords (c : VectorPair g b) {v w : c.Total}
    (hv : c.proj v = c.proj w) (h : ∀ i, coordHom c i v = coordHom c i w) : v = w :=
  Pair.Total.ext hv (funext fun i => congrArg Pair.Total.fiber (h i))

section Lifting

variable {p : ℕ} [Fact p.Prime] {b : ι → (ZMod p)ˣ}

theorem vector_mem_Z_iff (c : VectorPair g b) (a : (ZMod p)ˣ) (v : c.Total) :
    v ∈ Top.Z p c.lift a ↔ c.proj v ∈ Top.Z p g a ∧
      ∀ i, coordHom c i v ∈ Top.Z p (coordPair c i).lift a := by
  constructor
  · intro hv
    exact ⟨Top.map_Z_le p a (f := c.proj) c.seq.rightHom_surjective
      (fun _ => rfl) ⟨v,hv,rfl⟩, fun i =>
        Top.map_Z_le p a (coordHom_surjective c i) (fun _ => rfl) ⟨v,hv,rfl⟩⟩
  · rintro ⟨hx, hi⟩
    obtain ⟨hxc,hxp,hxa⟩ := (Top.mem_Z p g a).mp hx
    have h (i : ι) := (Top.mem_Z _ _ _).mp (hi i)
    apply (Top.mem_Z _ _ _).mpr
    refine ⟨Subgroup.mem_center_iff.mpr ?_, ?_, ?_⟩
    · intro w
      apply total_ext_coords c
      · rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hxc]
      · intro i
        rw [map_mul, map_mul, Subgroup.mem_center_iff.mp (h i).1]
    · apply total_ext_coords c
      · rw [map_pow, map_one, hxp]
      · intro i
        rw [map_pow, map_one, (h i).2.1]
    · apply total_ext_coords c
      · rw [map_pow]
        exact hxa
      · intro i
        rw [map_pow]
        exact (h i).2.2

/-- An element of the base admits a central lift of a given weight if and
only if it has that weight and it lifts in every coordinate extension. -/
theorem vector_map_Z (c : VectorPair g b) (a : (ZMod p)ˣ) :
    (Top.Z p c.lift a).map c.proj = Top.Z p g a ⊓
      ⨅ i, (Top.Z p (coordPair c i).lift a).map (coordPair c i).proj := by
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_iInf]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hx, hh⟩ := (vector_mem_Z_iff c a v).mp hv
    exact ⟨hx, fun i => ⟨coordHom c i v, hh i, rfl⟩⟩
  · rintro ⟨hx,hh⟩
    choose w hw hwx using fun i => Subgroup.mem_map.mp (hh i)
    let v : c.Total := ⟨x, fun i => (w i).fiber⟩
    refine ⟨v, (vector_mem_Z_iff c a v).mpr ⟨hx,fun i => ?_⟩,rfl⟩
    rw [show coordHom c i v = w i from Pair.Total.ext (hwx i).symm rfl]
    exact hw i

/-- Once the coordinate classes are independent, the possible extra
central kernel is the simultaneous liftable subgroup in the base. -/
theorem vector_map_C (c : VectorPair g b) (a : (ZMod p)ˣ)
    (hk : c.proj.ker ≤ Top.D p c.lift) :
    (Top.C p c.lift a).map c.proj = Top.C p g a ⊓
      ⨅ i, (Top.Z p (coordPair c i).lift a).map (coordPair c i).proj := by
  rw [Top.map_C_eq a (f := c.proj) (g' := g) c.seq.rightHom_surjective (fun _ => rfl) hk,
    vector_map_Z, ← inf_assoc, inf_eq_left.mpr (Top.C_le_Z p g a)]

/-- Every vector in the kernel is a product of elements in the prescribed
central weight spaces, by decomposition into its standard coordinates. -/
theorem vector_ker_le_iSup_Z_inf [Fintype ι] {Ω : Type*} (c : VectorPair g b)
    (w : Ω → (ZMod p)ˣ) (hb : ∀ i, b i ∈ Set.range w) :
    c.proj.ker ≤ ⨆ j, Top.Z p c.lift (w j) ⊓ c.proj.ker := by
  classical
  let M := (⨆ j, Top.Z p c.lift (w j) ⊓ c.proj.ker).comap c.incl
  have hs (i : ι) (z : ZMod p) :
      Multiplicative.ofAdd (z • (Pi.single i 1 : ι → ZMod p)) ∈ M := by
    obtain ⟨j, hj⟩ := hb i
    let u : ι → ZMod p := z • Pi.single i 1
    change c.incl (.ofAdd u) ∈ ⨆ j, Top.Z p c.lift (w j) ⊓ c.proj.ker
    apply (le_iSup (fun j => Top.Z p c.lift (w j) ⊓ c.proj.ker) j :
        Top.Z p c.lift (w j) ⊓ c.proj.ker ≤ _)
    refine ⟨?_, rfl⟩
    change c.incl (.ofAdd u) ∈ Top.Z p c.lift (w j)
    rw [hj, Top.mem_Z]
    refine ⟨Subgroup.mem_center_iff.mpr (fun v => (c.central _ v).symm), ?_, ?_⟩
    · have hu : p • u = 0 := by
        funext t
        simp [nsmul_eq_mul]
      rw [← map_pow, ← ofAdd_nsmul, hu, ofAdd_zero, map_one]
    · have hu : diagonal b u = (b i : ZMod p).val • u := by
        funext t
        by_cases ht : t = i
        · subst t
          simp [nsmul_eq_mul]
        · simp [u, Pi.single_eq_of_ne ht]
      rw [c.lift_incl, ← map_pow, ← ofAdd_nsmul, hu]
  intro v hv
  have he : v = c.incl (.ofAdd v.fiber) := Pair.Total.ext hv rfl
  have hm : Multiplicative.ofAdd v.fiber ∈ M := by
    rw [pi_eq_sum_univ' v.fiber, ofAdd_sum]
    exact M.prod_mem fun i _ => hs i (v.fiber i)
  rw [he]
  exact hm

/-- The intrinsic kernel condition consists of independence and the absence
of any additional simultaneous lift at each prescribed weight. -/
theorem vector_ker_eq_iSup_iff [Fintype ι] {Ω : Type*} (c : VectorPair g b)
    (w : Ω → (ZMod p)ˣ) (hb : ∀ i, b i ∈ Set.range w) :
    c.proj.ker = ⨆ j, Top.C p c.lift (w j) ↔
      (∀ a : (ZMod p)ˣ, LinearIndependent (ZMod p) (weightClass (vectorClass c) a)) ∧
      ∀ j, Top.C p g (w j) ⊓
        (⨅ i, (Top.Z p (coordPair c i).lift (w j)).map (coordPair c i).proj) = ⊥ := by
  rw [← vector_ker_le_D_iff]
  constructor
  · intro he
    have hk : c.proj.ker ≤ Top.D p c.lift :=
      he.le.trans (iSup_le fun j => Top.C_le_D p c.lift (w j))
    refine ⟨hk, fun j => ?_⟩
    rw [← vector_map_C c (w j) hk, Subgroup.map_eq_bot_iff, he]
    exact le_iSup (fun j => Top.C p c.lift (w j)) j
  · rintro ⟨hk, h⟩
    apply le_antisymm
    · refine (vector_ker_le_iSup_Z_inf c w hb).trans ?_
      exact iSup_mono fun j => inf_le_inf_left _ hk
    · apply iSup_le
      intro j
      rw [← Subgroup.map_eq_bot_iff, vector_map_C c (w j) hk]
      exact h j

end Lifting

#print axioms Porc.Cocycle.vectorClass_eq_iff_iso
#print axioms Porc.Cocycle.vectorClass_surjective
#print axioms Porc.Cocycle.card_auto_vector
#print axioms Porc.Cocycle.classOf_weightFunctional
#print axioms Porc.Cocycle.vector_ker_le_D_iff
#print axioms Porc.Cocycle.vector_map_C
#print axioms Porc.Cocycle.vector_ker_eq_iSup_iff

section Blocks

open Porc.ExactMass

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} {w : Ω → (ZMod p)ˣ} {m : Ω → ℕ}

/-- Index the coordinates of a vector kernel in blocks of the specified sizes. -/
def blockWeights (w : Ω → (ZMod p)ˣ) (m : Ω → ℕ) :
    (Σ j, Fin (m j)) → (ZMod p)ˣ := fun i => w i.1

abbrev BlockPair (g : MulAut G) (w : Ω → (ZMod p)ˣ) (m : Ω → ℕ) :=
  VectorPair g (blockWeights w m)

private def blockFiber (hw : Function.Injective w) (m : Ω → ℕ) (j : Ω) :
    Fin (m j) ≃ {i // blockWeights w m i = w j} :=
  Equiv.ofBijective (fun t => ⟨⟨j,t⟩, rfl⟩) ⟨
    fun _ _ h => sigma_mk_injective (β := fun j : Ω => Fin (m j)) (i := j)
      (congrArg Subtype.val h), by
      rintro ⟨⟨j', t⟩, h⟩
      obtain rfl : j' = j := hw h
      exact ⟨t, rfl⟩⟩

theorem independent_blocks_iff (hw : Function.Injective w)
    (v : ∀ i, H g (blockWeights w m i)) :
    (∀ a : (ZMod p)ˣ, LinearIndependent (ZMod p) (weightClass v a)) ↔
      ∀ j : Ω, LinearIndependent (ZMod p) (M := H g (w j))
        (fun t : Fin (m j) => (v ⟨j, t⟩ : H g (w j))) := by
  constructor
  · intro h j
    exact (linearIndependent_equiv (blockFiber hw m j)).mpr (h (w j))
  · intro h a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨j,rfl⟩ := ha
      exact (linearIndependent_equiv (blockFiber hw m j)).mp (h j)
    · have : IsEmpty {i // blockWeights w m i = a} := ⟨fun i => ha ⟨i.val.1, i.property⟩⟩
      exact linearIndependent_empty_type

/-- The isomorphisms inducing the identity at both endpoints are exactly
the shear parameters in the mass formula. -/
def isoEquivShears (c : BlockPair g w m) :
    Pair.Iso c c ≃ Shears (Shear g w) m :=
  (isoEquivCoordinates c c).trans <|
    (Equiv.piCongrRight fun i => autoEquivKer (coordPair c i)).trans <|
      Equiv.piCurry (fun j (_ : Fin (m j)) => Shear g w j)

variable [Fintype Ω]

theorem block_ker_le_D_iff (hw : Function.Injective w) (c : BlockPair g w m) :
    c.proj.ker ≤ Top.D p c.lift ↔
      ∀ j : Ω, LinearIndependent (ZMod p) (M := H g (w j))
        (fun t : Fin (m j) => (vectorClass c ⟨j,t⟩ : H g (w j))) :=
  (vector_ker_le_D_iff c).trans (independent_blocks_iff hw (vectorClass c))

/-- Grouping by weight gives the independent frames in the mass formula. -/
def blockData (hw : Function.Injective w) (c : BlockPair g w m)
    (hk : c.proj.ker ≤ Top.D p c.lift) : Data g w m :=
  fun j => ⟨fun t => vectorClass c ⟨j,t⟩, (block_ker_le_D_iff hw c).mp hk j⟩

theorem blockData_eq_iff_iso (hw : Function.Injective w) (c d : BlockPair g w m)
    (hc : c.proj.ker ≤ Top.D p c.lift) (hd : d.proj.ker ≤ Top.D p d.lift) :
    blockData hw d hd = blockData hw c hc ↔ Nonempty (Pair.Iso c d) := by
  rw [← vectorClass_eq_iff_iso]
  constructor
  · intro h
    funext i
    exact congrFun (congrArg Subtype.val (congrFun h i.1)) i.2
  · intro h
    exact funext fun j => Subtype.ext (funext fun t => congrFun h ⟨j,t⟩)

theorem exists_blockData (hw : Function.Injective w) (x : Data g w m) :
    ∃ (c : BlockPair g w m) (hk : c.proj.ker ≤ Top.D p c.lift),
      blockData hw c hk = x := by
  obtain ⟨c,hc⟩ := vectorClass_surjective g (blockWeights w m)
    (fun i => (x i.1).val i.2)
  have hk : c.proj.ker ≤ Top.D p c.lift := by
    rw [block_ker_le_D_iff hw, hc]
    exact fun j => (x j).property
  exact ⟨c,hk, funext fun j => Subtype.ext (funext fun t => congrFun hc ⟨j,t⟩)⟩

theorem mem_excess_blockData (hw : Function.Injective w) (c : BlockPair g w m)
    (hk : c.proj.ker ≤ Top.D p c.lift) (j : Ω) (y : Central p g (w j)) :
    y ∈ excess g w m (blockData hw c hk) j ↔
      elt y ∈ (Top.C p c.lift (w j)).map c.proj := by
  rw [vector_map_C c (w j) hk, Subgroup.mem_inf, Subgroup.mem_iInf]
  simp only [excess, Submodule.mem_iInf, blockData, vectorClass]
  exact ⟨fun h => ⟨elt_mem y, fun i =>
      (mem_image (coordPair c i) y).mp (h i.1 i.2)⟩,
    fun h i t => (mem_image (coordPair c ⟨i,t⟩) y).mpr (h.2 ⟨i,t⟩)⟩

theorem excess_blockData_eq_bot_iff (hw : Function.Injective w) (c : BlockPair g w m)
    (hk : c.proj.ker ≤ Top.D p c.lift) (j : Ω) :
    excess g w m (blockData hw c hk) j = ⊥ ↔ Top.C p c.lift (w j) ≤ c.proj.ker := by
  constructor
  · intro h v hv
    let y : Central p g (w j) := Additive.ofMul ⟨c.proj v,
      Top.map_C_le p (w j) (f := c.proj) c.seq.rightHom_surjective
        (fun _ => rfl) ⟨v,hv,rfl⟩⟩
    have hy : y ∈ excess g w m (blockData hw c hk) j :=
      (mem_excess_blockData hw c hk j y).mpr ⟨v,hv,rfl⟩
    rw [h, Submodule.mem_bot] at hy
    exact congrArg elt hy
  · intro h
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨v,hv,he⟩ := (mem_excess_blockData hw c hk j y).mp hy
    rw [Submodule.mem_bot]
    apply Additive.toMul.injective
    exact Subtype.ext (he.symm.trans (h hv))

/-- The intrinsic kernel condition is precisely the vanishing of all
the excess subspaces used in the simultaneous Möbius inversion. -/
theorem block_ker_eq_iSup_iff (hw : Function.Injective w) (c : BlockPair g w m)
    (hk : c.proj.ker ≤ Top.D p c.lift) :
    c.proj.ker = ⨆ j, Top.C p c.lift (w j) ↔
      ∀ j, excess g w m (blockData hw c hk) j = ⊥ := by
  simp only [excess_blockData_eq_bot_iff]
  constructor
  · intro he j
    exact (le_iSup (fun j => Top.C p c.lift (w j)) j).trans he.ge
  · intro h
    refine le_antisymm ?_ (iSup_le h)
    refine (vector_ker_le_iSup_Z_inf c w (fun i => ⟨i.1, rfl⟩)).trans ?_
    exact iSup_mono fun j => inf_le_inf_left _ hk

/-- The concrete class of a pair whose vector kernel is intrinsic. -/
def exactData (hw : Function.Injective w) (c : BlockPair g w m)
    (hc : c.proj.ker = ⨆ j, Top.C p c.lift (w j)) : ExactData g w m :=
  let hk := hc.le.trans (iSup_le fun j => Top.C_le_D p c.lift (w j))
  ⟨blockData hw c hk, (block_ker_eq_iSup_iff hw c hk).mp hc⟩

theorem exactData_eq_iff_iso (hw : Function.Injective w) (c d : BlockPair g w m)
    (hc : c.proj.ker = ⨆ j, Top.C p c.lift (w j))
    (hd : d.proj.ker = ⨆ j, Top.C p d.lift (w j)) :
    exactData hw d hd = exactData hw c hc ↔ Nonempty (Pair.Iso c d) := by
  rw [Subtype.ext_iff]
  exact blockData_eq_iff_iso hw c d
    (hc.le.trans (iSup_le fun j => Top.C_le_D p c.lift (w j)))
    (hd.le.trans (iSup_le fun j => Top.C_le_D p d.lift (w j)))

theorem exists_exactData (hw : Function.Injective w) (x : ExactData g w m) :
    ∃ (c : BlockPair g w m) (hc : c.proj.ker = ⨆ j, Top.C p c.lift (w j)),
      exactData hw c hc = x := by
  obtain ⟨c,hk,he⟩ := exists_blockData hw x.val
  have hc := (block_ker_eq_iSup_iff hw c hk).mpr (by rw [he]; exact x.property)
  exact ⟨c,hc, Subtype.ext he⟩

#print axioms Porc.Cocycle.isoEquivShears
#print axioms Porc.Cocycle.block_ker_le_D_iff
#print axioms Porc.Cocycle.block_ker_eq_iSup_iff
#print axioms Porc.Cocycle.exactData_eq_iff_iso
#print axioms Porc.Cocycle.exists_exactData

end Blocks
end Porc.Cocycle
