import Porc.KernelAut

/-!
Endpoint changes for central extensions with a marked automorphism.

A transport consists of an isomorphism of middle objects and its two
induced endpoint automorphisms. We build the endpoint action by proving
existence and uniqueness of target classes under transport. This separates
the count of classes from the choice of representatives.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Porc.Endpoint
open Cocycle ExactMass

variable {G A : Type*} [Group G] [AddCommGroup A]
    {g : MulAut G} {a : AddAut A}

abbrev Ends (g : MulAut G) (a : AddAut A) := QuotientAut g × KernelAut a

theorem comm_quotient (q : QuotientAut g) (x : G) :
    q.val (g x) = g (q.val x) :=
  DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp q.property) x

theorem comm_kernel (l : KernelAut a) (u : A) :
    l.val.toAdd (a u) = a (l.val.toAdd u) :=
  DFunLike.congr_fun (congrArg Multiplicative.toAdd
    (Subgroup.mem_centralizer_singleton_iff.mp l.property)) u

variable {c d t : Pair g a} {r s : Ends g a}

/-- The endpoint equations for an isomorphism of middle objects. -/
structure Moves (c d : Pair g a) (r : Ends g a) (e : c.Total ≃* d.Total) : Prop where
  base : ∀ x, (e x).base = r.1.val x.base
  kernel : ∀ u : A, e (c.incl (.ofAdd u)) = d.incl (.ofAdd (r.2.val.toAdd u))
  lift : ∀ x, e (c.lift x) = d.lift (e x)

variable {e : c.Total ≃* d.Total} {f : d.Total ≃* t.Total}

theorem Moves.trans (he : Moves c d r e) (hf : Moves d t s f) :
    Moves c t (s * r) (e.trans f) where
  base x := (hf.base _).trans (congrArg s.1.val (he.base x))
  kernel u := (congrArg f (he.kernel u)).trans (hf.kernel _)
  lift x := (congrArg f (he.lift x)).trans (hf.lift _)

theorem Moves.symm (he : Moves c d r e) : Moves d c r⁻¹ e.symm where
  base x := by
    change _ = r.1.val.symm x.base
    apply r.1.val.injective
    rw [← he.base, e.apply_symm_apply, r.1.val.apply_symm_apply]
  kernel u := by
    apply e.injective
    change e (e.symm _) = e (c.incl (.ofAdd (r.2.val.toAdd.symm u)))
    rw [e.apply_symm_apply, he.kernel, AddEquiv.apply_symm_apply]
  lift x := by
    apply e.injective
    rw [e.apply_symm_apply, he.lift, e.apply_symm_apply]

theorem Moves.unique (he : Moves c d r e) (hf : Moves c d s e) : r = s := by
  apply Prod.ext
  · exact Subtype.ext (MulEquiv.ext fun x => (he.base (c.sec x)).symm.trans (hf.base _))
  · refine Subtype.ext (congrArg Multiplicative.ofAdd (AddEquiv.ext fun u => ?_))
    exact congrArg (fun y : d.Total => y.fiber) ((he.kernel u).symm.trans (hf.kernel u))

/-- Identity transport is precisely equivalence with fixed endpoints. -/
def isoEquiv (c d : Pair g a) :
    Pair.Iso c d ≃ {e : c.Total ≃* d.Total // Moves c d 1 e} where
  toFun e := ⟨e.val, e.property.1, fun u => e.property.2.1 (.ofAdd u), e.property.2.2⟩
  invFun e := ⟨e.val, e.property.base, fun u => e.property.kernel u.toAdd, e.property.lift⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport a cocycle and the corresponding lift correction. -/
def changeEnds (c : Pair g a) (r : Ends g a) : Pair g a where
  z x y := r.2.val.toAdd (c.z (r.1.val.symm x) (r.1.val.symm y))
  t x := r.2.val.toAdd (c.t (r.1.val.symm x))
  z_one_left _ := by simp
  z_one_right _ := by simp
  t_one := by simp
  cocycle x y z := by
    rw [map_mul, map_mul, ← map_add, ← map_add, c.cocycle]
  lift_eq x y := by
    have h (u : G) : r.1.val.symm (g u) = g (r.1.val.symm u) := comm_quotient r.1⁻¹ u
    rw [h, h, map_mul, ← comm_kernel, ← map_sub, c.lift_eq, map_sub, map_sub]

/-- The tautological isomorphism implementing the change of endpoints. -/
def transport (c : Pair g a) (r : Ends g a) : c.Total ≃* (changeEnds c r).Total where
  toFun x := ⟨r.1.val x.base, r.2.val.toAdd x.fiber⟩
  invFun x := ⟨r.1.val.symm x.base, r.2.val.toAdd.symm x.fiber⟩
  left_inv _ := Pair.Total.ext (MulEquiv.symm_apply_apply ..) (AddEquiv.symm_apply_apply ..)
  right_inv _ := Pair.Total.ext (MulEquiv.apply_symm_apply ..) (AddEquiv.apply_symm_apply ..)
  map_mul' x y := by
    apply Pair.Total.ext
    · exact map_mul r.1.val _ _
    · change r.2.val.toAdd (x.fiber + y.fiber + c.z x.base y.base) =
        r.2.val.toAdd x.fiber + r.2.val.toAdd y.fiber +
        r.2.val.toAdd (c.z (r.1.val.symm (r.1.val x.base)) (r.1.val.symm (r.1.val y.base)))
      rw [map_add, map_add, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem transport_moves (c : Pair g a) (r : Ends g a) :
    Moves c (changeEnds c r) r (transport c r) where
  base _ := rfl
  kernel _ := Pair.Total.ext (map_one r.1.val) rfl
  lift x := by
    apply Pair.Total.ext
    · exact comm_quotient r.1 x.base
    · change r.2.val.toAdd (a x.fiber + c.t x.base) =
        a (r.2.val.toAdd x.fiber) + r.2.val.toAdd (c.t (r.1.val.symm (r.1.val x.base)))
      rw [map_add, comm_kernel, MulEquiv.symm_apply_apply]

#print axioms transport_moves
#print axioms Moves.unique


section Restrict

/-- The isomorphism takes the designated kernel onto the designated kernel. -/
def Preserves (e : c.Total ≃* d.Total) : Prop := ∀ x, (e x).base = 1 ↔ x.base = 1

theorem Preserves.symm (h : Preserves e) : Preserves e.symm := by
  intro x
  rw [← h, e.apply_symm_apply]

theorem Moves.preserves (h : Moves c d r e) : Preserves e := by
  intro x
  rw [h.base, map_eq_one_iff _ r.1.val.injective]

private def baseMap (e : c.Total ≃* d.Total) (x : G) := (e (c.sec x)).base
private def fiberMap (e : c.Total ≃* d.Total) (u : A) :=
  (e (c.incl (.ofAdd u))).fiber

private theorem map_base (h : Preserves e) (x : c.Total) :
    baseMap e x.base = (e x).base := by
  have hi : (e (c.incl (.ofAdd x.fiber))).base = 1 := (h _).mpr rfl
  calc
    _ = (e (c.sec x.base) * e (c.incl (.ofAdd x.fiber))).base := by
      rw [Pair.base_mul, hi, mul_one]; rfl
    _ = _ := by rw [← map_mul, c.decompose]

private theorem map_incl (h : Preserves e) (u : A) :
    e (c.incl (.ofAdd u)) = d.incl (.ofAdd (fiberMap e u)) :=
  Pair.Total.ext ((h _).mpr rfl) rfl

private def descend (h : Preserves e) : MulAut G where
  toFun := baseMap e
  invFun := baseMap e.symm
  left_inv x := by
    change baseMap e.symm (e (c.sec x)).base = _
    rw [map_base h.symm, e.symm_apply_apply]
    rfl
  right_inv x := by
    change baseMap e (e.symm (d.sec x)).base = _
    rw [map_base h, e.apply_symm_apply]
    rfl
  map_mul' x y := by
    change baseMap e (c.sec x * c.sec y).base = _
    rw [map_base h, map_mul, Pair.base_mul]
    rfl

private def restrict (h : Preserves e) : AddAut A where
  toFun := fiberMap e
  invFun := fiberMap e.symm
  left_inv u := by
    change (e.symm (d.incl (.ofAdd (fiberMap e u)))).fiber = _
    rw [← map_incl h, e.symm_apply_apply]
    rfl
  right_inv u := by
    change (e (c.incl (.ofAdd (fiberMap e.symm u)))).fiber = _
    rw [← map_incl h.symm, e.apply_symm_apply]
    rfl
  map_add' u v := by
    change (e (c.incl (Multiplicative.ofAdd u * Multiplicative.ofAdd v))).fiber = _
    rw [map_mul, map_mul, map_incl h, map_incl h, ← map_mul]
    rfl


/-- Both endpoint maps are forced by the middle isomorphism. -/
theorem exists_move (h : Preserves e) (hl : ∀ x, e (c.lift x) = d.lift (e x)) :
    ∃ r : Ends g a, Moves c d r e := by
  have hq : descend h ∈ Subgroup.centralizer ({g} : Set (MulAut G)) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply MulEquiv.ext
    intro x
    change baseMap e (c.lift (c.sec x)).base = g (e (c.sec x)).base
    rw [map_base h, hl]
    rfl
  have hk : Multiplicative.ofAdd (restrict h) ∈
      Subgroup.centralizer ({Multiplicative.ofAdd a} : Set (Multiplicative (AddAut A))) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    refine congrArg Multiplicative.ofAdd (AddEquiv.ext fun u => ?_)
    change (e (c.incl (.ofAdd (a u)))).fiber = a (fiberMap e u)
    rw [← c.lift_incl, hl, map_incl h, d.lift_incl]
    rfl
  exact ⟨(⟨descend h,hq⟩, ⟨.ofAdd (restrict h),hk⟩), fun x => (map_base h x).symm,
    map_incl h, hl⟩

end Restrict

section Intrinsic

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {w : ι → (ZMod p)ˣ}

/-- The intrinsic subgroup made up of the central split weights in w. -/
def intrinsic (w : ι → (ZMod p)ˣ) (c : Pair g a) : Subgroup c.Total :=
  ⨆ i, Top.C p c.lift (w i)

theorem mem_intrinsic_iff (w : ι → (ZMod p)ˣ)
    (hl : ∀ x, e (c.lift x) = d.lift (e x)) (x : c.Total) :
    e x ∈ intrinsic w d ↔ x ∈ intrinsic w c := by
  have hm : (intrinsic w c).map e.toMonoidHom = intrinsic w d := by
    unfold intrinsic
    rw [Subgroup.map_iSup]
    exact congrArg iSup (funext fun i => Top.map_C_equiv (w i) e hl)
  rw [← hm, Subgroup.mem_map_equiv, e.symm_apply_apply]

theorem intrinsic_move (hc : c.proj.ker = intrinsic w c) (hd : d.proj.ker = intrinsic w d)
    (hl : ∀ x, e (c.lift x) = d.lift (e x)) : ∃ r : Ends g a, Moves c d r e := by
  apply exists_move _ hl
  intro x
  change e x ∈ d.proj.ker ↔ x ∈ c.proj.ker
  rw [hc, hd, mem_intrinsic_iff w hl]

theorem Moves.intrinsic_eq (h : Moves c d r e) (hc : c.proj.ker = intrinsic w c) :
    d.proj.ker = intrinsic w d := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_intrinsic_iff w h.lift, ← hc]
  exact h.preserves x

end Intrinsic

#print axioms exists_move
#print axioms intrinsic_move
#print axioms Moves.intrinsic_eq


section Action

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {w : ι → (ZMod p)ˣ} {m : ι → ℕ}

/-- Automorphisms of the two marked endpoints, with no chosen basis changes. -/
abbrev BlockEnds (g : MulAut G) (w : ι → (ZMod p)ˣ) (m : ι → ℕ) :=
  Ends g (diagonal (blockWeights w m))

variable [Fintype ι] [hw : Fact (Function.Injective w)]

/-- A representative of an exact coordinate class, chosen only to express
transport using concrete group isomorphisms. -/
def model (x : ExactData g w m) : BlockPair g w m :=
  (exists_exactData hw.out x).choose

theorem model_kernel (x : ExactData g w m) :
    (model x).proj.ker = intrinsic w (model x) :=
  (exists_exactData hw.out x).choose_spec.choose

theorem model_class (x : ExactData g w m) :
    exactData hw.out (model x) (model_kernel x) = x :=
  (exists_exactData hw.out x).choose_spec.choose_spec

/-- The relation that the class y is obtained from x by an endpoint change r. -/
def Connects (r : BlockEnds g w m) (x y : ExactData g w m) : Prop :=
  ∃ e, Moves (model x) (model y) r e

variable {x y z : ExactData g w m} {r s : BlockEnds g w m}

theorem Connects.trans (h : Connects r x y) (h' : Connects s y z) : Connects (s * r) x z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨e.trans f, he.trans hf⟩

theorem Connects.symm (h : Connects r x y) : Connects r⁻¹ y x := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm, he.symm⟩

theorem connects_one : Connects 1 x y ↔ y = x := by
  have h := exactData_eq_iff_iso hw.out (model x) (model y) (model_kernel x) (model_kernel y)
  rw [model_class, model_class] at h
  rw [h]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨(isoEquiv _ _).symm ⟨e,he⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.val,(isoEquiv _ _ e).property⟩

theorem Connects.unique (h : Connects r x y) (h' : Connects r x z) : y = z := by
  have hu := h'.symm.trans h
  rw [mul_inv_cancel] at hu
  exact connects_one.mp hu

theorem exists_target (r : BlockEnds g w m) (x : ExactData g w m) :
    ∃ y, Connects r x y := by
  let d := changeEnds (model x) r
  have hd : d.proj.ker = intrinsic w d := (transport_moves (model x) r).intrinsic_eq (model_kernel x)
  let y := exactData hw.out d hd
  obtain ⟨e⟩ := (exactData_eq_iff_iso hw.out d (model y) hd (model_kernel y)).mp (model_class y)
  have h := (transport_moves (model x) r).trans (isoEquiv d (model y) e).property
  rw [one_mul] at h
  exact ⟨y,_,h⟩

/-- All endpoint changes act on exact coordinate classes. -/
instance blockAction : MulAction (BlockEnds g w m) (ExactData g w m) where
  smul r x := (exists_target r x).choose
  one_smul x := connects_one.mp (exists_target 1 x).choose_spec
  mul_smul r s x := (exists_target (r * s) x).choose_spec.unique
    ((exists_target s x).choose_spec.trans (exists_target r _).choose_spec)

theorem smul_eq_iff : r • x = y ↔ Connects r x y := by
  constructor
  · rintro rfl
    exact (exists_target r x).choose_spec
  · exact (exists_target r x).choose_spec.unique

/-- After forgetting the two identifications, orbits are exactly the
isomorphism classes of marked middle objects. -/
theorem orbit_iff (x y : ExactData g w m) :
    MulAction.orbitRel (BlockEnds g w m) (ExactData g w m) x y ↔
      ∃ e : (model x).Total ≃* (model y).Total, ∀ u,
        e ((model x).lift u) = (model y).lift (e u) := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨e,he⟩ := (smul_eq_iff.mp hr).symm
    exact ⟨e,he.lift⟩
  · rintro ⟨e,he⟩
    obtain ⟨r,hr⟩ := intrinsic_move (model_kernel x) (model_kernel y) he
    exact ⟨r⁻¹,smul_eq_iff.mpr ⟨e.symm,hr.symm⟩⟩

#print axioms blockAction
#print axioms orbit_iff

/-- The full automorphism group of a marked middle object. -/
abbrev MiddleAut (x : ExactData g w m) := QuotientAut (model x).lift

private def inducedEnds (x : ExactData g w m) (u : MiddleAut x) : BlockEnds g w m :=
  (intrinsic_move (model_kernel x) (model_kernel x) (comm_quotient u)).choose

private theorem induced_moves (x : ExactData g w m) (u : MiddleAut x) :
    Moves (model x) (model x) (inducedEnds x u) u.val :=
  (intrinsic_move (model_kernel x) (model_kernel x) (comm_quotient u)).choose_spec

/-- Restriction of a middle automorphism to both endpoints. -/
def restriction (x : ExactData g w m) :
    MiddleAut x →* MulAction.stabilizer (BlockEnds g w m) x where
  toFun u := ⟨inducedEnds x u, smul_eq_iff.mpr ⟨u.val,induced_moves x u⟩⟩
  map_one' := Subtype.ext ((induced_moves x 1).unique
    (show Moves (model x) (model x) 1 (MulEquiv.refl _) from
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩))
  map_mul' u v := Subtype.ext ((induced_moves x (u * v)).unique
    ((induced_moves x v).trans (induced_moves x u)))

theorem restriction_surjective (x : ExactData g w m) :
    Function.Surjective (restriction x) := by
  intro r
  obtain ⟨e,he⟩ := smul_eq_iff.mp (show r.val • x = x from r.property)
  have he' : e ∈ Subgroup.centralizer ({(model x).lift} : Set (MulAut (model x).Total)) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (MulEquiv.ext he.lift)
  exact ⟨⟨e,he'⟩,Subtype.ext ((induced_moves x ⟨e,he'⟩).unique he)⟩


/-- Fixing both endpoints is exactly an automorphism in the marked
extension category. -/
def kernelEquivIso (x : ExactData g w m) :
    ↥(restriction x).ker ≃ Pair.Iso (model x) (model x) where
  toFun u := by
    have hu : inducedEnds x u.val = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp u.property)
    have h := induced_moves x u.val
    rw [hu] at h
    exact (isoEquiv _ _).symm ⟨u.val.val,h⟩
  invFun e := by
    let u : MiddleAut x := ⟨e.val,Subgroup.mem_centralizer_singleton_iff.mpr
      (MulEquiv.ext e.property.2.2)⟩
    exact ⟨u, MonoidHom.mem_ker.mpr (Subtype.ext
      ((induced_moves x u).unique (isoEquiv _ _ e).property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restriction kernel consists exactly of the independent shear
parameters counted in the mass formula. -/
def kernelEquivShears (x : ExactData g w m) :
    ↥(restriction x).ker ≃ Shears (Shear g w) m :=
  (kernelEquivIso x).trans (isoEquivShears (model x))

#print axioms restriction_surjective
#print axioms kernelEquivShears


end Action

section Mass

open Finset Module Gaussian

variable {ι : Type*} {p : ℕ} [Fact p.Prime] [Fintype ι]
  (g : MulAut G) (w : ι → (ZMod p)ˣ) [hw : Fact (Function.Injective w)] (m : ι → ℕ)

/-- Isomorphism classes of middle objects having these prescribed endpoints. -/
abbrev Classes := Quotient (MulAction.orbitRel (BlockEnds g w m) (ExactData g w m))

variable [Finite G] [DecidableEq ι]

instance classesFintype : Fintype (Classes g w m) := Fintype.ofFinite _

/-- Formula (1) for the actual automorphism groups of the middle objects.
The sum on the left has one term per isomorphism class, by orbit_iff. -/
theorem middle_mass :
    (∑ o : Classes g w m, (1 : ℚ) / Nat.card (MiddleAut o.out)) =
    ((1 : ℚ) / Nat.card (QuotientAut g)) *
      ∑ Y : ∀ i, Submodule (ZMod p) (Central p g (w i)), ∏ i,
       mu p (finrank (ZMod p) (Y i)) *
       (p : ℚ) ^ (-((m i : ℤ) * (Top.e p g (w i) : ℤ))) *
       coeff p (finrank (ZMod p) (simultaneous g w Y i)) (m i) := by
  have he : Nat.card (Endpoints (ZMod p) (QuotientAut g) m) =
      Nat.card (BlockEnds g w m) := by
    rw [Nat.card_prod, Nat.card_prod, card_kernelAut hw.out m]
  rw [← exact_mass g w m, he,
    ← GroupCount.sum_inv_stabilizer (BlockEnds g w m) (ExactData g w m), sum_div]
  refine sum_congr rfl fun o _ => ?_
  rw [← Subgroup.card_ker_mul_card_of_surjective (restriction_surjective o.out),
    Nat.card_congr (kernelEquivShears o.out), Nat.cast_mul]
  ring

end Mass

#print axioms middle_mass

end Porc.Endpoint
