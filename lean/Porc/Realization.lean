import Porc.Endpoints
import Porc.GroupHistogram

/-!
Realization of the endpoint mass inside the finite group count.

The fiber is defined by the existence of an actual short exact sequence on
the given group, with the required intrinsic kernel. The model representatives
and endpoint orbits enter only in the proof.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Porc.Endpoint

open Cocycle ExactMass

variable {G L B A : Type*} [Group G] [Group L] [Group B] [AddCommGroup A]
    {g : MulAut G} {b : MulAut L} {h : MulAut B} {a : AddAut A}

/-- Equivariant isomorphisms between groups with automorphisms. -/
abbrev MarkedIso (g : MulAut G) (b : MulAut L) :=
  {e : G ≃* L // ∀ x, e (g x) = b (e x)}

def MarkedIso.trans (e : MarkedIso g b) (f : MarkedIso b h) : MarkedIso g h :=
  ⟨e.val.trans f.val, fun x => (congrArg f.val (e.property x)).trans (f.property _)⟩

def MarkedIso.symm (e : MarkedIso g b) : MarkedIso b g :=
  ⟨e.val.symm, fun x => e.val.injective (by
    rw [e.val.apply_symm_apply, e.property, e.val.apply_symm_apply])⟩

def autEquivMarkedIso (g : MulAut G) : QuotientAut g ≃ MarkedIso g g where
  toFun e := ⟨e.val, comm_quotient e⟩
  invFun e := ⟨e.val, Subgroup.mem_centralizer_singleton_iff.mpr (MulEquiv.ext e.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def MarkedIso.conj (e : MarkedIso g b) : MarkedIso g g ≃ MarkedIso b b where
  toFun u := (e.symm.trans u).trans e
  invFun v := (e.trans v).trans e.symm
  left_inv u := by
    refine Subtype.ext (MulEquiv.ext fun x => ?_)
    change e.val.symm (e.val (u.val (e.val.symm (e.val x)))) = _
    rw [e.val.symm_apply_apply, e.val.symm_apply_apply]
  right_inv v := by
    refine Subtype.ext (MulEquiv.ext fun x => ?_)
    change e.val (e.val.symm (v.val (e.val (e.val.symm x)))) = _
    rw [e.val.apply_symm_apply, e.val.apply_symm_apply]

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {w : ι → (ZMod p)ˣ} {m : ι → ℕ}

/-- An intrinsic extension is an actual group with the prescribed marked
quotient, prescribed kernel action and intrinsic kernel. -/
def IsMiddle (g : MulAut G) (w : ι → (ZMod p)ˣ) (m : ι → ℕ) (b : MulAut L) : Prop :=
  ∃ S : GroupExtension (Multiplicative ((Σ i, Fin (m i)) → ZMod p)) L G,
    S.rightHom.ker = (⨆ i, Top.C p b (w i)) ∧
    (∀ u, b (S.inl (.ofAdd u)) = S.inl (.ofAdd (diagonal (blockWeights w m) u))) ∧
    ∀ x, S.rightHom (b x) = g (S.rightHom x)

theorem IsMiddle.e_eq (hy : IsMiddle g w m b) (a : (ZMod p)ˣ) :
    Top.e p b a = Top.e p g a := by
  obtain ⟨S,hk,_,ho⟩ := hy
  exact Top.e_eq a S.rightHom_surjective ho
    (hk.le.trans (iSup_le fun i => Top.C_le_D p b (w i)))


/-- Transport the injection and projection along an isomorphism of the
middle group. -/
def transportSeq (c : Pair g a) (e : c.Total ≃* L) :
    GroupExtension (Multiplicative A) L G where
  inl := e.toMonoidHom.comp c.incl
  rightHom := c.proj.comp e.symm.toMonoidHom
  inl_injective := e.injective.comp c.seq.inl_injective
  rightHom_surjective := c.seq.rightHom_surjective.comp e.symm.surjective
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ u, e (c.incl u) = x) ↔ c.proj (e.symm x) = 1
    simp_rw [← e.eq_symm_apply]
    exact show e.symm x ∈ c.seq.inl.range ↔ e.symm x ∈ c.seq.rightHom.ker by
      rw [c.seq.range_inl_eq_ker_rightHom]

private theorem intrinsic_transport {c : Pair g a} (e : MarkedIso c.lift b)
    (w : ι → (ZMod p)ˣ) (x : c.Total) :
    e.val x ∈ (⨆ i, Top.C p b (w i)) ↔ x ∈ intrinsic w c := by
  have hm : (intrinsic w c).map e.val.toMonoidHom = ⨆ i, Top.C p b (w i) := by
    unfold intrinsic
    rw [Subgroup.map_iSup]
    exact congrArg iSup (funext fun i => Top.map_C_equiv (w i) e.val e.property)
  rw [← hm, Subgroup.mem_map_equiv, e.val.symm_apply_apply]

theorem IsMiddle.of_pair {c : BlockPair g w m} (hc : c.proj.ker = intrinsic w c)
    (e : MarkedIso c.lift b) : IsMiddle g w m b := by
  refine ⟨transportSeq c e.val, ?_, ?_, ?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.val.surjective y
    rw [intrinsic_transport e w, ← hc]
    change c.proj (e.val.symm (e.val x)) = 1 ↔ c.proj x = 1
    rw [e.val.symm_apply_apply]
  · intro u
    change b (e.val (c.incl (.ofAdd u))) = e.val (c.incl _)
    rw [← e.property, c.lift_incl]
  · intro x
    exact congrArg c.proj (e.symm.property x)

theorem IsMiddle.exists_pair (hy : IsMiddle g w m b) :
    ∃ c : BlockPair g w m, c.proj.ker = intrinsic w c ∧ Nonempty (MarkedIso c.lift b) := by
  obtain ⟨S,hk,ha,ho⟩ := hy
  have hc : S.inl.range ≤ Subgroup.center L := by
    rw [S.range_inl_eq_ker_rightHom, hk]
    exact iSup_le fun i => (Top.C_le_Z p b (w i)).trans (Top.Z_le_center p b (w i))
  obtain ⟨c,e,hp,_,he⟩ := Cocycle.exists_pair S g (diagonal (blockWeights w m)) b
    (fun u v => (Subgroup.mem_center_iff.mp (hc ⟨u,rfl⟩) v).symm) ha ho
  let E : MarkedIso c.lift b := ⟨e,he⟩
  refine ⟨c,?_,⟨E⟩⟩
  ext x
  rw [← intrinsic_transport E w, ← hk]
  change x.base = 1 ↔ S.rightHom (e x) = 1
  rw [hp]

#print axioms IsMiddle.of_pair
#print axioms IsMiddle.exists_pair


section Classify

variable [Fintype ι] [hw : Fact (Function.Injective w)]

theorem classes_eq {o o' : Classes g w m}
    (e : MarkedIso (model o.out).lift (model o'.out).lift) : o = o' :=
  (Quotient.out_eq o).symm.trans ((Quotient.sound
    ((orbit_iff _ _).mpr ⟨e.val,e.property⟩)).trans (Quotient.out_eq o'))

/-- The orbit count exhausts all actual intrinsic extensions and has no
duplication after the endpoint identifications are forgotten. -/
theorem isMiddle_iff :
    IsMiddle g w m b ↔
      ∃! o : Classes g w m, Nonempty (MarkedIso (model o.out).lift b) := by
  constructor
  · intro hy
    obtain ⟨c,hc,⟨e⟩⟩ := hy.exists_pair
    let x := exactData hw.out c hc
    obtain ⟨f⟩ := (exactData_eq_iff_iso hw.out c (model x) hc (model_kernel x)).mp
      (model_class x)
    let F : MarkedIso c.lift (model x).lift := ⟨f.val,f.property.2.2⟩
    let o : Classes g w m := Quotient.mk _ x
    obtain ⟨u,hu⟩ := (orbit_iff o.out x).mp (Quotient.exact (Quotient.out_eq o))
    let U : MarkedIso (model o.out).lift b :=
      MarkedIso.trans ⟨u,hu⟩ (F.symm.trans e)
    refine ⟨o,⟨U⟩,?_⟩
    rintro o' ⟨E⟩
    exact classes_eq (E.trans U.symm)
  · rintro ⟨o,⟨e⟩,_⟩
    exact IsMiddle.of_pair (model_kernel o.out) e

end Classify

section Labelled

open GroupCount GroupHistogram

variable {X : Type*}

/-- Equivariant isomorphisms for the carrier used in the finite group count. -/
abbrev OnLabel (g : MulAut G) (z : FixedPairs X) :=
  @MarkedIso G X _ z.val.2 g (automorphism z)

def labelledEquiv (z z' : FixedPairs X) :
    @MarkedIso X X z.val.2 z'.val.2 (automorphism z) (automorphism z') ≃ PairIso z z' :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun _ =>
    ⟨fun h => Equiv.ext h, fun h x => DFunLike.congr_fun h x⟩)

def markedAutEquiv {z : FixedPairs X} (e : OnLabel g z) : QuotientAut g ≃ PairIso z z :=
  (autEquivMarkedIso g).trans ((@MarkedIso.conj G X _ z.val.2 g (automorphism z) e).trans
    (labelledEquiv z z))

theorem obj_eq_of_label {o o' : PairClasses X} (e : OnLabel g o.out)
    (f : OnLabel g o'.out) : o = o' := by
  let u := @MarkedIso.symm G X _ o.out.val.2 g (automorphism o.out) e
  let v := @MarkedIso.trans X G X o.out.val.2 _ o'.out.val.2
    (automorphism o.out) g (automorphism o'.out) u f
  have h := (pair_orbit_iff o'.out o.out).mpr ⟨labelledEquiv _ _ v⟩
  exact ((Quotient.out_eq o').symm.trans
    ((Quotient.sound h).trans (Quotient.out_eq o))).symm

theorem exists_label [Finite G] (g : MulAut G) {N : ℕ} (hG : Nat.card G = N) :
    ∃ o : PairClasses (Fin N), Nonempty (OnLabel g o.out) := by
  let e := Finite.equivFinOfCardEq hG
  let K : Group G := inferInstance
  let H := GroupCount.transport e K
  let E := transportIso e K
  let σ := composeIso H K H (inverseIso K H E) (composeIso K K H g E)
  let z : FixedPairs (Fin N) := ⟨(underlying H H σ, H), relabel_of_iso H H σ⟩
  let r : OnLabel g z := ⟨E, by
    intro x
    change e (g x) = e (g (e.symm (e x)))
    rw [Equiv.symm_apply_apply]⟩
  let o : PairClasses (Fin N) := Quotient.mk _ z
  obtain ⟨f⟩ := (pair_orbit_iff o.out z).mp (Quotient.exact (Quotient.out_eq o))
  exact ⟨o,⟨@MarkedIso.trans G (Fin N) (Fin N) _ z.val.2 o.out.val.2
    g (automorphism z) (automorphism o.out) r ((labelledEquiv z o.out).symm f)⟩⟩

end Labelled

#print axioms isMiddle_iff
#print axioms exists_label


section Fiber

open Finset GroupCount GroupHistogram Module Gaussian

variable {n : ℕ}

def inFiber (g : MulAut G) (w : ι → (ZMod p)ˣ) (m : ι → ℕ) (o : Object n p) : Prop :=
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  IsMiddle g w m (automorphism o.out)

/-- Actual isomorphism classes in the prescribed extension fiber. -/
def fiber (g : MulAut G) (w : ι → (ZMod p)ˣ) (m : ι → ℕ) (n : ℕ) : Finset (Object n p) :=
  (objects n p).filter (inFiber g w m)

theorem mem_fiber (o : Object n p) :
    o ∈ fiber g w m n ↔ inFiber g w m o := by simp [fiber]

theorem multiplicity_of_mem_fiber {o : Object n p} (h : o ∈ fiber g w m n)
    (a : (ZMod p)ˣ) : multiplicity n p o a = shifted p g a := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  have h' : IsMiddle g w m (automorphism o.out) := (mem_fiber o).mp h
  exact congrArg (· + if a = 1 then 1 else 0) (h'.e_eq a)

variable [Fintype ι] [hw : Fact (Function.Injective w)]

theorem mem_fiber_iff (o : Object n p) :
    o ∈ fiber g w m n ↔
      ∃! t : Classes g w m, Nonempty (OnLabel (model t.out).lift o.out) := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  rw [mem_fiber]
  exact isMiddle_iff (g := g) (w := w) (m := m) (b := automorphism o.out)

theorem mem_fiber_of_label {o : Object n p} {t : Classes g w m}
    (e : OnLabel (model t.out).lift o.out) : o ∈ fiber g w m n := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  apply (mem_fiber o).mpr
  exact IsMiddle.of_pair (b := automorphism o.out) (model_kernel t.out) e

theorem card_model (x : ExactData g w m) :
    Nat.card (model x).Total = Nat.card G * p ^ (∑ i, m i) := by
  rw [Pair.card_total, Nat.card_fun, Nat.card_zmod, Nat.card_sigma]
  simp

variable [Finite G] [DecidableEq ι]


variable (g w m)

/-- Formula (1) for a specified quotient, inside the original sum on finite
groups of order p^n with an automorphism. -/
theorem fiber_mass (hsize : Nat.card G * p ^ (∑ i, m i) = p ^ n) :
    (∑ o ∈ fiber g w m n, weight n p o) =
    ((1 : ℚ) / Nat.card (QuotientAut g)) *
      ∑ Y : ∀ i, Submodule (ZMod p) (Central p g (w i)), ∏ i,
       mu p (finrank (ZMod p) (Y i)) *
       (p : ℚ) ^ (-((m i : ℤ) * (Top.e p g (w i) : ℤ))) *
       coeff p (finrank (ZMod p) (simultaneous g w Y i)) (m i) := by
  rw [← middle_mass]
  symm
  have hex (t : Classes g w m) :=
    exists_label (model t.out).lift ((card_model t.out).trans hsize)
  let F : Classes g w m → Object n p := fun t => (hex t).choose
  let E : ∀ t, OnLabel (model t.out).lift (F t).out :=
    fun t => Classical.choice (hex t).choose_spec
  have hf (t : Classes g w m) : F t ∈ fiber g w m n := mem_fiber_of_label (E t)
  refine sum_bij (fun t _ => F t) (fun t _ => hf t) ?_ ?_ ?_
  · intro t _ u _ h
    have hu : Nonempty (OnLabel (model u.out).lift (F t).out) := by rw [h]; exact ⟨E u⟩
    exact ((mem_fiber_iff (F t)).mp (hf t)).unique ⟨E t⟩ hu
  · intro o ho
    obtain ⟨t,⟨e⟩,_⟩ := (mem_fiber_iff o).mp ho
    exact ⟨t,mem_univ t,obj_eq_of_label (E t) e⟩
  · intro t _
    rw [weight, ← Nat.card_congr (markedAutEquiv (E t))]

end Fiber

#print axioms card_model
#print axioms mem_fiber_iff
#print axioms multiplicity_of_mem_fiber
#print axioms fiber_mass

end Porc.Endpoint

