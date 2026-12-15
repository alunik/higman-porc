import Porc.Realization

/-!
A frame specifies an extension with independent coordinates, without requiring
the designated kernel to exhaust the intrinsic central subgroup. We count
placements of a fixed subgroup by recording the induced endpoint maps, then
the shear for those fixed maps.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Porc.FreeFrame
open Cocycle ExactMass Endpoint

variable {p : ℕ} [Fact p.Prime] {G L : Type*} [Group G] [Group L]
  {ι : Type*} [Fintype ι] {g : MulAut G} {w : ι → (ZMod p)ˣ}
  [hw : Fact (Function.Injective w)] {y : ι → ℕ} {h : MulAut L} {S : Subgroup L}

def model (x : Data g w y) : BlockPair g w y :=
  (exists_blockData hw.out x).choose

theorem model_ker_le_D (x : Data g w y) :
    (model x).proj.ker ≤ Top.D p (model x).lift :=
  (exists_blockData hw.out x).choose_spec.choose

theorem model_class (x : Data g w y) :
    blockData hw.out (model x) (model_ker_le_D x) = x :=
  (exists_blockData hw.out x).choose_spec.choose_spec

/-- A frame and an identification taking its distinguished kernel onto S. -/
abbrev Place (g : MulAut G) (w : ι → (ZMod p)ˣ) [Fact (Function.Injective w)]
    (y : ι → ℕ) (h : MulAut L) (S : Subgroup L) :=
  Σ x : Data g w y, {e : MarkedIso (model x).lift h //
    (model x).proj.ker.map e.val.toMonoidHom = S}

#print axioms model_ker_le_D
#print axioms model_class

section Transport

variable {A : Type*} [AddCommGroup A] {a : AddAut A}
    {c d : Pair g a} {r : Ends g a} {e : c.Total ≃* d.Total}

theorem moves_ker_le_D (m : Moves c d r e) (hc : c.proj.ker ≤ Top.D p c.lift) :
    d.proj.ker ≤ Top.D p d.lift := by
  intro z hz
  obtain ⟨x,rfl⟩ := e.surjective z
  exact Top.map_D_le p (g := c.lift) (g' := d.lift) (f := e.toMonoidHom) m.lift
    ⟨x,hc ((m.preserves x).mp hz),rfl⟩

private abbrev Positioned (c : Pair g a) (h : MulAut L) (S : Subgroup L) :=
  {e : MarkedIso c.lift h // c.proj.ker.map e.val.toMonoidHom = S}

private theorem positioned_mem (u : Positioned c h S) (x : c.Total) :
    u.val.val x ∈ S ↔ x ∈ c.proj.ker := by
  obtain ⟨v,rfl⟩ := u
  rw [Subgroup.mem_map_equiv, v.val.symm_apply_apply]

private abbrev Arrow (c d : Pair g a) :=
  {e : MarkedIso c.lift d.lift // Preserves e.val}

private def positionEquiv (u : Positioned c h S) (d : Pair g a) :
    Positioned d h S ≃ Arrow c d where
  toFun v := ⟨u.val.trans v.val.symm, by
    intro x
    change v.val.val.symm (u.val.val x) ∈ d.proj.ker ↔ x ∈ c.proj.ker
    rw [← positioned_mem v, MulEquiv.apply_symm_apply, positioned_mem u]⟩
  invFun f := ⟨f.val.symm.trans u.val, by
    ext z
    obtain ⟨x,rfl⟩ := u.val.val.surjective z
    rw [Subgroup.mem_map_equiv, positioned_mem u]
    change f.val.val (u.val.val.symm (u.val.val x)) ∈ d.proj.ker ↔ x ∈ c.proj.ker
    rw [MulEquiv.symm_apply_apply]
    exact f.property x⟩
  left_inv v := by
    refine Subtype.ext (Subtype.ext (MulEquiv.ext fun x => ?_))
    change u.val.val (u.val.val.symm (v.val.val x)) = _
    rw [MulEquiv.apply_symm_apply]
  right_inv f := by
    refine Subtype.ext (Subtype.ext (MulEquiv.ext fun x => ?_))
    change f.val.val (u.val.val.symm (u.val.val x)) = _
    rw [MulEquiv.symm_apply_apply]

private abbrev Moving (c d : Pair g a) (r : Ends g a) :=
  {e : c.Total ≃* d.Total // Moves c d r e}

private def record (c d : Pair g a) : Arrow c d ≃ Σ r : Ends g a, Moving c d r where
  toFun f :=
    let t := exists_move f.property f.val.property
    ⟨t.choose, f.val.val, t.choose_spec⟩
  invFun v := ⟨⟨v.2.val,v.2.property.lift⟩,v.2.property.preserves⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r,e,m⟩
    apply Sigma.ext
    · exact (exists_move m.preserves m.lift).choose_spec.unique m
    · refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
      intro f
      change Moves c d (exists_move m.preserves m.lift).choose f ↔ Moves c d r f
      rw [(exists_move m.preserves m.lift).choose_spec.unique m]

/-- Once an endpoint change has been realized, all its realizations differ
by automorphisms fixing the endpoints. -/
private def differ (u : Moving c d r) : Moving c d r ≃ Pair.Iso c c :=
  Equiv.trans (show Moving c d r ≃ Moving c c 1 from
    { toFun := fun v => ⟨v.val.trans u.val.symm, by
        simpa only [inv_mul_cancel] using v.property.trans u.property.symm⟩
      invFun := fun v => ⟨v.val.trans u.val, by
        simpa only [mul_one] using v.property.trans u.property⟩
      left_inv := fun v => Subtype.ext (MulEquiv.ext fun x =>
        u.val.apply_symm_apply (v.val x))
      right_inv := fun v => Subtype.ext (MulEquiv.ext fun x =>
        u.val.symm_apply_apply (v.val x)) }) (isoEquiv c c).symm

end Transport

section Frames

private theorem target_exists (x : Data g w y) (r : BlockEnds g w y) :
    ∃ z : Data g w y, Nonempty (Moving (model x) (model z) r) := by
  let d := changeEnds (model x) r
  have hd : d.proj.ker ≤ Top.D p d.lift :=
    moves_ker_le_D (transport_moves (model x) r) (model_ker_le_D x)
  let z := blockData hw.out d hd
  obtain ⟨f⟩ := (blockData_eq_iff_iso hw.out d (model z) hd (model_ker_le_D z)).mp
    (model_class z)
  have ht := (transport_moves (model x) r).trans (isoEquiv d (model z) f).property
  rw [one_mul] at ht
  exact ⟨z,⟨⟨_,ht⟩⟩⟩

private theorem target_unique {x z t : Data g w y} {r : BlockEnds g w y}
    (u : Moving (model x) (model z) r) (v : Moving (model x) (model t) r) :
    z = t := by
  have hu := v.property.symm.trans u.property
  rw [mul_inv_cancel] at hu
  have he := (blockData_eq_iff_iso hw.out (model t) (model z)
    (model_ker_le_D t) (model_ker_le_D z)).mpr ⟨(isoEquiv _ _).symm ⟨_,hu⟩⟩
  rwa [model_class, model_class] at he

private def targetEquiv {x z : Data g w y} {r : BlockEnds g w y}
    (u : Moving (model x) (model z) r) :
    (Σ t : Data g w y, Moving (model x) (model t) r) ≃ Shears (Shear g w) y := by
  let i : Moving (model x) (model z) r → Σ t : Data g w y, Moving (model x) (model t) r :=
    fun v => ⟨z,v⟩
  have hi : Function.Bijective i := by
    constructor
    · exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨t,v⟩
      have he := target_unique u v
      subst t
      exact ⟨v,rfl⟩
  exact (Equiv.ofBijective i hi).symm.trans ((differ u).trans (isoEquivShears (model x)))

private def allTargets (x : Data g w y) (r : BlockEnds g w y) :
    (Σ t : Data g w y, Moving (model x) (model t) r) ≃ Shears (Shear g w) y :=
  targetEquiv (Classical.choice (target_exists x r).choose_spec)

/-- Choosing a single placement identifies every placement by its endpoint
change and a shear. The construction also works for zero-dimensional blocks. -/
def placeEquiv (u : Place g w y h S) :
    Place g w y h S ≃ BlockEnds g w y × Shears (Shear g w) y := by
  let x := u.1
  let e : Place g w y h S ≃
      Σ z : Data g w y, Σ r : BlockEnds g w y, Moving (model x) (model z) r :=
    Equiv.sigmaCongrRight fun z =>
      (positionEquiv u.2 (model z)).trans (record (model x) (model z))
  let swap : (Σ z : Data g w y, Σ r : BlockEnds g w y, Moving (model x) (model z) r) ≃
      (Σ r : BlockEnds g w y, Σ z : Data g w y, Moving (model x) (model z) r) :=
    ⟨fun v => ⟨v.2.1,v.1,v.2.2⟩, fun v => ⟨v.2.1,v.1,v.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact (e.trans swap).trans ((Equiv.sigmaCongrRight (allTargets x)).trans
    (Equiv.sigmaEquivProd _ _))

theorem card_place (hne : Nonempty (Place g w y h S)) :
    Nat.card (Place g w y h S) =
      Nat.card (BlockEnds g w y) * Nat.card (Shears (Shear g w) y) := by
  obtain ⟨u⟩ := hne
  rw [Nat.card_congr (placeEquiv u), Nat.card_prod]

end Frames

#print axioms placeEquiv
#print axioms card_place

end Porc.FreeFrame
