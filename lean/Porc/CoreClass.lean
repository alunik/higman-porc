import Porc.SplitWeight

/-!
Splitting off a scalar elementary factor on the fixed carriers of the group count.
Cancellation uses injectivity of the first diagonal block of a marked isomorphism
and of that of its inverse, even when the two factors have different sizes.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.CoreClass

open Endpoint GroupHistogram SplitWeight
open scoped Classical

section Cancellation

variable {G H P Q : Type*} [Group G] [Group H] [CommGroup P] [CommGroup Q]
    {g : MulAut G} {h : MulAut H} {k : MulAut P} {l : MulAut Q}

private abbrev Iso (g : MulAut G) (k : MulAut P) (h : MulAut H) (l : MulAut Q) :=
  MarkedIso (MulEquiv.prodCongr g k) (MulEquiv.prodCongr h l)

private def first (e : Iso g k h l) : G →* H :=
  (MonoidHom.fst H Q).comp (e.val.toMonoidHom.comp (MonoidHom.inl G P))

private def outgoing (e : Iso g k h l) : Outgoing g l :=
  ⟨(MonoidHom.snd H Q).comp (e.val.toMonoidHom.comp (MonoidHom.inl G P)), by
    intro x
    have he := congrArg Prod.snd (e.property (x,1))
    change (e.val (g x, k 1)).2 = l (e.val (x,1)).2 at he
    rw [map_one] at he
    exact he⟩

private def incoming (e : Iso g k h l) : Incoming h k :=
  ⟨(MonoidHom.fst H Q).comp (e.val.toMonoidHom.comp (MonoidHom.inr G P)), by
    constructor
    · intro y
      have he := congrArg Prod.fst (e.property (1,y))
      change (e.val (g 1, k y)).1 = h (e.val (1,y)).1 at he
      rw [map_one] at he
      exact he
    · intro y
      apply Subgroup.mem_center_iff.mpr
      intro x
      obtain ⟨z,hz⟩ := e.val.surjective (x,1)
      have hc : z * (1,y) = (1,y) * z := Prod.ext (by simp) (mul_comm _ _)
      have he := congrArg e.val hc
      rw [map_mul, map_mul, hz] at he
      exact congrArg Prod.fst he⟩

private theorem first_injective (hr : SplitWeight.Reduced g l) (e : Iso g k h l) :
    Function.Injective (first e) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have he : e.val (x,1) = (1,(outgoing e).val x) := Prod.ext hx rfl
  have hi : (incoming e.symm).val ((outgoing e).val x) = x := by
    change (e.val.symm (1,(outgoing e).val x)).1 = x
    rw [← he, MulEquiv.symm_apply_apply]
  have hb : (outgoing e).val x = 1 :=
    (congrArg (outgoing e).val hi).symm.trans (hr _ _ _)
  rw [hb, map_one] at hi
  exact hi.symm

/-- A product isomorphism identifies the cores provided both cross composites vanish. -/
theorem cancel_core [Finite H] (hr : SplitWeight.Reduced g l)
    (hr' : SplitWeight.Reduced h k) (e : MarkedIso (MulEquiv.prodCongr g k)
      (MulEquiv.prodCongr h l)) : Nonempty (MarkedIso g h) := by
  have hi := first_injective hr e
  have hb := Finite.injective_iff_bijective.mp (hi.comp (first_injective hr' e.symm))
  have hs : Function.Surjective (first e) := by
    intro y
    obtain ⟨x,hx⟩ := hb.2 y
    exact ⟨first e.symm x,hx⟩
  refine ⟨⟨MulEquiv.ofBijective (first e) ⟨hi,hs⟩, ?_⟩⟩
  intro x
  have he := congrArg Prod.fst (e.property (x,1))
  change (e.val (g x, k 1)).1 = h (e.val (x,1)).1 at he
  rw [map_one] at he
  exact he

end Cancellation

variable {p d n s d' s' : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ}
    {G H : Type*} [Group G] [Group H] {g : MulAut G} {h : MulAut H}

/-- No visible central scalar line at the chosen mark. -/
def Reduced (a : (ZMod p)ˣ) (b : Object d p) : Prop :=
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  Top.Z p (automorphism b.out) a ≤ Top.K p (automorphism b.out) a

/-- The target object represents the product of the core with s scalar lines. -/
abbrev ProductLabel (a : (ZMod p)ˣ) (b : Object d p) (s : ℕ) (o : Object n p) :=
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  OnLabel (MulEquiv.prodCongr (automorphism b.out) (action (fun _ : Fin s => a))) o.out

theorem reduced_of_iso (e : MarkedIso g h) (hr : Top.Z p g a ≤ Top.K p g a) :
    Top.Z p h a ≤ Top.K p h a := by
  intro x hx
  have hz : e.val.symm x ∈ Top.Z p g a :=
    Top.map_Z_le p a (f := e.symm.val.toMonoidHom) e.symm.val.surjective
      e.symm.property ⟨x,hx,rfl⟩
  exact Top.map_K_le p a (f := e.val.toMonoidHom) e.property
    ⟨_,hr hz,e.val.apply_symm_apply x⟩

theorem summand_iso [Finite G] (R : Top.CentralSplit p g {a}) :
    ∃ t : ℕ, Nonempty (MarkedIso (action (fun _ : Fin t => a)) R.summandAut) := by
  let w : Unit → (ZMod p)ˣ := fun _ => a
  let s := Top.e p R.summandAut a
  let m : Unit → ℕ := fun _ => s
  have hw : Function.Injective w := fun _ _ _ => Subsingleton.elim _ _
  have hs : ∀ x, x ∈ ({a} : Finset _) ↔ x ∈ Set.range w := by
    intro x
    simp [w, eq_comm]
  let d : Fin s ≃ (Σ i, Fin (m i)) :=
    ⟨fun j => ⟨(),j⟩, fun i => i.2, fun _ => rfl, fun _ => rfl⟩
  let u : MarkedIso (action (fun _ : Fin s => a)) (action (Cocycle.blockWeights w m)) :=
    reindex d fun _ => rfl
  exact ⟨s,⟨u.trans (summandIso R hw hs).symm⟩⟩

private theorem iso_card (e : MarkedIso g h) : Nat.card G = Nat.card H :=
  Nat.card_congr e.val.toEquiv

private def iso_refl (g : MulAut G) : MarkedIso g g := ⟨MulEquiv.refl _, fun _ => rfl⟩

theorem product_card (p d s : ℕ) [Fact p.Prime] :
    Nat.card (Fin (p ^ d) × SplitWeight.Vector p (Fin s)) = p ^ (d + s) := by
  rw [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd (α := Fin s → ZMod p)),
    Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, pow_add]

variable {b : Object d p} {b' : Object d' p} {o o' : Object n p}

theorem product_length (e : ProductLabel a b s o) : d + s = n := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  change p ^ (d + s) = p ^ n
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  rw [← product_card, iso_card (g := MulEquiv.prodCongr (automorphism b.out)
    (action (fun _ : Fin s => a))) (h := automorphism o.out) e, Nat.card_fin]

theorem exists_product (a : (ZMod p)ˣ) (b : Object d p) (s : ℕ) (hn : d + s = n) :
    ∃ o : Object n p, Nonempty (ProductLabel a b s o) := by
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  exact exists_label (MulEquiv.prodCongr (automorphism b.out) (action (fun _ : Fin s => a)))
    ((product_card p d s).trans (congrArg (p ^ ·) hn))

theorem unique_product (e : ProductLabel a b s o) (e' : ProductLabel a b s o') :
    o = o' := by
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  exact obj_eq_of_label e e'

theorem exists_core (a : (ZMod p)ˣ) (o : Object n p) :
    ∃ (d : ℕ) (b : Object d p) (s : ℕ), d + s = n ∧ Reduced a b ∧
      Nonempty (ProductLabel a b s o) := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  let g := automorphism o.out
  obtain ⟨R⟩ := Top.CentralSplit.exists_split p g {a}
  obtain ⟨s,⟨f⟩⟩ := summand_iso R
  have hd := R.core.card_subgroup_dvd_card
  rw [Nat.card_fin] at hd
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  obtain ⟨b,⟨e⟩⟩ := exists_label R.coreAut hd
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  have hr : Reduced a b := reduced_of_iso (g := R.coreAut) (h := automorphism b.out)
    e (R.core_reduced a (by simp))
  let u : MarkedIso (MulEquiv.prodCongr (automorphism b.out) (action (fun _ : Fin s => a)))
      (MulEquiv.prodCongr R.coreAut R.summandAut) :=
    prodIso (MarkedIso.symm (g := R.coreAut) (b := automorphism b.out) e) f
  let v : MarkedIso (MulEquiv.prodCongr R.coreAut R.summandAut) g :=
    ⟨R.productEquiv, R.productEquiv_eqv⟩
  let w : ProductLabel a b s o := u.trans v
  exact ⟨d,b,s,product_length w,hr,⟨w⟩⟩

theorem unique_core (hr : Reduced a b) (hr' : Reduced a b')
    (e : ProductLabel a b s o) (e' : ProductLabel a b' s' o) :
    d = d' ∧ s = s' ∧ HEq b b' := by
  have hi : Nonempty (@MarkedIso (Fin (p ^ d)) (Fin (p ^ d')) b.out.val.2 b'.out.val.2
      (automorphism b.out) (automorphism b'.out)) := by
    let _ : Group (Fin (p ^ n)) := o.out.val.2
    let _ : Group (Fin (p ^ d)) := b.out.val.2
    let _ : Group (Fin (p ^ d')) := b'.out.val.2
    let u : MarkedIso (MulEquiv.prodCongr (automorphism b.out) (action (fun _ : Fin s => a)))
        (automorphism o.out) := e
    let v : MarkedIso (MulEquiv.prodCongr (automorphism b'.out) (action (fun _ : Fin s' => a)))
        (automorphism o.out) := e'
    exact cancel_core (reduced_of_Z_le_K (fun _ => hr))
      (reduced_of_Z_le_K (fun _ => hr')) (u.trans v.symm)
  obtain ⟨i⟩ := hi
  have hd : d = d' := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    simpa using (@iso_card _ _ b.out.val.2 b'.out.val.2 _ _ i)
  have hs := product_length e
  have hs' := product_length e'
  refine ⟨hd,by omega,?_⟩
  subst d'
  let _ : Group (Fin (p ^ d)) := b.out.val.2
  have id : OnLabel (automorphism b.out) b.out := iso_refl (automorphism b.out)
  exact heq_of_eq (obj_eq_of_label id i)

#print axioms cancel_core
#print axioms exists_product
#print axioms unique_product
#print axioms exists_core
#print axioms unique_core

end Porc.CoreClass
