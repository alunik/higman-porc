import Porc.CoreFormula
import Porc.CoreClass

/-!
Uniqueness in the simultaneous quotient decomposition. Equal labels fix the
intrinsic kernel. Cancellation identifies the reduced bases, and the split
top of the kernel recovers every coordinate of its multiplicity vector.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.CoreFormula
open Endpoint GroupHistogram Cocycle

variable {p : ℕ} [Fact p.Prime]

section Middle
variable {G H L : Type*} [Group G] [Group H] [Group L]
  {g : MulAut G} {h : MulAut H} {l : MulAut L}
  {ι ι' : Type*} {w : ι → (ZMod p)ˣ} {w' : ι' → (ZMod p)ˣ}
  {d : ι → ℕ} {d' : ι' → ℕ}

/-- Two quotient maps with the same intrinsic kernel give isomorphic
marked quotients, even if their kernel coordinates are indexed differently. -/
theorem middle_quotient_iso (u : IsMiddle g w d l) (v : IsMiddle h w' d' l)
    (hk : (⨆ i, Top.C p l (w i)) = ⨆ i, Top.C p l (w' i)) :
    Nonempty (MarkedIso g h) := by
  obtain ⟨S,hs,_,hs'⟩ := u
  obtain ⟨T,ht,_,ht'⟩ := v
  have he : S.rightHom.ker = T.rightHom.ker := hs.trans (hk.trans ht.symm)
  let e := QuotientGroup.liftEquiv S.rightHom.ker S.rightHom_surjective rfl
  let f := QuotientGroup.liftEquiv S.rightHom.ker T.rightHom_surjective he
  let i := e.symm.trans f
  have hi (x : L) : i (S.rightHom x) = T.rightHom x := by
    change f (e.symm (e (QuotientGroup.mk' _ x))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨⟨i,?_⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := S.rightHom_surjective y
  rw [← hs',hi,hi,ht']

private def rangeEquiv {A : Type*} [Group A] (f : A →* L)
    (hf : Function.Injective f) : A ≃* f.range :=
  { Equiv.ofInjective f hf with
    map_mul' := fun x y => Subtype.ext (f.map_mul x y) }

/-- The kernel itself has a canonical marked isomorphism type. -/
theorem middle_dimensions [Fintype ι] (hw : Function.Injective w) {t : ι → ℕ}
    (u : IsMiddle g w d l) (v : IsMiddle h w t l) : d = t := by
  obtain ⟨S,hs,hs',_⟩ := u
  obtain ⟨T,ht,ht',_⟩ := v
  have he : S.inl.range = T.inl.range := by
    rw [S.range_inl_eq_ker_rightHom,T.range_inl_eq_ker_rightHom,hs,ht]
  let e := rangeEquiv S.inl S.inl_injective
  let f := rangeEquiv T.inl T.inl_injective
  let i := (e.trans (MulEquiv.subgroupCongr he)).trans f.symm
  have hi (x) : T.inl (i x) = S.inl x := by
    change (f (f.symm (MulEquiv.subgroupCongr he (e x)))).val = _
    rw [f.apply_symm_apply]
    rfl
  let a := AddEquiv.toMultiplicative (diagonal (blockWeights w d))
  let b := AddEquiv.toMultiplicative (diagonal (blockWeights w t))
  have hi' (x) : i (a x) = b (i x) := by
    apply T.inl_injective
    rw [hi]
    exact (hs' x.toAdd).symm.trans ((congrArg l (hi x).symm).trans (ht' (i x).toAdd))
  funext j
  have htj := shifted_of_equiv p a b i hi' (w j)
  unfold shifted a b at htj
  rw [DirectProduct.e_block w hw,DirectProduct.e_block w hw] at htj
  exact Nat.add_right_cancel htj

end Middle

variable {κ : Type} {r n B : ℕ} {m m' : κ → ℕ} {A A' : Base κ p B}

private theorem base_eq (hl : A.labels = A'.labels) (hu : A.unit = A'.unit)
    (e : MarkedIso A.g A'.g) : A = A' := by
  have hn : A.n = A'.n := by
    apply Fin.ext
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    exact (Nat.card_fin _).symm.trans
      ((Nat.card_congr e.val.toEquiv).trans (Nat.card_fin _))
  cases A with
  | mk hp k o l u =>
    cases A' with
    | mk hp' k' o' l' u' =>
      dsimp at hn hl hu
      subst k' l' u'
      let X : Base κ p B := ⟨hp,k,o,l,u⟩
      have id : OnLabel X.g o.out := ⟨MulEquiv.refl X.Carrier, fun _ => rfl⟩
      have ho : o = o' := obj_eq_of_label id e
      subst o'
      rfl

variable [Fintype κ]

theorem Base.eq_of_padded_iso (hA : A.Supported) (hA' : A'.Supported)
    (hl : A.labels = A'.labels) (e : MarkedIso (A.padded m) (A'.padded m')) :
    A = A' := by
  have hu : A.unit = A'.unit := hA.1 (hA.2.1.trans (by rw [hl,hA'.2.1]))
  have hr (a : (ZMod p)ˣ) : Top.Z p A.g a ≤ Top.K p A.g a :=
    (hA.2.2.2 a).trans (Top.D_le_K p A.g a)
  have hr' (a : (ZMod p)ˣ) : Top.Z p A'.g a ≤ Top.K p A'.g a :=
    (hA'.2.2.2 a).trans (Top.D_le_K p A'.g a)
  have hh : Nonempty (MarkedIso A.g A'.g) := CoreClass.cancel_core
    (SplitWeight.reduced_of_Z_le_K (fun _ => hr _))
    (SplitWeight.reduced_of_Z_le_K (fun _ => hr' _)) e
  exact base_eq hl hu (Classical.choice hh)

omit [Fintype κ] in
private theorem kernel_eq {L : Type*} [Group L] (l : MulAut L)
    (hl : A.labels = A'.labels) :
    (⨆ i, Top.C p l (A.outputs i)) = ⨆ i, Top.C p l (A'.outputs i) := by
  unfold Base.outputs Base.Out Base.prodLabel
  rw [hl]

theorem unique_fitting {x y : QuotientIndex κ p r B} {o : Object n p}
    (hx : x ∈ fitting p r B m) (hy : y ∈ fitting p r B m)
    (hl : x.1.labels = y.1.labels)
    (ho : o ∈ x.1.fiber n m (c x)) (ho' : o ∈ y.1.fiber n m (c y)) :
    x = y := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  let l := automorphism o.out
  have u : IsMiddle (x.1.padded m) x.1.outputs (c x) l :=
    (mem_fiber o).mp ho
  have v : IsMiddle (y.1.padded m) y.1.outputs (c y) l :=
    (mem_fiber o).mp ho'
  obtain ⟨e⟩ := middle_quotient_iso u v (kernel_eq l hl)
  have hxy := Base.eq_of_padded_iso (mem_fitting.mp hx).1 (mem_fitting.mp hy).1 hl e
  rcases x with ⟨A,d⟩
  rcases y with ⟨A',d'⟩
  change A = A' at hxy
  subst A'
  have hd : d = d' := funext fun j =>
    Fin.ext (congrFun (middle_dimensions Subtype.val_injective u v) j)
  subst d'
  rfl

#print axioms middle_quotient_iso
#print axioms middle_dimensions
#print axioms Base.eq_of_padded_iso
#print axioms unique_fitting
end Porc.CoreFormula
