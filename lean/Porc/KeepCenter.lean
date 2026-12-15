import Porc.Defect
import Porc.Reconstruct
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
DirectTail §5.2, equation (10). Choose one obstruction per nonidentity
coset of W/C, then count the bad linear maps on C. The argument also
works when W=C and the target of the random map has dimension zero.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.KeepCenter
open Defect
open scoped commutatorElement

variable {p u m : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- Each zero condition on a random map costs the whole target. If all
maps were bad, store their first offending index and translate each map
by an arbitrary target value at that point. -/
theorem avoid {I : Type*} [Finite I] (x : I → Vec p m)
    (hx : ∀ i, x i ≠ 0) (hi : Nat.card I < p^u) :
    ∃ f : Vec p m →ₗ[ZMod p] Vec p u, ∀ i, f (x i) ≠ 0 := by
  classical
  let F := Vec p m →ₗ[ZMod p] Vec p u
  have : Finite F := Module.finite_of_finite (ZMod p)
  have h (i : I) : ∃ j, x i j ≠ 0 := by
    by_contra! hn
    exact hx i (funext hn)
  choose j hj using h
  let T (i : I) (z : Vec p u) : F :=
    (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin m => ZMod p) (j i)).smulRight
      ((x i (j i))⁻¹ • z)
  have hT (i : I) (z : Vec p u) : T i z (x i) = z := by
    change x i (j i) • ((x i (j i))⁻¹ • z) = z
    rw [← mul_smul, mul_inv_cancel₀ (hj i), one_smul]
  by_contra! hall
  choose i hi' using hall
  let enc : F × Vec p u → I × F := fun a => (i a.1, a.1 + T (i a.1) a.2)
  have hinj : Function.Injective enc := by
    rintro ⟨f,z⟩ ⟨g,w⟩ he
    obtain ⟨ei,ef⟩ := Prod.mk.inj he
    change i f = i g at ei
    change f + T (i f) z = g + T (i g) w at ef
    have ev := LinearMap.congr_fun ef (x (i f))
    rw [LinearMap.add_apply, LinearMap.add_apply, hi', hT, ei, hi', hT, zero_add,
      zero_add] at ev
    subst w
    rw [ei] at ef
    exact Prod.ext (add_right_cancel ef) rfl
  have hcard := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_prod, Nat.card_prod, mul_comm (Nat.card F), Vec, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod] at hcard
  exact hi.not_ge (Nat.le_of_mul_le_mul_right hcard Nat.card_pos)

/-- Avoid any list of fewer than p^u nontrivial elements of the ambient
group. Elements outside C impose no condition. -/
theorem avoid_subgroup {I : Type*} [Finite I] (x : I → G)
    (hx : ∀ i, x i ≠ 1) (hi : Nat.card I < p^u) :
    ∃ Y : Subgroup G, Y ≤ centralDerived p G ∧
      Y.relIndex (centralDerived p G) ≤ p^u ∧ ∀ i, x i ∉ Y := by
  classical
  let C := centralDerived p G
  let J := {i : I // x i ∈ C}
  let e := centralCoordinates p G
  let v (j : J) := (e.symm ⟨x j.val,j.property⟩).toAdd
  have hv (j : J) : v j ≠ 0 := by
    intro hz
    have hz' : e.symm ⟨x j.val,j.property⟩ = 1 := hz
    exact hx j.val (congrArg Subtype.val (e.symm.map_eq_one_iff.mp hz'))
  have hj : Nat.card J < p^u :=
    (Nat.card_le_card_of_injective (fun j : J => j.val) Subtype.val_injective).trans_lt hi
  obtain ⟨f,hf⟩ := avoid v hv hj
  let φ : C →* Multiplicative (Vec p u) :=
    f.toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom
  let Y := φ.ker.map C.subtype
  have hy : Y ≤ C := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  refine ⟨Y,hy,?_,?_⟩
  · have h := Y.relIndex_mul_card C
    rw [inf_eq_left.mpr hy, show Nat.card Y = Nat.card φ.ker from
      Subgroup.card_map_of_injective C.subtype_injective] at h
    have he : Y.relIndex C = Nat.card φ.range := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card φ.ker)
      rw [h, mul_comm, Subgroup.card_ker_mul_card_range]
    change Y.relIndex C ≤ _
    rw [he]
    have ht := Nat.card_le_card_of_injective φ.range.subtype φ.range.subtype_injective
    change Nat.card φ.range ≤ Nat.card (Fin u → ZMod p) at ht
    rwa [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at ht
  · rintro i ⟨a,ha,he⟩
    let j : J := ⟨i,he ▸ a.property⟩
    apply hf j
    have eq : (⟨x j.val,j.property⟩ : C) = a := Subtype.ext he.symm
    unfold v
    rw [eq]
    exact (MonoidHom.mem_ker.mp ha : φ a = 1)

omit [Fact p.Prime] in
theorem card_image (Y W : Subgroup G) [Y.Normal] (h : Y ≤ W) :
    Nat.card (W.map (QuotientGroup.mk' Y)) * Nat.card Y = Nat.card W := by
  rw [← Reconstruct.card_lift_subgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr h]

omit [Fact p.Prime] [Finite G] in
theorem map_le (Y : Subgroup G) [Y.Normal] :
    (centralDerived p G).map (QuotientGroup.mk' Y) ≤ centralDerived p (G ⧸ Y) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hw,hz,hp⟩ := mem_centralDerived.mp hx
  refine mem_centralDerived.mpr ⟨?_,?_,?_⟩
  · rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective Y)]
    exact ⟨x,hw,rfl⟩
  · exact Subgroup.map_center_le_center (QuotientGroup.mk'_surjective Y) ⟨x,hz,rfl⟩
  · rw [← map_pow, hp, map_one]

omit [Fact p.Prime] [Finite G] in
theorem witness {w : G} (hw : w ∈ commutator G) (hn : w ∉ centralDerived p G) :
    ∃ z : G, z ≠ 1 ∧ ∀ (Y : Subgroup G) [Y.Normal],
      QuotientGroup.mk' Y w ∈ centralDerived p (G ⧸ Y) → z ∈ Y := by
  by_cases hp : w^p = 1
  · have hc : w ∉ Subgroup.center G :=
      fun h => hn (mem_centralDerived.mpr ⟨hw,h,hp⟩)
    rw [Subgroup.mem_center_iff] at hc
    obtain ⟨x,hx⟩ := not_forall.mp hc
    refine ⟨⁅x,w⁆,fun h => hx (commutatorElement_eq_one_iff_mul_comm.mp h),?_⟩
    intro Y _ hy
    rw [← QuotientGroup.ker_mk' Y, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (mem_centralDerived.mp hy).2.1 _
  · refine ⟨w^p,hp,?_⟩
    intro Y _ hy
    rw [← QuotientGroup.ker_mk' Y, MonoidHom.mem_ker, map_pow]
    exact (mem_centralDerived.mp hy).2.2

/-- Equation (10), including the rank-zero case. -/
theorem keep (hu : Nat.card (commutator G) = p^u * Nat.card (centralDerived p G)) :
    ∃ (Y : Subgroup G) (_ : Y.Normal), Y ≤ centralDerived p G ∧
      Y.relIndex (centralDerived p G) ≤ p^u ∧
      centralDerived p (G ⧸ Y) = (centralDerived p G).map (QuotientGroup.mk' Y) := by
  classical
  let C := centralDerived p G
  let q := QuotientGroup.mk' C
  let D := (commutator G).map q
  have hcw : C ≤ commutator G := fun _ h => (mem_centralDerived.mp h).1
  have hd : Nat.card D = p^u := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card C)
    exact (card_image C (commutator G) hcw).trans hu
  let I := {z : D // z ≠ 1}
  have hi : Nat.card I < p^u := by
    let _ := Fintype.ofFinite D
    rw [← hd, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := (1 : D)) (not_not.mpr rfl)
  have hr (i : I) : ∃ w : G, w ∈ commutator G ∧ q w = i.val.val := i.val.property
  choose w hw hw' using hr
  have hn (i : I) : w i ∉ C := by
    intro h
    apply i.property
    apply Subtype.ext
    rw [← hw']
    exact MonoidHom.mem_ker.mp (show w i ∈ q.ker by
      unfold q
      rw [QuotientGroup.ker_mk']
      exact h)
  choose z hz hz' using fun i => witness (hw i) (hn i)
  obtain ⟨Y,hy,hidx,hy'⟩ := avoid_subgroup z hz hi
  let _ : Y.Normal := Subgroup.normal_of_le_center
    (fun _ h => (mem_centralDerived.mp (hy h)).2.1)
  refine ⟨Y,inferInstance,hy,hidx,le_antisymm ?_ (map_le Y)⟩
  intro a ha
  have hwq : a ∈ (commutator G).map (QuotientGroup.mk' Y) := by
    rw [map_commutator_of_surjective (QuotientGroup.mk'_surjective Y)]
    exact (mem_centralDerived.mp ha).1
  obtain ⟨v,hv,rfl⟩ := hwq
  by_cases hvC : v ∈ C
  · exact ⟨v,hvC,rfl⟩
  exfalso
  let i : I := ⟨⟨q v,v,hv,rfl⟩, by
    intro e
    have h : q v = 1 := congrArg Subtype.val e
    apply hvC
    rw [← QuotientGroup.ker_mk' C, MonoidHom.mem_ker]
    exact h⟩
  have hdiff : w i * v⁻¹ ∈ C := by
    rw [← QuotientGroup.ker_mk' C, MonoidHom.mem_ker]
    change q _ = _
    rw [map_mul, hw', map_inv]
    exact mul_inv_cancel (q v)
  apply hy' i
  apply hz' i Y
  have hmul := (centralDerived p (G ⧸ Y)).mul_mem
    (map_le (p := p) Y ⟨_, hdiff, rfl⟩) ha
  rwa [← map_mul, inv_mul_cancel_right] at hmul

omit [Finite G] in
theorem frattini_map (Y : Subgroup G) [Y.Normal] (hY : Y ≤ frattini G) :
    (frattini G).map (QuotientGroup.mk' Y) = frattini (G ⧸ Y) := by
  let q := QuotientGroup.mk' Y
  have hq := QuotientGroup.mk'_surjective Y
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
    (frattini_le_comap_frattini_of_surjective hq)) ?_
  refine (Subgroup.map_comap_eq_self_of_surjective hq _).symm.le.trans (Subgroup.map_mono ?_)
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  have hm : (M.map q).comap q = M := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr]
    exact (QuotientGroup.ker_mk' Y).le.trans (hY.trans (frattini_le_coatom hM))
  have hmc : IsCoatom (M.map q) := by
    constructor
    · intro ht
      exact hM.1 (by rw [← hm, ht, Subgroup.comap_top])
    · intro L hL
      have hlt := (Subgroup.comap_lt_comap_of_surjective hq).mpr hL
      rw [hm] at hlt
      exact Subgroup.comap_injective hq (by rw [Subgroup.comap_top]; exact hM.2 _ hlt)
  exact (Subgroup.comap_mono (frattini_le_coatom hmc)).trans hm.le

omit [Finite G] in
theorem index_map (Y W : Subgroup G) [Y.Normal] (hy : Y ≤ W) :
    (W.map (QuotientGroup.mk' Y)).index = W.index := by
  rw [Subgroup.index_map, QuotientGroup.ker_mk', sup_eq_left.mpr hy,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Y), Subgroup.index_top, mul_one]

/-- The abelianization and the Frattini quotient retain their orders. -/
theorem same_indices (hG : IsPGroup p G) (Y : Subgroup G) [Y.Normal]
    (hy : Y ≤ centralDerived p G) :
    (commutator (G ⧸ Y)).index = (commutator G).index ∧
    (frattini (G ⧸ Y)).index = (frattini G).index := by
  have hw : Y ≤ commutator G := fun _ h => (mem_centralDerived.mp (hy h)).1
  have hf := hy.trans (centralDerived_le_frattini hG)
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective Y),
    ← frattini_map Y hf]
  exact ⟨index_map Y _ hw,index_map Y _ hf⟩

omit [Fact p.Prime] in
/-- The central index in the derived subgroup is unchanged. -/
theorem preserve (Y : Subgroup G) [Y.Normal] (hy : Y ≤ centralDerived p G)
    (he : centralDerived p (G ⧸ Y) = (centralDerived p G).map (QuotientGroup.mk' Y))
    (hu : Nat.card (commutator G) = p^u * Nat.card (centralDerived p G)) :
    Nat.card (commutator (G ⧸ Y)) = p^u * Nat.card (centralDerived p (G ⧸ Y)) := by
  have hw : Y ≤ commutator G := fun _ h => (mem_centralDerived.mp (hy h)).1
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card Y)
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective Y), he,
    card_image Y _ hw, mul_assoc, card_image Y _ hy, hu]

/-- If W has length w, the retained derived subgroup has length w' at
most 2u. The kernel has length y = w-w', and both quotient indices agree. -/
theorem keep_sizes {w : ℕ} (hG : IsPGroup p G)
    (hw : Nat.card (commutator G) = p^w)
    (hu : Nat.card (commutator G) = p^u * Nat.card (centralDerived p G)) :
    ∃ (Y : Subgroup G) (_ : Y.Normal) (y w' : ℕ),
      Y ≤ centralDerived p G ∧ Y.relIndex (centralDerived p G) ≤ p^u ∧
      centralDerived p (G ⧸ Y) = (centralDerived p G).map (QuotientGroup.mk' Y) ∧
      Nat.card Y = p^y ∧ Nat.card (commutator (G ⧸ Y)) = p^w' ∧
      Nat.card (commutator (G ⧸ Y)) = p^u * Nat.card (centralDerived p (G ⧸ Y)) ∧
      y + w' = w ∧ w' ≤ 2*u ∧
      (commutator (G ⧸ Y)).index = (commutator G).index ∧
      (frattini (G ⧸ Y)).index = (frattini G).index := by
  obtain ⟨Y,hn,hy,hidx,he⟩ := keep hu
  obtain ⟨y,hy'⟩ := IsPGroup.iff_card.mp (hG.to_subgroup Y)
  obtain ⟨w',hw'⟩ := IsPGroup.iff_card.mp ((hG.to_quotient Y).to_subgroup (commutator (G ⧸ Y)))
  have hpres := preserve Y hy he hu
  refine ⟨Y,hn,y,w',hy,hidx,he,hy',hw',hpres,?_,?_,same_indices hG Y hy⟩
  · apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    change p^(y+w') = p^w
    rw [pow_add, ← hy', ← hw', mul_comm, ← hw,
      ← map_commutator_of_surjective (QuotientGroup.mk'_surjective Y)]
    exact card_image Y _ (fun _ h => (mem_centralDerived.mp (hy h)).1)
  · have hq : Nat.card (centralDerived p (G ⧸ Y)) = Y.relIndex (centralDerived p G) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card Y)
      rw [he, card_image Y _ hy]
      have h := Y.relIndex_mul_card (centralDerived p G)
      rwa [inf_eq_left.mpr hy, eq_comm] at h
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← hw', hpres, hq, two_mul, pow_add]
    exact Nat.mul_le_mul_left _ hidx

/-- Convert the length of the chosen kernel into the total quotient order. -/
theorem quotient_card {n y : ℕ} (Y : Subgroup G) [Y.Normal]
    (hg : Nat.card G = p^n) (hy : Nat.card Y = p^y) :
    Nat.card (G ⧸ Y) = p^(n-y) := by
  have hle : y ≤ n := by
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← hy, ← hg]
    exact Nat.card_le_card_of_injective Y.subtype Y.subtype_injective
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card Y)
  rw [← Y.card_eq_card_quotient_mul_card_subgroup, hg, hy, ← pow_add, Nat.sub_add_cancel hle]

#print axioms quotient_card
#print axioms avoid
#print axioms keep
#print axioms keep_sizes
end Porc.KeepCenter
