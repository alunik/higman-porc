import Porc.FrameSlots

/-!
Cost of the Frattini law and the remaining frame in the last step of the
tail estimate. The central coordinates and coset representatives are chosen
once for each law. They contribute no additional slots.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Porc.FrameCount
open Defect

variable {p n d t c : ℕ} [Fact p.Prime]

/-- A transversal with exactly one representative for each coset. -/
theorem exists_T {W : Type*} [Group W] [Finite W] (hW : Nat.card W = p^t) (hc : c ≤ t)
    (incl : Multiplicative (Vec p c) →* W) (hinj : Function.Injective incl)
    (hcen : incl.range ≤ Subgroup.center W) :
    ∃ T : Fin (p^(t-c)) → W, ∀ w, ∃ k u, w = T k * incl u := by
  let _ := Subgroup.normal_of_le_center hcen
  have hi : Nat.card incl.range = p ^ c := by
    let e : Multiplicative (Vec p c) ≃ incl.range := Equiv.ofInjective incl hinj
    rw [← Nat.card_congr e, Nat.card_congr Multiplicative.toAdd]
    simp [Vec]
  have hq : Nat.card (W ⧸ incl.range) = p ^ (t-c) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p ^ c from pow_pos (Fact.out : p.Prime).pos _)
    rw [← pow_add, Nat.sub_add_cancel hc, ← hW, ← hi,
      ← incl.range.card_eq_card_quotient_mul_card_subgroup]
  let q := QuotientGroup.mk' incl.range
  let e := Finite.equivFinOfCardEq hq
  choose s hs using QuotientGroup.mk'_surjective incl.range
  refine ⟨fun k => s (e.symm k), fun w => ?_⟩
  have he : q (s (e.symm (e (q w)))) = q w := by
    rw [Equiv.symm_apply_apply]
    exact hs _
  have hm : (s (e.symm (e (q w))))⁻¹ * w ∈ incl.range := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  obtain ⟨u,hu⟩ := hm
  exact ⟨e (q w),u,(eq_inv_mul_iff_mul_eq.mp hu).symm⟩

variable {G H : Type*} [Group G] [Group H]

/-- Choose the common central inclusion in a representative Frattini group. -/
theorem lift [Finite G] (hG : IsPGroup p G)
    (i : Multiplicative (Vec p c) ≃* centralDerived p G) :
    ∃ incl : Multiplicative (Vec p c) →* frattini G, Function.Injective incl ∧
      incl.range ≤ Subgroup.center (frattini G) ∧ ∀ u, (incl u).val = (i u).val := by
  let incl := (Subgroup.inclusion (centralDerived_le_frattini hG)).comp i.toMonoidHom
  refine ⟨incl, ?_, ?_, fun _ => rfl⟩
  · exact (Subgroup.inclusion_injective (centralDerived_le_frattini hG)).comp i.injective
  · rintro _ ⟨u,rfl⟩
    exact Subgroup.mem_center_iff.mpr fun z => Subtype.ext
      (Subgroup.mem_center_iff.mp (mem_centralDerived.mp (i u).property).2.1 z.val)

/-- Transfer the central coordinates to another realization of the same law. -/
theorem transport [Finite H] (hH : IsPGroup p H)
    (i : Multiplicative (Vec p c) ≃* centralDerived p G)
    (incl : Multiplicative (Vec p c) →* frattini G) (hincl : ∀ u, (incl u).val = (i u).val)
    (e : frattini G ≃* frattini H)
    (he : ∀ z, (e z).val ∈ centralDerived p H ↔ z.val ∈ centralDerived p G) :
    ∃ i' : Multiplicative (Vec p c) ≃* centralDerived p H,
      ∀ u, (e (incl u)).val = (i' u).val := by
  let f := ((frattini H).subtype.comp (e.toMonoidHom.comp incl)).codRestrict
    (centralDerived p H) (fun u => (he (incl u)).mpr (by rw [hincl]; exact (i u).property))
  have hi : Function.Injective f := by
    intro u v huv
    have h : incl u = incl v := e.injective (Subtype.ext (congrArg (fun z : centralDerived p H => z.val) huv))
    exact i.injective (Subtype.ext ((hincl u).symm.trans
      ((congrArg Subtype.val h).trans (hincl v))))
  have hs : Function.Surjective f := by
    intro v
    let z : frattini H := ⟨v.val, centralDerived_le_frattini hH v.property⟩
    have hz : (e.symm z).val ∈ centralDerived p G :=
      (he _).mp (by rw [MulEquiv.apply_symm_apply]; exact v.property)
    obtain ⟨u,hu⟩ := i.surjective ⟨_,hz⟩
    have hu' : incl u = e.symm z := Subtype.ext ((hincl u).trans (congrArg Subtype.val hu))
    refine ⟨u,Subtype.ext ?_⟩
    change (e (incl u)).val = v.val
    rw [hu',MulEquiv.apply_symm_apply]
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩, fun _ => rfl⟩

#print axioms exists_T
#print axioms lift
#print axioms transport

omit [Fact p.Prime] in
/-- Add the cost of the law to the uniform cost of a frame for that law.
The family need not have a common underlying carrier. -/
theorem card_sigma {J : Type*} [Finite J]
    (hJ : Nat.card J ≤ p^(t*t+t*(t-c).choose 2)) (hn : d+t=n)
    (F : J → Type*) [∀ j, Finite (F j)]
    (hF : ∀ j, Nat.card (F j) ≤ p^(d*(t-c)*t + d*t + (t-c)*d.choose 2 + (d+t)^2)) :
    Nat.card (Σ j, F j) ≤ p^Automorphism.slots n d c := by
  let _ : Fintype J := Fintype.ofFinite _
  let b := d*(t-c)*t + d*t + (t-c)*d.choose 2 + (d+t)^2
  calc
    _ = ∑ j, Nat.card (F j) := Nat.card_sigma
    _ ≤ ∑ _ : J, p^b := Finset.sum_le_sum fun j _ => hF j
    _ = Nat.card J * p^b := by simp [Nat.card_eq_fintype_card]
    _ ≤ p^(t*t+t*(t-c).choose 2) * p^b := Nat.mul_le_mul_right _ hJ
    _ = _ := by
      rw [← pow_add, ← hn, Automorphism.slots, Nat.add_sub_cancel_left]
      dsimp [b]
      congr 1
      ring

#print axioms card_sigma

/-- Combined count for the realized central laws and their admissible frames. -/
theorem card {J : Type*} [Finite J]
    (hJ : Nat.card J ≤ p^(t*t+t*(t-c).choose 2)) (hn : d+t=n) (hc : c ≤ t)
    (W : J → Type*) [∀ j, Group (W j)] [∀ j, Finite (W j)]
    (hW : ∀ j, Nat.card (W j) = p^t)
    (incl : ∀ j, Multiplicative (Vec p c) →* W j)
    (hinj : ∀ j, Function.Injective (incl j))
    (hcen : ∀ j, (incl j).range ≤ Subgroup.center (W j))
    (T : ∀ j, Fin (p^(t-c)) → W j)
    (hT : ∀ j w, ∃ k u, w=T j k * incl j u) :
    Nat.card (Σ j : J, {F // FrameBase.Good (d:=d) (incl j) (T j) F}) ≤
      p^Automorphism.slots n d c :=
  card_sigma hJ hn (fun j => {F // FrameBase.Good (d:=d) (incl j) (T j) F})
    fun j => FrameSlots.card (d:=d) (hW j) hc (incl j) (hinj j) (hcen j) (T j) (hT j)

#print axioms card

end Porc.FrameCount
