import Porc.Recognition
import Porc.ModelTests
import Porc.Exhaustion
import Porc.Commutator

/-!
From the measured top and the exhausted kernel to concrete model coordinates.
A weight occurs three times on the first axis and once on each other
generator axis. The kernel uses one or two copies at each product weight.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Surjections

open Weights GroupHistogram Incidence
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (L : Labels (ZMod p))

abbrev TopIndex := Fin 3 ⊕ Index
abbrev OutputIndex := Σ i : Index, Fin (dim i)

def topWeight : TopIndex → (ZMod p)ˣ := Sum.elim (fun _ => xWeight L) (yWeight L)

def outputWeight (i : OutputIndex) : (ZMod p)ˣ := xWeight L * yWeight L i.1

theorem no_yy (i j k : Index) : xWeight L * yWeight L k ≠ yWeight L i * yWeight L j := by
  intro h
  have h' : L.val (Kind.y i).slot * L.val (Kind.y j).slot = L.val (Kind.z k).slot :=
    h.symm.trans (L.property.1.central_label L.property.2 k).symm
  cases (L.property.1.bracket_iff L.property.2 _ _ _).mp h'

private theorem y_weight_inj : Function.Injective (yWeight L) := by
  intro i j h
  by_contra hne
  exact (separated L).y_ne_y i j hne (congrArg Units.val h)

private theorem different_top (i : Index) : xWeight L ≠ yWeight L i :=
  fun h => (separated L).x_ne_y i (congrArg Units.val h)

private theorem fiber_top_x :
    Nat.card {i // topWeight L i = xWeight L} = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_sum_type]
  have hy (i : Index) : yWeight L i ≠ xWeight L := (different_top L i).symm
  simp [topWeight, hy]

private theorem fiber_top_y (i : Index) :
    Nat.card {j // topWeight L j = yWeight L i} = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_sum_type]
  simp [topWeight, different_top, (y_weight_inj L).eq_iff]

private theorem fiber_top_other (b : (ZMod p)ˣ) (hx : b ≠ xWeight L)
    (hy : ∀ i, b ≠ yWeight L i) : Nat.card {j // topWeight L j = b} = 0 := by
  let _ : IsEmpty {j // topWeight L j = b} :=
    ⟨by rintro ⟨i | i,h⟩; exact hx h.symm; exact hy i h.symm⟩
  exact Nat.card_of_isEmpty

variable {G : Type*} [Group G] (g : MulAut G)

theorem top_fibers (hs : ∀ i, shifted p g (L.val i) = Measurement.mult i)
    (hz : ∀ a, a ∉ Set.range L.val → shifted p g a = 0) (b : (ZMod p)ˣ) :
    Nat.card {i // topWeight L i = b} = Top.e p g b := by
  by_cases hb : b ∈ Set.range L.val
  · obtain ⟨i,rfl⟩ := hb
    have h1 : L.val i = 1 ↔ i = base := by
      exact ⟨fun h => L.property.1.injective (h.trans L.property.2.symm),
        fun h => (congrArg L.val h).trans L.property.2⟩
    have h := hs i
    rw [shifted, Measurement.mult] at h
    simp only [h1] at h
    by_cases hx : i = Measurement.x
    · subst i
      have he : Top.e p g (xWeight L) = 3 := by
        simpa [xWeight, Kind.slot, Measurement.x, letter, base, Subtype.ext_iff] using h
      exact (fiber_top_x L).trans he.symm
    rw [ite_eq_right hx] at h
    by_cases hy : ∃ j, i = Measurement.y j
    · obtain ⟨j,rfl⟩ := hy
      have he : Top.e p g (yWeight L j) = 1 := by
        simpa [yWeight, Kind.slot, Measurement.y, letter, base, Subtype.ext_iff] using h
      exact (fiber_top_y L j).trans he.symm
    have hy' := not_exists.mp hy
    simp only [slot_card hx hy'] at h
    have he : Top.e p g (L.val i) = 0 := by omega
    exact (fiber_top_other L (L.val i) (L.property.1.injective.ne hx)
      (fun j => L.property.1.injective.ne (hy' j))).trans he.symm
  · have h := hz b hb
    unfold shifted at h
    exact (fiber_top_other L b (fun e => hb ⟨Measurement.x, e.symm⟩)
      (fun i e => hb ⟨Measurement.y i, e.symm⟩)).trans (by omega)

theorem output_card : Fintype.card OutputIndex = 45 := by
  simp [OutputIndex, Index, dim, Fintype.card_sigma, Fintype.sum_sum_type]

theorem output_fibers (hd : ∀ i, dim i ≤ Top.e p g (xWeight L * yWeight L i))
    (b : (ZMod p)ˣ) : Nat.card {u // outputWeight L u = b} ≤ Top.e p g b := by
  by_cases h : b ∈ Set.range (fun i => xWeight L * yWeight L i)
  · obtain ⟨i,rfl⟩ := h
    refine le_trans ?_ (hd i)
    have hiff (j : Index) : xWeight L * yWeight L j = xWeight L * yWeight L i ↔ j = i :=
      ⟨fun h => y_weight_inj L (mul_left_cancel h), fun h => by rw [h]⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_sigma]
    simp [outputWeight, hiff]
  · let _ : IsEmpty {u // outputWeight L u = b} :=
      ⟨fun u => h ⟨u.val.1, u.property⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

section Splittings

variable (q : (G ⧸ Top.D p g) ≃* Multiplicative (TopIndex → ZMod p))
    (d : Top.D p g ≃* Multiplicative (OutputIndex → ZMod p))

private def topProj (a : G) : V3 (ZMod p) × (Index → ZMod p) :=
  let v := (q (QuotientGroup.mk' (Top.D p g) a)).toAdd
  (fun j => v (.inl j), fun i => v (.inr i))

private theorem topProj_mul (a b : G) : topProj g q (a*b) = topProj g q a + topProj g q b := by
  unfold topProj
  rw [map_mul, map_mul]
  rfl

private theorem topProj_surj : Function.Surjective (topProj g q) := by
  rintro ⟨r,t⟩
  let v := Multiplicative.ofAdd (Sum.elim r t)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (Top.D p g) (q.symm v)
  refine ⟨a, ?_⟩
  unfold topProj
  rw [ha, MulEquiv.apply_symm_apply]
  rfl

private theorem topProj_ker (a : G) : topProj g q a = 0 ↔ a ∈ Top.D p g := by
  let π := QuotientGroup.mk' (Top.D p g)
  constructor
  · intro h
    have he : q (π a) = q 1 := by
      rw [map_one]
      apply Multiplicative.toAdd.injective
      funext j
      cases j with
      | inl k => exact congrFun (congrArg Prod.fst h) k
      | inr i => exact congrFun (congrArg Prod.snd h) i
    exact (QuotientGroup.eq_one_iff _).mp (q.injective he)
  · intro h
    have he : QuotientGroup.mk' (Top.D p g) a = 1 := (QuotientGroup.eq_one_iff _).mpr h
    unfold topProj
    rw [he, map_one]
    rfl

abbrev OutputVector (p : ℕ) := ∀ i : Index, Fin (dim i) → ZMod p

private def collect (z : OutputVector p) : Multiplicative (OutputIndex → ZMod p) :=
  Multiplicative.ofAdd (fun i => z i.1 i.2)

private def kernelInc (z : OutputVector p) : G := (d.symm (collect z)).val

private theorem kernelInc_add (z w : OutputVector p) :
    kernelInc g d (z+w) = kernelInc g d z * kernelInc g d w := by
  unfold kernelInc
  rw [show collect (z+w) = collect z * collect w from rfl, map_mul]
  rfl

private theorem kernelInc_inj : Function.Injective (kernelInc g d) := by
  intro z w h
  have he : collect z = collect w := d.symm.injective (Subtype.ext h)
  exact funext fun i => funext fun j => congrArg (fun v => v.toAdd ⟨i,j⟩) he

private theorem kernelInc_iff (a : G) :
    a ∈ Top.D p g ↔ ∃ z, kernelInc g d z = a := by
  constructor
  · intro h
    let v : Top.D p g := ⟨a,h⟩
    let z : OutputVector p := fun i j => (d v).toAdd ⟨i,j⟩
    refine ⟨z, ?_⟩
    exact congrArg Subtype.val (d.symm_apply_apply v)
  · rintro ⟨z,rfl⟩
    exact (d.symm (collect z)).property

variable (hq : ∀ v i, (q (QuotientGroup.congr _ _ g (Top.stable_D p g) v)).toAdd i =
      (topWeight L i : ZMod p) * (q v).toAdd i)
    (hd : ∀ v i, (d (Commutator.subgroupAction g (Top.stable_D p g) v)).toAdd i =
      (outputWeight L i : ZMod p) * (d v).toAdd i)

include hq in
private theorem topProj_action (a : G) :
    topProj g q (g a) = ((xWeight L : ZMod p) • (topProj g q a).1,
      fun i => (yWeight L i : ZMod p) * (topProj g q a).2 i) := by
  let v := QuotientGroup.mk' (Top.D p g) a
  exact Prod.ext (funext fun j => hq v (.inl j)) (funext fun i => hq v (.inr i))

include hd in
private theorem kernelInc_action (z : OutputVector p) :
    g (kernelInc g d z) = kernelInc g d
      (fun i => ((xWeight L : ZMod p) * (yWeight L i : ZMod p)) • z i) := by
  let v := d.symm (collect z)
  have h : Commutator.subgroupAction g (Top.stable_D p g) v =
      d.symm (collect (fun i => ((xWeight L : ZMod p) * (yWeight L i : ZMod p)) • z i)) := by
    apply d.injective
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    funext i
    rw [hd, show d v = collect z from d.apply_symm_apply _]
    rfl
  exact congrArg Subtype.val h

include hq hd in
theorem raw_of_splittings (hs : Cocycle.Exhausted p (QuotientGroup.mk' (Top.D p g))) :
    ∃ s : Families (ZMod p),
      Nonempty {e : Model (rawMaps s) ≃* G // ∀ a, e (rawMarked L s a) = g (e a)} := by
  let π := QuotientGroup.mk' (Top.D p g)
  have hmem (z : OutputVector p) : kernelInc g d z ∈ π.ker :=
    MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr (d.symm (collect z)).property)
  let C : Model.CentralCoordinates (V3 (ZMod p)) (fun i : Index => Target (ZMod p) (dim i))
      (xWeight L) (yWeight L) g := {
    proj := topProj g q
    inc := kernelInc g d
    proj_mul := topProj_mul g q
    inc_add := kernelInc_add g d
    surj := topProj_surj g q
    inj := kernelInc_inj g d
    ker := fun a => (topProj_ker g q a).trans (kernelInc_iff g d a)
    central := fun z => hs.central p π (hmem z)
    proj_action := topProj_action L g q hq
    inc_action := kernelInc_action L g d hd }
  have kill (f : G → ZMod p) (hf : ∀ a b, f (a*b) = f a + f b) (z : OutputVector p) :
      f (C.inc z) = 0 := by
    have hχ : Top.IsChar p (MulEquiv.refl G) 1 f := ⟨hf, fun a => by simp⟩
    exact hχ.zero_of_mem_K (hs.ker_le_frattini p π (hmem z))
  obtain ⟨β,hβ,h⟩ := C.recognition (separated L) (no_yy L) kill
  exact ⟨fun i => ⟨β i, hβ i⟩, h⟩

end Splittings
end Porc.Surjections

#print axioms Porc.Surjections.top_fibers
#print axioms Porc.Surjections.output_fibers
#print axioms Porc.Surjections.raw_of_splittings
