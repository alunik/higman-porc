import Porc.DiagonalTop
import Porc.Commutator
import Porc.Exhaustion
import Porc.LabelDimensions

/-!
The identity slot in the cubic incidence test. Inflation and its quotient
are treated separately, so the action on the full cohomology group need
not be semisimple.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Identity

open Cocycle Weights Measurement GroupHistogram
open Module

variable {p : ℕ} [Fact p.Prime]

/-- The equality case of the inflation bound supplies all three hypotheses
of the commutator and power tests. -/
theorem conditions {G : Type*} [Group G] {D : Subgroup G} [D.Normal]
    (hs : Exhausted p (QuotientGroup.mk' D)) : Commutator.Conditions p D := by
  have hc := hs.central p _
  have he := hs.exponent p _
  have hf := hs.ker_le_frattini p _
  rw [QuotientGroup.ker_mk'] at hc he hf
  refine ⟨hc, he, ?_⟩
  intro f h d
  exact (Top.mem_K p (MulEquiv.refl G) 1).mp (hf d.property) f
    ⟨h, fun x => by simp⟩

/-- If the source has no eigenvectors at a given scalar, then neither does
the image. The difference operator restricts to an automorphism of the kernel. -/
theorem image_vanish {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V]
    (F : V →ₗ[k] W) (T : V →ₗ[k] V) (S : W →ₗ[k] W)
    (h : ∀ v, F (T v) = S (F v)) (a : k)
    (hz : finrank k (LinearMap.ker (T - a • LinearMap.id)) = 0)
    (w : W) (hw : S w = a • w) (hw' : w ∈ LinearMap.range F) : w = 0 := by
  let A := T - a • LinearMap.id
  have ha : Function.Injective A :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have hA (v : V) : F (A v) = S (F v) - a • F v := by
    change F (T v - a • v) = _
    rw [map_sub, h, map_smul]
  let B : F.ker →ₗ[k] F.ker := (A.comp F.ker.subtype).codRestrict F.ker (by
    intro x
    rw [LinearMap.mem_ker]
    change F (A x.val) = 0
    rw [hA, LinearMap.mem_ker.mp x.property, map_zero, smul_zero, sub_zero])
  have hb : Function.Injective B := fun _ _ e => Subtype.ext (ha (congrArg Subtype.val e))
  obtain ⟨v, rfl⟩ := hw'
  have hv : A v ∈ F.ker := LinearMap.mem_ker.mpr (by rw [hA, hw, sub_self])
  obtain ⟨x, hx⟩ := (LinearMap.surjective_of_injective hb) ⟨A v, hv⟩
  have he : x.val = v := ha (congrArg Subtype.val hx)
  exact he ▸ LinearMap.mem_ker.mp x.property

/-- When the quotient contributes no eigenvectors, every positive measured
dimension must be detected by the two tests in (D). -/
theorem detected {G : Type} [Group G] [Finite G] {D : Subgroup G} [D.Normal]
    (g : MulAut G) (hg : D.map g.toMonoidHom = D) (a : (ZMod p)ˣ)
    (hz : finrank (ZMod p) (LinearMap.ker
      (pull (ZMod p) (QuotientGroup.congr D D g hg) - (a : ZMod p) • LinearMap.id)) = 0)
    (hpos : 0 < eigendim p g a) :
    ∃ u : E (ZMod p) G, pull (ZMod p) g u = (a : ZMod p) • u ∧
      u ∉ LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D)) := by
  let H := LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)
  have hn : H ≠ ⊥ := by
    intro h
    change 0 < (finrank (ZMod p) H : ℤ) at hpos
    rw [h] at hpos
    simp at hpos
  obtain ⟨u, hu, hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : pull (ZMod p) g u = (a : ZMod p) • u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
  refine ⟨u, he, fun hm => hu' ?_⟩
  exact image_vanish (inflate (ZMod p) (QuotientGroup.mk' D)) _ _
    (inflate_pull _ _ g (QuotientGroup.congr D D g hg) (fun _ => rfl)) _ hz u he hm

private theorem fiber_card {ι A : Type*} (n : ι → ℕ) (f : ι → A) (hf : Function.Injective f)
    (i : ι) :
    Nat.card {x : Σ a, Fin (n a) // f x.1 = f i} = n i := by
  let e : Fin (n i) → {x : Σ a, Fin (n a) // f x.1 = f i} := fun j => ⟨⟨i,j⟩,rfl⟩
  have hb : Function.Bijective e := by
    constructor
    · intro x y h
      simpa [e] using h
    · rintro ⟨⟨j, x⟩, h⟩
      have : j = i := hf h
      subst j
      exact ⟨x,rfl⟩
  rw [← Nat.card_eq_of_bijective e hb, Nat.card_fin]

abbrev CentralIndex := Σ i, Fin (Surjections.dim i)

theorem card_centralIndex : Fintype.card CentralIndex = 45 := by
  simp [CentralIndex, Fintype.card_sigma, Fintype.sum_sum_type,
    Surjections.dim, Surjections.Index]

def centralWeight (L : I → (ZMod p)ˣ) (i : Surjections.Index) := L x * L (y i)

theorem centralWeight_injective {L : I → (ZMod p)ˣ} (he : ExactTable L) :
    Function.Injective (centralWeight L) := by
  intro i j h
  have heq : y i = y j := he.injective (mul_left_cancel (show L x * L (y i) = L x * L (y j) from h))
  simpa [y, letter, Subtype.ext_iff] using heq

theorem central_fibers {G : Type*} [Group G] (g : MulAut G)
    (L : I → (ZMod p)ˣ) (he : ExactTable L)
    (hd : ∀ i : Surjections.Index, Surjections.dim i ≤ Top.e p g (L x * L (y i)))
    (a : (ZMod p)ˣ) :
    Nat.card {j : CentralIndex // centralWeight L j.1 = a} ≤ Top.e p g a := by
  by_cases ha : a ∈ Set.range (centralWeight L)
  · obtain ⟨i,rfl⟩ := ha
    rw [fiber_card Surjections.dim _ (centralWeight_injective he)]
    exact hd i
  · have : IsEmpty {j : CentralIndex // centralWeight L j.1 = a} :=
      ⟨fun j => ha ⟨j.val.1,j.property⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

abbrev TopIndex (p : ℕ) {G : Type*} [Group G] (g : MulAut G) :=
  Σ a : (ZMod p)ˣ, Fin (Top.e p g a)

theorem top_fibers (p : ℕ) {G : Type*} [Group G] (g : MulAut G) (a : (ZMod p)ˣ) :
    Nat.card {j : TopIndex p g // j.1 = a} = Top.e p g a :=
  fiber_card (Top.e p g) id Function.injective_id a

theorem top_weight (z : Item p) (ht : chooseTop z) (a : (ZMod p)ˣ)
    (ha : 0 < @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) a) :
    AlgebraWeight z.labels a := by
  have hm : a ∈ Set.range z.labels := by
    by_contra hn
    exact ha.ne' (LabelDimensions.e_outside z ht a hn)
  obtain ⟨s,rfl⟩ := hm
  have hh : mult s ≠ 0 := by
    rw [← LabelDimensions.e_add_extra z ht]
    omega
  rcases LabelDimensions.positive_slot hh with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨j,rfl⟩)

theorem central_weight (L : I → (ZMod p)ˣ) (j : CentralIndex) :
    AlgebraWeight L (centralWeight L j.1) :=
  Or.inr (Or.inr ⟨none, some j.1, rfl⟩)

/-- With no eigenvectors of the requested weight on the quotient, the
remaining two tests give a cochain weight from the specified generators. -/
theorem cochain_of_generators {G : Type} [Group G] [Finite G]
    {D : Subgroup G} [D.Normal] {ι κ : Type*}
    (L : I → (ZMod p)ˣ) (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (hs : Exhausted p (QuotientGroup.mk' D))
    (d : ι → D) (v : κ → G ⧸ D) (hd : Subgroup.closure (Set.range d) = ⊤)
    (hv : Subgroup.closure (Set.range v) = ⊤)
    (b : ι → (ZMod p)ˣ) (c : κ → (ZMod p)ˣ)
    (hb : ∀ i, Commutator.subgroupAction g hg (d i) = d i ^ (b i : ZMod p).val)
    (hc : ∀ j, QuotientGroup.congr D D g hg (v j) = v j ^ (c j : ZMod p).val)
    (hB : ∀ i, AlgebraWeight L (b i)) (hC : ∀ j, AlgebraWeight L (c j))
    (a : (ZMod p)ˣ) (hpos : 0 < eigendim p g a)
    (hz : finrank (ZMod p) (LinearMap.ker
      (pull (ZMod p) (QuotientGroup.congr D D g hg) - (a : ZMod p) • LinearMap.id)) = 0) :
    CochainWeight L a := by
  obtain ⟨u, hu, hn⟩ := detected g hg a hz hpos
  rcases Commutator.weight_of_not_inflated (conditions hs) g hg d v hd hv
      (fun i => (b i : ZMod p)) (fun j => (c j : ZMod p)) hb hc u a hu hn with
      ⟨i, hi⟩ | ⟨i, j, hij⟩
  · have e : a = b i := Units.ext hi
    exact Or.inl (e.symm ▸ hB i)
  · exact Or.inr ⟨b i, c j, hB i, hC j, Units.ext hij⟩

/-- Identify the unit using generators of the prescribed weights and the vanishing
of the cubic eigenspace on the quotient. The two tested slots can be arbitrary. -/
theorem identity_of_generators (z : Item p) (ht : chooseTop z) (he : ExactTable z.labels)
    (hs : letI := z.obj.out.val.2
          Exhausted p (QuotientGroup.mk' (Top.D p (automorphism z.obj.out))))
    (hd : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          let k := Commutator.subgroupAction g (Top.stable_D p g)
          ∃ d : CentralIndex → Top.D p g, Subgroup.closure (Set.range d) = ⊤ ∧
            ∀ l, k (d l) = d l ^ (centralWeight z.labels l.1 : ZMod p).val)
    (hv : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          let q := QuotientGroup.congr _ _ g (Top.stable_D p g)
          ∃ v : TopIndex p g → Fin (p ^ (z.r.val + 33)) ⧸ Top.D p g,
            Subgroup.closure (Set.range v) = ⊤ ∧
            ∀ l, q (v l) = v l ^ (l.1 : ZMod p).val)
    (i j : Fin 15)
    (hpos : 0 < @eigendim p _ _ z.obj.out.val.2 (automorphism z.obj.out)
      (probe z.labels none (some (.inl i)) (some (.inr j))))
    (hz : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          let q := QuotientGroup.congr _ _ g (Top.stable_D p g)
          let a := probe z.labels none (some (.inl i)) (some (.inr j))
          finrank (ZMod p) (LinearMap.ker (pull (ZMod p) q - (a : ZMod p) • LinearMap.id)) = 0) :
    z.labels base = 1 := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  obtain ⟨d, hd, hb⟩ := hd
  obtain ⟨v, hv, hc⟩ := hv
  apply he.identify_identity (LabelDimensions.identity z ht) none (some (.inl i)) (some (.inr j))
  exact cochain_of_generators z.labels g (Top.stable_D p g) hs d v hd hv
    (fun l => centralWeight z.labels l.1) (fun l => l.1) hb hc
    (central_weight z.labels) (fun l => top_weight z ht l.1 (Nat.zero_lt_of_lt l.2.isLt))
    _ hpos hz

/-- A single positive cubic incidence forces the constant slot to carry the
identity. This conclusion precedes the choice of normalized model coordinates. -/
theorem identity (hp : 2 < p) (z : Item p) (ht : chooseTop z) (he : ExactTable z.labels)
    (hD : letI := z.obj.out.val.2
          Nat.card (Top.D p (automorphism z.obj.out)) = p ^ 45)
    (hs : letI := z.obj.out.val.2
          Exhausted p (QuotientGroup.mk' (Top.D p (automorphism z.obj.out))))
    (hd : letI := z.obj.out.val.2
          let g := automorphism z.obj.out
          ∀ l : Surjections.Index, Surjections.dim l ≤
            Top.e p (Commutator.subgroupAction g (Top.stable_D p g))
              (z.labels x * z.labels (y l)))
    (i j : Fin 15)
    (hpos : 0 < @eigendim p _ _ z.obj.out.val.2 (automorphism z.obj.out)
      (probe z.labels none (some (.inl i)) (some (.inr j)))) :
    z.labels base = 1 := by
  let _ := z.obj.out.val.2
  let g := automorphism z.obj.out
  let k := Commutator.subgroupAction g (Top.stable_D p g)
  have hcard : Nat.card (Top.D p g) = p ^ Fintype.card CentralIndex := by
    rw [card_centralIndex]
    exact hD
  have hgen := Top.exists_weight_generators p k
    (fun l : CentralIndex => centralWeight z.labels l.1) hcard (central_fibers k z.labels he hd)
  have htop := Top.exists_top_generators p g (fun l : TopIndex p g => l.1) (top_fibers p g)
  refine identity_of_generators z ht he hs hgen htop i j hpos ?_
  let a := probe z.labels none (some (.inl i)) (some (.inr j))
  have hm : (fun l => Top.e p g (z.labels l) + if z.labels l = 1 then 1 else 0) = mult :=
    funext (LabelDimensions.e_add_extra z ht)
  exact (Top.finrank_quotient hp g z.labels ht.1 (LabelDimensions.one_in_range z ht)
      (LabelDimensions.e_outside z ht) a).trans
    ((congrArg (Elementary.M z.labels a) hm).trans (LabelDimensions.cubic z he i j))

#print axioms image_vanish
#print axioms cochain_of_generators
#print axioms identity
end Porc.Identity
