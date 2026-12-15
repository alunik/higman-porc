import Porc.OneFiber
import Porc.DirectProduct
import Porc.Repeat

/-! Inflation for a single marked subspace, and its height after adding scalar lines. -/

noncomputable section
namespace Porc.OneFiber
open Module ExactMass Cocycle
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [Group Q]
  {g : MulAut G} {h : MulAut Q} {a : (ZMod p)ˣ}

private theorem lift_section (π : G →* Q) (comm : ∀ x, π (g x) = h (π x))
    (b : (ZMod p)ˣ) (hk : π.ker ≤ Top.Z p g b) (d : ScalarPair g b) :
    (∃ σ : π.ker →* d.Total, (∀ x, (σ x).base = x.val) ∧
      (∀ x y, σ x * y = y * σ x) ∧
      (∀ x, σ (kernelAut π comm x) = d.lift (σ x))) ↔
    π.ker ≤ (Top.Z p d.lift b).map d.proj := by
  have hs (x : π.ker) : kernelAut π comm x = x ^ (b : ZMod p).val :=
    Subtype.ext (hk x.property).2.2
  constructor
  · rintro ⟨σ,hσ,hc,he⟩ x hx
    let u : π.ker := ⟨x,hx⟩
    have hp : u ^ p = 1 := Subtype.ext (hk hx).2.1
    exact ⟨σ u, ⟨Subgroup.mem_center_iff.mpr (fun y => (hc u y).symm),
      by rw [← map_pow, hp, map_one], by rw [← he, hs, map_pow]⟩, hσ u⟩
  · intro H
    let L := Top.Z p d.lift b ⊓ π.ker.comap d.proj
    let : CommGroup L := { (inferInstance : Group L) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property.1.1 x.val) }
    let : CommGroup π.ker := { (inferInstance : Group π.ker) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hk y.property).1 x.val) }
    let f : L →* π.ker := (d.proj.comp L.subtype).codRestrict _ (fun x => x.property.2)
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y,hy,hyx⟩ := H x.property
      exact ⟨⟨y, hy, show d.proj y ∈ π.ker from hyx.symm ▸ x.property⟩, Subtype.ext hyx⟩
    obtain ⟨s,hs'⟩ := Elementary.exists_section (p := p) f hf
      (fun x => Subtype.ext x.property.1.2.1) (fun x => Subtype.ext (hk x.property).2.1)
    refine ⟨L.subtype.comp s, fun x => congrArg Subtype.val (hs' x),
      fun x y => (Subgroup.mem_center_iff.mp (s x).property.1.1 y).symm, ?_⟩
    intro x
    rw [hs, map_pow]
    exact (s x).property.1.2.2.symm

variable [Finite G] [Finite Q]

theorem height_inflate (π : G →* Q) (comm : ∀ x, π (g x) = h (π x))
    (hπ : Function.Surjective π) (Y : Output g a)
    (hy : ∀ x, x ∈ π.ker ↔ ∃ y : Y, elt y.val = x) :
    height g a Y + Top.e p (kernelAut π comm) (a^2) =
      finrank (ZMod p) (DirectProduct.eigen h (a^2)) + Top.e p g (a^2) := by
  have hk : π.ker ≤ Top.C p g (a^2) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (hy x).mp hx
    exact elt_mem y.val
  have hz := hk.trans (Top.C_le_Z p g (a^2))
  have hc := hz.trans (Top.Z_le_center p g (a^2))
  have hd := hk.trans (Top.C_le_D p g (a^2))
  have he : simultaneous g (fun _ : Unit => a^2) (fun _ => Y) () =
      LinearMap.range (inflateH π (a^2) comm) := by
    ext u
    obtain ⟨d, rfl⟩ := class_surjective g (a^2) u
    rw [class_mem_range_inflateH_iff π comm (a^2) hπ hc, lift_section π comm (a^2) hz]
    simp only [simultaneous, Submodule.mem_iInf, mem_scalarTest, mem_image]
    constructor
    · intro H x hx
      obtain ⟨y,rfl⟩ := (hy x).mp hx
      exact H () y
    · exact fun H _ y => H ((hy _).mpr ⟨y,rfl⟩)
  rw [height, he]
  exact finrank_range_inflateH π comm p (a^2) hπ hc (hd.trans (Top.D_le_K p g (a^2)))

#print axioms height_inflate

private def subgroupOf (Y : Output g a) : Subgroup G where
  carrier := {x | ∃ y : Y, elt y.val = x}
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by
    rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,rfl⟩
  inv_mem' := by
    rintro x ⟨u,rfl⟩
    exact ⟨-u,rfl⟩

omit [Finite G] in
private theorem subgroupOf_le (Y : Output g a) : subgroupOf Y ≤ Top.C p g (a^2) := by
  rintro x ⟨y,rfl⟩
  exact elt_mem _

private theorem subgroupOf_stable (Y : Output g a) :
    (subgroupOf Y).map g.toMonoidHom = subgroupOf Y := by
  apply Subgroup.eq_of_le_of_card_ge _
    (Subgroup.card_map_of_injective (f := g.toMonoidHom) g.injective).ge
  rintro _ ⟨x,hx,rfl⟩
  change g x ∈ subgroupOf Y
  rw [(subgroupOf_le Y hx).1.2.2]
  exact (subgroupOf Y).pow_mem hx _

omit [Finite G] [Finite Q] in
private theorem ker_prod_e {P : Type} [Group P] (t : MulAut P)
    (π : G →* Q) (comm : ∀ x, π (g x) = h (π x)) (b : (ZMod p)ˣ) :
    Top.e p (kernelAut (π.prodMap (MonoidHom.id P))
      (g := MulEquiv.prodCongr g t) (h := MulEquiv.prodCongr h t)
      (fun x => Prod.ext (comm x.1) rfl)) b =
    Top.e p (kernelAut π comm) b := by
  let F := π.prodMap (MonoidHom.id P)
  let f : F.ker →* π.ker := ((MonoidHom.fst G P).comp F.ker.subtype).codRestrict _
    (fun x => congrArg Prod.fst (MonoidHom.mem_ker.mp x.property))
  have hf : Function.Surjective f := by
    intro x
    exact ⟨⟨(x.val,1), Prod.ext (MonoidHom.mem_ker.mp x.property) rfl⟩,rfl⟩
  apply Top.e_eq (f := f) b hf (fun _ => rfl)
  intro x hx
  have hx2 := congrArg Prod.snd (MonoidHom.mem_ker.mp x.property)
  have h1 : x = 1 := Subtype.ext (Prod.ext (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    hx2)
  rw [h1]
  exact Subgroup.one_mem _


open Repeat

omit [Finite G] [Finite Q] in
private theorem ker_repeat (π : G →* Q) (s : ℕ) (Y : Output g a)
    (hy : ∀ x, x ∈ π.ker ↔ ∃ y : Y, elt y.val = x)
    (x : G × Lines p s) :
    x ∈ (π.prodMap (MonoidHom.id (Lines p s))).ker ↔
      ∃ y : submoduleEquiv g a s (a^2) Y, elt y.val = x := by
  constructor
  · intro hx
    have he := MonoidHom.mem_ker.mp hx
    obtain ⟨y,hy'⟩ := (hy x.1).mp (congrArg Prod.fst he)
    have h2 := congrArg Prod.snd he
    exact ⟨⟨centralEquiv g a s (a^2) y.val,
      (mem_submoduleEquiv _ _ _ _ _ _).mpr y.property⟩, Prod.ext hy' h2.symm⟩
  · rintro ⟨⟨y,hy'⟩,rfl⟩
    obtain ⟨z,rfl⟩ := (centralEquiv g a s (a^2)).surjective y
    have hz := (mem_submoduleEquiv _ _ _ _ _ _).mp hy'
    exact Prod.ext (MonoidHom.mem_ker.mp ((hy _).mpr ⟨⟨z,hz⟩,rfl⟩)) rfl

/-- Adding s central scalar lines preserves the kernel correction, contributes
the mixed forms and the alternating forms, and adds both a power and a
character for each line when a is the identity. -/
theorem height_repeat (hp : 2 < p) (g : MulAut G) (a : (ZMod p)ˣ) (s : ℕ)
    (Y : Output g a) :
    height (mark g a s) a (submoduleEquiv g a s (a^2) Y) =
      height g a Y + Top.e p g a*s + s.choose 2 + 2*(if a = 1 then 1 else 0)*s := by
  let N := subgroupOf Y
  let _ := Subgroup.normal_of_le_center ((subgroupOf_le Y).trans
    ((Top.C_le_Z p g (a^2)).trans (Top.Z_le_center p g (a^2))))
  let π := QuotientGroup.mk' N
  let h := QuotientGroup.congr N N g (subgroupOf_stable Y)
  have comm : ∀ x, π (g x) = h (π x) := fun _ => rfl
  have hy : ∀ x, x ∈ π.ker ↔ ∃ y : Y, elt y.val = x := by
    rw [show π.ker = N from QuotientGroup.ker_mk' N]
    exact fun _ => Iff.rfl
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have H := height_inflate π comm hπ Y hy
  let F := π.prodMap (MonoidHom.id (Lines p s))
  have cf : ∀ x, F (mark g a s x) = mark h a s (F x) :=
    fun x => Prod.ext (comm x.1) rfl
  have hf : Function.Surjective F := by
    intro x
    obtain ⟨y,hy'⟩ := hπ x.1
    exact ⟨(y,x.2),Prod.ext hy' rfl⟩
  have R := height_inflate F cf hf (a := a) (submoduleEquiv g a s (a^2) Y)
    (ker_repeat π s Y hy)
  have ht : Top.e p g a = Top.e p h a :=
    Top.e_eq a hπ comm (by
      rw [show π.ker = N from QuotientGroup.ker_mk' N]
      exact (subgroupOf_le Y).trans (Top.C_le_D p g (a^2)))
  have he : a = a^2 ↔ a = 1 := by
    rw [sq]
    constructor
    · intro h'
      exact mul_left_cancel (h'.symm.trans (mul_one a).symm)
    · rintro rfl
      simp
  have hd : finrank (ZMod p) (DirectProduct.eigen (mark h a s) (a^2)) =
      finrank (ZMod p) (DirectProduct.eigen h (a^2)) + Top.e p h a * s + s.choose 2 +
        (if a = 1 then s else 0) := by
    rw [sq]
    exact DirectProduct.finrank_single hp h a s
  have hk : Top.e p (kernelAut F cf) (a^2) = Top.e p (kernelAut π comm) (a^2) :=
    ker_prod_e (action a s) π comm (a^2)
  rw [hk, hd, ← ht, e_mark, if_congr he rfl rfl] at R
  by_cases ha : a = 1
  · rw [ite_eq_left ha] at R
    rw [ite_eq_left ha, mul_one]
    omega
  · rw [ite_eq_right ha] at R
    rw [ite_eq_right ha, mul_zero, zero_mul]
    omega

#print axioms height_repeat

end Porc.OneFiber
