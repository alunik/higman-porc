import Porc.Defect
import Porc.ShortLifts

/-! Perturbing the generators so that their simple commutators generate
the derived group, as required for the small-u estimate in DirectTail §4. -/
set_option autoImplicit false
noncomputable section
namespace Porc.SpanLifts
open scoped Classical commutatorElement
open Subgroup

variable {G : Type*} [Group G] {p d w : ℕ} [Fact p.Prime]

private abbrev M (p : ℕ) := Multiplicative (ZMod p)
private abbrev Character (p : ℕ) (G : Type*) [Group G] := commutator G →* M p

private theorem card_M (p : ℕ) [Fact p.Prime] : Nat.card (M p) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A proper subgroup of a finite p-group is killed by a nontrivial character. -/
private theorem separate [Finite G] (hG : IsPGroup p G) (S : Subgroup G) (hs : S ≠ ⊤) :
    ∃ f : G →* M p, f ≠ 1 ∧ S ≤ f.ker := by
  obtain ⟨N,hN,hSN⟩ := (eq_top_or_exists_le_coatom S).resolve_left hs
  let _ := hG.isNilpotent
  let _ : N.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom N hN
  have hn : Nat.card (G ⧸ N) = p :=
    N.index_eq_card.symm.trans (hG.isCoatom_iff_index_eq_prime.mp hN)
  let e := mulEquivOfPrimeCardEq hn (card_M p)
  let f := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have he : f.ker = N := by
    ext x
    change e (QuotientGroup.mk' N x) = 1 ↔ x ∈ N
    rw [map_eq_one_iff _ e.injective]
    exact QuotientGroup.eq_one_iff x
  refine ⟨f,?_,he.symm ▸ hSN⟩
  intro h
  exact hN.ne_top (by rw [← he,h,MonoidHom.ker_one])

def bracket (x y : G) : commutator G :=
  ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)⟩

private def variation (χ : Character p G) (x : G) : Character p G :=
  (χ.comp (MulAut.conjNormal (H := commutator G) x).toMonoidHom) * χ⁻¹

private theorem variation_apply (χ : Character p G) (x : G) (r : commutator G) :
    variation χ x r = χ (bracket x r.val) := by
  have he : bracket x r.val = MulAut.conjNormal x r * r⁻¹ := Subtype.ext rfl
  rw [he,map_mul,map_inv]
  rfl

private theorem variation_inner (χ : Character p G) (x : G) (u r : commutator G) :
    variation χ (u.val * x) r = variation χ x r := by
  have he : MulAut.conjNormal (u.val * x) r =
      u * (MulAut.conjNormal x r) * u⁻¹ := by
    apply Subtype.ext
    change (u.val * x) * r.val * (u.val * x)⁻¹ =
      u.val * (x * r.val * x⁻¹) * u.val⁻¹
    simp [mul_inv_rev,mul_assoc]
  change χ (MulAut.conjNormal (u.val * x) r) * (χ r)⁻¹ =
    χ (MulAut.conjNormal x r) * (χ r)⁻¹
  rw [he,map_mul,map_mul,map_inv,mul_comm (χ u),mul_inv_cancel_right]

private theorem translate (χ : Character p G) (x z : G) (r : commutator G) :
    χ (bracket x (r.val * z)) = variation χ x r * χ (bracket x z) := by
  have he : bracket x (r.val * z) = bracket x r.val * r * bracket x z * r⁻¹ :=
    Subtype.ext (commutatorElement_mul_right_eq_mul_conj x r.val z)
  rw [he,map_mul,map_mul,map_mul,map_inv,variation_apply,
    mul_right_comm (χ (bracket x r.val)),mul_inv_cancel_right]

private def lift (x : Fin d → G) (v : Fin d → commutator G) (i : Fin d) : G :=
  (v i).val * x i

private def Kills (x : Fin d → G) (χ : Character p G) (v : Fin d → commutator G) : Prop :=
  ∀ i j, χ (bracket (lift x v i) (lift x v j)) = 1

private theorem moving [Finite G] (χ : Character p G) (hχ : χ ≠ 1)
    {x : Fin d → G} {v : Fin d → commutator G}
    (hg : closure (Set.range (lift x v)) = ⊤) (hk : Kills x χ v) :
    ∃ i, Function.Surjective (variation χ (x i)) := by
  have : Fact (Nat.card (M p)).Prime := by rw [card_M]; infer_instance
  by_contra! h
  have hv (i : Fin d) (r : commutator G) : variation χ (x i) r = 1 := by
    have he := (variation χ (x i)).range.eq_bot_or_eq_top_of_prime_card.resolve_right
      (fun ht => h i (MonoidHom.range_eq_top.mp ht))
    exact mem_bot.mp (he ▸ (show variation χ (x i) r ∈ (variation χ (x i)).range from ⟨r,rfl⟩))
  let D := χ.ker.map (commutator G).subtype
  have hle : ⁅closure (Set.range (lift x v)),closure (Set.range (lift x v))⁆ ≤ D := by
    apply Reconstruct.derived_le_of_generators
    · rintro _ ⟨i,rfl⟩ _ ⟨r,hr,rfl⟩
      refine ⟨MulAut.conjNormal (lift x v i) r,?_,rfl⟩
      have he : variation χ (lift x v i) r = 1 :=
        (variation_inner χ (x i) (v i) r).trans (hv i r)
      change χ (MulAut.conjNormal (lift x v i) r) * (χ r)⁻¹ = 1 at he
      exact (mul_inv_eq_one.mp he).trans (MonoidHom.mem_ker.mp hr)
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨bracket _ _, hk i j,rfl⟩
  rw [hg] at hle
  apply hχ
  ext r : 1
  obtain ⟨z,hz,he⟩ := hle r.property
  exact (show z = r from Subtype.ext he) ▸ MonoidHom.mem_ker.mp hz

variable [Finite G]

/-- With one moving generator fixed, independently changing the other
letters recovers d-1 scalar labels from a tuple of perturbations. -/
private theorem kills_card {x : Fin d → G}
    (hg : ∀ v, closure (Set.range (lift x v)) = ⊤)
    (χ : Character p G) (hχ : χ ≠ 1) :
    Nat.card {v // Kills x χ v} * p^d ≤ Nat.card (Fin d → commutator G) * p := by
  by_cases h : ∃ v, Kills x χ v
  · obtain ⟨v,hv⟩ := h
    obtain ⟨i,hi⟩ := moving χ hχ (hg v) hv
    choose r hr using hi
    let shift (u : Fin d → commutator G) (z : Fin d → M p) (j : Fin d) :=
      r (z j) * u j
    have recover (u : {v // Kills x χ v}) (z : Fin d → M p) (j : Fin d) :
        χ (bracket (lift x u.val i) (lift x (shift u.val z) j)) = z j := by
      have hu : lift x (shift u.val z) j = (r (z j)).val * lift x u.val j :=
        mul_assoc _ _ _
      rw [hu,translate,u.property i j,mul_one]
      exact (variation_inner χ (x i) (u.val i) (r (z j))).trans (hr _)
    let f := fun a : {v // Kills x χ v} × (Fin d → M p) =>
      (shift a.1.val a.2, a.2 i)
    have hf : Function.Injective f := by
      rintro ⟨u,z⟩ ⟨u',z'⟩ h
      obtain ⟨h₁,h₂⟩ : shift u.val z = shift u'.val z' ∧ z i = z' i := Prod.mk.inj h
      have h₃ : u.val i = u'.val i := by
        have hh := congrFun h₁ i
        simp only [shift,h₂,mul_right_inj] at hh
        exact hh
      have h₄ : z = z' := by
        funext j
        rw [← recover u z j, ← recover u' z' j, h₁,
          show lift x u.val i = lift x u'.val i by rw [lift,lift,h₃]]
      subst z'
      exact Prod.ext (Subtype.ext (funext fun j => mul_left_cancel (congrFun h₁ j))) rfl
    have hh := Nat.card_le_card_of_injective f hf
    simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,card_M] using hh
  · have : IsEmpty {v // Kills x χ v} := ⟨fun a => h ⟨a.val,a.property⟩⟩
    simp

/-- The simple commutators, regarded as elements of the derived group,
generate that group after changing the lifts. -/
theorem exists_in_derived (hG : IsPGroup p G) (hw : Nat.card (commutator G) = p^w)
    (hd : w < d-1) {x : Fin d → G} (hx : closure (Set.range x) = ⊤) :
    ∃ v : Fin d → commutator G,
      closure (Set.range (fun ij : Fin d × Fin d =>
        bracket ((v ij.1).val * x ij.1) ((v ij.2).val * x ij.2))) = ⊤ := by
  by_contra! hall
  have : Finite (Character p G) := Finite.of_injective
    (fun f : Character p G => (f : commutator G → M p)) DFunLike.coe_injective
  let X := {χ : Character p G // χ ≠ 1}
  let Bad := Σ χ : X, {v // Kills x χ.val v}
  let forget : Bad → (Fin d → commutator G) := fun z => z.2.val
  have hs : Function.Surjective forget := by
    intro v
    obtain ⟨χ,hχ,hk⟩ := separate (hG.to_subgroup (commutator G)) _ (hall v)
    refine ⟨⟨⟨χ,hχ⟩,v,?_⟩,rfl⟩
    intro i j
    exact hk (subset_closure ⟨(i,j),rfl⟩)
  have hX : Nat.card X ≤ p^w := by
    have h := Nat.card_le_card_of_injective (Subtype.val : X → Character p G) Subtype.val_injective
    apply h.trans
    simpa only [card_M] using (Denominator.card_hom_le (H := M p) hw)
  let _ := Fintype.ofFinite X
  let N := Nat.card (Fin d → commutator G)
  have hgen : ∀ v, closure (Set.range (lift x v)) = ⊤ := fun v => ShortLifts.perturb hG hx v
  have hb : N * p^d ≤ N * p^(w+1) := calc
    _ ≤ Nat.card Bad * p^d := Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective forget hs)
    _ = ∑ χ : X, Nat.card {v // Kills x χ.val v} * p^d := by
      unfold Bad; rw [Nat.card_sigma, Finset.sum_mul]
    _ ≤ ∑ _ : X, N * p := Finset.sum_le_sum fun χ _ => kills_card hgen χ.val χ.property
    _ = Nat.card X * (N * p) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card (α := X)]
    _ ≤ p^w * (N * p) := Nat.mul_le_mul_right _ hX
    _ = _ := by rw [pow_succ]; ring
  have hN : 0 < N := Nat.card_pos
  have hh := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    (Nat.le_of_mul_le_mul_left hb hN)
  omega

theorem exists_perturb (hG : IsPGroup p G) (hw : Nat.card (commutator G) = p^w)
    (hd : w < d-1) {x : Fin d → G} (hx : closure (Set.range x) = ⊤) :
    ∃ v : Fin d → commutator G,
      closure (Set.range (fun ij : Fin d × Fin d =>
        ⁅(v ij.1).val * x ij.1, (v ij.2).val * x ij.2⁆)) = commutator G := by
  obtain ⟨v,hv⟩ := exists_in_derived hG hw hd hx
  refine ⟨v,?_⟩
  have he := congrArg (Subgroup.map (commutator G).subtype) hv
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, range_subtype] at he
  exact he

/-- A single tuple with both properties needed by the central variation argument. -/
theorem exists_short_span {n : ℕ} (hn : Nat.card G = p^n)
    (hw : Nat.card (commutator G) = p^w) (hd : Nat.card (G ⧸ frattini G) = p^d)
    (hwd : w < d-1) :
    ∃ x : Fin d → G, closure (Set.range x) = ⊤ ∧
      (∀ i : Fin d, i.val < d-(n-d-w) → (x i)^p ∈ commutator G) ∧
      closure (Set.range (fun ij : Fin d × Fin d => ⁅x ij.1, x ij.2⁆)) = commutator G := by
  obtain ⟨x,hx,hs⟩ := ShortLifts.exists_short hn hw hd
  have hG := IsPGroup.of_card hn
  obtain ⟨v,hv⟩ := exists_perturb hG hw hwd hx
  exact ⟨_, ShortLifts.perturb hG hx v, fun i hi => ShortLifts.perturb_pow (hs i hi) (v i), hv⟩

#print axioms exists_perturb
#print axioms exists_short_span
end Porc.SpanLifts
