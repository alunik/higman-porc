import Porc.Excluded
import Porc.Denominator

/-!
The two ranks controlling the actual defect of a marked group.
We first allow arbitrary coordinates for the two elementary abelian groups.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.Defect
open Module

variable {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]
variable {V C : Type*} [AddCommGroup V] [AddCommGroup C]
  [Module (ZMod p) V] [Module (ZMod p) C]

theorem frattini_le_D (p : ℕ) [Fact p.Prime] (g : MulAut G) :
    frattini G ≤ Top.D p g := by
  intro x hx
  rw [Top.mem_D]
  intro a
  rw [Top.mem_K]
  intro χ hχ
  let φ : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun y => Multiplicative.ofAdd (χ y))
      (fun y z => congrArg Multiplicative.ofAdd (hχ.mul y z))
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    infer_instance
  have hφ : φ x = 1 := by
    rcases φ.range.eq_bot_or_eq_top_of_prime_card with h | h
    · have hm : φ x ∈ φ.range := ⟨x, rfl⟩
      rw [h] at hm
      exact hm
    · have hco : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod p))) :=
        ⟨bot_ne_top, fun H hH => H.eq_bot_or_eq_top_of_prime_card.resolve_left hH.ne'⟩
      exact frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective
        (MonoidHom.range_eq_top.mp h) hco) hx
  exact congrArg Multiplicative.toAdd hφ

/-- The map from the marked group to the cokernel of P-a has exactly the
weight kernel. This works also when P has nontrivial Jordan blocks. -/
theorem e_eq [Finite V] (g : MulAut G) (a : (ZMod p)ˣ)
    (π : G →* Multiplicative V) (P : V ≃ₗ[ZMod p] V)
    (hs : Function.Surjective π) (hk : π.ker ≤ frattini G)
    (hP : ∀ x, (π (g x)).toAdd = P (π x).toAdd) :
    Top.e p g a = finrank (ZMod p) (LinearMap.ker
      (P.toLinearMap - (a : ZMod p) • LinearMap.id)) := by
  let T := P.toLinearMap - (a : ZMod p) • LinearMap.id
  let U := LinearMap.range T
  let q := U.mkQ.toAddMonoidHom.toMultiplicative.comp π
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨v,hv⟩ := U.mkQ_surjective y.toAdd
    obtain ⟨x,hx⟩ := hs (.ofAdd v)
    exact ⟨x, Multiplicative.toAdd.injective (show U.mkQ (π x).toAdd = y.toAdd by
      rw [hx]; exact hv)⟩
  have herr (x : G) :
      (π (g x * (x ^ (a : ZMod p).val)⁻¹)).toAdd = T (π x).toAdd := by
    rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hP,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact (sub_eq_add_neg _ _).symm
  have hmem (x : G) : x ∈ q.ker ↔ (π x).toAdd ∈ U := by
    change U.mkQ (π x).toAdd = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero U
  have he : Top.K p g a = q.ker := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ (⟨x,y,rfl⟩ | ⟨x,rfl⟩ | ⟨x,rfl⟩) <;> change _ ∈ q.ker
      · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (q y), mul_inv_cancel]
      · rw [hmem, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
          ZMod.natCast_self, zero_smul]
        exact U.zero_mem
      · rw [hmem, herr]
        exact LinearMap.mem_range_self T _
    · intro x hx
      obtain ⟨v,hv⟩ := (hmem x).mp hx
      obtain ⟨y,hy⟩ := hs (.ofAdd v)
      let z := g y * (y ^ (a : ZMod p).val)⁻¹
      have hxz : π x = π z := by
        apply Multiplicative.toAdd.injective
        unfold z
        rw [herr, hy]
        exact hv.symm
      have hm : x * z⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxz, mul_inv_cancel]
      have hz : z ∈ Top.K p g a := Top.scalar_mem_K p g a y
      simpa only [inv_mul_cancel_right] using (Top.K p g a).mul_mem
        (Top.D_le_K p g a (frattini_le_D p g (hk hm))) hz
  have hc : Nat.card (G ⧸ q.ker) = Nat.card (V ⧸ U) :=
    Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv.trans
      Multiplicative.toAdd)
  rw [Top.e, he, hc, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Nat.log_pow (Fact.out : p.Prime).one_lt]
  change _ = finrank (ZMod p) (LinearMap.ker T)
  have hl : finrank (ZMod p) U + finrank (ZMod p) (LinearMap.ker T) =
      finrank (ZMod p) V := T.finrank_range_add_finrank_ker
  have hr := U.finrank_quotient_add_finrank
  omega

/-- The central weight space contains the eigenspace in any invariant
central elementary subgroup lying in the Frattini subgroup. -/
theorem central_le [Finite G] [Finite C] (g : MulAut G) (a : (ZMod p)ˣ)
    (ι : Multiplicative C →* G) (Q : C ≃ₗ[ZMod p] C)
    (hi : Function.Injective ι) (hz : ι.range ≤ Subgroup.center G)
    (hf : ι.range ≤ frattini G)
    (hQ : ∀ x, g (ι x) = ι (.ofAdd (Q x.toAdd))) :
    finrank (ZMod p) (LinearMap.ker (Q.toLinearMap - (a : ZMod p) • LinearMap.id)) ≤
      Nat.log p (Nat.card (Top.C p g a)) := by
  let E := LinearMap.ker (Q.toLinearMap - (a : ZMod p) • LinearMap.id)
  have h (x : E) : ι (.ofAdd x.val) ∈ Top.C p g a := by
    have hm : ι (.ofAdd x.val) ∈ ι.range := ⟨_,rfl⟩
    refine ⟨⟨hz hm, ?_, ?_⟩, frattini_le_D p g (hf hm)⟩
    · rw [← map_pow, ← map_one ι]
      apply congrArg ι
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, toAdd_one]
    · rw [hQ, ← map_pow]
      apply congrArg ι
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)
  let f : E → Top.C p g a := fun x => ⟨_, h x⟩
  have hinj : Function.Injective f := fun _ _ he =>
    Subtype.ext (Multiplicative.ofAdd.injective (hi (congrArg Subtype.val he)))
  have hc := Nat.log_mono_right (b := p) (Nat.card_le_card_of_injective f hinj)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Nat.log_pow (Fact.out : p.Prime).one_lt] at hc
  exact hc

/-- For a representative on any carrier, the rank inequality holds for
every choice of elementary abelian coordinates. -/
theorem defect_le [Finite G] [Finite V] [Finite C] (n : ℕ) (g : MulAut G) (a : (ZMod p)ˣ)
    (π : G →* Multiplicative V) (P : V ≃ₗ[ZMod p] V)
    (hs : Function.Surjective π) (hk : π.ker ≤ frattini G)
    (hP : ∀ x, (π (g x)).toAdd = P (π x).toAdd)
    (ι : Multiplicative C →* G) (Q : C ≃ₗ[ZMod p] C)
    (hi : Function.Injective ι) (hz : ι.range ≤ Subgroup.center G)
    (hf : ι.range ≤ frattini G) (hQ : ∀ x, g (ι x) = ι (.ofAdd (Q x.toAdd))) :
    n - Top.e p g a - Nat.log p (Nat.card (Top.C p g (a^2))) ≤
      n - finrank (ZMod p) V - finrank (ZMod p) C +
      finrank (ZMod p) (LinearMap.range (P.toLinearMap - (a : ZMod p) • LinearMap.id)) +
      finrank (ZMod p) (LinearMap.range (Q.toLinearMap - (a : ZMod p)^2 • LinearMap.id)) := by
  rw [e_eq g a π P hs hk hP]
  have hc := central_le g (a^2) ι Q hi hz hf hQ
  rw [Units.val_pow_eq_pow_val] at hc
  have hr := (P.toLinearMap - (a : ZMod p) • LinearMap.id).finrank_range_add_finrank_ker
  have hs' := (Q.toLinearMap - (a : ZMod p)^2 • LinearMap.id).finrank_range_add_finrank_ker
  omega

open GroupHistogram GroupCount

theorem excluded_le [Finite V] [Finite C] (o : Object n p) (a : (ZMod p)ˣ) :
    let _ : Group (Fin (p^n)) := o.out.val.2
    let g := automorphism o.out
    ∀ (π : Fin (p^n) →* Multiplicative V) (P : V ≃ₗ[ZMod p] V),
      Function.Surjective π → π.ker ≤ frattini (Fin (p^n)) →
      (∀ x, (π (g x)).toAdd = P (π x).toAdd) →
      ∀ (ι : Multiplicative C →* Fin (p^n)) (Q : C ≃ₗ[ZMod p] C),
      Function.Injective ι → ι.range ≤ Subgroup.center (Fin (p^n)) →
      ι.range ≤ frattini (Fin (p^n)) → (∀ x, g (ι x) = ι (.ofAdd (Q x.toAdd))) →
      Excluded.defect n p o a ≤
        n - finrank (ZMod p) V - finrank (ZMod p) C +
        finrank (ZMod p) (LinearMap.range (P.toLinearMap - (a : ZMod p) • LinearMap.id)) +
        finrank (ZMod p) (LinearMap.range (Q.toLinearMap - (a : ZMod p)^2 • LinearMap.id)) := by
  intro _ g π P hs hk hP ι Q hi hz hf hQ
  exact defect_le n g a π P hs hk hP ι Q hi hz hf hQ

/-- The subgroup of the derived group central in the ambient group and
killed by p. It is characteristic without any assumption on G. -/
def centralDerived (p : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {x | x ∈ commutator G ∧ x ∈ Subgroup.center G ∧ x^p = 1}
  one_mem' := ⟨Subgroup.one_mem _, Subgroup.one_mem _, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx', hp⟩ ⟨hy, hy', hq⟩
    have hxy : Commute x y := Subgroup.mem_center_iff.mp hy' x
    exact ⟨Subgroup.mul_mem _ hx hy, Subgroup.mul_mem _ hx' hy',
      by rw [hxy.mul_pow, hp, hq, one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx, hx', hp⟩
    exact ⟨Subgroup.inv_mem _ hx, Subgroup.inv_mem _ hx', by rw [inv_pow, hp, inv_one]⟩

omit [Fact p.Prime] in
theorem mem_centralDerived {x : G} :
    x ∈ centralDerived p G ↔ x ∈ commutator G ∧ x ∈ Subgroup.center G ∧ x^p = 1 := Iff.rfl

instance (p : ℕ) : (centralDerived p G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  rintro g _ ⟨x, hx, rfl⟩
  obtain ⟨hw,hz,hp⟩ := mem_centralDerived.mp hx
  have hc (H : Subgroup G) [H.Characteristic] (h : x ∈ H) : g.toMonoidHom x ∈ H :=
    Subgroup.characteristic_iff_map_le.mp (inferInstance : H.Characteristic) g ⟨_,h,rfl⟩
  exact mem_centralDerived.mpr ⟨hc _ hw,hc _ hz,by rw [← map_pow,hp,map_one]⟩

theorem derived_le_frattini [Finite G] (hG : IsPGroup p G) : commutator G ≤ frattini G := by
  rw [commutator_def]
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  simpa only [commutatorElement_def, mul_inv_rev, mul_assoc] using
    (Denominator.frattini_relations hG x y).2

theorem centralDerived_le_frattini [Finite G] (hG : IsPGroup p G) :
    centralDerived p G ≤ frattini G :=
  fun _ hx => derived_le_frattini hG (mem_centralDerived.mp hx).1

abbrev Vec (p d : ℕ) := Fin d → ZMod p

private def toCoordinates (p : ℕ) [Fact p.Prime] (U : Type*) [AddCommGroup U]
    [Module (ZMod p) U] [Finite U] {d : ℕ} (hd : finrank (ZMod p) U = d) :
    Multiplicative U ≃* Multiplicative (Vec p d) :=
  AddEquiv.toMultiplicative (finBasisOfFinrankEq (ZMod p) U hd).equivFun.toAddEquiv

private def coordinates (p : ℕ) [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (he : ∀ x : H, x^p = 1) :
    H ≃* Multiplicative (Vec p (Nat.log p (Nat.card H))) := by
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule (fun u => he u.toMul)
  let _ : Fintype (Additive H) := Fintype.ofFinite _
  have hd : finrank (ZMod p) (Additive H) = Nat.log p (Nat.card H) := by
    have hh : Nat.card H = p ^ finrank (ZMod p) (Additive H) := by
      change Nat.card (Additive H) = _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    rw [hh, Nat.log_pow (Fact.out : p.Prime).one_lt]
  exact toCoordinates p (Additive H) hd

def quotientCoordinates [Finite G] (hG : IsPGroup p G) :
    G ⧸ frattini G ≃* Multiplicative (Vec p (Nat.log p (Nat.card (G ⧸ frattini G)))) := by
  let _ := Denominator.quotientCommGroup hG
  exact coordinates p (Denominator.quotient_pow hG)

def centralCoordinates (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] :
    Multiplicative (Vec p (Nat.log p (Nat.card (centralDerived p G)))) ≃* centralDerived p G := by
  let _ : CommGroup (centralDerived p G) :=
    { (inferInstance : Group (centralDerived p G)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp
        (mem_centralDerived.mp y.property).2.1 x.val) }
  exact (coordinates p (H := centralDerived p G)
    (fun x => Subtype.ext (show (x.val)^p = 1 from (mem_centralDerived.mp x.property).2.2))).symm

/-- Linearize a multiplicative automorphism of an elementary abelian group. -/
def linearize (p : ℕ) [Fact p.Prime] {U : Type*} [AddCommGroup U] [Module (ZMod p) U]
    (g : MulAut (Multiplicative U)) : U ≃ₗ[ZMod p] U :=
  LinearEquiv.ofBijective ((AddMonoidHom.mk' (fun x : U => (g (.ofAdd x)).toAdd)
    (fun x y => congrArg Multiplicative.toAdd (map_mul g (.ofAdd x) (.ofAdd y)))).toZModLinearMap p)
    (show Function.Bijective g from g.bijective)

def inducedP (g : MulAut G) (q : G ⧸ frattini G ≃* Multiplicative V) : V ≃ₗ[ZMod p] V :=
  linearize p ((q.symm.trans (QuotientGroup.congr _ _ g
    (Subgroup.characteristic_iff_map_eq.mp (frattini_characteristic (G := G)) g))).trans q)

def inducedQ (g : MulAut G) (i : Multiplicative C ≃* centralDerived p G) : C ≃ₗ[ZMod p] C :=
  linearize p ((i.trans ((g.subgroupMap (centralDerived p G)).trans
    (MulEquiv.subgroupCongr (Subgroup.characteristic_iff_map_eq.mp inferInstance g)))).trans i.symm)

def projection (q : G ⧸ frattini G ≃* Multiplicative V) : G →* Multiplicative V :=
  q.toMonoidHom.comp (QuotientGroup.mk' (frattini G))

def inclusion (i : Multiplicative C ≃* centralDerived p G) : Multiplicative C →* G :=
  (centralDerived p G).subtype.comp i.toMonoidHom

theorem projection_ker (q : G ⧸ frattini G ≃* Multiplicative V) :
    (projection q).ker = frattini G := by
  ext x
  rw [MonoidHom.mem_ker]
  change q (QuotientGroup.mk' _ x) = 1 ↔ _
  rw [map_eq_one_iff q q.injective]
  exact QuotientGroup.eq_one_iff _

theorem projection_P (g : MulAut G) (q : G ⧸ frattini G ≃* Multiplicative V) (x : G) :
    (projection q (g x)).toAdd = inducedP (p := p) g q (projection q x).toAdd := by
  let t := QuotientGroup.congr _ _ g
    (Subgroup.characteristic_iff_map_eq.mp (frattini_characteristic (G := G)) g)
  change _ = (q (t (q.symm (q (QuotientGroup.mk' _ x))))).toAdd
  rw [q.symm_apply_apply]
  rfl

omit [Fact p.Prime] [Module (ZMod p) C] in
theorem inclusion_range (i : Multiplicative C ≃* centralDerived p G) :
    (inclusion i).range = centralDerived p G := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact (i u).property
  · intro hx
    obtain ⟨u,hu⟩ := i.surjective ⟨x,hx⟩
    exact ⟨u,congrArg Subtype.val hu⟩

theorem inclusion_Q (g : MulAut G) (i : Multiplicative C ≃* centralDerived p G)
    (x : Multiplicative C) :
    g (inclusion i x) = inclusion i (.ofAdd (inducedQ g i x.toAdd)) := by
  let t := (g.subgroupMap (centralDerived p G)).trans
    (MulEquiv.subgroupCongr (Subgroup.characteristic_iff_map_eq.mp inferInstance g))
  change _ = (i (i.symm (t (i x)))).val
  rw [i.apply_symm_apply]
  rfl

theorem sizes [Finite G] [Finite V] [Finite C] (hG : Nat.card G = p ^ n)
    (q : G ⧸ frattini G ≃* Multiplicative V) (i : Multiplicative C ≃* centralDerived p G) :
    finrank (ZMod p) V + finrank (ZMod p) C ≤ n := by
  have h₁ : Nat.card (G ⧸ frattini G) = p ^ finrank (ZMod p) V := by
    rw [Nat.card_congr (q.toEquiv.trans Multiplicative.toAdd),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h₂ : Nat.card (centralDerived p G) = p ^ finrank (ZMod p) C := by
    rw [Nat.card_congr (i.symm.toEquiv.trans Multiplicative.toAdd),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h₃ := centralDerived_le_frattini (IsPGroup.of_card hG)
  have h₄ : Nat.card (centralDerived p G) ≤ Nat.card (frattini G) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion h₃) (Subgroup.inclusion_injective h₃)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)] at hG
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [pow_add, ← h₁, ← h₂, ← hG]
  exact Nat.mul_le_mul_left _ h₄

/-- Concrete form for the chosen isomorphism class. The two coordinate
isomorphisms exist by quotientCoordinates and centralCoordinates. -/
theorem coordinate_le [Finite V] [Finite C] (o : Object n p) (a : (ZMod p)ˣ) :
    let _ : Group (Fin (p^n)) := o.out.val.2
    let g := automorphism o.out
    ∀ (q : Fin (p^n) ⧸ frattini (Fin (p^n)) ≃* Multiplicative V)
      (i : Multiplicative C ≃* centralDerived p (Fin (p^n))),
      Excluded.defect n p o a ≤
        n - finrank (ZMod p) V - finrank (ZMod p) C +
        finrank (ZMod p) (LinearMap.range ((inducedP (p := p) g q).toLinearMap -
          (a : ZMod p) • LinearMap.id)) +
        finrank (ZMod p) (LinearMap.range ((inducedQ g i).toLinearMap -
          (a : ZMod p)^2 • LinearMap.id)) := by
  intro _ g q i
  refine excluded_le o a (projection q) (inducedP g q)
    (q.surjective.comp (QuotientGroup.mk'_surjective _)) (projection_ker q).le
    (projection_P g q) (inclusion i) (inducedQ g i)
    (Subtype.val_injective.comp i.injective) ?_ ?_ (inclusion_Q g i)
  · rw [inclusion_range]
    exact fun _ hx => (mem_centralDerived.mp hx).2.1
  · rw [inclusion_range]
    exact centralDerived_le_frattini (IsPGroup.of_card (Nat.card_fin (p^n)))

private theorem length_add [Finite G] (hG : IsPGroup p G)
    {H K : Subgroup G} (h : H ≤ K) :
    Nat.log p (H.relIndex K) + Nat.log p (Nat.card H) = Nat.log p (Nat.card K) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  have hmul := Subgroup.relIndex_mul_card H K
  rw [inf_eq_left.mpr h,hm,hk] at hmul
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show H.relIndex K ∣ p^k from ⟨_,hmul.symm⟩)
  rw [hj,← pow_add] at hmul
  rw [hj,hm,hk,Nat.log_pow hp.one_lt,Nat.log_pow hp.one_lt,Nat.log_pow hp.one_lt]
  exact Nat.pow_right_injective hp.one_lt hmul

/-- The remaining length in the rank bound is exactly δ+u, measured on
the two successive subgroup intervals from C to G' to Φ. -/
theorem radius_eq [Finite G] [Finite V] [Finite C] (hG : Nat.card G = p ^ n)
    (q : G ⧸ frattini G ≃* Multiplicative V) (i : Multiplicative C ≃* centralDerived p G) :
    n - finrank (ZMod p) V - finrank (ZMod p) C =
      Nat.log p ((commutator G).relIndex (frattini G)) +
      Nat.log p ((centralDerived p G).relIndex (commutator G)) := by
  have hp := (Fact.out : p.Prime)
  have hpg := IsPGroup.of_card hG
  have h₁ := length_add hpg (derived_le_frattini hpg)
  have h₂ := length_add hpg (show centralDerived p G ≤ commutator G from
    fun _ hx => (mem_centralDerived.mp hx).1)
  have h₃ : Nat.card (G ⧸ frattini G) = p ^ finrank (ZMod p) V := by
    rw [Nat.card_congr (q.toEquiv.trans Multiplicative.toAdd),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h₄ : Nat.card (centralDerived p G) = p ^ finrank (ZMod p) C := by
    rw [Nat.card_congr (i.symm.toEquiv.trans Multiplicative.toAdd),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hpg.to_subgroup (frattini G))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G),h₃,hk,← pow_add] at hG
  have hsum := Nat.pow_right_injective hp.one_lt hG
  rw [hk,Nat.log_pow hp.one_lt] at h₁
  rw [h₄,Nat.log_pow hp.one_lt] at h₂
  omega

/-- The small-rank branch gives a retained mark of large multiplicity.
All bounds refer to the quotient class itself. -/
theorem retained_large [Finite V] [Finite C] {M R l : ℕ} (o : Object n p) (a : (ZMod p)ˣ) :
    let _ : Group (Fin (p^n)) := o.out.val.2
    let g := automorphism o.out
    ∀ (q : Fin (p^n) ⧸ frattini (Fin (p^n)) ≃* Multiplicative V)
      (i : Multiplicative C ≃* centralDerived p (Fin (p^n))),
      n - finrank (ZMod p) V - finrank (ZMod p) C ≤ R →
      n + 4*M < 2 * finrank (ZMod p) V →
      finrank (ZMod p) (LinearMap.range ((inducedP (p := p) g q).toLinearMap -
        (a : ZMod p) • LinearMap.id)) ≤ 2*M →
      finrank (ZMod p) (LinearMap.range ((inducedQ g i).toLinearMap -
        (a : ZMod p)^2 • LinearMap.id)) ≤ l →
      a ∈ Excluded.retained n p (2*M+R+l) o ∧ n < 2 * Excluded.d n p o a := by
  intro _ g q i hR hn hP hQ
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨by rw [labels_eq_univ]; exact Finset.mem_univ _, ?_⟩
    rw [Nat.add_comm (2*M) R]
    exact (coordinate_le o a q i).trans (Nat.add_le_add (Nat.add_le_add hR hP) hQ)
  · have h : Excluded.d n p o a = finrank (ZMod p) (LinearMap.ker
        ((inducedP (p := p) g q).toLinearMap - (a : ZMod p) • LinearMap.id)) :=
      e_eq g a (projection q) (inducedP g q)
        (q.surjective.comp (QuotientGroup.mk'_surjective _)) (projection_ker q).le
        (projection_P g q)
    have hr := ((inducedP (p := p) g q).toLinearMap -
      (a : ZMod p) • LinearMap.id).finrank_range_add_finrank_ker
    omega

end Porc.Defect
#print axioms Porc.Defect.e_eq
#print axioms Porc.Defect.central_le
#print axioms Porc.Defect.excluded_le
#print axioms Porc.Defect.sizes
#print axioms Porc.Defect.quotientCoordinates
#print axioms Porc.Defect.centralCoordinates
#print axioms Porc.Defect.coordinate_le
#print axioms Porc.Defect.radius_eq
#print axioms Porc.Defect.retained_large
