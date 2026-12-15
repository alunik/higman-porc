import Porc.ManyBound
import Porc.ManySplit

/-! Existence in the ordered partition of §6. The exact kernel is the
product of the central weight spaces at all distinct products of labels.
We realize its coordinates before splitting the marked quotient. -/

set_option autoImplicit false
noncomputable section
namespace Porc.CoreFormula
open GroupHistogram Endpoint ExactMass Cocycle Module Finset
open scoped Classical

namespace Intrinsic

private theorem comm {p : ℕ} {G : Type} [Group G] {ι : Type}
    (g : MulAut G) (w : ι → (ZMod p)ˣ) :
    Pairwise fun i j : ι => ∀ x y : G, x ∈ Top.C p g (w i) → y ∈ Top.C p g (w j) →
      Commute x y := fun _ j _ _ _ _ hy =>
  Subgroup.mem_center_iff.mp (Top.Z_le_center p g (w j) (Top.C_le_Z p g (w j) hy)) _

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {ι : Type}
    (g : MulAut G) (w : ι → (ZMod p)ˣ)

def dims (i : ι) : ℕ := finrank (ZMod p) (Central p g (w i))

private def basisMap (i : ι) :
    (Fin (dims g w i) → ZMod p) ≃ₗ[ZMod p] Central p g (w i) :=
  LinearEquiv.ofFinrankEq (R := ZMod p) _ _ (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
    rfl)

private abbrev V := (Σ i, Fin (dims g w i)) → ZMod p

private def blocks : Multiplicative (V g w) ≃* (∀ i, Top.C p g (w i)) where
  toFun u i := (basisMap g w i (fun t => u.toAdd ⟨i,t⟩)).toMul
  invFun x := .ofAdd fun z => (basisMap g w z.1).symm (.ofMul (x z.1)) z.2
  left_inv u := by
    apply Multiplicative.toAdd.injective
    funext ⟨i,t⟩
    exact congrFun ((basisMap g w i).symm_apply_apply (fun t => u.toAdd ⟨i,t⟩)) t
  right_inv x := funext fun i =>
    congrArg Additive.toMul ((basisMap g w i).apply_symm_apply (.ofMul (x i)))
  map_mul' u v := funext fun i => congrArg Additive.toMul
    (map_add (basisMap g w i) (fun t => u.toAdd ⟨i,t⟩) (fun t => v.toAdd ⟨i,t⟩))

omit [Finite G] in
private theorem act (i : ι) (x : Central p g (w i)) :
    g (elt x) = elt ((w i : ZMod p) • x) := by
  have hs : (w i : ZMod p) • x = (w i : ZMod p).val • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hs]
  exact ((Top.mem_Z p g (w i)).mp (Top.C_le_Z p g (w i) (elt_mem x))).2.2

def kernel : Subgroup G := ⨆ i, Top.C p g (w i)

instance normal : (kernel g w).Normal := Subgroup.normal_of_le_center
  (iSup_le fun i => (Top.C_le_Z p g (w i)).trans (Top.Z_le_center p g (w i)))

def quotient : MulAut (G ⧸ kernel g w) :=
  QuotientGroup.congr _ _ g (by
    rw [kernel, Subgroup.map_iSup]
    exact congrArg iSup (funext fun i => Top.stable_C p g (w i)))

variable [Fintype ι]

private def inclusion : Multiplicative (V g w) →* G :=
  (Subgroup.noncommPiCoprod (H := fun i => Top.C p g (w i)) (comm g w)).comp
    (blocks g w).toMonoidHom

private theorem inclusion_range : (inclusion g w).range = kernel g w := by
  let F := Subgroup.noncommPiCoprod (H := fun i => Top.C p g (w i)) (comm g w)
  trans F.range
  · ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨blocks g w u,rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := (blocks g w).surjective u
      exact ⟨v,rfl⟩
  · exact Subgroup.noncommPiCoprod_range

private theorem inclusion_injective (hw : Function.Injective w) :
    Function.Injective (inclusion g w) :=
  (Subgroup.injective_noncommPiCoprod_of_iSupIndep
    (hcomm := comm g w) ((Top.independent_C p g).comp hw)).comp (blocks g w).injective

private theorem inclusion_action (u : V g w) :
    g (inclusion g w (.ofAdd u)) =
      inclusion g w (.ofAdd (diagonal (blockWeights w (dims g w)) u)) := by
  simp only [inclusion, MonoidHom.comp_apply, Subgroup.noncommPiCoprod_apply]
  refine (Finset.map_noncommProd _ _ _ g).trans ?_
  apply Finset.noncommProd_congr rfl
  intro i _
  change g (elt (basisMap g w i (fun t => u ⟨i,t⟩))) =
    elt (basisMap g w i ((w i : ZMod p) • (fun t => u ⟨i,t⟩)))
  rw [act, map_smul]

theorem middle (hw : Function.Injective w) : IsMiddle (quotient g w) w (dims g w) g := by
  let S : GroupExtension (Multiplicative (V g w)) G (G ⧸ kernel g w) := {
    inl := inclusion g w
    rightHom := QuotientGroup.mk' (kernel g w)
    inl_injective := inclusion_injective g w hw
    rightHom_surjective := QuotientGroup.mk'_surjective _
    range_inl_eq_ker_rightHom := by rw [inclusion_range, QuotientGroup.ker_mk'] }
  exact ⟨S, QuotientGroup.ker_mk' _, inclusion_action g w, fun _ => rfl⟩

theorem card_kernel (hw : Function.Injective w) :
    Nat.card (kernel g w) = p^(∑ i, dims g w i) := by
  let e : Multiplicative (V g w) ≃ (inclusion g w).range := Equiv.ofInjective _ (inclusion_injective g w hw)
  rw [← inclusion_range, ← Nat.card_congr e, Nat.card_congr Multiplicative.toAdd]
  unfold V
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_sigma]
  simp

theorem quotient_size {n r : ℕ} (hw : Function.Injective w)
    (hg : Nat.card G = p^n) (hn : n = r + ∑ a, Top.e p g a) :
    ∃ k t : ℕ, Nat.card (G ⧸ kernel g w) = p^k ∧
      Nat.card (Top.D p (quotient g w)) = p^t ∧ t + ∑ i, dims g w i = r := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp
    ((kernel g w).card_quotient_dvd_card.trans hg.dvd)
  have hsize := (kernel g w).card_eq_card_quotient_mul_card_subgroup
  rw [hg, hk, card_kernel g w hw, ← pow_add] at hsize
  have h := Nat.pow_right_injective hp.one_lt hsize
  refine ⟨k,_,hk,Top.card_D p (quotient g w) hk,?_⟩
  have hle := Top.sum_e_le p (quotient g w) hk
  have he : Top.e p g = Top.e p (quotient g w) := funext (middle g w hw).e_eq
  rw [he] at hn
  omega

end Intrinsic

#print axioms Intrinsic.middle
#print axioms Intrinsic.card_kernel

variable {p : ℕ} [Fact p.Prime]

private theorem transfer {G Q H ι : Type} [Group G] [Group Q] [Group H]
    {g : MulAut G} {q : MulAut Q} {h : MulAut H} {w : ι → (ZMod p)ˣ} {d : ι → ℕ}
    (hm : IsMiddle q w d g) (e : MarkedIso h q) : IsMiddle h w d g := by
  obtain ⟨S,hk,hi,ho⟩ := hm
  have he : (e.symm.val.toMonoidHom.comp S.rightHom).ker = S.rightHom.ker := by
    ext x
    exact map_eq_one_iff _ e.symm.val.injective
  let T : GroupExtension (Multiplicative ((Σ i, Fin (d i)) → ZMod p)) G H := {
    inl := S.inl
    inl_injective := S.inl_injective
    rightHom := e.symm.val.toMonoidHom.comp S.rightHom
    rightHom_surjective := e.symm.val.surjective.comp S.rightHom_surjective
    range_inl_eq_ker_rightHom := S.range_inl_eq_ker_rightHom.trans he.symm }
  refine ⟨T,he.trans hk,hi,fun x => ?_⟩
  exact (congrArg e.symm.val (ho x)).trans (e.symm.property _)

variable {κ : Type} [Fintype κ] {r n B : ℕ}

private abbrev Products (l : κ → (ZMod p)ˣ) :=
  Set.range (fun ij : κ × κ => l ij.1 * l ij.2)

private theorem assemble (d : κ → ℕ) (o : Object n p) (l : κ → (ZMod p)ˣ)
    (A : Base κ p B) (hs : A.Supported) (ha : A.labels = l) (hd : A.h ≤ d)
    (v : Products l → ℕ) (hv : A.residual + (∑ i, v i) = r)
    (hm : inFiber (A.padded d) (fun i : Products l => i.val) v o) :
    ∃ x : QuotientIndex κ p r B, x ∈ fitting p r B d ∧
      x.1.labels = l ∧ o ∈ x.1.fiber n d (c x) := by
  subst l
  have hle (i : A.Out) : v i ≤ r := by
    have h := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact h.trans ((Nat.le_add_left _ A.residual).trans hv.le)
  let x : QuotientIndex κ p r B := ⟨A,fun i => ⟨v i,Nat.lt_succ_of_le (hle i)⟩⟩
  refine ⟨x,mem_fitting.mpr ⟨hs,hv,hd⟩,rfl,?_⟩
  exact (mem_fiber o).mpr hm

open Intrinsic

theorem exists_fitting (hp : 2 < p) (m d : κ → ℕ) (_hd : ∀ i, 0 < d i)
    (o : Object (r + (∑ i, d i) - 1) p) (l : κ → (ZMod p)ˣ)
    (hl : l ∈ Ordered.tuples _ d p o) :
    ∃ x : QuotientIndex κ p r (cutoff r m), x ∈ fitting p r (cutoff r m) d ∧
      x.1.labels = l ∧ o ∈ x.1.fiber (r + (∑ i, d i) - 1) d (c x) := by
  let n := r + (∑ i, d i) - 1
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  let g := automorphism o.out
  let w : Products l → (ZMod p)ˣ := Subtype.val
  have hw : Function.Injective w := Subtype.val_injective
  have hn : n = r + ∑ a, Top.e p g a := by
    have ht := Ordered.sum_eq_of_mem hl
    rw [labels_eq_univ] at ht
    change (∑ i, d i) = ∑ a, shifted p g a at ht
    simp only [shifted, sum_add_distrib] at ht
    have hone : (∑ a : (ZMod p)ˣ, if a = 1 then 1 else 0 : ℕ) = 1 := by simp
    rw [hone] at ht
    unfold n
    omega
  obtain ⟨k,t,hk,ht,htr⟩ := quotient_size g w hw (Nat.card_fin _) hn
  let q := quotient g w
  have hm := middle g w hw
  have hmatch : Ordered.Matches d (shifted p q) l := by
    have he : shifted p g = shifted p q := funext fun a => by
      unfold shifted
      rw [hm.e_eq a]
    rw [← he]
    exact Ordered.mem_tuples.mp hl
  obtain ⟨R⟩ := Top.CentralSplit.exists_split p q (univ.image l)
  have hB : Nat.card R.core ≤ p ^ cutoff r m := by
    refine ManyBound.cutoff m (ManyBound.small hp g q l w _ hm hk ht ?_ ?_ R) (by omega)
    · exact fun a ha => Nat.eq_zero_of_add_eq_zero_right (hmatch.2.2 a ha)
    · exact fun i j => ⟨⟨_,(show ∃ ij : κ × κ, l ij.1 * l ij.2 = l i * l j from
        ⟨(i,j),rfl⟩)⟩,rfl⟩
  obtain ⟨A,hs,ha,hd,⟨e⟩,hr⟩ := exists_base q l d hk hmatch R hB
  apply assemble d o l A hs ha hd (dims g w)
  · rw [hr,ht,Nat.log_pow (Fact.out : p.Prime).one_lt]
    exact htr
  · exact transfer hm e

#print axioms exists_fitting
end Porc.CoreFormula
