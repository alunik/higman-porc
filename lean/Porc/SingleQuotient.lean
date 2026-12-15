import Porc.Realization
import Porc.Excluded

/-!
Disintegration over the quotient by the intrinsic central square weight.

For a marked group of order p^n and a nonzero scalar a, the central subgroup
at a^2 has order p^c. Its marked quotient determines precisely one class of
order p^(n-c) in the finite count. All top multiplicities pass to that class.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Porc.Endpoint
open Cocycle ExactMass GroupHistogram Excluded Module Finset

/-- Classes of order p^n with prescribed quotient and a kernel of dimension
c at the square of the marked weight. -/
def baseFiber (p n k c : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) (b : Object k p) :
    Finset (Object n p) :=
  let _ : Group (Fin (p ^ k)) := b.out.val.2
  fiber (automorphism b.out) (fun _ : Unit => a ^ 2) (fun _ => c) n

variable {p n k c : ℕ} [Fact p.Prime] {G L : Type*} [Group G] [Group L]
  {a : (ZMod p)ˣ} {g : MulAut G} {l : MulAut L}

/-- Actual automorphism on the quotient, before relabelling its carrier. -/
def squareQuotient (g : MulAut G) (a : (ZMod p)ˣ) :
    MulAut (G ⧸ Top.C p g (a ^ 2)) :=
  QuotientGroup.congr _ _ g (Top.stable_C p g (a ^ 2))

theorem central_length [Finite G] (g : MulAut G) (u : (ZMod p)ˣ) :
    Nat.log p (Nat.card (Top.C p g u)) = finrank (ZMod p) (Central p g u) := by
  change Nat.log p (Nat.card (Central p g u)) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem central_card [Finite G] (g : MulAut G) (u : (ZMod p)ˣ) :
    Nat.card (Top.C p g u) = p ^ Nat.log p (Nat.card (Top.C p g u)) := by
  rw [central_length]
  change Nat.card (Central p g u) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

private abbrev V (p c : ℕ) := (Σ _ : Unit, Fin c) → ZMod p

private def coordinateEquiv [Finite G]
    (hc : Nat.log p (Nat.card (Top.C p g (a^2))) = c) :
    V p c ≃ₗ[ZMod p] Central p g (a^2) :=
  LinearEquiv.ofFinrankEq (R := ZMod p) _ _ (by
    rw [← central_length, hc, finrank_fintype_fun_eq_card]
    simp)

private def injection [Finite G] (hc : Nat.log p (Nat.card (Top.C p g (a^2))) = c) :
    Multiplicative (V p c) ≃* ↥(Top.C p g (a^2)) where
  toFun x := (coordinateEquiv hc x.toAdd).toMul
  invFun x := .ofAdd ((coordinateEquiv hc).symm (.ofMul x))
  left_inv x := congrArg Multiplicative.ofAdd ((coordinateEquiv hc).symm_apply_apply x.toAdd)
  right_inv x := congrArg Additive.toMul ((coordinateEquiv hc).apply_symm_apply (.ofMul x))
  map_mul' x y := congrArg Additive.toMul (map_add (coordinateEquiv hc) x.toAdd y.toAdd)

private theorem scalar_action (u : (ZMod p)ˣ) (y : Central p g u) :
    g (elt y) = elt ((u : ZMod p) • y) := by
  have hs : (u : ZMod p) • y = (u : ZMod p).val • y := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hs]
  exact ((Top.mem_Z p g u).mp (Top.C_le_Z p g u (elt_mem y))).2.2


private def singleSeq [Finite G] (hc : Nat.log p (Nat.card (Top.C p g (a^2))) = c)
    (e : MarkedIso (squareQuotient g a) l) :
    GroupExtension (Multiplicative (V p c)) G L where
  inl := (Top.C p g (a^2)).subtype.comp (injection hc).toMonoidHom
  rightHom := e.val.toMonoidHom.comp (QuotientGroup.mk' (Top.C p g (a^2)))
  inl_injective := Subtype.coe_injective.comp (injection hc).injective
  rightHom_surjective := e.val.surjective.comp (QuotientGroup.mk'_surjective _)
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ u, (injection hc u).val = x) ↔ e.val (QuotientGroup.mk' _ x) = 1
    rw [map_eq_one_iff _ e.val.injective,
      show QuotientGroup.mk' (Top.C p g (a^2)) x = 1 ↔ x ∈ Top.C p g (a^2)
      from QuotientGroup.eq_one_iff x]
    constructor
    · rintro ⟨u,rfl⟩
      exact (injection hc u).property
    · intro hx
      obtain ⟨u,hu⟩ := (injection hc).surjective ⟨x,hx⟩
      exact ⟨u,congrArg Subtype.val hu⟩

theorem isMiddle_of_square [Finite G] (hc : Nat.log p (Nat.card (Top.C p g (a^2))) = c)
    (e : MarkedIso (squareQuotient g a) l) :
    IsMiddle l (fun _ : Unit => a ^ 2) (fun _ => c) g := by
  refine ⟨singleSeq hc e, ?_, ?_, ?_⟩
  · rw [iSup_const]
    ext x
    change e.val (QuotientGroup.mk' _ x) = 1 ↔ x ∈ Top.C p g (a^2)
    rw [map_eq_one_iff _ e.val.injective]
    exact QuotientGroup.eq_one_iff x
  · intro u
    change g (elt (coordinateEquiv hc u)) =
      elt (coordinateEquiv hc (((a ^ 2 : (ZMod p)ˣ) : ZMod p) • u))
    rw [scalar_action, map_smul]
  · intro x
    exact e.property (QuotientGroup.mk' _ x)

theorem square_of_isMiddle
    (h : IsMiddle l (fun _ : Unit => a ^ 2) (fun _ => c) g) :
    Nat.log p (Nat.card (Top.C p g (a^2))) = c ∧
      Nonempty (MarkedIso (squareQuotient g a) l) := by
  obtain ⟨S,hk,_,ho⟩ := h
  rw [iSup_const] at hk
  constructor
  · rw [← hk, ← S.range_inl_eq_ker_rightHom]
    have he : Multiplicative (V p c) ≃ S.inl.range :=
      Equiv.ofInjective S.inl S.inl_injective
    rw [← Nat.card_congr he, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_zmod, Nat.card_sigma]
    simp [Nat.log_pow (Fact.out : p.Prime).one_lt]
  · let e := QuotientGroup.liftEquiv (Top.C p g (a^2)) S.rightHom_surjective hk.symm
    refine ⟨⟨e,?_⟩⟩
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Top.C p g (a^2)) x
    exact ho y

#print axioms isMiddle_of_square
#print axioms square_of_isMiddle


/-- A concrete quotient identification, independent of a choice of kernel
coordinates or a choice of section. -/
abbrev SquareLabel (a : (ZMod p)ˣ) (o : Object n p) (b : Object k p) :=
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  OnLabel (squareQuotient (automorphism o.out) a) b.out

theorem mem_baseFiber_iff {o : Object n p} {b : Object k p} :
    o ∈ baseFiber p n k c a b ↔
      centralDim n p o a = c ∧ Nonempty (SquareLabel a o b) := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  let _ : Group (Fin (p ^ k)) := b.out.val.2
  let l := automorphism b.out
  let g := automorphism o.out
  change o ∈ fiber l (fun _ : Unit => a ^ 2) (fun _ => c) n ↔ _
  rw [mem_fiber]
  constructor
  · exact square_of_isMiddle (g := g) (l := l) (a := a)
  · rintro ⟨hc,⟨e⟩⟩
    exact isMiddle_of_square (g := g) (l := l) (a := a) hc e

theorem centralDim_of_mem_baseFiber {o : Object n p} {b : Object k p}
    (h : o ∈ baseFiber p n k c a b) : centralDim n p o a = c :=
  (mem_baseFiber_iff.mp h).1

theorem baseFiber_unique {o : Object n p} {b b' : Object k p}
    (h : o ∈ baseFiber p n k c a b) (h' : o ∈ baseFiber p n k c a b') : b = b' := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  obtain ⟨_, ⟨e⟩⟩ := mem_baseFiber_iff.mp h
  obtain ⟨_, ⟨e'⟩⟩ := mem_baseFiber_iff.mp h'
  exact obj_eq_of_label (g := squareQuotient (automorphism o.out) a) e e'

/-- The order of the marked quotient is forced by the order and intrinsic
central dimension of the middle group. -/
theorem card_squareQuotient [Finite G] (hG : Nat.card G = p ^ n)
    (hc : Nat.log p (Nat.card (Top.C p g (a^2))) = c) (hn : n = k + c) :
    Nat.card (G ⧸ Top.C p g (a^2)) = p ^ k := by
  have h := (Top.C p g (a^2)).card_eq_card_quotient_mul_card_subgroup
  rw [hG, hn, pow_add, central_card g, hc] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) h.symm

theorem existsUnique_baseFiber {o : Object n p} (hc : centralDim n p o a = c)
    (hn : n = k + c) : ∃! b : Object k p, o ∈ baseFiber p n k c a b := by
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  let g := automorphism o.out
  obtain ⟨b,he⟩ := exists_label (squareQuotient g a)
    (card_squareQuotient (g := g) (a := a) (Nat.card_fin _) hc hn)
  have hb : o ∈ baseFiber p n k c a b := mem_baseFiber_iff.mpr ⟨hc,he⟩
  exact ⟨b,hb,fun _ h' => baseFiber_unique h' hb⟩

theorem existsUnique_intrinsic_base (o : Object n p) (a : (ZMod p)ˣ) :
    ∃! b : Object (n - centralDim n p o a) p,
      o ∈ baseFiber p n (n - centralDim n p o a) (centralDim n p o a) a b := by
  have h := defect_split o a
  exact existsUnique_baseFiber rfl (by omega)

#print axioms mem_baseFiber_iff
#print axioms existsUnique_baseFiber
#print axioms existsUnique_intrinsic_base


theorem multiplicity_of_mem_baseFiber {o : Object n p} {b : Object k p}
    (h : o ∈ baseFiber p n k c a b) (v : (ZMod p)ˣ) :
    multiplicity n p o v = multiplicity k p b v := by
  let _ : Group (Fin (p ^ k)) := b.out.val.2
  exact multiplicity_of_mem_fiber (g := automorphism b.out)
    (w := fun _ : Unit => a^2) (m := fun _ => c) h v

theorem d_of_mem_baseFiber {o : Object n p} {b : Object k p}
    (h : o ∈ baseFiber p n k c a b) (v : (ZMod p)ˣ) :
    d n p o v = d k p b v := by
  have hv := multiplicity_of_mem_baseFiber h v
  unfold GroupHistogram.multiplicity pairShifted shifted at hv
  exact Nat.add_right_cancel hv

theorem defect_of_mem_baseFiber {o : Object n p} {b : Object k p}
    (h : o ∈ baseFiber p n k c a b) (hn : n = k + c) :
    defect n p o a = k - d k p b a := by
  rw [Excluded.defect, d_of_mem_baseFiber h, centralDim_of_mem_baseFiber h]
  omega

theorem powerWeight_of_mem_baseFiber {o : Object n p} {b : Object k p}
    (h : o ∈ baseFiber p n k c a b) (js : List ℕ) :
    powerWeight n p o js = powerWeight k p b js := by
  unfold powerWeight
  rw [funext (multiplicity_of_mem_baseFiber h)]

/-- Partition a fixed central-dimension stratum by the marked quotient. -/
theorem sum_baseFiber (hn : n = k + c) (a : (ZMod p)ˣ) (f : Object n p → ℚ) :
    (∑ o ∈ (objects n p).filter (fun o => centralDim n p o a = c), f o) =
      ∑ b ∈ objects k p, ∑ o ∈ baseFiber p n k c a b, f o := by
  have he : (objects n p).filter (fun o => centralDim n p o a = c) =
      (objects k p).biUnion (baseFiber p n k c a) := by
    ext o
    simp only [mem_filter, mem_objects, true_and, mem_biUnion]
    exact ⟨fun hc => (existsUnique_baseFiber hc hn).exists,
      fun ⟨_,ho⟩ => centralDim_of_mem_baseFiber ho⟩
  rw [he]
  refine sum_biUnion ?_
  intro b _ b' _ hne
  exact disjoint_left.mpr fun _ hb hb' => hne (baseFiber_unique hb hb')

open Gaussian

/-- The scalar class space satisfying the single square-weight lift test. -/
def singleTest (g : MulAut G) (a : (ZMod p)ˣ)
    (Y : Submodule (ZMod p) (Central p g (a^2))) : Submodule (ZMod p) (H g (a^2)) :=
  simultaneous g (fun _ : Unit => a^2) (fun _ => Y) ()

theorem mem_singleTest (Y : Submodule (ZMod p) (Central p g (a^2))) (u : H g (a^2)) :
    u ∈ singleTest g a Y ↔ Y ≤ image u (a^2) := by
  simp only [singleTest, simultaneous, Submodule.mem_iInf, mem_scalarTest]
  exact ⟨fun h y hy => h () ⟨y,hy⟩, fun h _ y => h y.property⟩

/-- Formula (1) after fixing just the square of one marked label. -/
theorem baseFiber_mass (hn : n = k + c) (a : (ZMod p)ˣ) (b : Object k p) :
    let _ : Group (Fin (p ^ k)) := b.out.val.2
    let g := automorphism b.out
    (∑ o ∈ baseFiber p n k c a b, weight n p o) =
      weight k p b * ∑ Y : Submodule (ZMod p) (Central p g (a^2)),
        mu p (finrank (ZMod p) Y) *
        (p : ℚ) ^ (-((c : ℤ) * (d k p b (a^2) : ℤ))) *
        coeff p (finrank (ZMod p) (singleTest g a Y)) c := by
  let _ : Group (Fin (p ^ k)) := b.out.val.2
  let g := automorphism b.out
  let w := fun _ : Unit => a^2
  let m := fun _ : Unit => c
  let _ : Fact (Function.Injective w) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  have hs : Nat.card (Fin (p^k)) * p ^ (∑ i, m i) = p^n := by simp [hn, pow_add, m]
  have ha : (1 : ℚ) / Nat.card (QuotientAut g) = weight k p b := by
    let e : QuotientAut g ≃ GroupCount.PairIso b.out b.out :=
      (autEquivMarkedIso g).trans (labelledEquiv b.out b.out)
    rw [Nat.card_congr e]
    rfl
  dsimp only
  unfold baseFiber
  rw [fiber_mass g w m hs, ha]
  apply congrArg (weight k p b * ·)
  let E := Equiv.funUnique Unit (Submodule (ZMod p) (Central p g (a^2)))
  apply Fintype.sum_equiv E
  intro Y
  rw [Fintype.prod_unique]
  have he : Y = fun _ : Unit => Y () := funext fun i => by cases i; rfl
  rw [he]
  rfl

#print axioms sum_baseFiber
#print axioms defect_of_mem_baseFiber
#print axioms powerWeight_of_mem_baseFiber
#print axioms baseFiber_mass

end Porc.Endpoint

