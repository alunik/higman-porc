import Porc.Inflation
import Porc.Elementary
import Mathlib.Algebra.Module.Hom
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-!
Commutator and power tests on central elementary abelian subgroups.
All actions on scalar cochains use direct pullback.
-/

set_option autoImplicit false

namespace Porc.Commutator
noncomputable section

open Cocycle

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {D : Subgroup G}

/-- We only need the inclusion of D in the kernels of the scalar characters. -/
structure Conditions (p : ℕ) (D : Subgroup G) : Prop where
  central : D ≤ Subgroup.center G
  exponent : ∀ d : D, d ^ p = 1
  kills : ∀ f : G → ZMod p, (∀ x y, f (x * y) = f x + f y) → ∀ d : D, f d = 0

omit [Fact p.Prime] in
theorem Conditions.comm (h : Conditions p D) (d : D) (x : G) :
    (d : G) * x = x * d := ((Subgroup.mem_center_iff.mp (h.central d.property)) x).symm

omit [Fact p.Prime] in
theorem Conditions.pow (h : Conditions p D) (d : D) : (d : G) ^ p = 1 := by
  exact_mod_cast congrArg (fun a : D => (a : G)) (h.exponent d)

/-- The difference of the products of two section values in the central coordinate. -/
def skew (z : Z (ZMod p) G) (d x : G) : ZMod p := z.val d x - z.val x d

theorem skew_mul (z : Z (ZMod p) G) {d x y : G}
    (hx : d * x = x * d) (hy : d * y = y * d) :
    skew z d (x * y) = skew z d x + skew z d y := by
  have a := z.property.2.2 d x y
  have b := z.property.2.2 x y d
  have c := z.property.2.2 x d y
  rw [hx] at a
  rw [hy] at c
  unfold skew
  linear_combination -a - b + c

theorem mul_skew (z : Z (ZMod p) G) {d e x : G}
    (hd : d * x = x * d) (he : e * x = x * e) :
    skew z (d * e) x = skew z d x + skew z e x := by
  have h := skew_mul z hd.symm he.symm
  unfold skew at *
  linear_combination -h

theorem skew_vanish (h : Conditions p D) (z : Z (ZMod p) G) (d e : D) :
    skew z d e = 0 :=
  h.kills (skew z d) (fun x y => skew_mul z (h.comm d x) (h.comm d y)) e

theorem symm_on_subgroup (h : Conditions p D) (z : Z (ZMod p) G) (d e : D) :
    z.val d e = z.val e d := sub_eq_zero.mp (skew_vanish h z d e)

/-- The central coordinate of the pth power of a lift with zero central coordinate. -/
def power (z : Z (ZMod p) G) (d : G) : ZMod p :=
  ∑ i ∈ Finset.range p, z.val (d ^ i) d

private def pair (z : Z (ZMod p) G) :
    Pair (MulEquiv.refl G) (AddEquiv.refl (ZMod p)) where
  z := z.val
  t _ := 0
  z_one_left := z.property.1
  z_one_right := z.property.2.1
  cocycle := z.property.2.2
  t_one := rfl
  lift_eq _ _ := by simp

theorem power_mul (h : Conditions p D) (z : Z (ZMod p) G) (d e : D) :
    power z ((d : G) * e) = power z d + power z e := by
  let c := pair z
  have hc : Commute (c.sec d) (c.sec e) := by
    apply Pair.Total.ext
    · exact h.comm d e
    · change 0 + 0 + z.val d e = 0 + 0 + z.val e d
      rw [symm_on_subgroup h z d e]
  have ht := hc.mul_pow p
  change (⟨(d : G) * e, 0 + 0 + z.val d e⟩ : c.Total) ^ p =
    (⟨d, 0⟩ : c.Total) ^ p * (⟨e, 0⟩ : c.Total) ^ p at ht
  rw [c.pow_mk, c.pow_mk, c.pow_mk, h.pow d, h.pow e] at ht
  have hf := congrArg Pair.Total.fiber ht
  change p • (0 + 0 + z.val d e) + power z ((d : G) * e) =
    p • (0 : ZMod p) + power z d + (p • (0 : ZMod p) + power z e) + z.val 1 1 at hf
  simpa [nsmul_eq_mul, z.property.1] using hf

private theorem boundary_power_sum (r : N (ZMod p) G) (x : G) (n : ℕ) :
    ∑ i ∈ Finset.range n, (boundary (ZMod p) G r).val (x ^ i) x =
      r.val (x ^ n) - n • r.val x := by
  induction n with
  | zero =>
    have h : r.val 1 = 0 := r.property
    simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, succ_nsmul]
    change r.val (x ^ n) - n • r.val x + (r.val (x ^ n * x) - r.val (x ^ n) - r.val x) = _
    abel

theorem power_boundary (h : Conditions p D) (r : N (ZMod p) G) (d : D) :
    power (boundary (ZMod p) G r) d = 0 := by
  unfold power
  rw [boundary_power_sum, h.pow, show r.val 1 = 0 from r.property]
  simp [nsmul_eq_mul]

variable [D.Normal]

private def representative (D : Subgroup G) [D.Normal] (v : G ⧸ D) : G :=
  (QuotientGroup.mk'_surjective D v).choose

private theorem repr_spec (v : G ⧸ D) :
    QuotientGroup.mk' D (representative D v) = v :=
  (QuotientGroup.mk'_surjective D v).choose_spec

private def component (D : Subgroup G) [D.Normal] (x : G) : D :=
  ⟨(representative D (QuotientGroup.mk' D x))⁻¹ * x, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' D _ = 1
    rw [map_mul, map_inv, repr_spec, inv_mul_cancel]⟩

private theorem decompose (x : G) :
    representative D (QuotientGroup.mk' D x) * (component D x : G) = x :=
  mul_inv_cancel_left _ _

private theorem skew_repr (h : Conditions p D) (z : Z (ZMod p) G) (d : D) (x : G) :
    skew z d (representative D (QuotientGroup.mk' D x)) = skew z d x := by
  let r := representative D (QuotientGroup.mk' D x)
  calc
    _ = skew z d r + skew z d (component D x) := by rw [skew_vanish h, add_zero]
    _ = skew z d (r * (component D x : G)) :=
      (skew_mul z (h.comm d r) (h.comm d _)).symm
    _ = _ := by rw [show r * (component D x : G) = x from decompose x]

/-- A biadditive map on the central subgroup and the quotient, together with
a character of the central subgroup. These are bilinear and linear over the
prime field when both arguments are elementary abelian. -/
abbrev Target (p : ℕ) (D : Subgroup G) [D.Normal] :=
  (Additive D →+ Additive (G ⧸ D) →+ ZMod p) × (Additive D →+ ZMod p)

private def commChar (h : Conditions p D) (z : Z (ZMod p) G) (d : D) :
    Additive (G ⧸ D) →+ ZMod p :=
  AddMonoidHom.mk' (fun v => skew z d (representative D v.toMul)) (by
    intro v w
    change skew z d (representative D (v.toMul * w.toMul)) = _
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective D v.toMul
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective D w.toMul
    rw [← hx, ← hy, ← map_mul, skew_repr h, skew_repr h, skew_repr h]
    exact skew_mul z (h.comm d x) (h.comm d y))

private def commForm (h : Conditions p D) (z : Z (ZMod p) G) :
    Additive D →+ Additive (G ⧸ D) →+ ZMod p :=
  AddMonoidHom.mk' (fun d => commChar h z d.toMul) (by
    intro d e
    apply AddMonoidHom.ext
    intro x
    exact mul_skew z (h.comm d.toMul (representative D x.toMul)) (h.comm e.toMul _))

def testsZ (h : Conditions p D) : Z (ZMod p) G →ₗ[ZMod p] Target p D where
  toFun z := (commForm h z, AddMonoidHom.mk' (fun d : Additive D => power z d.toMul)
    (fun d e => power_mul h z d.toMul e.toMul))
  map_add' z w := by
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro d
      apply AddMonoidHom.ext
      intro x
      let r := representative D x.toMul
      change z.val d.toMul r + w.val d.toMul r - (z.val r d.toMul + w.val r d.toMul) =
        (z.val d.toMul r - z.val r d.toMul) + (w.val d.toMul r - w.val r d.toMul)
      abel
    · apply AddMonoidHom.ext
      intro d
      change power (z + w) d.toMul = power z d.toMul + power w d.toMul
      exact Finset.sum_add_distrib
  map_smul' a z := by
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro d
      apply AddMonoidHom.ext
      intro x
      exact (smul_sub a (z.val d.toMul (representative D x.toMul))
        (z.val (representative D x.toMul) d.toMul)).symm
    · apply AddMonoidHom.ext
      intro d
      change power (a • z) d.toMul = a • power z d.toMul
      unfold power
      rw [Finset.smul_sum]
      rfl

theorem testsZ_comm (h : Conditions p D) (z : Z (ZMod p) G) (d : D) (x : G) :
    (testsZ h z).1 (.ofMul d) (.ofMul (QuotientGroup.mk' D x)) = skew z d x :=
  skew_repr h z d x

theorem testsZ_pow (h : Conditions p D) (z : Z (ZMod p) G) (d : D) :
    (testsZ h z).2 (.ofMul d) = power z d := rfl

theorem testsZ_eq_zero_iff (h : Conditions p D) (z : Z (ZMod p) G) :
    testsZ h z = 0 ↔ (∀ d : D, ∀ x : G, z.val d x = z.val x d) ∧
      (∀ d : D, power z d = 0) := by
  constructor
  · intro ht
    constructor
    · intro d x
      apply sub_eq_zero.mp
      change skew z d x = 0
      rw [← testsZ_comm h, ht]
      rfl
    · intro d
      rw [← testsZ_pow h, ht]
      rfl
  · rintro ⟨hc, hp⟩
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro d
      apply AddMonoidHom.ext
      intro v
      exact sub_eq_zero.mpr (hc d.toMul (representative D v.toMul))
    · exact AddMonoidHom.ext fun d => hp d.toMul

/-- The two tests descend to ordinary central extension classes. -/
def tests (h : Conditions p D) : E (ZMod p) G →ₗ[ZMod p] Target p D :=
  (LinearMap.range (boundary (ZMod p) G)).liftQ (testsZ h) (by
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker, testsZ_eq_zero_iff]
    refine ⟨?_, power_boundary h r⟩
    intro d x
    change r.val ((d : G) * x) - r.val d - r.val x = r.val (x * d) - r.val x - r.val d
    rw [h.comm]
    abel)

theorem tests_mk (h : Conditions p D) (z : Z (ZMod p) G) :
    tests h (Submodule.Quotient.mk z) = testsZ h z := rfl

private theorem quotient_subgroup (d : D) : QuotientGroup.mk' D d = 1 :=
  (QuotientGroup.eq_one_iff _).mpr d.property

private theorem component_mul (x : G) (d : D) :
    component D (x * d) = component D x * d := by
  apply Subtype.ext
  change (representative D (QuotientGroup.mk' D (x * d)))⁻¹ * (x * d) =
    ((representative D (QuotientGroup.mk' D x))⁻¹ * x) * d
  rw [map_mul, quotient_subgroup, mul_one, mul_assoc]

omit [D.Normal] in
/-- When the power test vanishes, the extension splits over the subgroup. -/
private theorem split_restriction (h : Conditions p D) (z : Z (ZMod p) G)
    (hp : ∀ d : D, power z d = 0) :
    ∃ r : D → ZMod p, ∀ d e : D, r (d * e) = r d + r e + z.val d e := by
  let _ : CommGroup D :=
    { (inferInstance : Group D) with mul_comm := fun d e => Subtype.ext (h.comm d e) }
  let w := inflateZ (ZMod p) D.subtype z
  have hv (d : D) : ∑ i ∈ Finset.range p, w.val (d ^ i) d = 0 := by
    simpa only [w, inflateZ_apply, Subgroup.subtype_apply, Subgroup.coe_pow, power] using hp d
  obtain ⟨r, hr⟩ := Elementary.split w h.exponent (symm_on_subgroup h z) hv
  refine ⟨r.val, ?_⟩
  intro d e
  have hr' : r.val (d * e) - r.val d - r.val e = z.val d e :=
    congrFun (congrFun (congrArg Subtype.val hr) d) e
  rw [← hr']
  abel

/-- Extend a splitting cochain on the subgroup by translating along a
choice of representatives. Subtracting the value at one allows an arbitrary
choice of representative for the identity coset. -/
private theorem extend_splitting (z : Z (ZMod p) G) (r : D → ZMod p)
    (hr : ∀ d e : D, r (d * e) = r d + r e + z.val d e) :
    ∃ f : N (ZMod p) G, ∀ x : G, ∀ d : D, (boundary (ZMod p) G f).val x d = z.val x d := by
  let f (x : G) := r (component D x) +
    z.val (representative D (QuotientGroup.mk' D x)) (component D x)
  have hf (x : G) (d : D) : f (x * d) = f x + r d + z.val x d := by
    dsimp only [f]
    rw [component_mul, map_mul, quotient_subgroup, mul_one, hr, Subgroup.coe_mul]
    have hz := z.property.2.2 (representative D (QuotientGroup.mk' D x)) (component D x) d
    rw [decompose] at hz
    linear_combination -hz
  refine ⟨⟨fun x => f x - f 1, show f 1 - f 1 = 0 from sub_self _⟩, ?_⟩
  intro x d
  have h1 := hf 1 d
  rw [one_mul, z.property.1, add_zero] at h1
  change f (x * d) - f 1 - (f x - f 1) - (f d - f 1) = z.val x d
  rw [hf, h1]
  abel

/-- Vanishing of both tests permits a change of section to an inflated cocycle. -/
theorem exists_inflated_representative (h : Conditions p D) (z : Z (ZMod p) G)
    (ht : testsZ h z = 0) :
    ∃ (w : Z (ZMod p) (G ⧸ D)) (f : N (ZMod p) G),
      inflateZ (ZMod p) (QuotientGroup.mk' D) w = z - boundary (ZMod p) G f := by
  obtain ⟨hc, hp⟩ := (testsZ_eq_zero_iff h z).mp ht
  obtain ⟨r, hr⟩ := split_restriction h z hp
  obtain ⟨f, hf⟩ := extend_splitting z r hr
  suffices ∃ w, inflateZ (ZMod p) (QuotientGroup.mk' D) w = z - boundary (ZMod p) G f by
    obtain ⟨w, hw⟩ := this
    exact ⟨w, f, hw⟩
  apply exists_inflateZ _ _ (QuotientGroup.mk'_surjective D)
  intro a ha x
  let d : D := ⟨a, (QuotientGroup.eq_one_iff _).mp ha⟩
  have hs : (boundary (ZMod p) G f).val d x = (boundary (ZMod p) G f).val x d := by
    change f.val ((d : G) * x) - f.val d - f.val x = f.val (x * d) - f.val x - f.val d
    rw [h.comm]
    abel
  exact ⟨sub_eq_zero.mpr ((hc d x).trans ((hf x d).symm.trans hs.symm)),
    sub_eq_zero.mpr (hf x d).symm⟩

theorem testsZ_inflate (h : Conditions p D) (w : Z (ZMod p) (G ⧸ D)) :
    testsZ h (inflateZ (ZMod p) (QuotientGroup.mk' D) w) = 0 := by
  apply (testsZ_eq_zero_iff h _).mpr
  constructor
  · intro d x
    rw [inflateZ_apply, inflateZ_apply, quotient_subgroup, w.property.1, w.property.2.1]
  · intro d
    unfold power
    exact Finset.sum_eq_zero fun i _ => by rw [inflateZ_apply, quotient_subgroup, w.property.2.1]

/-- Exactness at the ordinary scalar cohomology of the whole group. -/
theorem ker_tests (h : Conditions p D) :
    LinearMap.ker (tests h) = LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D)) := by
  apply Submodule.ext
  intro u
  constructor
  · obtain ⟨z, rfl⟩ := (LinearMap.range (boundary (ZMod p) G)).mkQ_surjective u
    intro hu
    obtain ⟨w, f, hw⟩ := exists_inflated_representative h z hu
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [inflate_mk, hw]
    change (LinearMap.range (boundary (ZMod p) G)).mkQ (z - boundary (ZMod p) G f) = _
    have hb : (LinearMap.range (boundary (ZMod p) G)).mkQ (boundary (ZMod p) G f) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨f, rfl⟩
    rw [map_sub, hb, sub_zero]
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := (LinearMap.range (boundary (ZMod p) (G ⧸ D))).mkQ_surjective v
    exact testsZ_inflate h w

/-- The quotient of ordinary extension classes by the inflated classes. -/
abbrev ModInflation (p : ℕ) [Fact p.Prime] (D : Subgroup G) [D.Normal] :=
  E (ZMod p) G ⧸ LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))

/-- The linear map in (D). -/
def injection (h : Conditions p D) : ModInflation p D →ₗ[ZMod p] Target p D :=
  (LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))).liftQ (tests h)
    (ker_tests h).ge

theorem injection_mk (h : Conditions p D) (u : E (ZMod p) G) :
    injection h (Submodule.Quotient.mk u) = tests h u := rfl

theorem injection_injective (h : Conditions p D) : Function.Injective (injection h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, rfl⟩ := (LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))).mkQ_surjective x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← ker_tests h]
  exact hx

/-- The restriction of the automorphism to the stable subgroup. -/
def subgroupAction (g : MulAut G) (hg : D.map g.toMonoidHom = D) : MulAut D :=
  (g.subgroupMap D).trans (MulEquiv.subgroupCongr hg)

/-- Simultaneous pullback of the bilinear form and the linear form. -/
def targetPull (p : ℕ) [Fact p.Prime] (g : MulAut G) (hg : D.map g.toMonoidHom = D) :
    Target p D →ₗ[ZMod p] Target p D where
  toFun t :=
    let d := MonoidHom.toAdditive (subgroupAction g hg).toMonoidHom
    let q := MonoidHom.toAdditive (QuotientGroup.congr D D g hg).toMonoidHom
    ((AddMonoidHom.compHom' q).comp (t.1.comp d), t.2.comp d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tests_pull (h : Conditions p D) (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (u : E (ZMod p) G) :
    tests h (pull (ZMod p) g u) = targetPull p g hg (tests h u) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary (ZMod p) G)).mkQ_surjective u
  change testsZ h (pullTwo g z) = targetPull p g hg (testsZ h z)
  apply Prod.ext
  · apply AddMonoidHom.ext
    intro d
    apply AddMonoidHom.ext
    intro v
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective D v.toMul
    change (testsZ h (pullTwo g z)).1 d (.ofMul v.toMul) =
      (testsZ h z).1 (.ofMul (subgroupAction g hg d.toMul))
        (.ofMul (QuotientGroup.congr D D g hg v.toMul))
    rw [← hx]
    exact (testsZ_comm h (pullTwo g z) d.toMul x).trans
      (testsZ_comm h z (subgroupAction g hg d.toMul) (g x)).symm
  · apply AddMonoidHom.ext
    intro d
    change power (pullTwo g z) d.toMul = power z (g d.toMul)
    apply Finset.sum_congr rfl
    intro i _
    change z.val (g ((d.toMul : G) ^ i)) (g d.toMul) = z.val (g d.toMul ^ i) (g d.toMul)
    rw [map_pow]

/-- Pullback preserves inflated classes, so it acts on their quotient. -/
def quotientPull (p : ℕ) [Fact p.Prime] (g : MulAut G) (hg : D.map g.toMonoidHom = D) :
    ModInflation p D →ₗ[ZMod p] ModInflation p D :=
  (LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))).mapQ _ (pull (ZMod p) g) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨pull (ZMod p) (QuotientGroup.congr D D g hg) v,
      inflate_pull (ZMod p) (QuotientGroup.mk' D) g (QuotientGroup.congr D D g hg)
        (fun _ => rfl) v⟩)

/-- Equivariance of the injection in (D). -/
theorem injection_equivariant (h : Conditions p D) (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (u : ModInflation p D) :
    injection h (quotientPull p g hg u) = targetPull p g hg (injection h u) := by
  obtain ⟨v, rfl⟩ := (LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))).mkQ_surjective u
  exact tests_pull h g hg v

/-- No invariant complement of the inflated classes is needed to detect a weight. -/
theorem eigenvector_alternative (h : Conditions p D) (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (u : E (ZMod p) G) (a : ZMod p) (hu : pull (ZMod p) g u = a • u) :
    u ∈ LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D)) ∨
      (tests h u ≠ 0 ∧ targetPull p g hg (tests h u) = a • tests h u) := by
  by_cases ht : tests h u = 0
  · left
    rwa [← ker_tests h, LinearMap.mem_ker]
  · right
    refine ⟨ht, ?_⟩
    rw [← tests_pull, hu, map_smul]

omit [D.Normal] in
/-- For a subgroup of the Frattini subgroup every scalar character vanishes.
This gives the hypotheses of (D) for a central elementary abelian Frattini subgroup. -/
theorem Conditions.of_le_frattini (hc : D ≤ Subgroup.center G)
    (he : ∀ d : D, d ^ p = 1) (hf : D ≤ frattini G) : Conditions p D := by
  refine ⟨hc, he, ?_⟩
  intro f ha d
  let φ : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x))
      (fun x y => congrArg Multiplicative.ofAdd (ha x y))
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    infer_instance
  have hφ : φ d = 1 := by
    rcases φ.range.eq_bot_or_eq_top_of_prime_card with h | h
    · have hm : φ d ∈ φ.range := ⟨d, rfl⟩
      rw [h] at hm
      exact hm
    · have hco : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod p))) :=
        ⟨bot_ne_top, fun H hH => H.eq_bot_or_eq_top_of_prime_card.resolve_left hH.ne'⟩
      exact frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective
        (MonoidHom.range_eq_top.mp h) hco) (hf d.property)
  exact congrArg Multiplicative.toAdd hφ

private theorem nonzero_generator {A B ι : Type*} [Group A] [AddGroup B] (x : ι → A)
    (hx : Subgroup.closure (Set.range x) = ⊤) (f : Additive A →+ B) (hf : f ≠ 0) :
    ∃ i, f (.ofMul (x i)) ≠ 0 := by
  by_contra! hz
  let φ := AddMonoidHom.toMultiplicativeRight f
  have hk : Subgroup.closure (Set.range x) ≤ φ.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact congrArg Multiplicative.ofAdd (hz i)
  rw [hx] at hk
  apply hf
  apply AddMonoidHom.ext
  intro u
  have hu : φ u.toMul = 1 := hk (Subgroup.mem_top _)
  exact congrArg Multiplicative.toAdd hu

private theorem char_power {A : Type*} [Group A] (f : Additive A →+ ZMod p)
    (x : A) (a : ZMod p) :
    f (.ofMul (x ^ a.val)) = a * f (.ofMul x) := by
  change f (a.val • Additive.ofMul x) = _
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem bi_power {A B : Type*} [Group A] [Group B]
    (f : Additive A →+ Additive B →+ ZMod p) (x : A) (y : B) (a b : ZMod p) :
    f (.ofMul (x ^ a.val)) (.ofMul (y ^ b.val)) = (a * b) * f (.ofMul x) (.ofMul y) := by
  rw [char_power]
  change b * f.flip (.ofMul y) (.ofMul (x ^ a.val)) = _
  rw [char_power, ← mul_assoc, mul_comm b a]
  rfl

/-- On generating families of weight vectors, the only possible weights of
the two tests are the subgroup weights and the mixed products. -/
theorem target_weight {ι κ : Type*} (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (d : ι → D) (v : κ → G ⧸ D) (hd : Subgroup.closure (Set.range d) = ⊤)
    (hv : Subgroup.closure (Set.range v) = ⊤)
    (b : ι → ZMod p) (c : κ → ZMod p)
    (hb : ∀ i, subgroupAction g hg (d i) = d i ^ (b i).val)
    (hc : ∀ j, QuotientGroup.congr D D g hg (v j) = v j ^ (c j).val)
    (t : Target p D) (ht : t ≠ 0) (a : ZMod p) (ha : targetPull p g hg t = a • t) :
    (∃ i, a = b i) ∨ (∃ i j, a = b i * c j) := by
  by_cases h : t.2 = 0
  · have h₁ : t.1 ≠ 0 := fun e => ht (Prod.ext e h)
    obtain ⟨i, hi⟩ := nonzero_generator d hd t.1 h₁
    obtain ⟨j, hj⟩ := nonzero_generator v hv (t.1 (.ofMul (d i))) hi
    have he := congrArg (fun u : Target p D => u.1 (.ofMul (d i)) (.ofMul (v j))) ha
    change t.1 (.ofMul (subgroupAction g hg (d i)))
      (.ofMul (QuotientGroup.congr D D g hg (v j))) =
        a * t.1 (.ofMul (d i)) (.ofMul (v j)) at he
    rw [hb, hc, bi_power] at he
    exact Or.inr ⟨i, j, mul_right_cancel₀ hj he.symm⟩
  · obtain ⟨i, hi⟩ := nonzero_generator d hd t.2 h
    have he := congrArg (fun u : Target p D => u.2 (.ofMul (d i))) ha
    change t.2 (.ofMul (subgroupAction g hg (d i))) = a * t.2 (.ofMul (d i)) at he
    rw [hb, char_power] at he
    exact Or.inl ⟨i, mul_right_cancel₀ hi he.symm⟩

/-- An eigenclass outside the inflation image must have one of the listed
weights, even when the ambient cohomology action is not semisimple. -/
theorem weight_of_not_inflated {ι κ : Type*} (h : Conditions p D)
    (g : MulAut G) (hg : D.map g.toMonoidHom = D)
    (d : ι → D) (v : κ → G ⧸ D) (hd : Subgroup.closure (Set.range d) = ⊤)
    (hv : Subgroup.closure (Set.range v) = ⊤)
    (b : ι → ZMod p) (c : κ → ZMod p)
    (hb : ∀ i, subgroupAction g hg (d i) = d i ^ (b i).val)
    (hc : ∀ j, QuotientGroup.congr D D g hg (v j) = v j ^ (c j).val)
    (u : E (ZMod p) G) (a : ZMod p) (hu : pull (ZMod p) g u = a • u)
    (hn : u ∉ LinearMap.range (inflate (ZMod p) (QuotientGroup.mk' D))) :
    (∃ i, a = b i) ∨ (∃ i j, a = b i * c j) := by
  obtain ⟨ht, ha⟩ := (eigenvector_alternative h g hg u a hu).resolve_left hn
  exact target_weight g hg d v hd hv b c hb hc (tests h u) ht a ha

#print axioms Conditions.of_le_frattini
#print axioms ker_tests
#print axioms injection_injective
#print axioms injection_equivariant
#print axioms eigenvector_alternative
#print axioms weight_of_not_inflated

end
end Porc.Commutator
