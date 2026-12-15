import Porc.Inflation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
Central extension classes of an elementary abelian group with prime-field kernel.
The two invariants are the commutator pairing and the power of a lift.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Elementary

open Cocycle

variable {p : ℕ} [Fact p.Prime]

private theorem exists_section_add (p : ℕ) [Fact p.Prime]
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y]
    (f : X →+ Y) (hf : Function.Surjective f) :
    ∃ s : Y →+ X, ∀ y, f (s y) = y := by
  let F := f.toZModLinearMap p
  have hF : Function.Surjective F := hf
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  exact ⟨s.toAddMonoidHom, fun x => LinearMap.congr_fun hs x⟩

/-- A surjection between elementary abelian groups has a multiplicative section. -/
theorem exists_section {L D : Type*} [CommGroup L] [CommGroup D] (f : L →* D)
    (hf : Function.Surjective f) (hL : ∀ x : L, x ^ p = 1) (hD : ∀ x : D, x ^ p = 1) :
    ∃ s : D →* L, ∀ x, f (s x) = x := by
  let _ : Module (ZMod p) (Additive L) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (hL x.toMul))
  let _ : Module (ZMod p) (Additive D) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (hD x.toMul))
  let F := MonoidHom.toAdditive f
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨y, hy⟩ := hf x.toMul
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  obtain ⟨s, hs⟩ := exists_section_add p F hF
  let t : D →* L := {
    toFun x := (s (.ofMul x)).toMul
    map_one' := congrArg Additive.toMul (map_zero s)
    map_mul' x y := congrArg Additive.toMul (map_add s (.ofMul x) (.ofMul y)) }
  exact ⟨t, fun x => congrArg Additive.toMul (hs (.ofMul x))⟩

variable {D : Type*} [CommGroup D]

/-- An ordinary cocycle as a marked extension with the identity lift. -/
def trivialLift (z : Z (ZMod p) D) :
    Pair (MulEquiv.refl D) (AddEquiv.refl (ZMod p)) where
  z := z.val
  t := fun _ => 0
  z_one_left := z.property.1
  z_one_right := z.property.2.1
  cocycle := z.property.2.2
  t_one := rfl
  lift_eq x y := by simp

private theorem comm_total (z : Z (ZMod p) D)
    (hs : ∀ x y : D, z.val x y = z.val y x) (x y : (trivialLift z).Total) :
    x * y = y * x :=
  ((trivialLift z).central_iff x.base x.fiber).mpr ⟨mul_comm x.base, hs x.base⟩ y

/-- Symmetry and vanishing of the powers of lifts force splitting. -/
theorem split (z : Z (ZMod p) D) (hp : ∀ x : D, x ^ p = 1)
    (hs : ∀ x y : D, z.val x y = z.val y x)
    (hv : ∀ x : D, ∑ i ∈ Finset.range p, z.val (x ^ i) x = 0) :
    z ∈ LinearMap.range (boundary (ZMod p) D) := by
  let c := trivialLift z
  let _ : CommGroup c.Total :=
    { (inferInstance : Group c.Total) with mul_comm := comm_total z hs }
  have hL : ∀ x : c.Total, x ^ p = 1 := by
    rintro ⟨x, u⟩
    exact (c.pow_eq_one_iff x u p (hp x)
      (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])).mpr (hv x)
  obtain ⟨s, h⟩ := exists_section c.proj c.seq.rightHom_surjective hL hp
  have hb (x : D) : (s x).base = x := h x
  refine ⟨⟨fun x => (s x).fiber, by change (s 1).fiber = 0; rw [map_one]; rfl⟩, ?_⟩
  apply Subtype.ext
  funext x y
  change (s (x * y)).fiber - (s x).fiber - (s y).fiber = c.z x y
  rw [map_mul, Pair.fiber_mul, hb, hb]
  abel


/-- The central coordinate of the pth power of a lift. -/
def powerValue (z : Z (ZMod p) D) (x : D) : ZMod p :=
  ∑ i ∈ Finset.range p, z.val (x ^ i) x

theorem powerValue_add (z w : Z (ZMod p) D) (x : D) :
    powerValue (z + w) x = powerValue z x + powerValue w x := by
  simp [powerValue, Finset.sum_add_distrib]

theorem powerValue_sub (z w : Z (ZMod p) D) (x : D) :
    powerValue (z - w) x = powerValue z x - powerValue w x := by
  simp [powerValue, Finset.sum_sub_distrib]

theorem powerValue_smul (a : ZMod p) (z : Z (ZMod p) D) (x : D) :
    powerValue (a • z) x = a * powerValue z x := by
  simp [powerValue, Finset.mul_sum]

theorem powerValue_boundary (r : N (ZMod p) D) (x : D) (hx : x ^ p = 1) :
    powerValue (boundary (ZMod p) D r) x = 0 := by
  change (∑ i ∈ Finset.range p, (r.val (x ^ i * x) - r.val (x ^ i) - r.val x)) = 0
  simp only [← pow_succ, Finset.sum_sub_distrib (g := fun _ => r.val x)]
  rw [Finset.sum_range_sub (fun i => r.val (x ^ i)), hx, pow_zero, sub_self,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul, sub_zero]

private theorem powerValue_symmetric (z : Z (ZMod p) D)
    (hs : ∀ x y : D, z.val x y = z.val y x) (x y : D) (hx : x ^ p = 1) :
    powerValue z (x * y) = powerValue z x + powerValue z y := by
  let c := trivialLift z
  have hf (u : c.Total) : (u ^ p).fiber = powerValue z u.base := by
    obtain ⟨a, b⟩ := u
    rw [c.pow_mk, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
    rfl
  have hb : (c.sec x ^ p).base = 1 :=
    (map_pow c.proj (c.sec x) p).trans hx
  have hxy : Commute (c.sec x) (c.sec y) := comm_total z hs _ _
  have h := congrArg Pair.Total.fiber (hxy.mul_pow p)
  rw [hf, Pair.base_mul, Pair.fiber_mul, hf, hf, hb, c.z_one_left, add_zero] at h
  exact h

/-- The carry in addition of standard representatives, before reduction. -/
private def carry (x y : ZMod p) : ℕ := (x.val + y.val) / p

private theorem carry_spec (x y : ZMod p) :
    p * carry x y + (x + y).val = x.val + y.val := by
  rw [carry, ZMod.val_add]
  exact Nat.div_add_mod _ _

private theorem carry_cocycle (x y w : ZMod p) :
    carry x y + carry (x + y) w = carry y w + carry x (y + w) := by
  apply Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
  rw [Nat.mul_add, Nat.mul_add]
  have h₁ := carry_spec x y
  have h₂ := carry_spec (x + y) w
  have h₃ := carry_spec y w
  have h₄ := carry_spec x (y + w)
  rw [add_assoc] at h₂
  omega

private theorem sum_carry (x : ZMod p) :
    ∑ i ∈ Finset.range p, carry (i • x) x = x.val := by
  have aux (n : ℕ) :
      p * (∑ i ∈ Finset.range n, carry (i • x) x) + (n • x).val = n * x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, succ_nsmul, Nat.succ_mul]
      have hc := carry_spec (n • x) x
      omega
  have h := aux p
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.val_zero, add_zero] at h
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Pulling the standard cyclic extension back along a linear functional. -/
def powerCocycle (τ : V →ₗ[ZMod p] ZMod p) : Z (ZMod p) (Multiplicative V) :=
  ⟨fun x y => (carry (τ x.toAdd) (τ y.toAdd) : ZMod p), by
    refine ⟨fun x => ?_, fun x => ?_, fun x y w => ?_⟩
    · simp [carry, Nat.div_eq_of_lt (τ x.toAdd).val_lt]
    · simp [carry, Nat.div_eq_of_lt (τ x.toAdd).val_lt]
    · simp only [toAdd_mul, map_add, ← Nat.cast_add, carry_cocycle]⟩

theorem powerValue_powerCocycle (τ : V →ₗ[ZMod p] ZMod p) (x : Multiplicative V) :
    powerValue (powerCocycle τ) x = τ x.toAdd := by
  change (∑ i ∈ Finset.range p, (carry (τ (x ^ i).toAdd) (τ x.toAdd) : ZMod p)) = _
  simp only [toAdd_pow, map_nsmul, ← Nat.cast_sum, sum_carry, ZMod.natCast_zmod_val]

theorem powerCocycle_symmetric (τ : V →ₗ[ZMod p] ZMod p) (x y : Multiplicative V) :
    (powerCocycle τ).val x y = (powerCocycle τ).val y x := by
  simp [powerCocycle, carry, add_comm]


/-- Alternating bilinear forms on the given vector space. -/
def Alt (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    Submodule (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) where
  carrier := {B | ∀ x, B x x = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro B C hB hC x
    change B x x + C x x = 0
    rw [hB x, hC x, add_zero]
  smul_mem' := by
    intro c B hB x
    change c * B x x = 0
    rw [hB x, mul_zero]

instance instAltAddCommGroup : AddCommGroup (Alt p V) :=
  Submodule.addCommGroup (R := ZMod p) (M := V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (Alt p V)

theorem alt_self (B : Alt p V) (x : V) : B.val x x = 0 := B.property x

theorem alt_swap (B : Alt p V) (x y : V) : B.val y x = -B.val x y := by
  have h := alt_self B (x + y)
  simp only [map_add, LinearMap.add_apply, alt_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem skew_mul_right (z : Z (ZMod p) D) (d x y : D) :
    z.val d (x * y) - z.val (x * y) d =
      (z.val d x - z.val x d) + (z.val d y - z.val y d) := by
  have a := z.property.2.2 d x y
  have b := z.property.2.2 x y d
  have c := z.property.2.2 x d y
  rw [mul_comm d x] at a
  rw [mul_comm d y] at c
  linear_combination -a - b + c

private theorem skew_mul_left (z : Z (ZMod p) D) (x y d : D) :
    z.val (x * y) d - z.val d (x * y) =
      (z.val x d - z.val d x) + (z.val y d - z.val d y) := by
  linear_combination -skew_mul_right z d x y

private def skewRow (z : Z (ZMod p) (Multiplicative V)) (x : V) : V →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun y : V =>
    z.val (.ofAdd x) (.ofAdd y) - z.val (.ofAdd y) (.ofAdd x))
      (fun y w => skew_mul_right z (.ofAdd x) (.ofAdd y) (.ofAdd w))).toZModLinearMap p

/-- The central commutator, evaluated on the standard lifts. -/
def skew (z : Z (ZMod p) (Multiplicative V)) : Alt p V :=
  ⟨(AddMonoidHom.mk' (skewRow z) (fun x y => LinearMap.ext fun d =>
      skew_mul_left z (.ofAdd x) (.ofAdd y) (.ofAdd d))).toZModLinearMap p,
    fun x => sub_self (z.val (.ofAdd x) (.ofAdd x))⟩

theorem skew_apply (z : Z (ZMod p) (Multiplicative V)) (x y : V) :
    (skew z).val x y = z.val (.ofAdd x) (.ofAdd y) - z.val (.ofAdd y) (.ofAdd x) := rfl

/-- An alternating form times one half is itself a normalized cocycle. -/
def altCocycle (B : Alt p V) : Z (ZMod p) (Multiplicative V) :=
  ⟨fun x y => (2 : ZMod p)⁻¹ * B.val x.toAdd y.toAdd, by
    refine ⟨fun x => ?_, fun x => ?_, fun x y w => ?_⟩
    · simp
    · simp
    · simp only [toAdd_mul, map_add, LinearMap.add_apply, mul_add]
      abel⟩

theorem powerValue_altCocycle (B : Alt p V) (x : Multiplicative V) :
    powerValue (altCocycle B) x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change (2 : ZMod p)⁻¹ * B.val (x ^ i).toAdd x.toAdd = 0
  rw [toAdd_pow, map_nsmul, LinearMap.smul_apply, alt_self, smul_zero, mul_zero]

theorem skew_altCocycle (hp : 2 < p) (B : Alt p V) : skew (altCocycle B) = B := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two hp.ne'
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (2 : ZMod p)⁻¹ * B.val x y - (2 : ZMod p)⁻¹ * B.val y x = B.val x y
  rw [← mul_sub, alt_swap B x y, sub_neg_eq_add, ← two_mul, inv_mul_cancel_left₀ h2]

theorem pow_eq_one (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (x : Multiplicative V) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, toAdd_one]

/-- Subtracting one half the commutator gives a symmetric cocycle with
the same power values. The power law then follows in a commutative group. -/
theorem powerValue_mul (hp : 2 < p) (z : Z (ZMod p) (Multiplicative V))
    (x y : Multiplicative V) :
    powerValue z (x * y) = powerValue z x + powerValue z y := by
  let w := altCocycle (skew z)
  have hs (a b : Multiplicative V) : (z - w).val a b = (z - w).val b a := by
    have h := congrArg (fun B : Alt p V => B.val a.toAdd b.toAdd)
      (skew_altCocycle hp (skew z))
    change w.val a b - w.val b a = z.val a b - z.val b a at h
    change z.val a b - w.val a b = z.val b a - w.val b a
    linear_combination -h
  simpa only [powerValue_sub, w, powerValue_altCocycle, sub_zero] using
    powerValue_symmetric (z - w) hs x y (pow_eq_one p x)

/-- For odd primes the pth power of a lift is a linear functional. -/
def power (hp : 2 < p) (z : Z (ZMod p) (Multiplicative V)) : V →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun x : V => powerValue z (.ofAdd x))
    (fun x y => powerValue_mul hp z (.ofAdd x) (.ofAdd y))).toZModLinearMap p

theorem power_apply (hp : 2 < p) (z : Z (ZMod p) (Multiplicative V)) (x : V) :
    power hp z x = powerValue z (.ofAdd x) := rfl


/-- The two linear tests on cocycles before passage to extension classes. -/
def invariants (hp : 2 < p) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    Z (ZMod p) (Multiplicative V) →ₗ[ZMod p] (Alt p V) × (V →ₗ[ZMod p] ZMod p) where
  toFun z := (skew z, power hp z)
  map_add' z w := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change (skew (z + w)).val x y = (skew z).val x y + (skew w).val x y
      simp only [skew_apply, Submodule.coe_add, Pi.add_apply]
      abel
    · exact LinearMap.ext fun x => powerValue_add z w (.ofAdd x)
  map_smul' a z := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change (skew (a • z)).val x y = a • (skew z).val x y
      simp only [skew_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_sub]
    · exact LinearMap.ext fun x => powerValue_smul a z (.ofAdd x)

theorem invariants_ker (hp : 2 < p) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    LinearMap.ker (invariants hp V) =
      LinearMap.range (boundary (ZMod p) (Multiplicative V)) := by
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    refine split z (pow_eq_one p) (fun x y => ?_) (fun x => ?_)
    · exact sub_eq_zero.mp (congrArg
        (fun u : (Alt p V) × (V →ₗ[ZMod p] ZMod p) => u.1.val x.toAdd y.toAdd) hz)
    · exact congrArg (fun u : (Alt p V) × (V →ₗ[ZMod p] ZMod p) => u.2 x.toAdd) hz
  · rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change (r.val (.ofAdd x * .ofAdd y) - r.val (.ofAdd x) - r.val (.ofAdd y)) -
        (r.val (.ofAdd y * .ofAdd x) - r.val (.ofAdd y) - r.val (.ofAdd x)) = 0
      rw [mul_comm]
      abel
    · exact LinearMap.ext fun x => powerValue_boundary r (.ofAdd x) (pow_eq_one p _)

theorem invariants_surjective (hp : 2 < p) (V : Type*) [AddCommGroup V]
    [Module (ZMod p) V] : Function.Surjective (invariants hp V) := by
  rintro ⟨B, τ⟩
  refine ⟨altCocycle B + powerCocycle τ, ?_⟩
  rw [map_add]
  apply Prod.ext
  · have hz : skew (powerCocycle τ) = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact sub_eq_zero.mpr (powerCocycle_symmetric τ (.ofAdd x) (.ofAdd y))
    change skew (altCocycle B) + skew (powerCocycle τ) = B
    rw [skew_altCocycle hp, hz, add_zero]
  · apply LinearMap.ext
    intro x
    change powerValue (altCocycle B) (.ofAdd x) + powerValue (powerCocycle τ) (.ofAdd x) = τ x
    rw [powerValue_altCocycle, powerValue_powerCocycle, zero_add]
    rfl

private def descend {k X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (N : Submodule k X) (f : X →ₗ[k] Y)
    (h : LinearMap.ker f = N) (hs : Function.Surjective f) : (X ⧸ N) ≃ₗ[k] Y :=
  (Submodule.quotEquivOfEq _ _ h.symm).trans (f.quotKerEquivOfSurjective hs)

/-- The natural decomposition of ordinary scalar central extension classes
into an alternating pairing and a power functional. -/
def equiv (hp : 2 < p) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    E (ZMod p) (Multiplicative V) ≃ₗ[ZMod p] (Alt p V) × (V →ₗ[ZMod p] ZMod p) :=
  descend (k := ZMod p) (X := Z (ZMod p) (Multiplicative V))
    (Y := (Alt p V) × (V →ₗ[ZMod p] ZMod p))
    (LinearMap.range (boundary (ZMod p) (Multiplicative V)))
    (invariants hp V) (invariants_ker hp V) (invariants_surjective hp V)

@[simp] theorem equiv_mk (hp : 2 < p) (z : Z (ZMod p) (Multiplicative V)) :
    equiv hp V (Submodule.Quotient.mk z) = (skew z, power hp z) := rfl


variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- Regard a homomorphism of elementary groups as a linear map. -/
def linearOfMul (p : ℕ) [Fact p.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] (f : Multiplicative V →* Multiplicative W) :
    V →ₗ[ZMod p] W :=
  (AddMonoidHom.mk' (fun x : V => (f (.ofAdd x)).toAdd)
    (fun x y => congrArg Multiplicative.toAdd (map_mul f (.ofAdd x) (.ofAdd y)))).toZModLinearMap p

/-- Direct pullback in both slots of the form and in the functional. -/
def precomp (f : V →ₗ[ZMod p] W) :
    ((Alt p W) × (W →ₗ[ZMod p] ZMod p)) →ₗ[ZMod p]
      ((Alt p V) × (V →ₗ[ZMod p] ZMod p)) where
  toFun u := (⟨u.1.val.compl₁₂ f f, fun x => alt_self u.1 (f x)⟩, u.2.comp f)
  map_add' _ _ := by
    apply Prod.ext
    · exact Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
    · exact LinearMap.ext fun _ => rfl
  map_smul' _ _ := by
    apply Prod.ext
    · exact Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
    · exact LinearMap.ext fun _ => rfl

/-- Naturality for arbitrary group homomorphisms between elementary groups. -/
theorem equiv_inflate (hp : 2 < p) (f : Multiplicative V →* Multiplicative W)
    (u : E (ZMod p) (Multiplicative W)) :
    equiv hp V (inflate (ZMod p) f u) =
      precomp (linearOfMul p f) (equiv hp W u) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary (ZMod p) (Multiplicative W))).mkQ_surjective u
  rw [Submodule.mkQ_apply, inflate_mk, equiv_mk, equiv_mk]
  apply Prod.ext
  · exact Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  · apply LinearMap.ext
    intro x
    change powerValue (inflateZ (ZMod p) f z) (.ofAdd x) = powerValue z (f (.ofAdd x))
    simp only [powerValue, inflateZ_apply, map_pow]

/-- Equivariance for the direct pullback action on extension classes. -/
theorem equiv_pull (hp : 2 < p) (g : MulAut (Multiplicative V))
    (u : E (ZMod p) (Multiplicative V)) :
    equiv hp V (pull (ZMod p) g u) =
      precomp (linearOfMul p g.toMonoidHom) (equiv hp V u) :=
  equiv_inflate hp g.toMonoidHom u


section Diagonal

open Module

variable {ι : Type*} [LinearOrder ι]

/-- The strictly upper triangular positions in a basis. -/
abbrev Upper (ι : Type*) [LinearOrder ι] := {q : ι × ι // q.1 < q.2}

private def readUpper (b : Basis ι (ZMod p) V) :
    (Alt p V) →ₗ[ZMod p] (Upper ι → ZMod p) where
  toFun B q := B.val (b q.val.1) (b q.val.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The strict upper triangle is a complete set of independent coordinates. -/
def upperEquiv (b : Basis ι (ZMod p) V) :
    (Alt p V) ≃ₗ[ZMod p] (Upper ι → ZMod p) := by
  refine LinearEquiv.ofBijective (readUpper b) ⟨?_, ?_⟩
  · intro B C he
    have ht (i j : ι) (h : i < j) : B.val (b i) (b j) = C.val (b i) (b j) :=
      congrFun he ⟨(i, j), h⟩
    apply Subtype.ext
    apply b.ext
    intro i
    apply b.ext
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · exact ht i j h
    · rw [alt_self, alt_self]
    · rw [alt_swap B (b j) (b i), alt_swap C (b j) (b i), ht j i h]
  · intro t
    let m (i j : ι) : ZMod p := if h : i < j then t ⟨(i, j), h⟩ else 0
    let B := b.constr (ZMod p) (fun i => b.constr (ZMod p) (m i))
    have hB (i j : ι) : B (b i) (b j) = m i j := by simp [B]
    let C : Alt p V := ⟨B - B.flip, fun x => sub_self (B x x)⟩
    refine ⟨C, ?_⟩
    funext q
    obtain ⟨⟨i, j⟩, hij⟩ := q
    change B (b i) (b j) - B (b j) (b i) = t ⟨(i, j), hij⟩
    change i < j at hij
    rw [hB, hB]
    simp [m, hij, hij.not_gt]

/-- Together the alternating and power coordinates are indexed by pairs and singles. -/
def coordinates (hp : 2 < p) (b : Basis ι (ZMod p) V) :
    E (ZMod p) (Multiplicative V) ≃ₗ[ZMod p] (Upper ι ⊕ ι → ZMod p) :=
  (equiv hp V).trans <|
    ((upperEquiv b).prodCongr (b.constr (ZMod p)).symm).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm

/-- The weights are products on commutators and single weights on powers. -/
def coordinateWeight (w : ι → (ZMod p)ˣ) : Upper ι ⊕ ι → (ZMod p)ˣ
  | .inl q => w q.val.1 * w q.val.2
  | .inr i => w i

theorem coordinates_pull (hp : 2 < p) (b : Basis ι (ZMod p) V) (w : ι → (ZMod p)ˣ)
    (g : MulAut (Multiplicative V))
    (hg : ∀ i, linearOfMul p g.toMonoidHom (b i) = (w i : ZMod p) • b i)
    (u : E (ZMod p) (Multiplicative V)) (j : Upper ι ⊕ ι) :
    coordinates hp b (pull (ZMod p) g u) j =
      (coordinateWeight w j : ZMod p) * coordinates hp b u j := by
  let f := linearOfMul p g.toMonoidHom
  rcases j with ⟨⟨i, j⟩, _⟩ | i
  · change (equiv hp V (pull (ZMod p) g u)).1.val (b i) (b j) =
      ((w i * w j : (ZMod p)ˣ) : ZMod p) * (equiv hp V u).1.val (b i) (b j)
    rw [equiv_pull]
    change (equiv hp V u).1.val (f (b i)) (f (b j)) = _
    dsimp only [f]
    rw [hg, hg, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      Units.val_mul, mul_assoc, mul_left_comm]
  · change (equiv hp V (pull (ZMod p) g u)).2 (b i) =
      (w i : ZMod p) * (equiv hp V u).2 (b i)
    rw [equiv_pull]
    change (equiv hp V u).2 (f (b i)) = _
    dsimp only [f]
    rw [hg, map_smul, smul_eq_mul]

/-- A diagonal operator has one free coordinate per occurrence of the selected weight. -/
def diagonalKernelEquiv {I X : Type*} [AddCommGroup X] [Module (ZMod p) X]
    (F : X →ₗ[ZMod p] X) (c : X ≃ₗ[ZMod p] (I → ZMod p)) (w : I → (ZMod p)ˣ)
    (h : ∀ x i, c (F x) i = (w i : ZMod p) * c x i) (a : (ZMod p)ˣ) :
    ↥(LinearMap.ker (F - (a : ZMod p) • LinearMap.id)) ≃ₗ[ZMod p]
      ({i // w i = a} → ZMod p) := by
  let K := LinearMap.ker (F - (a : ZMod p) • LinearMap.id)
  let l : K →ₗ[ZMod p] ({i // w i = a} → ZMod p) := {
    toFun x i := c x.val i.val
    map_add' x y := by funext i; simp
    map_smul' r x := by funext i; simp }
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    apply c.injective
    funext i
    rw [Submodule.coe_zero, map_zero, Pi.zero_apply]
    by_cases hi : w i = a
    · exact congrFun hx ⟨i, hi⟩
    have hFx : F x.val = (a : ZMod p) • x.val :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)
    have hci := h x.val i
    rw [hFx, map_smul, Pi.smul_apply, smul_eq_mul] at hci
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr hci))).resolve_left
      (sub_ne_zero.mpr (fun he => hi (Units.ext he.symm)))
  · intro t
    let v (i : I) := if hi : w i = a then t ⟨i, hi⟩ else 0
    have hv : F (c.symm v) = (a : ZMod p) • c.symm v := by
      apply c.injective
      funext i
      rw [h, map_smul, Pi.smul_apply, smul_eq_mul, c.apply_symm_apply]
      by_cases hi : w i = a <;> simp [v, hi]
    refine ⟨⟨c.symm v, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hv)⟩, ?_⟩
    funext i
    change c (c.symm v) i.val = _
    rw [c.apply_symm_apply]
    exact dite_eq_left i.property

variable [Fintype ι]

/-- The direct-pullback eigenspace counts the indicated pairs and singles. -/
theorem finrank_diagonal (hp : 2 < p) (b : Basis ι (ZMod p) V) (w : ι → (ZMod p)ˣ)
    (g : MulAut (Multiplicative V))
    (hg : ∀ i, linearOfMul p g.toMonoidHom (b i) = (w i : ZMod p) • b i)
    (a : (ZMod p)ˣ) :
    finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)) =
      Nat.card {q : ι × ι // q.1 < q.2 ∧ w q.1 * w q.2 = a} + Nat.card {i // w i = a} := by
  let e := diagonalKernelEquiv (pull (ZMod p) g) (coordinates hp b) (coordinateWeight w)
    (coordinates_pull hp b w g hg) a
  rw [e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  exact congrArg (fun n => n + Nat.card {i // w i = a}) (Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : ι × ι => q.1 < q.2)
      (fun q => w q.1 * w q.2 = a)))

end Diagonal


section Counting

open Finset

variable {A I J : Type*} [CommMonoid A] [DecidableEq A] [Fintype I] [LinearOrder I]

/-- The quadratic expression in (5), including pairs of equal labels. -/
def M (w : I → A) (a : A) (m : I → ℕ) : ℕ :=
  (∑ i, ∑ j, if i < j ∧ w i * w j = a then m i * m j else 0) +
    ∑ i, if w i * w i = a then (m i).choose 2 else 0

/-- The mixed contribution when adjoining two families of lines. -/
def cross (w : I → A) (a : A) (m n : I → ℕ) : ℕ :=
  ∑ i, ∑ j, if w i * w j = a then m i * n j else 0

private def diagonal (w : I → A) (a : A) (m : I → ℕ) : ℕ :=
  ∑ i, if w i * w i = a then m i else 0

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl,
      Nat.succ_mul n (n + 1), Nat.mul_succ n n]
    omega

private theorem cross_self (w : I → A) (a : A) (m : I → ℕ) :
    cross w a m m = 2 * M w a m + diagonal w a m := by
  let U (i j : I) := if i < j ∧ w i * w j = a then m i * m j else 0
  let B (i : I) := if w i * w i = a then m i * m i else 0
  have he : cross w a m m =
      ∑ i, ∑ j, (U i j + U j i + if j = i then B i else 0) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [U, hij, hij.not_gt, hij.ne']
    · simp [U, B]
    · simp [U, hji, hji.not_gt, hji.ne, mul_comm (w j) (w i), mul_comm (m j) (m i)]
  have hs : (∑ i, ∑ j, U j i) = ∑ i, ∑ j, U i j := sum_comm
  have hb : ∑ i, B i = 2 * (∑ i, if w i * w i = a then (m i).choose 2 else 0)
      + diagonal w a m := by
    rw [diagonal, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : w i * w i = a <;> simp [h, B, twice_choose_two]
  rw [he]
  simp only [sum_add_distrib, hs, sum_ite_eq', mem_univ, ite_true, hb]
  change _ = 2 * ((∑ i, ∑ j, U i j) + _) + _
  omega

omit [LinearOrder I] in
theorem cross_comm (w : I → A) (a : A) (m n : I → ℕ) :
    cross w a m n = cross w a n m := by
  unfold cross
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (w j), mul_comm (m j)]

omit [LinearOrder I] in
theorem cross_add_right (w : I → A) (a : A) (m n r : I → ℕ) :
    cross w a m (n + r) = cross w a m n + cross w a m r := by
  simp only [cross, Pi.add_apply, mul_add, ite_add_ite, ← sum_add_distrib]

omit [LinearOrder I] in
theorem cross_add_left (w : I → A) (a : A) (m n r : I → ℕ) :
    cross w a (m + n) r = cross w a m r + cross w a n r := by
  rw [cross_comm, cross_add_right, cross_comm _ _ r m, cross_comm _ _ r n]

theorem M_add (w : I → A) (a : A) (m n : I → ℕ) :
    M w a (m + n) = M w a m + M w a n + cross w a m n := by
  have hd : diagonal w a (m + n) = diagonal w a m + diagonal w a n := by
    simp only [diagonal, Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  have h := cross_self w a (m + n)
  rw [cross_add_left, cross_add_right, cross_add_right, cross_self, cross_self,
    cross_comm _ _ n m, hd] at h
  omega


variable [Fintype J]

/-- Multiplicities of the labels assigned to the basis vectors by f. -/
def fibers (f : J → I) (i : I) : ℕ := Nat.card {j // f j = i}

omit [LinearOrder I] in
private theorem sum_fibers [DecidableEq I] (f : J → I) (v : I → ℕ) :
    ∑ j, v (f j) = ∑ i, fibers f i * v i := by
  rw [← sum_fiberwise' univ f v]
  simp only [sum_const, smul_eq_mul, fibers, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem cross_fibers (w : I → A) (a : A) (f : J → I) :
    cross (w ∘ f) a (fun _ => 1) (fun _ => 1) = cross w a (fibers f) (fibers f) := by
  unfold cross
  simp only [Function.comp_apply, mul_one]
  rw [sum_fibers f (fun i => ∑ j, if w i * w (f j) = a then 1 else 0)]
  apply sum_congr rfl
  intro i _
  rw [sum_fibers f (fun j => if w i * w j = a then 1 else 0), mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : w i * w j = a <;> simp [h]

private theorem diagonal_fibers (w : I → A) (a : A) (f : J → I) :
    diagonal (w ∘ f) a (fun _ => 1) = diagonal w a (fibers f) := by
  unfold diagonal
  simp only [Function.comp_apply]
  rw [sum_fibers f (fun i => if w i * w i = a then 1 else 0)]
  apply sum_congr rfl
  intro i _
  by_cases h : w i * w i = a <;> simp [h]

theorem pair_card [LinearOrder J] (w : I → A) (a : A) (f : J → I) :
    Nat.card {q : J × J // q.1 < q.2 ∧ w (f q.1) * w (f q.2) = a} =
      M w a (fibers f) := by
  have h := cross_fibers w a f
  rw [cross_self, cross_self, diagonal_fibers] at h
  have e : M (w ∘ f) a (fun _ => 1) = M w a (fibers f) := by omega
  rw [← e, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp [M]

/-- The extra formal line of weight one used in the shifted histogram. -/
def extra (w : I → A) (i : I) : ℕ := if w i = 1 then 1 else 0

theorem M_extra (w : I → A) (hw : Function.Injective w) (a : A) :
    M w a (extra w) = 0 := by
  unfold M
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h : i < j ∧ w i * w j = a
    · rw [ite_eq_left h]
      by_cases hi : w i = 1
      · have hj : w j ≠ 1 := fun hj => h.1.ne (hw (hi.trans hj.symm))
        simp [extra, hj]
      · simp [extra, hi]
    · exact ite_eq_right h
  · apply sum_eq_zero
    intro i _
    have hl : extra w i < 2 := by unfold extra; split <;> decide
    simp [Nat.choose_eq_zero_of_lt hl]

omit [LinearOrder I] in
theorem cross_extra (w : I → A) (hw : Function.Injective w) (h1 : 1 ∈ Set.range w)
    (a : A) (v : I → ℕ) :
    cross w a v (extra w) = ∑ i, if w i = a then v i else 0 := by
  obtain ⟨i₀, h₀⟩ := h1
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i₀]
  · simp [h₀, extra]
  · intro j _ hj
    have hj' : w j ≠ 1 := fun h => hj (hw (h.trans h₀.symm))
    simp [extra, hj']
  · simp

theorem single_card (w : I → A) (hw : Function.Injective w) (h1 : 1 ∈ Set.range w)
    (a : A) (f : J → I) :
    Nat.card {j // w (f j) = a} = cross w a (fibers f) (extra w) := by
  rw [cross_extra w hw h1, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rw [sum_fibers f (fun i => if w i = a then 1 else 0)]
  apply sum_congr rfl
  intro i _
  by_cases h : w i = a <;> simp [h]

/-- Counting the new lines alone, the power terms account for exactly one
extra line of weight one in the upper-triangular formula. -/
theorem shifted_card [LinearOrder J] (w : I → A) (hw : Function.Injective w)
    (h1 : 1 ∈ Set.range w) (a : A) (f : J → I) :
    Nat.card {q : J × J // q.1 < q.2 ∧ w (f q.1) * w (f q.2) = a} +
      Nat.card {j // w (f j) = a} = M w a (fibers f + extra w) := by
  rw [M_add, M_extra _ hw, add_zero, pair_card, single_card _ hw h1]

/-- The arithmetic part of (5). The core contributes its unshifted top t
to the mixed terms, and the new family contributes its shifted count. -/
theorem M_increment (w : I → A) (hw : Function.Injective w) (a : A) (t v : I → ℕ) :
    M w a (v + extra w) + cross w a t v =
      M w a (t + v + extra w) - M w a (t + extra w) := by
  rw [M_add w a v, M_extra _ hw, M_add w a (t + v), M_add w a t v, M_add w a t,
    cross_add_left, M_extra _ hw]
  omega

end Counting


section Shifted

open Module
variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J]

/-- The action on the dual has exactly the eigenvalues of the original
action, with their original multiplicities. -/
def dualPull (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (g : MulAut (Multiplicative V)) :
    (V →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p) where
  toFun τ := τ.comp (linearOfMul p g.toMonoidHom)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

private def charEquiv (g : MulAut (Multiplicative V)) (a : (ZMod p)ˣ) :
    {χ : Multiplicative V → ZMod p // Top.IsChar p g a χ} ≃
      ↥(LinearMap.ker (dualPull p g - (a : ZMod p) • LinearMap.id)) where
  toFun χ := by
    let τ := (AddMonoidHom.mk' (fun x : V => χ.val (.ofAdd x))
      (fun x y => χ.property.mul (.ofAdd x) (.ofAdd y))).toZModLinearMap p
    refine ⟨τ, LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)⟩
    exact LinearMap.ext fun x => χ.property.scalar (.ofAdd x)
  invFun τ := by
    have h : dualPull p g τ.val = (a : ZMod p) • τ.val :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp τ.property)
    refine ⟨fun x => τ.val x.toAdd, ⟨fun x y => ?_, fun x => ?_⟩⟩
    · rw [toAdd_mul, map_add]
    · exact LinearMap.congr_fun h x.toAdd
  left_inv _ := rfl
  right_inv τ := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem e_diagonal (b : Basis J (ZMod p) V) (w : J → (ZMod p)ˣ)
    (g : MulAut (Multiplicative V))
    (hg : ∀ i, linearOfMul p g.toMonoidHom (b i) = (w i : ZMod p) • b i)
    (a : (ZMod p)ˣ) : Top.e p g a = Nat.card {j // w j = a} := by
  have : Finite V := Finite.of_injective b.equivFun b.equivFun.injective
  let c : (V →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (J → ZMod p) := (b.constr (ZMod p)).symm
  have h (x : V →ₗ[ZMod p] ZMod p) (i : J) :
      c (dualPull p g x) i = (w i : ZMod p) * c x i := by
    change x (linearOfMul p g.toMonoidHom (b i)) = (w i : ZMod p) * x (b i)
    rw [hg, map_smul, smul_eq_mul]
  have he := Nat.card_congr ((charEquiv g a).trans
    (diagonalKernelEquiv (dualPull p g) c w h a).toEquiv)
  rw [Top.card_char, Nat.card_fun, Nat.card_zmod] at he
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt he

omit [Fintype I] [LinearOrder I] in
theorem e_fibers (b : Basis J (ZMod p) V) (w : I → (ZMod p)ˣ)
    (hw : Function.Injective w) (f : J → I) (g : MulAut (Multiplicative V))
    (hg : ∀ j, linearOfMul p g.toMonoidHom (b j) = (w (f j) : ZMod p) • b j) (i : I) :
    Top.e p g (w i) = fibers f i := by
  rw [e_diagonal b (w ∘ f) g hg]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => hw.eq_iff)

/-- Formula (5) when the group consists exclusively of the added lines.
A formal unit line accounts for the power coordinate of each actual line. -/
theorem finrank_shifted (hp : 2 < p) (b : Basis J (ZMod p) V) (w : I → (ZMod p)ˣ)
    (hw : Function.Injective w) (h1 : 1 ∈ Set.range w) (f : J → I)
    (g : MulAut (Multiplicative V))
    (hg : ∀ j, linearOfMul p g.toMonoidHom (b j) = (w (f j) : ZMod p) • b j)
    (a : (ZMod p)ˣ) :
    finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)) =
      M w a (fun i => Top.e p g (w i) + if w i = 1 then 1 else 0) := by
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  rw [finrank_diagonal hp b (w ∘ f) g hg]
  refine (shifted_card w hw h1 a f).trans ?_
  congr 1
  funext i
  rw [e_fibers b w hw f g hg]
  rfl

/-- The elementary eigenspace plus the mixed contribution with the core
is the difference of the two shifted quadratic expressions in (5). -/
theorem finrank_increment (hp : 2 < p) (b : Basis J (ZMod p) V) (w : I → (ZMod p)ˣ)
    (hw : Function.Injective w) (h1 : 1 ∈ Set.range w) (f : J → I)
    (g : MulAut (Multiplicative V))
    (hg : ∀ j, linearOfMul p g.toMonoidHom (b j) = (w (f j) : ZMod p) • b j)
    (a : (ZMod p)ˣ) (t : I → ℕ) :
    finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)) +
      cross w a t (fibers f) =
        M w a (t + fibers f + extra w) - M w a (t + extra w) := by
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  rw [finrank_diagonal hp b (w ∘ f) g hg]
  exact (congrArg (fun n => n + cross w a t (fibers f)) (shifted_card w hw h1 a f)).trans
    (M_increment w hw a t (fibers f))


/-- Reindex the mixed term by basis vectors of the new elementary summand.
Each basis vector of weight c tests the core at weight a / c. -/
theorem cross_eq_sum {A : Type*} [CommGroup A] [DecidableEq A] (w : I → A)
    (hw : Function.Injective w) (f : J → I) (a : A) (e : A → ℕ)
    (he : ∀ b, b ∉ Set.range w → e b = 0) :
    cross w a (fun i => e (w i)) (fibers f) = ∑ j, e (a / w (f j)) := by
  rw [sum_fibers f (fun i => e (a / w i)), cross, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a / w j ∈ Set.range w
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left (eq_div_iff_mul_eq'.mp hi), hi, mul_comm]
    · intro k _ hk
      exact ite_eq_right (fun heq => hk (hw ((eq_div_iff_mul_eq'.mpr heq).trans hi.symm)))
    · simp
  · rw [he _ h, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi => h ⟨i, eq_div_iff_mul_eq'.mpr hi⟩)

/-- The shifted formula with the mixed term expressed directly through the
characters of the core, without any semisimplicity hypothesis on the core. -/
theorem finrank_increment_sum {G : Type*} [Group G] (g₀ : MulAut G)
    (hp : 2 < p) (b : Basis J (ZMod p) V) (w : I → (ZMod p)ˣ)
    (hw : Function.Injective w) (h1 : 1 ∈ Set.range w) (f : J → I)
    (h₀ : ∀ c, c ∉ Set.range w → Top.e p g₀ c = 0) (g : MulAut (Multiplicative V))
    (hg : ∀ j, linearOfMul p g.toMonoidHom (b j) = (w (f j) : ZMod p) • b j)
    (a : (ZMod p)ˣ) :
    finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)) +
      (∑ j, Top.e p g₀ (a / w (f j))) =
        M w a (fun i => Top.e p g₀ (w i) + Top.e p g (w i) + if w i = 1 then 1 else 0)
        - M w a (fun i => Top.e p g₀ (w i) + if w i = 1 then 1 else 0) := by
  rw [← cross_eq_sum w hw f a (Top.e p g₀) h₀]
  have e : (fun i => Top.e p g (w i)) = fibers f := funext (e_fibers b w hw f g hg)
  have h := finrank_increment hp b w hw h1 f g hg a (fun i => Top.e p g₀ (w i))
  conv_rhs =>
    change M w a ((fun i => Top.e p g₀ (w i)) + (fun i => Top.e p g (w i)) + extra w) - _
    rw [e]
  exact h

end Shifted

end Porc.Elementary

#print axioms Porc.Elementary.split
#print axioms Porc.Elementary.equiv
#print axioms Porc.Elementary.equiv_inflate
#print axioms Porc.Elementary.equiv_pull
#print axioms Porc.Elementary.finrank_diagonal
#print axioms Porc.Elementary.M_add
#print axioms Porc.Elementary.shifted_card
#print axioms Porc.Elementary.M_increment
#print axioms Porc.Elementary.e_diagonal
#print axioms Porc.Elementary.finrank_shifted
#print axioms Porc.Elementary.finrank_increment
#print axioms Porc.Elementary.finrank_increment_sum
