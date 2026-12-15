import Porc.Inflation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option autoImplicit false

/-! Ordinary inflation for a normal subgroup which need not be central. -/

namespace Porc.Cocycle
noncomputable section

variable (k : Type*) [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)

/-- Invariance under conjugation by G is expressed using the relation
x d = e x. This describes the dual of the elementary coinvariants even
when the kernel is nonabelian. -/
def invariant : Submodule k (Characters k π.ker) where
  carrier := {χ | ∀ (x : G) (d e : π.ker), x * d = e * x → χ.val.val d = χ.val.val e}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro χ ψ hχ hψ x d e he
    exact congrArg₂ (· + ·) (hχ x d e he) (hψ x d e he)
  smul_mem' := by
    intro a χ hχ x d e he
    exact congrArg (a • ·) (hχ x d e he)

abbrev Invariants := ↥(invariant k π)

theorem restrict_of_boundary (z : Z k Q) (r : N k G) (hz : boundary k G r = inflateZ k π z) :
    ∃ χ : Invariants k π, χ.val.val = inflateN k π.ker.subtype r := by
  have he (x y : G) : r.val (x * y) - r.val x - r.val y = z.val (π x) (π y) :=
    congrArg (fun u : Z k G => u.val x y) hz
  have hxd (x : G) (d : π.ker) : r.val (x * d) = r.val x + r.val d := by
    have ha := he x d
    rw [MonoidHom.mem_ker.mp d.property, z.property.2.1, sub_eq_zero,
      sub_eq_iff_eq_add, add_comm] at ha
    exact ha
  have hdx (d : π.ker) (x : G) : r.val (d * x) = r.val d + r.val x := by
    have ha := he d x
    rw [MonoidHom.mem_ker.mp d.property, z.property.1, sub_eq_zero,
      sub_eq_iff_eq_add, add_comm] at ha
    exact ha
  have hm : inflateN k π.ker.subtype r ∈ LinearMap.ker (boundary k π.ker) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext d e
    change r.val (d.val * e.val) - r.val d - r.val e = 0
    rw [hxd]
    abel
  refine ⟨⟨⟨_, hm⟩, ?_⟩, rfl⟩
  intro x d e hd
  change r.val d = r.val e
  apply add_left_cancel (a := r.val x)
  rw [← hxd, hd, hdx, add_comm]

/-- Restrict the trivializing one-cochain to an invariant character. -/
def restrictOfBoundary (z : Z k Q) (r : N k G) (hz : boundary k G r = inflateZ k π z) :
    Invariants k π :=
  ⟨⟨inflateN k π.ker.subtype r, by
    obtain ⟨χ, he⟩ := restrict_of_boundary k π z r hz
    rw [← he]
    exact χ.val.property⟩, by
    obtain ⟨χ, he⟩ := restrict_of_boundary k π z r hz
    intro x d e hde
    change (inflateN k π.ker.subtype r).val d = (inflateN k π.ker.subtype r).val e
    rw [← he]
    exact χ.property x d e hde⟩

theorem restrictOfBoundary_val (z : Z k Q) (r : N k G) (hz : boundary k G r = inflateZ k π z) :
    (restrictOfBoundary k π z r hz).val.val = inflateN k π.ker.subtype r := rfl

theorem invariant_ext {χ ψ : Invariants k π} (he : χ.val.val = ψ.val.val) : χ = ψ :=
  Subtype.ext (Subtype.ext he)

/-- The restrictions from G to the kernel are invariant. -/
def restrictChar : Characters k G →ₗ[k] Invariants k π where
  toFun χ := restrictOfBoundary k π 0 χ.val <| by
    rw [LinearMap.mem_ker.mp χ.property, map_zero]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictChar_val (χ : Characters k G) :
    (restrictChar k π χ).val.val = inflateN k π.ker.subtype χ.val := rfl

/-- The dual of the elementary coinvariants modulo the restrictions of
ordinary characters from the ambient group. -/
abbrev TransTarget := Invariants k π ⧸ LinearMap.range (restrictChar k π)

/-- A representative on Q and a primitive for its pullback. -/
def primitives : Submodule k (Z k Q × N k G) :=
  LinearMap.ker ((inflateZ k π).coprod (-(boundary k G)))

def Primitives := ↥(primitives k π)

instance : AddCommGroup (Primitives k π) := inferInstanceAs (AddCommGroup ↥(primitives k π))

instance : Module k (Primitives k π) := inferInstanceAs (Module k ↥(primitives k π))

theorem mem_primitives (z : Z k Q) (r : N k G) :
    (z, r) ∈ primitives k π ↔ boundary k G r = inflateZ k π z := by
  change inflateZ k π z + -(boundary k G r) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]

def primClass : Primitives k π →ₗ[k] LinearMap.ker (inflate k π) where
  toFun v := ⟨Submodule.Quotient.mk v.val.1, by
    rw [LinearMap.mem_ker, inflate_mk, Submodule.Quotient.mk_eq_zero]
    exact ⟨v.val.2, (mem_primitives k π _ _).mp v.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem primClass_surjective : Function.Surjective (primClass k π) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k Q)).mkQ_surjective x
  change (Submodule.Quotient.mk (inflateZ k π z) : E k G) = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨r, hr⟩ := hx
  exact ⟨⟨(z, r), (mem_primitives k π _ _).mpr hr⟩, rfl⟩

def primRestrict : Primitives k π →ₗ[k] Invariants k π where
  toFun v := restrictOfBoundary k π v.val.1 v.val.2 ((mem_primitives k π _ _).mp v.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def primTarget : Primitives k π →ₗ[k] TransTarget k π :=
  (LinearMap.range (restrictChar k π)).mkQ.comp (primRestrict k π)

/-- Changing a trivialization or the representative leaves its class
unchanged after restriction and passage to the quotient. -/
theorem ker_primClass_le :
    LinearMap.ker (primClass k π) ≤ LinearMap.ker (primTarget k π) := by
  intro v hv
  have he : (Submodule.Quotient.mk v.val.1 : E k Q) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hv)
  rw [Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨s, hs⟩ := he
  have hχ : v.val.2 - inflateN k π s ∈ LinearMap.ker (boundary k G) := by
    rw [LinearMap.mem_ker, map_sub, (mem_primitives k π _ _).mp v.property,
      ← inflate_boundary, hs, sub_self]
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk (primRestrict k π v) : TransTarget k π) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨_, hχ⟩, invariant_ext k π ?_⟩
  change inflateN k π.ker.subtype (v.val.2 - inflateN k π s) = inflateN k π.ker.subtype v.val.2
  rw [map_sub, restrict_inflateN, sub_zero]

theorem ker_primTarget_le (hπ : Function.Surjective π) :
    LinearMap.ker (primTarget k π) ≤ LinearMap.ker (primClass k π) := by
  intro v hv
  change (Submodule.Quotient.mk (primRestrict k π v) : TransTarget k π) = 0 at hv
  rw [Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨χ, hχ⟩ := hv
  have hr : inflateN k π.ker.subtype (v.val.2 - χ.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun ψ : Invariants k π => ψ.val.val) hχ.symm
  have hz : boundary k G (v.val.2 - χ.val) = inflateZ k π v.val.1 := by
    rw [map_sub, LinearMap.mem_ker.mp χ.property, sub_zero]
    exact (mem_primitives k π _ _).mp v.property
  obtain ⟨s, hs⟩ := exists_inflateN_of_boundary π hπ _ _ hr hz
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  change (Submodule.Quotient.mk v.val.1 : E k Q) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨s, inflateZ_injective k π hπ ?_⟩
  rw [inflate_boundary, hs, hz]

/-- Restricting a primitive gives the injection (C) into invariant
characters modulo restrictions of ordinary characters. -/
def ordinaryTrans : ↥(LinearMap.ker (inflate k π)) →ₗ[k] TransTarget k π :=
  LinearMap.liftOfSurjective (f := primClass k π) (primClass_surjective k π) ⟨primTarget k π, ker_primClass_le k π⟩

theorem ordinaryTrans_prim (v : Primitives k π) :
    ordinaryTrans k π (primClass k π v) = primTarget k π v := by
  exact LinearMap.equivOfSurjective_apply (f := primClass k π) (g := primTarget k π) (primClass_surjective k π) (ker_primClass_le k π)

theorem ordinaryTrans_injective (hπ : Function.Surjective π) :
    Function.Injective (ordinaryTrans k π) := by
  intro x y hxy
  obtain ⟨v, rfl⟩ := primClass_surjective k π x
  obtain ⟨w, rfl⟩ := primClass_surjective k π y
  rw [ordinaryTrans_prim, ordinaryTrans_prim] at hxy
  have he : v - w ∈ LinearMap.ker (primTarget k π) := by
    rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
  have hz := LinearMap.mem_ker.mp (ker_primTarget_le k π hπ he)
  rwa [map_sub, sub_eq_zero] at hz

/-- Direct action on ordinary characters. -/
def pullChar (g : G ≃* G) : Characters k G →ₗ[k] Characters k G where
  toFun χ := ⟨pullOne g χ.val, by
    have he : boundary k G (pullOne g χ.val) = pullTwo g (boundary k G χ.val) :=
      (inflate_boundary k g.toMonoidHom χ.val).symm
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp χ.property, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x))

/-- Direct action on invariant characters of the kernel. -/
def pullInv (comm : ∀ x, π (g x) = h (π x)) : Invariants k π →ₗ[k] Invariants k π where
  toFun χ := ⟨pullChar k (kernelAut π comm) χ.val, by
    intro x d e he
    apply χ.property (g x) (kernelAut π comm d) (kernelAut π comm e)
    change g x * g d = g e * g x
    rw [← map_mul, he, map_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullTransTarget (comm : ∀ x, π (g x) = h (π x)) :
    TransTarget k π →ₗ[k] TransTarget k π :=
  (LinearMap.range (restrictChar k π)).mapQ _ (pullInv k π comm) <| by
    rintro _ ⟨χ, rfl⟩
    exact ⟨pullChar k g χ, rfl⟩

def pullKerInflate (comm : ∀ x, π (g x) = h (π x)) :
    ↥(LinearMap.ker (inflate k π)) →ₗ[k] LinearMap.ker (inflate k π) :=
  ((pull k h).comp (LinearMap.ker (inflate k π)).subtype).codRestrict _ <| by
    intro x
    rw [LinearMap.mem_ker]
    change inflate k π (pull k h x.val) = 0
    rw [inflate_pull k π g h comm, LinearMap.mem_ker.mp x.property, map_zero]

/-- The injection is equivariant, including when the automorphism has
nontrivial unipotent parts. -/
theorem ordinaryTrans_pull (x : LinearMap.ker (inflate k π)) :
    ordinaryTrans k π (pullKerInflate k π comm x) =
      pullTransTarget k π comm (ordinaryTrans k π x) := by
  obtain ⟨v, rfl⟩ := primClass_surjective k π x
  have hpr : (pullTwo h v.val.1, pullOne g v.val.2) ∈ primitives k π := by
    rw [mem_primitives]
    have he : boundary k G (pullOne g v.val.2) = pullTwo g (boundary k G v.val.2) :=
      (inflate_boundary k g.toMonoidHom v.val.2).symm
    rw [he, (mem_primitives k π _ _).mp v.property]
    apply Subtype.ext
    funext x y
    change v.val.1.val (π (g x)) (π (g y)) = v.val.1.val (h (π x)) (h (π y))
    rw [comm, comm]
  change ordinaryTrans k π (primClass k π ⟨_, hpr⟩) =
    pullTransTarget k π comm (ordinaryTrans k π (primClass k π v))
  exact (ordinaryTrans_prim k π ⟨_, hpr⟩).trans
    (congrArg (pullTransTarget k π comm) (ordinaryTrans_prim k π v).symm)

end
end Porc.Cocycle

#print axioms Porc.Cocycle.ordinaryTrans_injective
#print axioms Porc.Cocycle.ordinaryTrans_pull

namespace Porc.Cocycle
noncomputable section
open Module

variable (p : ℕ) [Fact p.Prime] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)

theorem character_iff (χ : N (ZMod p) G) :
    χ ∈ LinearMap.ker (boundary (ZMod p) G) ↔ Top.IsChar p (MulEquiv.refl G) 1 χ.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · intro x y
      have he : χ.val (x * y) - χ.val x - χ.val y = 0 :=
        congrArg (fun z : Z (ZMod p) G => z.val x y) h
      rwa [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at he
    · intro x
      simp
  · intro h
    apply Subtype.ext
    funext x y
    change χ.val (x * y) - χ.val x - χ.val y = 0
    rw [h.mul]
    abel

def charactersEquiv :
    Characters (ZMod p) G ≃ {χ : G → ZMod p // Top.IsChar p (MulEquiv.refl G) 1 χ} where
  toFun χ := ⟨χ.val.val, (character_iff p _).mp χ.property⟩
  invFun χ := ⟨⟨χ.val, χ.property.one⟩, (character_iff p _).mpr χ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_characters [Finite G] :
    finrank (ZMod p) (Characters (ZMod p) G) = Top.e p (MulEquiv.refl G) 1 := by
  have h := Nat.card_congr (charactersEquiv (G := G) p)
  rw [Top.card_char, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  have hlog := congrArg (Nat.log p) h
  simpa only [Nat.log_pow (Fact.out : p.Prime).one_lt] using hlog

theorem finrank_ker_inflate_le [Finite G] [Finite Q] (hπ : Function.Surjective π) :
    finrank (ZMod p) (LinearMap.ker (inflate (ZMod p) π)) ≤
      finrank (ZMod p) (TransTarget (ZMod p) π) :=
  LinearMap.finrank_le_finrank_of_injective (ordinaryTrans_injective (ZMod p) π hπ)

theorem finrank_transTarget_le [Finite G] :
    finrank (ZMod p) (TransTarget (ZMod p) π) ≤
      finrank (ZMod p) (Invariants (ZMod p) π) :=
  Nat.le.intro (LinearMap.range (restrictChar (ZMod p) π)).finrank_quotient_add_finrank

theorem finrank_characters_le [Finite G] {n : ℕ} (hc : Nat.card G = p ^ n) :
    finrank (ZMod p) (Characters (ZMod p) G) ≤ n := by
  rw [finrank_characters]
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← Top.card_quotient_K, ← hc]
  exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _)

theorem finrank_ker_inflate_bound [Finite G] [Finite Q] {n : ℕ}
    (hπ : Function.Surjective π) (hc : Nat.card π.ker = p ^ n) :
    finrank (ZMod p) (LinearMap.ker (inflate (ZMod p) π)) ≤ n :=
  (finrank_ker_inflate_le p π hπ).trans ((finrank_transTarget_le p π).trans
    ((invariant (ZMod p) π).finrank_le.trans (finrank_characters_le p hc)))

end
end Porc.Cocycle

#print axioms Porc.Cocycle.finrank_ker_inflate_bound

namespace Porc.Cocycle
noncomputable section
open Module

variable (p : ℕ) [Fact p.Prime] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)

/-- The equality case of the elementary coinvariant bound. -/
structure Exhausted : Prop where
  all_invariant : invariant (ZMod p) π = ⊤
  no_restrictions : LinearMap.range (restrictChar (ZMod p) π) = ⊥
  elementary : Top.K p (MulEquiv.refl π.ker) 1 = ⊥

theorem exhausted_of_le [Finite G] [Finite Q] {n : ℕ}
    (hπ : Function.Surjective π) (hc : Nat.card π.ker = p ^ n)
    (hle : n ≤ finrank (ZMod p) (LinearMap.ker (inflate (ZMod p) π))) :
    Exhausted p π := by
  have h₁ := finrank_ker_inflate_le p π hπ
  have h₂ := finrank_transTarget_le p π
  have h₃ : finrank (ZMod p) (Invariants (ZMod p) π) ≤
      finrank (ZMod p) (Characters (ZMod p) π.ker) := (invariant (ZMod p) π).finrank_le
  have h₄ := finrank_characters_le p hc
  constructor
  · apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm h₃ (h₄.trans (hle.trans (h₁.trans h₂)))
  · rw [← Submodule.finrank_eq_zero]
    have he := (LinearMap.range (restrictChar (ZMod p) π)).finrank_quotient_add_finrank
    change finrank (ZMod p) (TransTarget (ZMod p) π) + _ =
      finrank (ZMod p) (Invariants (ZMod p) π) at he
    omega
  · have he : Top.e p (MulEquiv.refl π.ker) 1 = n := by
      rw [← finrank_characters]
      exact le_antisymm h₄ (hle.trans (h₁.trans (h₂.trans h₃)))
    rw [Subgroup.eq_bot_iff_card]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ n from pow_pos (Fact.out : p.Prime).pos _)
    rw [mul_one, ← hc]
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Top.K p (MulEquiv.refl π.ker) 1)
    rw [Top.card_quotient_K, he, ← hc] at hm
    exact hm.symm

theorem Exhausted.central (he : Exhausted p π) : π.ker ≤ Subgroup.center G := by
  intro d hd
  apply Subgroup.mem_center_iff.mpr
  intro x
  let e : π.ker := ⟨x * d * x⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hd,
      mul_one, mul_inv_cancel]⟩
  let u : π.ker := ⟨d, hd⟩
  have hx : x * u.val = e.val * x := by
    change x * d = x * d * x⁻¹ * x
    rw [inv_mul_cancel_right]
  have h0 : u * e⁻¹ ∈ Top.K p (MulEquiv.refl π.ker) 1 := by
    rw [Top.mem_K]
    intro χ hχ
    let ψ : Characters (ZMod p) π.ker := (charactersEquiv p).symm ⟨χ, hχ⟩
    have hi : ψ ∈ invariant (ZMod p) π := he.all_invariant.ge Submodule.mem_top
    have hχ' : χ u = χ e := hi x u e hx
    rw [hχ.mul, hχ.inv, hχ', add_neg_cancel]
  rw [he.elementary, Subgroup.mem_bot, mul_inv_eq_one] at h0
  exact hx.trans (congrArg (fun a : π.ker => a.val * x) h0.symm)

theorem Exhausted.exponent (he : Exhausted p π) (d : π.ker) : d ^ p = 1 := by
  have hp := Top.pow_mem_K p (MulEquiv.refl π.ker) 1 d
  rwa [he.elementary, Subgroup.mem_bot] at hp

theorem Exhausted.ker_le_frattini (he : Exhausted p π) :
    π.ker ≤ Top.K p (MulEquiv.refl G) 1 := by
  intro d hd
  rw [Top.mem_K]
  intro χ hχ
  let ψ : Characters (ZMod p) G := (charactersEquiv p).symm ⟨χ, hχ⟩
  have hψ : restrictChar (ZMod p) π ψ ∈ LinearMap.range (restrictChar (ZMod p) π) :=
    ⟨ψ, rfl⟩
  rw [he.no_restrictions, Submodule.mem_bot] at hψ
  exact congrArg (fun v : Invariants (ZMod p) π => v.val.val.val ⟨d, hd⟩) hψ

theorem Exhausted.D_eq_frattini (he : Exhausted p π) (g : MulAut G) (hD : π.ker = Top.D p g) :
    Top.D p g = Top.K p (MulEquiv.refl G) 1 := by
  refine le_antisymm (hD ▸ he.ker_le_frattini p π) ?_
  intro d hd
  rw [Top.mem_D]
  intro a
  rw [Top.mem_K]
  intro χ hχ
  exact (Top.mem_K p (MulEquiv.refl G) 1).mp hd χ ⟨hχ.mul, fun x => by simp⟩

end
end Porc.Cocycle

#print axioms Porc.Cocycle.exhausted_of_le
#print axioms Porc.Cocycle.Exhausted.central
#print axioms Porc.Cocycle.Exhausted.exponent
#print axioms Porc.Cocycle.Exhausted.D_eq_frattini

/-! Geometric multiplicity loss under an equivariant map. -/
namespace Porc.Cocycle
noncomputable section
open Module

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem eigenspace_sum_le [Module.Finite k V] {ι : Type*} [Fintype ι]
    (T : V →ₗ[k] V) (μ : ι → k) (hμ : Function.Injective μ) :
    ∑ i, finrank k (LinearMap.ker (T - μ i • LinearMap.id)) ≤ finrank k V := by
  classical
  let U (i : ι) := Module.End.eigenspace T (μ i)
  have hi : iSupIndep U := (Module.End.eigenspaces_iSupIndep T).comp hμ
  have h := LinearMap.finrank_le_finrank_of_injective hi.dfinsupp_lsum_injective
  have h' : ∑ i, finrank k (U i) ≤ finrank k V := by
    rw [← Module.finrank_directSum]
    exact h
  have hU (i : ι) : U i = LinearMap.ker (T - μ i • LinearMap.id) :=
    Module.End.eigenspace_def
  refine le_trans (le_of_eq ?_) h'
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun S : Submodule k V => finrank k S) (hU i).symm

/-- A map of representations loses at most the geometric multiplicity
of the same weight on its kernel. -/
theorem eigenspace_loss_le [Module.Finite k V] [Module.Finite k W]
    (f : V →ₗ[k] W) (T : V →ₗ[k] V) (S : W →ₗ[k] W)
    (U : ↥(LinearMap.ker f) →ₗ[k] LinearMap.ker f) (a : k)
    (hf : ∀ x, f (T x) = S (f x))
    (hu : ∀ x, (U x).val = T x.val) :
    finrank k (LinearMap.ker (T - a • LinearMap.id)) ≤
      finrank k (LinearMap.ker (S - a • LinearMap.id)) +
        finrank k (LinearMap.ker (U - a • LinearMap.id)) := by
  let T' := T - a • LinearMap.id
  let S' := S - a • LinearMap.id
  let U' := U - a • LinearMap.id
  let F : ↥(LinearMap.ker T') →ₗ[k] ↥(LinearMap.ker S') :=
    (f.comp (LinearMap.ker T').subtype).codRestrict _ <| by
      intro x
      have he : T x.val - a • x.val = 0 := LinearMap.mem_ker.mp x.property
      rw [LinearMap.mem_ker]
      change S (f x.val) - a • f x.val = 0
      rw [← hf, ← map_smul, ← map_sub, he, map_zero]
  let j : ↥(LinearMap.ker F) →ₗ[k] ↥(LinearMap.ker U') := {
    toFun x := by
      have hfx : f x.val.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
      let y : LinearMap.ker f := ⟨x.val.val, LinearMap.mem_ker.mpr hfx⟩
      refine ⟨y, LinearMap.mem_ker.mpr (Subtype.ext ?_)⟩
      change (U y).val - a • y.val = 0
      rw [hu]
      exact LinearMap.mem_ker.mp x.val.property
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hj : Function.Injective j := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker U' => x.val.val) he))
  have h := F.finrank_range_add_finrank_ker
  exact h ▸ Nat.add_le_add (LinearMap.range F).finrank_le
    (LinearMap.finrank_le_finrank_of_injective hj)

end
end Porc.Cocycle

#print axioms Porc.Cocycle.eigenspace_sum_le
#print axioms Porc.Cocycle.eigenspace_loss_le

namespace Porc.Cocycle
noncomputable section
open Module

variable (p : ℕ) [Fact p.Prime] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x))

/-- In the equality case the full dual is the target of transgression. -/
def Exhausted.charEquiv (he : Exhausted p π) :
    Characters (ZMod p) π.ker ≃ₗ[ZMod p] TransTarget (ZMod p) π :=
  let f : Characters (ZMod p) π.ker →ₗ[ZMod p] TransTarget (ZMod p) π := {
    toFun χ := Submodule.Quotient.mk (⟨χ, he.all_invariant.ge Submodule.mem_top⟩ :
      Invariants (ZMod p) π)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  LinearEquiv.ofBijective f <| by
    constructor
    · intro x y hxy
      let X : Invariants (ZMod p) π := ⟨x, he.all_invariant.ge Submodule.mem_top⟩
      let Y : Invariants (ZMod p) π := ⟨y, he.all_invariant.ge Submodule.mem_top⟩
      change (Submodule.Quotient.mk X : TransTarget (ZMod p) π) = Submodule.Quotient.mk Y at hxy
      rw [Submodule.Quotient.eq, he.no_restrictions, Submodule.mem_bot, sub_eq_zero] at hxy
      exact congrArg Subtype.val hxy
    · intro x
      obtain ⟨χ, rfl⟩ := (LinearMap.range (restrictChar (ZMod p) π)).mkQ_surjective x
      exact ⟨χ.val, rfl⟩

def Exhausted.toChar (he : Exhausted p π) :
    ↥(LinearMap.ker (inflate (ZMod p) π)) →ₗ[ZMod p] Characters (ZMod p) π.ker :=
  (he.charEquiv p π).symm.toLinearMap.comp (ordinaryTrans (ZMod p) π)

theorem Exhausted.toChar_injective (he : Exhausted p π) (hπ : Function.Surjective π) :
    Function.Injective (he.toChar p π) :=
  (he.charEquiv p π).symm.injective.comp (ordinaryTrans_injective (ZMod p) π hπ)

theorem Exhausted.toChar_pull (he : Exhausted p π) (x : LinearMap.ker (inflate (ZMod p) π)) :
    he.toChar p π (pullKerInflate (ZMod p) π comm x) =
      pullChar (ZMod p) (kernelAut π comm) (he.toChar p π x) := by
  let e := he.charEquiv p π
  have heq (y : Characters (ZMod p) π.ker) :
      e (pullChar (ZMod p) (kernelAut π comm) y) = pullTransTarget (ZMod p) π comm (e y) := rfl
  apply e.injective
  rw [heq]
  change e (e.symm (ordinaryTrans (ZMod p) π (pullKerInflate (ZMod p) π comm x))) =
    pullTransTarget (ZMod p) π comm (e (e.symm (ordinaryTrans (ZMod p) π x)))
  rw [e.apply_symm_apply, e.apply_symm_apply, ordinaryTrans_pull]

theorem Exhausted.eigenspace_le_e [Finite G] (he : Exhausted p π) (hπ : Function.Surjective π)
    (a : (ZMod p)ˣ) :
    finrank (ZMod p) (LinearMap.ker (pullKerInflate (ZMod p) π comm -
      (a : ZMod p) • LinearMap.id)) ≤ Top.e p (kernelAut π comm) a := by
  let V := LinearMap.ker (pullKerInflate (ZMod p) π comm - (a : ZMod p) • LinearMap.id)
  let y := kernelAut π comm
  let τ := he.toChar p π
  let L : ↥V →ₗ[ZMod p] ↥(LinearMap.ker (changes y a)) := {
    toFun x := by
      refine ⟨(τ x.val).val, (mem_ker_changes y a _).mpr ⟨?_, ?_⟩⟩
      · exact ((character_iff p _).mp (τ x.val).property).mul
      · intro d
        have hx : pullKerInflate (ZMod p) π comm x.val - (a : ZMod p) • x.val = 0 :=
          LinearMap.mem_ker.mp x.property
        have ht := he.toChar_pull p π comm x.val
        rw [sub_eq_zero.mp hx, map_smul] at ht
        exact congrArg (fun r : Characters (ZMod p) π.ker => r.val.val d) ht.symm
    map_add' x y := Subtype.ext (congrArg (fun χ : Characters (ZMod p) π.ker => χ.val)
      (map_add τ x.val y.val))
    map_smul' u x := Subtype.ext (congrArg (fun χ : Characters (ZMod p) π.ker => χ.val)
      (map_smul τ u x.val)) }
  have hi : Function.Injective L := by
    intro x x' hx
    apply Subtype.ext
    apply he.toChar_injective p π hπ
    exact Subtype.ext (congrArg (fun r : LinearMap.ker (changes y a) => r.val) hx)
  rw [← finrank_ker_changes]
  exact LinearMap.finrank_le_finrank_of_injective hi

variable {ι : Type*} [Fintype ι]

/-- The observed multiplicity losses, when they add to the full length
of the normal subgroup, force centrality, exponent p, and all the
specified multiplicities in its split quotient. -/
theorem exhaustion [Finite G] [Finite Q] (hπ : Function.Surjective π)
    (μ : ι → (ZMod p)ˣ) (hμ : Function.Injective μ) (c : ι → ℕ)
    (hc : Nat.card π.ker = p ^ (∑ i, c i))
    (hloss : ∀ i,
      finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (μ i : ZMod p) • LinearMap.id)) + c i ≤
      finrank (ZMod p) (LinearMap.ker (pull (ZMod p) h - (μ i : ZMod p) • LinearMap.id))) :
    Exhausted p π ∧ ∀ i, c i ≤ Top.e p (kernelAut π comm) (μ i) := by
  let T := pullKerInflate (ZMod p) π comm
  have he (i : ι) : c i ≤ finrank (ZMod p)
      (LinearMap.ker (T - (μ i : ZMod p) • LinearMap.id)) := by
    have hh := eigenspace_loss_le (inflate (ZMod p) π) (pull (ZMod p) h) (pull (ZMod p) g)
      T (μ i : ZMod p) (inflate_pull (ZMod p) π g h comm) (fun _ => rfl)
    exact Nat.le_of_add_le_add_left ((hloss i).trans hh)
  have hμ' : Function.Injective (fun i => (μ i : ZMod p)) := fun _ _ eq => hμ (Units.ext eq)
  have hle := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans
    (eigenspace_sum_le T _ hμ')
  have hash := exhausted_of_le p π hπ hc hle
  exact ⟨hash, fun i => (he i).trans (hash.eigenspace_le_e p π comm hπ _)⟩

end
end Porc.Cocycle

#print axioms Porc.Cocycle.exhaustion
