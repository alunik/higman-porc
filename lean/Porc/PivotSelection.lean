import Porc.Tail
import Mathlib.Data.Nat.Log
import Porc.Reconstruct
import Porc.ImposedRank
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Choose.Dvd

/-!
DirectTail §4.1. Count actual arrays in the group W. A first reference
array identifies all differences with elements of its center. Record
residues only on pairs not covered by the short powers. A fresh reference
in each residue fiber converts the three-letter identities to the
simultaneous linear cyclic equations.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.PivotSelection
open Module ImposedRank Subgroup

variable {d d₀ : ℕ}

abbrev Pair (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
abbrev Long (d d₀ : ℕ) := {ij : Pair d // ¬ij.val.2.val < d₀}

theorem card_pair (d : ℕ) : Fintype.card (Pair d) = d.choose 2 := by
  unfold Pair
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem card_long (h : d₀ ≤ d) : Nat.card (Long d d₀) = d.choose 2 - d₀.choose 2 := by
  let e : {ij : Pair d // ij.val.2.val < d₀} ≃ Pair d₀ :=
    { toFun := fun ij =>
        ⟨(⟨ij.val.val.1.val, lt_trans ij.val.property ij.property⟩,
           ⟨ij.val.val.2.val, ij.property⟩), ij.val.property⟩
      invFun := fun ij =>
        ⟨⟨(ij.val.1.castLE h, ij.val.2.castLE h), ij.property⟩, ij.val.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Long
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun i : Pair d => i.val.2.val < d₀),
    Fintype.card_congr e, card_pair, card_pair]

variable {K E W X : Type*} [Field K] [AddCommGroup E] [Module K E] [Group W]

/-- A chosen identification of the elementary central subgroup with an
additive space. The maps η are the differences of the actions from 1. -/
structure Central (A : Fin d → MulAut W) (η : Fin d → E →ₗ[K] E) where
  e : Multiplicative E →* center W
  inj : Function.Injective e
  act : ∀ i v, A i (e (.ofAdd v) : W) = (e (.ofAdd (η i v + v)) : W)

/-- The relevant identities of a commutator array, including (4). -/
structure Laws (A : Fin d → MulAut W) (c : Fin d → Fin d → W) : Prop where
  diag : ∀ i, c i i = 1
  skew : ∀ i j, c j i = (c i j)⁻¹
  triple : ∀ i j k, c i j * A j (c i k) * c j k = A i (c j k) * c i k * A k (c i j)

variable {A : Fin d → MulAut W} {η : Fin d → E →ₗ[K] E}

namespace Central
variable (D : Central A η)

def emb (v : E) : W := D.e (.ofAdd v)

theorem injective : Function.Injective D.emb :=
  fun _ _ h => Multiplicative.ofAdd.injective (D.inj (Subtype.ext h))

@[simp] theorem zero : D.emb 0 = 1 := by
  change (D.e 1 : W) = 1
  simp

theorem add (u v : E) : D.emb (u + v) = D.emb u * D.emb v := by
  simp [emb]

theorem neg (u : E) : D.emb (-u) = (D.emb u)⁻¹ := by
  simp [emb]

theorem commute (u : E) (w : W) : Commute (D.emb u) w :=
  (Subgroup.mem_center_iff.mp (D.e (.ofAdd u)).property w).symm

theorem action (i : Fin d) (u : E) : A i (D.emb u) = D.emb (η i u + u) := D.act i u

theorem difference {c c' : Fin d → Fin d → W} (hc : Laws A c) (hc' : Laws A c')
    (θ : Fin d → Fin d → E) (h : ∀ i j, c' i j = c i j * D.emb (θ i j)) :
    θ ∈ solutions η := by
  apply mem_solutions.mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    apply D.injective
    simpa only [hc.diag, hc'.diag, D.zero, one_mul] using (h i i).symm
  · intro i j
    apply D.injective
    apply mul_left_cancel (a := c j i)
    rw [← h, hc'.skew i j, h i j, mul_inv_rev, hc.skew i j, ← D.neg]
    exact (D.commute _ _).eq
  · intro i j k
    have q := Reconstruct.Cyclic.comm_difference (z := fun i j => D.emb (θ i j))
      hc.triple hc'.triple h (fun i j => (D.e (.ofAdd (θ i j))).property) i j k
    simp only [D.action, ← D.add] at q
    have eq := D.injective q
    have hs : θ k i = -θ i k := by
      apply D.injective
      apply mul_left_cancel (a := c k i)
      rw [← h, hc'.skew i k, h i k, mul_inv_rev, hc.skew i k, ← D.neg]
      exact (D.commute _ _).eq
    rw [hs, map_neg]
    calc
      _ = (η i (θ j k) + θ j k + θ i k + (η k (θ i j) + θ i j)) -
        (θ i j + (η j (θ i k) + θ i k) + θ j k) := by abel
      _ = 0 := sub_eq_zero.mpr eq.symm

/-- A single nonempty residue fiber embeds into the homogeneous solution space.
It suffices to compare increasing pairs. -/
theorem fiber_le [Finite E] (c : X → Fin d → Fin d → W) (hi : Function.Injective c)
    (hl : ∀ x, Laws A (c x))
    (hd : ∀ x y i j, i < j → ∃ v, c y i j = c x i j * D.emb v) :
    Nat.card X ≤ Nat.card (solutions η) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨x⟩ := h
    have hd' (y : X) (i j : Fin d) : ∃ v, c y i j = c x i j * D.emb v := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hd x y i j hij
      · exact ⟨0, by simp [(hl x).diag, (hl y).diag]⟩
      · obtain ⟨v,hv⟩ := hd x y j i hji
        refine ⟨-v, ?_⟩
        rw [(hl y).skew j i, hv, mul_inv_rev, (hl x).skew j i, ← D.neg]
        exact (D.commute _ _).eq
    choose θ hθ using hd'
    let code (y : X) : solutions η := ⟨θ y, D.difference (hl x) (hl y) _ (hθ y)⟩
    apply Nat.card_le_card_of_injective code
    intro a b hab
    have e : θ a = θ b := congrArg Subtype.val hab
    apply hi
    funext i j
    rw [hθ a, hθ b, e]

/-- Number of arrays after fixing the actions and the short powers.
The centrality hypothesis comes from equality of inner automorphisms.
The short-pair hypothesis comes from the norm kernel calculation. -/
theorem count [Finite W] [Finite E] [Finite X] (h₀ : d₀ ≤ d)
    (c : X → Fin d → Fin d → W) (hi : Function.Injective c)
    (hl : ∀ x, Laws A (c x))
    (hz : ∀ x y i j, (c x i j)⁻¹ * c y i j ∈ center W)
    (hs : ∀ x y i j, i < j → j.val < d₀ → ∃ v, c y i j = c x i j * D.emb v) :
    Nat.card X ≤ Nat.card (center W ⧸ D.e.range) ^ (d.choose 2 - d₀.choose 2) *
      Nat.card (solutions η) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨x⟩ := h
    let z (y : X) (i j : Fin d) : center W := ⟨_, hz x y i j⟩
    have zprop (y : X) (i j : Fin d) : c x i j * (z y i j : W) = c y i j :=
      mul_inv_cancel_left _ _
    let R := Long d d₀ → center W ⧸ D.e.range
    have : Finite (center W ⧸ D.e.range) := Finite.of_surjective _ (QuotientGroup.mk'_surjective D.e.range)
    let : Fintype R := Fintype.ofFinite R
    let ρ (y : X) : R := fun ij => QuotientGroup.mk' D.e.range
      (z y ij.val.val.1 ij.val.val.2)
    have step (r : R) : Nat.card {y // ρ y = r} ≤ Nat.card (solutions η) := by
      apply D.fiber_le (fun y : {y // ρ y = r} => c y.val)
        (hi.comp Subtype.val_injective) (fun y => hl y.val)
      intro a b i j hij
      by_cases hj : j.val < d₀
      · exact hs _ _ i j hij hj
      have eq : QuotientGroup.mk' D.e.range (z a.val i j) =
          QuotientGroup.mk' D.e.range (z b.val i j) :=
        congrFun (a.property.trans b.property.symm) (⟨⟨(i,j), hij⟩,hj⟩ : Long d d₀)
      obtain ⟨w, ⟨v,rfl⟩, hw⟩ := (QuotientGroup.mk'_eq_mk' _).mp eq
      refine ⟨v.toAdd, ?_⟩
      change c b.val i j = c a.val i j * (D.e v : W)
      rw [← zprop b.val, ← zprop a.val, ← hw, Subgroup.coe_mul, ← mul_assoc]
    calc
      _ = ∑ r : R, Nat.card {y // ρ y = r} := by
        rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv ρ)]
      _ ≤ ∑ _r : R, Nat.card (solutions η) := Finset.sum_le_sum fun r _ => step r
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
        unfold R
        rw [Nat.card_fun, card_long h₀]

end Central

section Norm
variable {Z : Type*} [AddCommGroup Z]
open Finset

private theorem end_mul_apply (a b : AddMonoid.End Z) (z : Z) : (a*b) z = a (b z) := rfl

/-- The integral norm polynomial evaluated on an additive abelian group.
The input U denotes the action minus the identity. -/
def normSum (U : AddMonoid.End Z) (n : ℕ) (z : Z) : Z :=
  ∑ j ∈ range n, n.choose (j+1) • (U ^ j) z

theorem normSum_succ (U : AddMonoid.End Z) (n : ℕ) (z : Z) :
    normSum U (n+1) z = U (normSum U n z) + normSum U n z + z := by
  unfold normSum
  simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (f := fun j => n.choose (j+1) • (U ^ j) z)]
  simp only [Nat.choose_zero_right, one_smul, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    zero_smul, add_zero, pow_zero, AddMonoid.End.one_apply, map_sum, map_nsmul,
    pow_succ', end_mul_apply]
  rw [add_right_comm]

theorem normSum_comm (U : AddMonoid.End Z) (n : ℕ) (z : Z) :
    normSum U n (U z) = U (normSum U n z) := by
  unfold normSum
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul, ← end_mul_apply, ← end_mul_apply,
    ← pow_succ, ← pow_succ']

private theorem normSum_eq {p : ℕ} (hp : p.Prime) (U : AddMonoid.End Z) (z : Z)
    (hn : (U ^ (p-1)) z = 0) (h : p • U z = 0) :
    normSum U p z = p • z := by
  unfold normSum
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp
  intro i hi hi0
  have hil := mem_range.mp hi
  by_cases ht : i = p-1
  · rw [ht, hn, smul_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (k := j+1+1) (by omega) (by omega)
  rw [ha, mul_comm p, mul_smul, pow_succ, end_mul_apply, ← map_nsmul, h,
    map_zero, smul_zero]

theorem normSum_zero_iff {p : ℕ} (hp : p.Prime) (U : AddMonoid.End Z)
    (hn : U ^ (p-1) = 0) (z : Z) : normSum U p z = 0 ↔ p • z = 0 := by
  have nil (w : Z) : (U ^ (p-1)) w = 0 := by rw [hn]; rfl
  constructor
  · have step (r : ℕ) (w : Z) (hw : (U ^ r) w = 0)
        (h : normSum U p w = 0) : p • w = 0 := by
      induction r generalizing w with
      | zero =>
        simp only [pow_zero, AddMonoid.End.one_apply] at hw
        rw [hw, smul_zero]
      | succ r ih =>
        rw [pow_succ, end_mul_apply] at hw
        have h' := ih (U w) hw (by rw [normSum_comm, h, map_zero])
        rwa [normSum_eq hp U w (nil w) h'] at h
    exact step (p-1) z (nil z)
  · intro h
    rw [normSum_eq hp U z (nil z) (by rw [← map_nsmul, h, map_zero]), h]

end Norm
open Reconstruct
open scoped commutatorElement IsMulCommutative
variable {p n : ℕ} {H : Type*} [Group H] {f : W →* H} {x : Fin d → H}
  {c : Fin d → Fin d → W}

theorem laws (h : ActionData f x A c) : Laws A c where
  diag i := h.inj (by rw [h.comm, commutatorElement_self, map_one])
  skew i j := h.inj (by rw [map_inv, h.comm, h.comm, commutatorElement_inv])
  triple := h.cyclic

def zAction (a : MulAut W) : AddMonoid.End (Additive (center W)) :=
  AddMonoidHom.mk' (fun z => .ofMul ⟨a z.toMul, by
    apply (Subgroup.map_center_eq a).le
    exact ⟨_, z.toMul.property, rfl⟩⟩)
    (by
      intro u v
      apply Additive.toMul.injective
      apply Subtype.ext
      exact map_mul a (u.toMul : W) (v.toMul : W))

def delta (a : MulAut W) : AddMonoid.End (Additive (center W)) := zAction a - 1

theorem delta_val (a : MulAut W) (z : Additive (center W)) :
    ((delta a z).toMul : W) = a z.toMul * (z.toMul : W)⁻¹ := by
  change ((zAction a z).toMul / z.toMul : center W).val = _
  rw [div_eq_mul_inv]
  rfl

/-- Nilpotence follows from an ambient central flag. -/
theorem delta_nil [Finite H] [Fact p.Prime] (hH : Nat.card H = p ^ n)
    (hp : n ≤ p-1) (h : ActionData f x A c) (i : Fin d) :
    delta (A i) ^ (p-1) = 0 := by
  have hpH : IsPGroup p H := IsPGroup.of_card hH
  obtain ⟨y,hy⟩ := exists_central_coordinates (W := (⊤ : Subgroup H)) hpH
    (d := n) (by rw [Subgroup.card_top, hH])
  apply AddMonoidHom.ext
  intro z
  have hs (r : ℕ) : f (((delta (A i) ^ r) z).toMul : W) ∈ tail y r := by
    induction r with
    | zero => rw [hy.generate]; trivial
    | succ r ih =>
      rw [pow_succ', end_mul_apply, delta_val, map_mul, map_inv, h.act, ← commutatorElement_def]
      exact hy.tail_central r (Subgroup.commutator_mem_commutator (show x i ∈ (⊤ : Subgroup H)
        from trivial) ih)
  have hlast := hs (p-1)
  have ht : {z | ∃ i : Fin n, p-1 ≤ i.val ∧ y i = z} = ∅ := by
    ext z
    simp only [Set.mem_ofPred, Set.notMem_empty, iff_false]
    rintro ⟨i,hi,_⟩
    omega
  rw [tail, ht, Subgroup.closure_empty, Subgroup.mem_bot] at hlast
  apply Additive.toMul.injective
  apply Subtype.ext
  apply h.inj
  exact hlast.trans (map_one f).symm

def word (a : MulAut W) (v : W) : ℕ → W
  | 0 => 1
  | m+1 => a (word a v m) * v

theorem word_comm (h : ActionData f x A c) (i j : Fin d) (m : ℕ) :
    f (word (A i) (c i j) m) = ⁅x i ^ m, x j⁆ := by
  induction m with
  | zero => simp [word]
  | succ m ih =>
    rw [word, map_mul, h.act, ih, h.comm, pow_succ', commutatorElement_mul_left_eq_conj_mul]

theorem word_eq (h : ActionData f x A c) (i j : Fin d) {u : W} (hu : f u = x i ^ p) :
    word (A i) (c i j) p = u * (A j u)⁻¹ := by
  apply h.inj
  rw [word_comm h, map_mul, map_inv, h.act, hu, commutatorElement_def]
  simp [mul_assoc]

theorem word_translate (a : MulAut W) (v : W) (z : Additive (center W)) (m : ℕ) :
    word a (v * z.toMul) m =
      word a v m * ((normSum (delta a) m z).toMul : W) := by
  induction m with
  | zero => simp [word, normSum]
  | succ m ih =>
    have e (u : Additive (center W)) : delta a u + u = zAction a u := sub_add_cancel _ _
    rw [word, word, ih, map_mul, normSum_succ, e]
    let u := normSum (delta a) m z
    change a (word a v m) * a u.toMul * (v * (z.toMul : W)) =
      a (word a v m) * v * (a u.toMul * (z.toMul : W))
    have hc : Commute (a u.toMul) v :=
      (Subgroup.mem_center_iff.mp (zAction a u).toMul.property v).symm
    rw [mul_assoc, hc.left_comm, ← mul_assoc]

theorem short_difference [Finite H] [Fact p.Prime] (hH : Nat.card H = p ^ n)
    (hp : n ≤ p-1) (h : ActionData f x A c)
    {B : Type*} [Group B] {g : W →* B} {y : Fin d → B} {c' : Fin d → Fin d → W}
    (h' : ActionData g y A c') (i j : Fin d) {u : W}
    (hu : f u = x i ^ p) (hu' : g u = y i ^ p) :
    ((c i j)⁻¹ * c' i j) ^ p = 1 := by
  let z : Additive (center W) := .ofMul ⟨_, h.central_difference h' i j⟩
  have he : c i j * (z.toMul : W) = c' i j := mul_inv_cancel_left _ _
  have hnorm := word_translate (A i) (c i j) z p
  rw [he, word_eq h' i j hu', word_eq h i j hu, eq_comm, mul_eq_left] at hnorm
  have hn : normSum (delta (A i)) p z = 0 :=
    Additive.toMul.injective (Subtype.ext hnorm)
  have hs := (normSum_zero_iff (Fact.out : p.Prime) _ (delta_nil hH hp h i) z).mp hn
  exact congrArg (fun v : Additive (center W) => (v.toMul : W)) hs

/-- The p-torsion subgroup inside the center. -/
def zOne (p : ℕ) (W : Type*) [Group W] : Subgroup (center W) where
  carrier := {w | w ^ p = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro u v hu hv
    change (u*v)^p = 1
    rw [mul_pow, show u^p = 1 from hu, show v^p = 1 from hv, one_mul]
  inv_mem' := by
    intro u hu
    change u⁻¹^p = 1
    rw [inv_pow, show u^p = 1 from hu, inv_one]

abbrev Space (p : ℕ) (W : Type*) [Group W] := Additive (zOne p W)

instance spaceModule : Module (ZMod p) (Space p W) :=
  AddCommGroup.zmodModule (fun z => congrArg Additive.ofMul (show z.toMul ^ p = 1 from
    Subtype.ext z.toMul.property))

def zLinear (p : ℕ) (a : MulAut W) : Space p W →ₗ[ZMod p] Space p W :=
  (AddMonoidHom.mk' (fun z : Space p W => Additive.ofMul
    (⟨(zAction a (.ofMul z.toMul.val)).toMul, by
      change (zAction a (.ofMul z.toMul.val)).toMul ^ p = 1
      apply Subtype.ext
      change a (z.toMul.val : W) ^ p = 1
      rw [← map_pow, ← Subgroup.coe_pow, show z.toMul.val ^ p = 1 from z.toMul.property]
      simp⟩ : zOne p W))
    (by
      intro u v
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Subtype.ext
      exact map_mul a (u.toMul.val : W) (v.toMul.val : W))).toZModLinearMap p

def coeff (p : ℕ) (A : Fin d → MulAut W) : Fin d → Space p W →ₗ[ZMod p] Space p W :=
  fun i => zLinear p (A i) - LinearMap.id

variable [Fact p.Prime]

def canonical (p : ℕ) [Fact p.Prime] (A : Fin d → MulAut W) : Central A (coeff p A) where
  e := { toFun := fun u => u.toAdd.toMul.val
         map_one' := rfl
         map_mul' := fun _ _ => rfl }
  inj := fun _ _ h => Multiplicative.toAdd.injective (Additive.toMul.injective (Subtype.ext h))
  act := by
    intro i v
    rw [coeff, LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel]
    rfl

theorem canonical_range : (canonical p A).e.range = zOne p W := by
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    exact u.toAdd.toMul.property
  · intro hw
    exact ⟨.ofAdd (.ofMul ⟨w,hw⟩),rfl⟩

theorem mem_common_iff (v : Space p W) :
    v ∈ common (coeff p A) ↔ ∀ i, A i v.toMul.val = (v.toMul.val : W) := by
  rw [mem_common]
  apply forall_congr'
  intro i
  rw [coeff, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨fun h => congrArg (fun u : Space p W => (u.toMul.val : W)) h,
    fun h => Additive.toMul.injective (Subtype.ext (Subtype.ext h))⟩

variable {w : ℕ}
def xSize (p : ℕ) (W : Type*) [Group W] := Nat.log p (Nat.card (W ⧸ center W))
def tSize (p : ℕ) (W : Type*) [Group W] := Nat.log p (Nat.card (center W ⧸ zOne p W))
def zDim (p : ℕ) [Fact p.Prime] (W : Type*) [Group W] := finrank (ZMod p) (Space p W)
def kSize (p : ℕ) [Fact p.Prime] (A : Fin d → MulAut W) := directions (coeff p A)

variable [Finite W]

theorem sizes (hw : Nat.card W = p ^ w) :
    Nat.card (W ⧸ center W) = p ^ xSize p W ∧
    Nat.card (center W ⧸ zOne p W) = p ^ tSize p W ∧
    w = xSize p W + tSize p W + zDim p W := by
  have hpow (m : ℕ) (hm : m ∣ Nat.card W) : m = p ^ Nat.log p m := by
    rw [hw] at hm
    obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hm
    rw [Nat.log_pow (Fact.out : p.Prime).one_lt]
  have hx := hpow _ (center W).card_quotient_dvd_card
  have ht := hpow _ ((zOne p W).card_quotient_dvd_card.trans (center W).card_subgroup_dvd_card)
  have hz : Nat.card (zOne p W) = p ^ zDim p W := by
    rw [Nat.card_congr Additive.ofMul, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
    rfl
  refine ⟨hx, ht, ?_⟩
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  dsimp only
  rw [← hw, (center W).card_eq_card_quotient_mul_card_subgroup,
    (zOne p W).card_eq_card_quotient_mul_card_subgroup, hx, ht, hz, ← pow_add, ← pow_add,
    ← add_assoc]
  rfl

theorem fixed_size (hw : Nat.card W = p ^ w) (A : Fin d → MulAut W) :
    w = xSize p W + tSize p W + kSize p A + finrank (ZMod p) (common (coeff p A)) := by
  have h := (sizes hw).2.2
  have h' := (common (coeff p A)).finrank_le
  unfold zDim at h
  unfold kSize directions
  omega

def slots (p : ℕ) [Fact p.Prime] (d₀ : ℕ) (A : Fin d → MulAut W) :=
  tSize p W * (d.choose 2 - d₀.choose 2) +
    (zDim p W * d.choose 2 - F d (kSize p A))

/-- Equation (8) for any collection of realizations in varying ambient
groups with common W, common actions and prescribed short powers. -/
theorem card_commutators [Finite X] (hw : Nat.card W = p ^ w)
    (h₀ : d₀ ≤ d) (hp : n ≤ p-1)
    {B : X → Type*} [∀ a, Group (B a)] [∀ a, Finite (B a)]
    (hB : ∀ a, Nat.card (B a) = p ^ n)
    (f : ∀ a, W →* B a) (y : ∀ a, Fin d → B a)
    (arr : X → Fin d → Fin d → W) (hi : Function.Injective arr)
    (h : ∀ a, ActionData (f a) (y a) A (arr a))
    (hpow : ∀ i : Fin d, i.val < d₀ → ∃ u : W, ∀ a, f a u = y a i ^ p) :
    Nat.card X ≤ p ^ slots p d₀ A := by
  have hs (a b : X) (i j : Fin d) (hij : i < j) (hj : j.val < d₀) :
      ∃ v, arr b i j = arr a i j * (canonical p A).emb v := by
    obtain ⟨u,hu⟩ := hpow i (lt_trans hij hj)
    let z : center W := ⟨_, (h a).central_difference (h b) i j⟩
    have hz : z ∈ zOne p W :=
      show z ^ p = 1 from Subtype.ext
        (short_difference (hB a) hp (h a) (h b) i j (hu a) (hu b))
    exact ⟨.ofMul ⟨z,hz⟩, (mul_inv_cancel_left _ _).symm⟩
  have bound := (canonical p A).count h₀ arr hi (fun a => laws (h a))
    (fun a b => (h a).central_difference (h b)) hs
  rw [canonical_range, (sizes hw).2.1, ← pow_mul] at bound
  refine bound.trans ?_
  unfold slots
  rw [pow_add]
  apply Nat.mul_le_mul_left
  simpa only [Nat.card_zmod, Fintype.card_fin, zDim, kSize] using card_solutions_le (coeff p A)

theorem slots_cast (hw : Nat.card W = p ^ w) (h₀ : d₀ ≤ d) (hk : kSize p A ≤ d) :
    (slots p d₀ A : ℚ) = Tail.commSlots d w d₀ (xSize p W) (tSize p W) (kSize p A) := by
  have hr : F d (kSize p A) ≤ zDim p W * d.choose 2 := by
    have h := finrank_solutions_le (coeff p A)
    rw [Fintype.card_fin] at h
    exact (Nat.le_add_left _ _).trans h
  rw [slots, Nat.cast_add, Nat.cast_sub hr, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.choose_le_choose 2 h₀), Tail.commSlots, Tail.rankLoss_cast hk,
    F, Nat.cast_sub (Nat.choose_le_choose 3 (Nat.sub_le _ _)), (sizes hw).2.2]
  simp only [Nat.cast_choose_two, Nat.cast_add, Tail.pairs]
  ring

omit [Finite W] in
theorem fixed_iff (h : ActionData f x A c) (hx : closure (Set.range x) = ⊤) (v : W) :
    (∀ i, A i v = v) ↔ f v ∈ center H := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hv
    have ht : closure (Set.range x) ≤ centralizer ({f v} : Set H) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      have hi := h.act i v
      rw [hv, eq_comm, mul_inv_eq_iff_eq_mul] at hi
      exact mem_centralizer_singleton_iff.mpr hi
    rw [hx] at ht
    exact fun y => mem_centralizer_singleton_iff.mp (ht (show y ∈ (⊤ : Subgroup H) from trivial))
  · intro hv i
    apply h.inj
    rw [h.act, hv, mul_inv_cancel_right]

omit [Finite W] in
def commonEquiv (h : ActionData f x A c) (hx : closure (Set.range x) = ⊤) :
    common (coeff p A) ≃ {v : W // v ^ p = 1 ∧ f v ∈ center H} where
  toFun u := ⟨u.val.toMul.val.val, congrArg Subtype.val
    (show u.val.toMul.val ^ p = 1 from u.val.toMul.property),
    (fixed_iff h hx _).mp ((mem_common_iff _).mp u.property)⟩
  invFun v := by
    have hz : v.val ∈ center W := by
      rw [Subgroup.mem_center_iff]
      intro y
      apply h.inj
      rw [map_mul, map_mul, Subgroup.mem_center_iff.mp v.property.2]
    let z : center W := ⟨_,hz⟩
    have hz' : z ∈ zOne p W := show z ^ p = 1 from Subtype.ext v.property.1
    exact ⟨.ofMul ⟨z,hz'⟩, (mem_common_iff _).mpr ((fixed_iff h hx _).mpr v.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify the parameter u with the index exponent of the actual central
p-torsion of the realized W. -/
theorem index_exponent (hw : Nat.card W = p ^ w) (h : ActionData f x A c)
    (hx : closure (Set.range x) = ⊤) :
    Nat.card W = p ^ (xSize p W + tSize p W + kSize p A) *
      Nat.card {v : W // v ^ p = 1 ∧ f v ∈ center H} := by
  rw [← Nat.card_congr (commonEquiv (p := p) h hx),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := common (coeff p A)), Nat.card_zmod, ← pow_add, ← fixed_size hw A]
  exact hw

/-- The lift cost used in §5.2. Only the quotient needs to have fixed
actions. The actual commutators are determined by their increasing pairs. -/
theorem card_commutator_lifts [Finite X] (hw : Nat.card W = p ^ w)
    (h₀ : d₀ ≤ d) (hp : n ≤ p-1)
    {B : X → Type*} [∀ a, Group (B a)] [∀ a, Finite (B a)]
    (hB : ∀ a, Nat.card (B a) = p ^ n)
    (f : ∀ a, W →* B a) (y : ∀ a, Fin d → B a)
    {U : Type*} [Group U] [Finite U] (q : U →* W) {l : ℕ}
    (hq : Nat.card q.ker = p ^ l)
    (arr : X → Fin d → Fin d → U)
    (hi : ∀ a b, (∀ i j, i < j → arr a i j = arr b i j) → a = b)
    (h : ∀ a, ActionData (f a) (y a) A (fun i j => q (arr a i j)))
    (hpow : ∀ i : Fin d, i.val < d₀ → ∃ u : W, ∀ a, f a u = y a i ^ p) :
    Nat.card X ≤ p ^ (slots p d₀ A + l * d.choose 2) := by
  classical
  let proj (a : X) (i j : Fin d) := q (arr a i j)
  let Y := Set.range proj
  let rep (r : Y) : X := r.property.choose
  have hr (r : Y) : proj (rep r) = r.val := r.property.choose_spec
  have small : Nat.card Y ≤ p ^ slots p d₀ A := by
    apply card_commutators (A := A) hw h₀ hp (B := fun r : Y => B (rep r))
      (fun r => hB (rep r)) (fun r => f (rep r)) (fun r => y (rep r))
      (fun r => r.val) Subtype.val_injective
    · intro r
      rw [← hr r]
      exact h (rep r)
    · intro i hi
      obtain ⟨u, hu⟩ := hpow i hi
      exact ⟨u, fun r => hu (rep r)⟩
  let idx (a : X) : Y := ⟨proj a,a,rfl⟩
  let diff (a : X) (i j : Fin d) : q.ker :=
    ⟨(arr (rep (idx a)) i j)⁻¹ * arr a i j, by
      have eq : q (arr (rep (idx a)) i j) = q (arr a i j) :=
        congrFun (congrFun (hr (idx a)) i) j
      rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel]⟩
  let code (a : X) : Y × (Pair d → q.ker) :=
    (idx a, fun ij => diff a ij.val.1 ij.val.2)
  have hc : Function.Injective code := by
    intro a b e
    have hidx : idx a = idx b := congrArg Prod.fst e
    apply hi
    intro i j hij
    have he : diff a i j = diff b i j :=
      congrFun (congrArg Prod.snd e) (⟨(i,j),hij⟩ : Pair d)
    have he' := congrArg Subtype.val he
    change (arr (rep (idx a)) i j)⁻¹ * arr a i j =
      (arr (rep (idx b)) i j)⁻¹ * arr b i j at he'
    rw [hidx] at he'
    exact mul_left_cancel he'
  refine (Nat.card_le_card_of_injective code hc).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Pair d), card_pair,
    hq, pow_add, pow_mul]
  exact Nat.mul_le_mul_right _ small

#print axioms card_commutators
#print axioms slots_cast
#print axioms index_exponent
#print axioms card_commutator_lifts
end Porc.PivotSelection
