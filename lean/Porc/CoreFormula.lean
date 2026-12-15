import Porc.Reduction
import Porc.Regroup
import Porc.ExactMass
import Porc.SplitWeight
import Porc.DirectProduct
import Porc.Repeat
import Porc.LiftCriterion

/-!
Section 6. Expand the exact extension count over a fixed central summand
decomposition. Each index records an actual marked group, a label tuple,
kernel dimensions and the subspaces for the simultaneous lift test.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.CoreFormula
open Finset Filter Gaussian MatrixSum
open scoped Classical

/-- The scalar parameters of a summand of (1) on a core. The output of
multiplication by the identity slot recovers an input label. -/
structure Datum (κ Ω : Type) where
  prod : κ → κ → Ω
  comm : ∀ i j, prod i j = prod j i
  unit : κ
  t : κ → ℕ
  z : κ → ℕ
  c : Ω → ℕ
  y : Ω → ℕ
  h₀ : Ω → ℕ
  weight : ℚ

namespace Datum
variable {κ Ω : Type} [Fintype κ] [LinearOrder κ] (D : Datum κ Ω)

def label (i : κ) : Ω := D.prod D.unit i

def δ (i : κ) : ℕ := if i = D.unit then 1 else 0

def height (i : κ) : ℕ := D.t i + D.δ i

def e (m : κ → ℕ) (a : Ω) : ℕ :=
  ∑ i, if D.label i = a then m i - D.δ i else 0

/-- Number of alternating pairs of weight a, including the diagonal contribution. -/
def M (m : κ → ℕ) (a : Ω) : ℕ :=
  ∑ i, ((∑ j, if i < j ∧ D.prod i j = a then m j else 0) * m i +
    if D.prod i i = a then (m i).choose 2 else 0)

/-- Equation (5) in the unshifted dimension of the lift test. -/
def H (m : κ → ℕ) (a : Ω) : ℕ :=
  D.h₀ a + (D.M m a - D.M D.height a) + (D.e m a - D.e D.height a)

def θ₀ (a : Ω) : ℤ := (D.h₀ a : ℤ) - D.e D.height a

def θ (m : κ → ℕ) (a : Ω) : ℤ := (D.H m a : ℤ) - D.e m a

theorem e_mono {m d : κ → ℕ} (h : d ≤ m) (a : Ω) : D.e d a ≤ D.e m a := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact Nat.sub_le_sub_right (h i) _
  · exact le_rfl

theorem M_mono {m d : κ → ℕ} (h : d ≤ m) (a : Ω) : D.M d a ≤ D.M m a := by
  refine sum_le_sum fun i _ => Nat.add_le_add (Nat.mul_le_mul ?_ (h i)) ?_
  · refine sum_le_sum fun j _ => ?_
    split
    · exact h j
    · exact le_rfl
  · split
    · exact Nat.choose_le_choose _ (h i)
    · exact le_rfl

theorem theta_eq {m : κ → ℕ} (h : D.height ≤ m) (a : Ω) :
    D.θ m a = D.θ₀ a + D.M m a - D.M D.height a := by
  have h₁ := D.M_mono h a
  have h₂ := D.e_mono h a
  unfold θ θ₀ H
  omega

variable [Fintype Ω]

theorem sum_pairs (m : κ → ℕ) (b : Ω → ℕ) :
    ∑ a, (b a : ℤ) * D.M m a =
      Exponential.exponent (fun i j => b (D.prod i j)) 0 m := by
  simp only [M, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero,
    Exponential.exponent, Pi.zero_apply, zero_mul, add_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  congr 1
  · congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, mul_ite]
  · simp [mul_ite]

theorem sum_top {m : κ → ℕ} (h : D.height ≤ m) (u : Ω → ℕ) :
    ∑ a, (u a : ℤ) * D.e m a =
      ∑ i, (u (D.label i) : ℤ) * ((m i : ℤ) - D.δ i) := by
  simp only [e, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : D.δ i ≤ m i := le_trans (Nat.le_add_left _ _) (h i)
  simp [mul_ite, Nat.cast_sub hi]

/-- An independent split c = b + u in every output coordinate. -/
abbrev Choice := ∀ a, Fin (D.c a + 1)

def u (b : D.Choice) (a : Ω) : ℕ := D.c a - (b a).val

def matrix (b : D.Choice) (i j : κ) : ℕ := (b (D.prod i j)).val

def linear (b : D.Choice) (i : κ) : ℤ := -(D.u b (D.label i) : ℤ)

def offset (b : D.Choice) : ℤ :=
  (∑ a, (((b a).val : ℤ) * (D.θ₀ a - D.M D.height a) -
    (D.u b a : ℤ) * (b a).val)) + ∑ i, (D.u b (D.label i) : ℤ) * D.δ i

/-- The exponent in (6) is the sum of a constant, an alternating-pair
quadratic, and the correction linear in the ordinary top dimensions. -/
theorem exponent_eq {m : κ → ℕ} (h : D.height ≤ m) (b : D.Choice) :
    (∑ a, (((b a).val : ℤ) * D.θ m a -
      (D.u b a : ℤ) * ((D.e m a : ℤ) + (b a).val))) =
    D.offset b + Exponential.exponent (D.matrix b) (D.linear b) m := by
  have hp := D.sum_pairs m (fun a => (b a).val)
  have ht := D.sum_top h (D.u b)
  simp only [D.theta_eq h, offset, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hp, ht]
  simp only [Exponential.exponent, matrix, linear, Pi.zero_apply, zero_mul, add_zero, neg_mul,
    mul_sub, sum_sub_distrib, sum_add_distrib, sum_neg_distrib]
  ring

/-- Formula (3), including zero whenever a repeated line count would be
negative. The core weight is independent of all the added multiplicities. -/
def automorphismWeight (m : κ → ℕ) (p : ℕ) : ℚ :=
  D.weight * ∏ i, repeated p (m i) (D.height i) (D.t i + D.z i)

/-- A summand in (1) with the central lift tests fixed. -/
def scalar (m : κ → ℕ) (p : ℕ) : ℚ :=
  D.automorphismWeight m p * ∏ a, mu p (D.y a) *
    (p : ℚ) ^ (-((D.c a : ℤ) * D.e m a)) * Gaussian.coeff p (D.H m a) (D.c a)

/-- The summand on the marked quotient side of the regrouping, before
combining the two correction indices. -/
def split (m : κ → ℕ) (p : ℕ) (b : D.Choice) : ℚ :=
  D.automorphismWeight m p * ∏ a, mu p (D.y a) *
    expanded p (D.θ m a) (D.e m a) (b a).val (D.u b a)

theorem scalar_eq {p : ℕ} (hp : 2 ≤ p) (m : κ → ℕ) :
    D.scalar m p = ∑ b : D.Choice, D.split m p b := by
  have hx := expansion_product hp (D.H m) D.c (D.e m)
  rw [prod_mul_distrib] at hx
  simp only [scalar, split, prod_mul_distrib, ← mul_sum, u, θ, Choice]
  rw [← hx]
  ring

def factor (p : ℕ) (b : D.Choice) (a : Ω) : ℚ :=
  mu p (D.y a) * mu p (D.u b a) / (G p (b a).val * G p (D.u b a))

def core (p : ℕ) (b : D.Choice) : Core κ where
  P := D.matrix b
  linear := D.linear b
  height := D.height
  shear := fun i => D.t i + D.z i
  weight := D.weight * (∏ a, D.factor p b a) * (p : ℚ) ^ D.offset b

theorem split_eq {p : ℕ} (hp : 2 ≤ p) (m : κ → ℕ) (b : D.Choice) :
    D.split m p b = (D.core p b).value m p := by
  have hq := q_ne_zero hp
  by_cases h : D.height ≤ m
  · have hm (a : Ω) :
        mu p (D.y a) * expanded p (D.θ m a) (D.e m a) (b a).val (D.u b a) =
        D.factor p b a * (p : ℚ) ^ (((b a).val : ℤ) * D.θ m a -
          (D.u b a : ℤ) * ((D.e m a : ℤ) + (b a).val)) := by
      rw [expanded, factor, sub_eq_add_neg, zpow_add₀ hq]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    unfold split automorphismWeight
    simp only [hm, prod_mul_distrib, Exponential.prod_zpow _ hq, D.exponent_eq h,
      zpow_add₀ hq, Core.value, core]
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, D.height i ≤ m i from h)
    have hz : (∏ j, repeated p (m j) (D.height j) (D.t j + D.z j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [repeated, hi])
    simp [split, automorphismWeight, Core.value, core, hz]

theorem core_bounded {B : ℕ} (ht : ∀ i, D.t i ≤ B) (hz : ∀ i, D.z i ≤ B)
    (hc : ∀ a, D.c a ≤ B) (p : ℕ) (b : D.Choice) :
    (D.core p b).Bounded (B + B + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [core, matrix]
    rw [D.comm i j]
  · intro i j
    exact (Nat.le_of_lt_succ (b (D.prod i j)).isLt).trans ((hc _).trans (by omega))
  · intro i
    have := hc (D.label i)
    simp only [core, linear, u, Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · intro i
    have := ht i
    simp only [core, height, δ]
    split <;> omega
  · intro i
    exact (Nat.add_le_add (ht i) (hz i)).trans (by omega)

end Datum

open GroupHistogram

/-- A group with its automorphism and labelled input tuple. The unit slot
will be unique on the valid rows, so keeping it here adds no multiplicity. -/
structure Base (κ : Type) (p B : ℕ) where
  prime : p.Prime
  n : Fin (B+1)
  obj : Object n.val p
  labels : κ → (ZMod p)ˣ
  unit : κ

namespace Base

variable {κ : Type} {p B : ℕ} (A : Base κ p B)

instance [Finite κ] [Fact p.Prime] : Finite (Base κ p B) := by
  let f : Base κ p B → (Σ n : Fin (B+1), Object n.val p) × (κ → (ZMod p)ˣ) × κ :=
    fun a => (⟨a.n,a.obj⟩,a.labels,a.unit)
  apply Finite.of_injective f
  rintro ⟨_,n,o,l,i⟩ ⟨_,n',o',l',i'⟩ he
  simp only [f, Prod.mk.injEq, Sigma.mk.injEq] at he
  obtain ⟨⟨rfl,ho⟩,rfl,rfl⟩ := he
  have : o = o' := eq_of_heq ho
  subst o'
  rfl

def prodLabel (ij : κ × κ) := A.labels ij.1 * A.labels ij.2
abbrev Out := Set.range A.prodLabel

def prod (i j : κ) : A.Out := Set.rangeFactorization A.prodLabel (i,j)

theorem comm (i j : κ) : A.prod i j = A.prod j i := Subtype.ext (mul_comm _ _)

abbrev testSpace (a : A.Out) :=
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  Submodule (ZMod p) (ExactMass.Central p (automorphism A.obj.out) a.val)

abbrev Tests := ∀ a, A.testSpace a

instance finiteTests [Finite κ] : Finite A.Tests := by
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  have : ∀ a, Finite (A.testSpace a) := fun a =>
    inferInstanceAs (Finite (Submodule (ZMod p)
      (ExactMass.Central p (automorphism A.obj.out) a.val)))
  unfold Tests
  infer_instance

def top (i : κ) : ℕ := @Top.e _ A.obj.out.val.2 p (automorphism A.obj.out) (A.labels i)

def center (i : κ) : ℕ :=
  Nat.log p (Nat.card (@Top.Z _ A.obj.out.val.2 p (automorphism A.obj.out) (A.labels i)))

def residual : ℕ := Nat.log p (Nat.card (@Top.D _ A.obj.out.val.2 p (automorphism A.obj.out)))

def reduced : Prop :=
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  ∀ a, Top.Z p (automorphism A.obj.out) a ≤ Top.D p (automorphism A.obj.out)

/-- Dimension of a subspace of the potential excess kernel. -/
def y (Y : A.Tests) (a : A.Out) : ℕ :=
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  Module.finrank (ZMod p) (Y a)

/-- Dimension of the simultaneous scalar lift test on the core itself. -/
def h₀ (Y : A.Tests) (a : A.Out) : ℕ :=
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  Module.finrank (ZMod p) (ExactMass.simultaneous (automorphism A.obj.out)
    (fun b : A.Out => b.val) Y a)

def datum (c : A.Out → ℕ) (Y : A.Tests) : Datum κ A.Out where
  prod := A.prod
  comm := A.comm
  unit := A.unit
  t := A.top
  z := A.center
  c := c
  y := A.y Y
  h₀ := A.h₀ Y
  weight := weight _ p A.obj

theorem top_le (i : κ) : A.top i ≤ B := by
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  refine le_trans (Top.e_le p (automorphism A.obj.out) (A.labels i) (n := A.n.val) ?_)
    (Nat.le_of_lt_succ A.n.isLt)
  simp

theorem center_le (i : κ) : A.center i ≤ B := by
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ : Group (Fin (p ^ A.n.val)) := A.obj.out.val.2
  have h := Nat.card_le_card_of_injective
    (fun x : Top.Z p (automorphism A.obj.out) (A.labels i) => x.val) Subtype.val_injective
  rw [Nat.card_fin] at h
  have h' := Nat.log_mono_right (b := p) h
  rw [Nat.log_pow A.prime.one_lt] at h'
  exact h'.trans (Nat.le_of_lt_succ A.n.isLt)

end Base
section Enumeration

variable {κ : Type} [Fintype κ] [LinearOrder κ] {p r B : ℕ}

/-- A core, a prospective central kernel and a family of lift tests.
Residual dimension r bounds each coordinate of the kernel. -/
abbrev Index (κ : Type) (p r B : ℕ) :=
  Σ A : Base κ p B, (A.Out → Fin (r+1)) × A.Tests

def row (z : Index κ p r B) : Datum κ z.1.Out :=
  z.1.datum (fun a => (z.2.1 a).val) z.2.2

def Valid (z : Index κ p r B) : Prop :=
  Function.Injective z.1.labels ∧ z.1.labels z.1.unit = 1 ∧
    (∀ a ∉ Set.range z.1.labels, multiplicity _ p z.1.obj a = 0) ∧ z.1.reduced ∧
    z.1.residual + (∑ a, (z.2.1 a).val) = r

def indices (κ : Type) [Fintype κ] (p r B : ℕ) : Finset (Index κ p r B) :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    let _ := Fintype.ofFinite (Index κ p r B)
    univ.filter Valid
  else ∅

omit [LinearOrder κ] in
theorem mem_indices (z : Index κ p r B) : z ∈ indices κ p r B ↔ Valid z := by
  simp [indices, z.1.prime]

def total (r B : ℕ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  ∑ z ∈ indices κ p r B, (row z).scalar m p

def selectedSum (r B : ℕ) (P : κ → κ → ℕ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  ∑ z ∈ indices κ p r B,
    ∑ b : (row z).Choice with (row z).matrix b = P, (row z).split m p b

abbrev ExpandedIndex (κ : Type) (p r B : ℕ) := Σ z : Index κ p r B, (row z).Choice

def expandedIndices (κ : Type) [Fintype κ] (p r B : ℕ) : Finset (ExpandedIndex κ p r B) :=
  (indices κ p r B).sigma fun _ => univ

def summand (p r B : ℕ) (x : ExpandedIndex κ p r B) : Core κ :=
  (row x.1).core p x.2

theorem summand_bounded (x : ExpandedIndex κ p r B) :
    (summand p r B x).Bounded ((B+r) + (B+r) + 1) := by
  refine Datum.core_bounded _ ?_ ?_ ?_ _ _
  · exact fun i => (x.1.1.top_le i).trans (Nat.le_add_right _ _)
  · exact fun i => (x.1.1.center_le i).trans (Nat.le_add_right _ _)
  · exact fun a => (Nat.le_of_lt_succ (x.1.2.1 a).isLt).trans (Nat.le_add_left _ _)

theorem total_eq (r B : ℕ) (m : κ → ℕ) (hp : 2 ≤ p) :
    total r B m p =
      ∑ x ∈ expandedIndices κ p r B, (summand p r B x).value m p := by
  unfold total expandedIndices
  rw [sum_sigma]
  refine sum_congr rfl fun z _ => ?_
  rw [Datum.scalar_eq _ hp]
  refine sum_congr ?_ fun b _ => (row z).split_eq hp m b
  ext b
  simp

theorem selectedSum_eq (r B : ℕ) (P : κ → κ → ℕ) (m : κ → ℕ) (hp : 2 ≤ p) :
    selectedSum r B P m p =
      ∑ x ∈ expandedIndices κ p r B with (summand p r B x).P = P,
        (summand p r B x).value m p := by
  unfold selectedSum expandedIndices
  rw [sum_filter, sum_sigma]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [Datum.split_eq _ hp]
  rfl

theorem realized {r B : ℕ} {P : κ → κ → ℕ} {m : κ → ℕ} {f : ℕ → ℚ}
    (ho : ∀ d : κ → ℕ, (∀ i, 0 < d i) →
      Ordered.mass (r + (∑ i, d i) - 1) d =ᶠ[onePrimes] total r B d)
    (hs : selectedSum r B P m =ᶠ[onePrimes] f) :
    Realized r P m f := by
  refine Realized.of_cores (fun p => expandedIndices κ p r B)
    (fun p => summand p r B) ?_ ?_ ?_
  · exact ⟨(B+r) + (B+r) + 1, Eventually.of_forall fun p x _ => summand_bounded x⟩
  · intro d hd
    apply (ho d hd).trans
    filter_upwards [onePrimes_le (eventually_ge_atTop 2)] with p hp
    exact total_eq r B d hp
  · refine EventuallyEq.trans ?_ hs
    filter_upwards [onePrimes_le (eventually_ge_atTop 2)] with p hp
    exact (selectedSum_eq r B P m hp).symm

/-- The first two terms cover the maximal size of the core of an actual
quotient by the group bound. The last term also retains every potential
quotient at the particular target m, before cancellations of lift tests. -/
def cutoff (r : ℕ) (m : κ → ℕ) : ℕ := r + 2*r*(r+1)^2 + ∑ i, m i

end Enumeration

open Measurement

/-- The exact extension mass grouped by the reduced core, with every possible
central summand multiplicity. Only the positive ordered masses are needed. -/
def Decomposition : Prop :=
  ∀ r : ℕ, ∀ d : I → ℕ, (∀ i, 0 < d i) →
    Ordered.mass (r + (∑ i, d i) - 1) d =ᶠ[onePrimes] total r (cutoff r mult) d

/-- Regroup the same summands at the target by the quotient by Y. This is
a count of independent frames with the endpoints and shears divided out. -/
def Regrouping : Prop :=
  ∀ r ≤ 45, ∀ v : Target → ℕ, Function.Injective v → (∀ i, r < v i) →
    ∀ᶠ p in onePrimes, ∀ [_hp : Fact p.Prime],
      selectedSum (r + ∑ i, v i) (cutoff (r + ∑ i, v i) mult) (selected v) mult p =
        ∑ z ∈ items p, ∑ t ∈ (Regroup.preChoices π (σ p z) v r).filter (fun t =>
          z.r.val + (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) = r + ∑ i, v i),
            Regroup.frameTerm z t.1 t.2.1 t.2.2

theorem matrixIdentities (ho : Decomposition) (hs : Regrouping) : MatrixIdentities := by
  intro r hr v hv hl
  refine realized (ho _) (EventuallyEq.trans ?_ (Regroup.pre_eq_raw r v))
  have prime : ∀ᶠ p in onePrimes, Nat.Prime p :=
    eventually_iff.mpr ⟨1,one_pos,0,fun _ _ hp _ => hp⟩
  filter_upwards [prime, hs r hr v hv hl] with p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  exact h.trans (Regroup.pre_eq_frames r v).symm

#print axioms Datum.exponent_eq
#print axioms Datum.scalar_eq
#print axioms Datum.split_eq
#print axioms realized
#print axioms matrixIdentities

/-! The group interpretation of the individual scalar rows. -/

open Cocycle ExactMass

namespace Blocks
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {κ Ω : Type}
  (g : MulAut G) (l : κ → (ZMod p)ˣ) (s : κ → ℕ) (a : (ZMod p)ˣ)

abbrev Lines (p : ℕ) (s : κ → ℕ) := SplitWeight.Vector p (Σ i, Fin (s i))

/-- A coordinate functional kills the common kernel of the split top.
The diagonal summand consequently contributes no element to D. -/
theorem mem_D (x : G × Lines p s) :
    x ∈ Top.D p (SplitWeight.product g l s) ↔ x.1 ∈ Top.D p g ∧ x.2 = 1 := by
  simp only [SplitWeight.product, Top.mem_D, Repeat.K_prod, Subgroup.mem_prod]
  constructor
  · intro hx
    refine ⟨fun c => (hx c).1, Multiplicative.toAdd.injective ?_⟩
    funext i
    exact (Top.mem_K p _ (l i.1)).mp (hx (l i.1)).2 (fun z => z.toAdd i)
      ⟨fun _ _ => rfl, fun _ => rfl⟩
  · rintro ⟨hx, he⟩ c
    exact ⟨hx c, he.symm ▸ (Top.K p _ c).one_mem⟩

theorem mem_C (x : G × Lines p s) :
    x ∈ Top.C p (SplitWeight.product g l s) a ↔ x.1 ∈ Top.C p g a ∧ x.2 = 1 := by
  rw [Top.mem_C, mem_D, Top.mem_C]
  constructor
  · rintro ⟨hz, hd, he⟩
    exact ⟨⟨Top.map_Z_le p a (f := MonoidHom.fst G (Lines p s))
      (g := SplitWeight.product g l s) (g' := g) (fun y => ⟨(y,1),rfl⟩)
      (fun _ => rfl) ⟨x,hz,rfl⟩,hd⟩,he⟩
  · rcases x with ⟨x,v⟩
    change (_ ∧ _) ∧ v = 1 → _
    rintro ⟨⟨hz,hd⟩,rfl⟩
    obtain ⟨hc,hp,ha⟩ := (Top.mem_Z p g a).mp hz
    refine ⟨(Top.mem_Z _ _ _).mpr ⟨Subgroup.mem_center_iff.mpr ?_,?_,?_⟩,hd,rfl⟩
    · intro y
      exact Prod.ext (Subgroup.mem_center_iff.mp hc y.1) ((mul_one _).trans (one_mul _).symm)
    · exact Prod.ext hp (one_pow _)
    · exact Prod.ext ha ((map_one (SplitWeight.action (blockWeights l s))).trans (one_pow _).symm)

private def includeCenter : Central p g a →+ Central p (SplitWeight.product g l s) a where
  toFun y := Additive.ofMul ⟨(elt y,1), (mem_C g l s a _).mpr ⟨elt_mem y,rfl⟩⟩
  map_zero' := rfl
  map_add' _ _ := congrArg Additive.ofMul (Subtype.ext (Prod.ext rfl (one_mul _).symm))

def centerEquiv : Central p g a ≃ₗ[ZMod p] Central p (SplitWeight.product g l s) a where
  __ := (includeCenter g l s a).toZModLinearMap p
  invFun y := Additive.ofMul ⟨(elt y).1, ((mem_C g l s a _).mp (elt_mem y)).1⟩
  left_inv _ := rfl
  right_inv y := congrArg Additive.ofMul (Subtype.ext
    (Prod.ext rfl ((mem_C g l s a _).mp (elt_mem y)).2.symm))

abbrev Tests (g : MulAut G) (w : Ω → (ZMod p)ˣ) :=
  ∀ i, Submodule (ZMod p) (Central p g (w i))

def testsEquiv (w : Ω → (ZMod p)ˣ) :
    Tests g w ≃ Tests (SplitWeight.product g l s) w :=
  Equiv.piCongrRight fun i =>
    (Submodule.orderIsoMapComap (centerEquiv g l s (w i))).toEquiv

@[simp] theorem testsEquiv_rank (w : Ω → (ZMod p)ˣ) (Y : Tests g w) (i : Ω) :
    Module.finrank (ZMod p) (testsEquiv g l s w Y i) = Module.finrank (ZMod p) (Y i) :=
  ((centerEquiv g l s (w i)).submoduleMap (Y i)).finrank_eq.symm

@[simp] theorem testsEquiv_mem (w : Ω → (ZMod p)ˣ) (Y : Tests g w) (i : Ω)
    (y : Central p g (w i)) :
    centerEquiv g l s (w i) y ∈ testsEquiv g l s w Y i ↔ y ∈ Y i := by
  change _ ∈ Submodule.orderIsoMapComap (centerEquiv g l s (w i)) (Y i) ↔ _
  rw [Submodule.orderIsoMapComap_apply', Submodule.mem_comap]
  simp

end Blocks

namespace Base
variable {κ : Type} {p B : ℕ} (A : Base κ p B)

/-- The carrier of the chosen representative, with its own group law. -/
def Carrier := Fin (p ^ A.n.val)

instance carrierGroup : Group A.Carrier := A.obj.out.val.2
instance carrierFinite : Finite A.Carrier := inferInstanceAs (Finite (Fin (p ^ A.n.val)))

def g : MulAut A.Carrier := automorphism A.obj.out

def Supported : Prop :=
  Function.Injective A.labels ∧ A.labels A.unit = 1 ∧
    (∀ a ∉ Set.range A.labels, multiplicity _ p A.obj a = 0) ∧ A.reduced

def h (i : κ) := multiplicity _ p A.obj (A.labels i)
def added (m : κ → ℕ) : κ → ℕ := m - A.h

theorem outside (hs : A.Supported) (a : (ZMod p)ˣ) (ha : a ∉ Set.range A.labels) :
    Top.e p A.g a = 0 := Nat.eq_zero_of_add_eq_zero_right (hs.2.2.1 a ha)

variable [Fintype κ] [LinearOrder κ]

omit [Fintype κ] in
theorem datum_height (hs : A.Supported) (c : A.Out → ℕ) (Y : A.Tests) :
    (A.datum c Y).height = A.h := by
  funext i
  have he : A.labels i = 1 ↔ i = A.unit := by
    rw [← hs.2.1, hs.1.eq_iff]
  simp only [Datum.height, datum, Datum.δ, h, GroupHistogram.multiplicity, pairShifted, shifted, he, top]
  exact congrArg (_ + ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

theorem datum_M (c : A.Out → ℕ) (Y : A.Tests) (m : κ → ℕ) (a : A.Out) :
    (A.datum c Y).M m a = Elementary.M A.labels a.val m := by
  have he (i j : κ) : (A.datum c Y).prod i j = a ↔ A.labels i * A.labels j = a.val :=
    Subtype.ext_iff
  simp only [Datum.M, sum_add_distrib, sum_mul, Elementary.M, he]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_comm]

variable [Fact p.Prime]

abbrev padded (m : κ → ℕ) := SplitWeight.product A.g A.labels (A.added m)

omit [LinearOrder κ] in
theorem padded_top (hs : A.Supported) (m : κ → ℕ) (i : κ) :
    Top.e p (A.padded m) (A.labels i) = A.top i + A.added m i := by
  rw [padded, SplitWeight.product, DirectProduct.e_prod, SplitWeight.action,
    DirectProduct.e_block A.labels hs.1]
  rfl

omit [LinearOrder κ] in
theorem padded_outside (hs : A.Supported) (m : κ → ℕ) (a : (ZMod p)ˣ)
    (ha : a ∉ Set.range A.labels) : Top.e p (A.padded m) a = 0 := by
  rw [padded, SplitWeight.product, DirectProduct.e_prod, SplitWeight.action,
    DirectProduct.e_block_other _ _ _ ha, A.outside hs _ ha, add_zero]

theorem datum_e (hs : A.Supported) (c : A.Out → ℕ) (Y : A.Tests)
    {m : κ → ℕ} (hm : A.h ≤ m) (a : A.Out) :
    (A.datum c Y).e m a = Top.e p (A.padded m) a.val := by
  have hl (i : κ) : (A.datum c Y).label i = a ↔ A.labels i = a.val := by
    rw [Subtype.ext_iff]
    change A.labels A.unit * A.labels i = a.val ↔ _
    rw [hs.2.1, one_mul]
  simp only [Datum.e, hl]
  by_cases ha : a.val ∈ Set.range A.labels
  · obtain ⟨i,hi⟩ := ha
    rw [← hi, A.padded_top hs]
    simp only [hs.1.eq_iff, sum_ite_eq', mem_univ, ite_true]
    have ht : A.h i = A.top i + (A.datum c Y).δ i :=
      congrFun (A.datum_height hs c Y).symm i
    have hm' : A.h i ≤ m i := hm i
    simp only [added, Pi.sub_apply]
    omega
  · rw [A.padded_outside hs _ _ ha]
    exact sum_eq_zero fun i _ => ite_eq_right (fun hi => ha ⟨i,hi⟩)

theorem padded_weight (hs : A.Supported) (c : A.Out → ℕ) (Y : A.Tests)
    {m : κ → ℕ} (hm : A.h ≤ m) :
    (A.datum c Y).automorphismWeight m p = (1 : ℚ) / Nat.card (QuotientAut (A.padded m)) := by
  have hr (i : κ) : Top.Z p A.g (A.labels i) ≤ Top.K p A.g (A.labels i) :=
    (hs.2.2.2 (A.labels i)).trans (Top.D_le_K p A.g (A.labels i))
  have he : Endpoint.OnLabel A.g A.obj.out := ⟨MulEquiv.refl _, fun _ => rfl⟩
  rw [Datum.automorphismWeight, A.datum_height hs, padded,
    SplitWeight.aut_card A.g hs.1 _ hr, Nat.card_congr (Endpoint.markedAutEquiv he),
    one_div, mul_inv, ← prod_inv_distrib]
  simp only [datum, repeated, weight, one_div, added, Pi.sub_apply, ite_eq_left (hm _)]
  rfl

end Base

namespace Base
variable {κ : Type} [Fintype κ] {p B : ℕ} [Fact p.Prime] (A : Base κ p B)

theorem tuple (hs : A.Supported) : A.labels ∈ Ordered.tuples _ A.h p A.obj :=
  Ordered.mem_tuples.mpr ⟨hs.1, fun _ => rfl, hs.2.2.1⟩

theorem padded_shifted (hs : A.Supported) {m : κ → ℕ} (hm : A.h ≤ m) (i : κ) :
    shifted p (A.padded m) (A.labels i) = m i := by
  have ht : A.h i = A.top i + if A.labels i = 1 then 1 else 0 := rfl
  have hi : A.h i ≤ m i := hm i
  rw [shifted, padded_top _ hs, added, Pi.sub_apply]
  omega

theorem padded_shifted_outside (hs : A.Supported) (m : κ → ℕ) (a : (ZMod p)ˣ)
    (ha : a ∉ Set.range A.labels) : shifted p (A.padded m) a = 0 := by
  have ha1 : a ≠ 1 := fun he => ha ⟨A.unit, hs.2.1.trans he.symm⟩
  rw [shifted, A.padded_outside hs _ a ha, ite_eq_right ha1, add_zero]

theorem residual_size (hs : A.Supported) :
    A.n.val + 1 = A.residual + ∑ i, A.h i := by
  have ht := Ordered.sum_eq_of_mem (A.tuple hs)
  rw [labels_eq_univ] at ht
  have he : (∑ i, A.h i) = (∑ a, Top.e p A.g a) + 1 := by
    rw [ht]
    change (∑ a, shifted p A.g a) = _
    simp [shifted, sum_add_distrib]
  have hc : Nat.card A.Carrier = p ^ A.n.val := Nat.card_fin _
  have hd : A.residual = A.n.val - ∑ a, Top.e p A.g a := by
    change Nat.log p (Nat.card (Top.D p A.g)) = _
    rw [Top.card_D p A.g hc, Nat.log_pow A.prime.one_lt]
  have := Top.sum_e_le p A.g hc
  omega

omit [Fact p.Prime] in
theorem added_size {m : κ → ℕ} (hm : A.h ≤ m) :
    (∑ i, A.h i) + (∑ i, A.added m i) = ∑ i, m i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.add_sub_of_le (hm i)

theorem padded_card (hs : A.Supported) {m : κ → ℕ} (hm : A.h ≤ m)
    {r : ℕ} (c : A.Out → ℕ) (hr : A.residual + (∑ a, c a) = r) :
    Nat.card (A.Carrier × Blocks.Lines p (A.added m)) * p ^ (∑ a, c a) =
      p ^ (r + (∑ i, m i) - 1) := by
  have hc : Nat.card A.Carrier = p ^ A.n.val := Nat.card_fin _
  rw [Nat.card_prod, hc, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
    Nat.card_zmod, Nat.card_sigma]
  simp only [Nat.card_fin, ← pow_add]
  congr 1
  have := A.residual_size hs
  have := A.added_size hm
  omega

/-- All candidate quotients at the specialization fit within the enlarged
cutoff, whether or not they occur as quotients by an exact kernel. -/
theorem fits_cutoff (hs : A.Supported) {m : κ → ℕ} (hm : A.h ≤ m)
    {r : ℕ} (hr : A.residual ≤ r) : A.n.val ≤ cutoff r m := by
  have := A.residual_size hs
  have hsum : (∑ i, A.h i) ≤ ∑ i, m i := sum_le_sum (fun i _ => hm i)
  unfold cutoff
  omega

end Base

namespace Blocks
open LiftCriterion Module
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {κ Ω : Type}
  (g : MulAut G) (l : κ → (ZMod p)ˣ) (s : κ → ℕ)
  (w : Ω → (ZMod p)ˣ) (Y : Tests g w)

/-- The marked family sits in the first factor under the inclusion. -/
theorem joint_map :
    joint (SplitWeight.product g l s) w (testsEquiv g l s w Y) =
      (joint g w Y).map (MonoidHom.inl G (Lines p s)) := by
  simp only [LiftCriterion.joint, Subgroup.map_iSup]
  refine iSup_congr fun i => ?_
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := (centerEquiv g l s (w i)).surjective y.toAdd.val
    have hy : z ∈ Y i := (testsEquiv_mem g l s w Y i z).mp (hz.symm ▸ y.toAdd.property)
    exact ⟨elt z, ⟨Multiplicative.ofAdd ⟨z,hy⟩,rfl⟩, congrArg elt hz⟩
  · rintro _ ⟨x,⟨y,rfl⟩,rfl⟩
    exact ⟨Multiplicative.ofAdd ⟨centerEquiv g l s (w i) y.toAdd.val,
      (testsEquiv_mem g l s w Y i _).mpr y.toAdd.property⟩,rfl⟩

theorem ker_quotient_prod :
    ((QuotientGroup.mk' (joint g w Y)).prodMap (MonoidHom.id (Lines p s))).ker =
      joint (SplitWeight.product g l s) w (testsEquiv g l s w Y) := by
  rw [joint_map]
  conv_rhs => rw [← QuotientGroup.ker_mk' (joint g w Y)]
  ext x
  constructor
  · intro hx
    have he := MonoidHom.mem_ker.mp hx
    exact ⟨x.1, MonoidHom.mem_ker.mpr (congrArg Prod.fst he),
      Prod.ext rfl (congrArg Prod.snd he).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact MonoidHom.mem_ker.mpr (Prod.ext (MonoidHom.mem_ker.mp hy) rfl)

variable [Finite G] [Fintype κ] [LinearOrder κ] [Fintype Ω]

/-- Equation (5) for all weights and all simultaneous lift tests.
Inflating at the marked subspaces on each side accounts for their
common correction, leaving the eigenvalue calculation on the quotient. -/
theorem height_repeat (hp : 2 < p) (hl : Function.Injective l) (h1 : 1 ∈ Set.range l)
    (h₀ : ∀ a, a ∉ Set.range l → Top.e p g a = 0) (hw : Function.Injective w) (j : Ω) :
    finrank (ZMod p) (simultaneous (SplitWeight.product g l s) w
      (testsEquiv g l s w Y) j) =
      finrank (ZMod p) (simultaneous g w Y j) +
        (Elementary.M l (w j) (fun i => shifted p (SplitWeight.product g l s) (l i)) -
         Elementary.M l (w j) (fun i => shifted p g (l i))) +
        (Top.e p (SplitWeight.product g l s) (w j) - Top.e p g (w j)) := by
  let π := QuotientGroup.mk' (joint g w Y)
  let h := quotientAction g w Y
  let F := π.prodMap (MonoidHom.id (Lines p s))
  have hf : Function.Surjective F := by
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (joint g w Y) x.1
    exact ⟨(y,x.2),Prod.ext hy rfl⟩
  have he : ∀ x, F (SplitWeight.product g l s x) = SplitWeight.product h l s (F x) :=
    fun _ => rfl
  have hq : ∀ a, Top.e p h a = Top.e p g a := quotient_e g w Y
  have hr := finrank_simultaneous (SplitWeight.product g l s) w (testsEquiv g l s w Y)
    F he (ker_quotient_prod g l s w Y) hw hf j
  have hc := finrank_quotient g w Y hw j
  have hd := DirectProduct.finrank_blocks hp h l hl h1
    (fun a ha => (hq a).trans (h₀ a ha)) s (w j)
  rw [testsEquiv_rank] at hr
  simp only [DirectProduct.eigen, hq] at hd
  change _ + _ = finrank (ZMod p) (DirectProduct.eigen
    (SplitWeight.product h l s) (w j)) + _ at hr
  rw [hd] at hr
  simp only [shifted, SplitWeight.product, DirectProduct.e_prod, SplitWeight.action,
    DirectProduct.e_block l hl] at hr ⊢
  change _ + _ = finrank (ZMod p) (DirectProduct.eigen h (w j)) + _ at hc
  unfold DirectProduct.eigen at hc
  omega

end Blocks

namespace Base
variable {κ : Type} [Fintype κ] [LinearOrder κ] {p B : ℕ} [Fact p.Prime] (A : Base κ p B)

abbrev outputs : A.Out → (ZMod p)ˣ := Subtype.val

theorem datum_H (hp : 2 < p) (hs : A.Supported) (c : A.Out → ℕ) (Y : A.Tests)
    {m : κ → ℕ} (hm : A.h ≤ m) (a : A.Out) :
    (A.datum c Y).H m a =
      Module.finrank (ZMod p) (simultaneous (A.padded m) A.outputs
        (Blocks.testsEquiv A.g A.labels (A.added m) A.outputs Y) a) := by
  have he := Blocks.height_repeat A.g A.labels (A.added m) A.outputs Y hp hs.1
    ⟨A.unit, hs.2.1⟩ (A.outside hs) Subtype.val_injective a
  have hh : (fun i => shifted p (A.padded m) (A.labels i)) = m :=
    funext (A.padded_shifted hs hm)
  have he₀ : (A.datum c Y).e A.h a = Top.e p A.g a.val := by
    rw [A.datum_e hs c Y le_rfl, padded, SplitWeight.product, DirectProduct.e_prod]
    by_cases ha : a.val ∈ Set.range A.labels
    · obtain ⟨i,hi⟩ := ha
      rw [← hi, SplitWeight.action, DirectProduct.e_block A.labels hs.1]
      simp [added]
    · rw [SplitWeight.action, DirectProduct.e_block_other _ _ _ ha, add_zero]
  rw [Datum.H, A.datum_height hs, A.datum_M, A.datum_M, A.datum_e hs c Y hm, he₀,
    he, hh]
  rfl

end Base

#print axioms Blocks.height_repeat
#print axioms Base.datum_H

namespace Base
variable {κ : Type} [Fintype κ] [LinearOrder κ] {p B : ℕ} [Fact p.Prime] (A : Base κ p B)

/-- Groups realizing this marked quotient with the given exact kernel. -/
def fiber (n : ℕ) (m : κ → ℕ) (c : A.Out → ℕ) : Finset (Object n p) :=
  Endpoint.fiber (A.padded m) A.outputs c n

/-- The group interpretation of (1), (3) and (5) combined. The summands
on the left use only tests on the reduced group itself. -/
theorem sum_scalar (hp : 2 < p) (hs : A.Supported) {m : κ → ℕ} (hm : A.h ≤ m)
    {r : ℕ} (c : A.Out → ℕ) (hr : A.residual + (∑ a, c a) = r) :
    ∑ Y : A.Tests, (A.datum c Y).scalar m p =
      ∑ o ∈ A.fiber (r + (∑ i, m i) - 1) m c, weight _ p o := by
  have : Fact (Function.Injective A.outputs) := ⟨Subtype.val_injective⟩
  rw [fiber, Endpoint.fiber_mass (A.padded m) A.outputs c (A.padded_card hs hm c hr), mul_sum]
  apply Fintype.sum_equiv (Blocks.testsEquiv A.g A.labels (A.added m) A.outputs)
  intro Y
  rw [Datum.scalar, A.padded_weight hs c Y hm]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  rw [A.datum_H hp hs c Y hm, A.datum_e hs c Y hm, Blocks.testsEquiv_rank]
  rfl

theorem scalar_zero (hs : A.Supported) {m : κ → ℕ} (hm : ¬ A.h ≤ m)
    (c : A.Out → ℕ) (Y : A.Tests) : (A.datum c Y).scalar m p = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, A.h i ≤ m i from hm)
  rw [Datum.scalar, Datum.automorphismWeight, A.datum_height hs]
  have hz : (∏ j, repeated p (m j) (A.h j) ((A.datum c Y).t j + (A.datum c Y).z j)) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [repeated,hi])
  rw [hz,mul_zero,zero_mul]

omit [LinearOrder κ] in
theorem labels_mem_tuples (hs : A.Supported) {m : κ → ℕ} (hm : A.h ≤ m)
    {n : ℕ} {c : A.Out → ℕ} {o : Object n p} (ho : o ∈ A.fiber n m c) :
    A.labels ∈ Ordered.tuples n m p o := by
  have he : multiplicity n p o = shifted p (A.padded m) :=
    funext fun a => Endpoint.multiplicity_of_mem_fiber ho a
  rw [Ordered.mem_tuples, he]
  exact ⟨hs.1, A.padded_shifted hs hm, A.padded_shifted_outside hs m⟩

end Base

#print axioms Base.sum_scalar

section FiberPartition

variable {κ : Type} [Fintype κ] {p r B : ℕ} [Fact p.Prime]

/-- The pair formed by a reduced marked group with labels and a kernel
multiplicity vector, before summing over central test subspaces. -/
abbrev QuotientIndex (κ : Type) (p r B : ℕ) :=
  Σ A : Base κ p B, A.Out → Fin (r+1)

def c (x : QuotientIndex κ p r B) (a : x.1.Out) : ℕ := (x.2 a).val

def mark (x : QuotientIndex κ p r B) (Y : x.1.Tests) : Index κ p r B :=
  ⟨x.1,x.2,Y⟩

def quotients (κ : Type) [Fintype κ] (p r B : ℕ) [Fact p.Prime] :
    Finset (QuotientIndex κ p r B) :=
  let _ := Fintype.ofFinite (QuotientIndex κ p r B)
  univ.filter fun x => x.1.Supported ∧ x.1.residual + (∑ a, c x a) = r

def fitting (p r B : ℕ) [Fact p.Prime] (m : κ → ℕ) : Finset (QuotientIndex κ p r B) :=
  (quotients κ p r B).filter fun x => x.1.h ≤ m

@[simp] theorem mem_quotients {x : QuotientIndex κ p r B} :
    x ∈ quotients κ p r B ↔ x.1.Supported ∧ x.1.residual + (∑ a, c x a) = r := by
  simp [quotients]

@[simp] theorem mem_fitting {x : QuotientIndex κ p r B} {m : κ → ℕ} :
    x ∈ fitting p r B m ↔
      x.1.Supported ∧ x.1.residual + (∑ a, c x a) = r ∧ x.1.h ≤ m := by
  simp [fitting, and_assoc]

theorem mark_mem (x : QuotientIndex κ p r B) (Y : x.1.Tests) :
    mark x Y ∈ indices κ p r B ↔ x ∈ quotients κ p r B := by
  rw [mem_indices,mem_quotients]
  simp only [mark, Valid, Base.Supported, c, and_assoc]
  congr! 15

theorem sum_indices (F : Index κ p r B → ℚ) :
    (∑ z ∈ indices κ p r B, F z) =
      ∑ x ∈ quotients κ p r B, ∑ Y : x.1.Tests, F (mark x Y) := by
  symm
  let S := (quotients κ p r B).sigma fun x => (univ : Finset x.1.Tests)
  trans ∑ z ∈ S, F (mark z.1 z.2)
  · unfold S
    rw [sum_sigma]
  refine sum_bij (fun z _ => mark z.1 z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun z hz => (mark_mem _ _).mpr (mem_sigma.mp hz).1
  · intro x _ y _ h
    exact congrArg (fun z : Index κ p r B =>
      (⟨⟨z.1,z.2.1⟩,z.2.2⟩ : Σ t : QuotientIndex κ p r B, t.1.Tests)) h
  · rintro ⟨A,d,Y⟩ hz
    exact ⟨⟨⟨A,d⟩,Y⟩, mem_sigma.mpr ⟨(mark_mem ⟨A,d⟩ Y).mp hz,mem_univ _⟩,rfl⟩

theorem sum_fitting (m : κ → ℕ) (F : Index κ p r B → ℚ)
    (hz : ∀ x ∈ quotients κ p r B, ¬ x.1.h ≤ m → ∀ Y, F (mark x Y) = 0) :
    (∑ z ∈ indices κ p r B, F z) =
      ∑ x ∈ fitting p r B m, ∑ Y : x.1.Tests, F (mark x Y) := by
  rw [sum_indices F, fitting, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  split
  · rfl
  · exact sum_eq_zero fun Y _ => hz x hx ‹_› Y

/-- Structural uniqueness of the quotient, the split summands and
the visible exact kernel for each ordered group. -/
def Partition (p r B : ℕ) [Fact p.Prime] (m : κ → ℕ) : Prop :=
  ∀ o : Object (r + (∑ i, m i) - 1) p, ∀ l ∈ Ordered.tuples _ m p o,
    ∃! x : QuotientIndex κ p r B, x ∈ fitting p r B m ∧
      x.1.labels = l ∧ o ∈ x.1.fiber (r + (∑ i, m i) - 1) m (c x)

theorem sum_partition (m : κ → ℕ) (h : Partition p r B m) :
    (∑ x ∈ fitting p r B m,
      ∑ o ∈ x.1.fiber (r + (∑ i, m i) - 1) m (c x), weight _ p o) =
    Ordered.mass (r + (∑ i, m i) - 1) m p := by
  let n := r + (∑ i, m i) - 1
  let src := (fitting p r B m).sigma fun x => x.1.fiber n m (c x)
  let tgt := (objects n p).sigma (Ordered.tuples n m p)
  let f (z : Σ _ : QuotientIndex κ p r B, Object n p) :
      Σ _ : Object n p, κ → (ZMod p)ˣ := ⟨z.2,z.1.1.labels⟩
  trans ∑ z ∈ src, weight n p z.2
  · unfold src
    rw [sum_sigma]
  trans ∑ z ∈ tgt, weight n p z.1
  · refine sum_bij (fun z _ => f z) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x,o⟩ hz
      obtain ⟨hx,ho⟩ := mem_sigma.mp hz
      obtain ⟨hs,_,hm⟩ := mem_fitting.mp hx
      exact mem_sigma.mpr ⟨mem_objects _, x.1.labels_mem_tuples hs hm ho⟩
    · rintro ⟨x,o⟩ hx ⟨y,o'⟩ hy he
      simp only [f,Sigma.mk.injEq,heq_eq_eq] at he
      obtain ⟨rfl,hl⟩ := he
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sigma.mp hy
      obtain ⟨hs,_,hm⟩ := mem_fitting.mp h₁
      have hxy := (h o _ (x.1.labels_mem_tuples hs hm h₂)).unique
        ⟨h₁,rfl,h₂⟩ ⟨h₃,hl.symm,h₄⟩
      change x = y at hxy
      subst y
      rfl
    · rintro ⟨o,l⟩ hz
      obtain ⟨x,⟨hx,hl,ho⟩,_⟩ := h o l (mem_sigma.mp hz).2
      exact ⟨⟨x,o⟩,mem_sigma.mpr ⟨hx,ho⟩,by simp [f,hl]⟩
  · unfold tgt
    rw [sum_sigma]
    rfl

variable [LinearOrder κ]

theorem total_eq_ordered (hp : 2 < p) (m : κ → ℕ) (h : Partition p r B m) :
    total r B m p = Ordered.mass (r + (∑ i, m i) - 1) m p := by
  unfold total
  rw [← sum_partition m h]
  refine (sum_fitting m _ ?_).trans ?_
  · intro x hx hm Y
    exact x.1.scalar_zero (mem_quotients.mp hx).1 hm _ Y
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨hs,hr,hm⟩ := mem_fitting.mp hx
    exact x.1.sum_scalar hp hs hm (c x) hr

end FiberPartition

#print axioms total_eq_ordered

theorem decomposition_of_partition
    (h : ∀ {p : ℕ} [Fact p.Prime], 2 < p → ∀ r (d : I → ℕ), (∀ i, 0 < d i) →
      Partition p r (cutoff r mult) d) : Decomposition := by
  intro r d hd
  have prime : ∀ᶠ p in onePrimes, Nat.Prime p :=
    eventually_iff.mpr ⟨1,one_pos,0,fun _ _ hp _ => hp⟩
  filter_upwards [prime, onePrimes_le (eventually_gt_atTop 2)] with p hp hp'
  let _ : Fact p.Prime := ⟨hp⟩
  exact (total_eq_ordered hp' d (h hp' r d hd)).symm

#print axioms decomposition_of_partition

end Porc.CoreFormula
