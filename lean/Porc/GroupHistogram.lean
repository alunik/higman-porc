import Porc.GroupCount
import Porc.Histogram
import Porc.TopBound

/-!
The shifted split multiplicities and masses on the actual group pairs.

For a prime p and a group G of order p^n with distinguished automorphism g,
the label a ranges over the units of ZMod p. Its multiplicity is the dimension
of the equivariant character space, with one extra copy of the unit label.
All classes and automorphism orders refer to marked groups.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.GroupHistogram
open Filter Finset GroupCount

section Characters

variable {G H : Type*} [Group G] [Group H]

/-- The a-eigenspace on additive characters under pullback by g. -/
def charSpace (p : ℕ) (g : MulAut G) (a : (ZMod p)ˣ) :
    Submodule (ZMod p) (G → ZMod p) where
  carrier := {χ | Top.IsChar p g a χ}
  zero_mem' := by
    constructor <;> intros <;> simp
  add_mem' := by
    intro χ ψ hχ hψ
    change Top.IsChar p g a χ at hχ
    change Top.IsChar p g a ψ at hψ
    constructor
    · intro x y
      simp only [Pi.add_apply, hχ.mul, hψ.mul]
      abel
    · intro x
      simp only [Pi.add_apply, hχ.scalar, hψ.scalar, mul_add]
  smul_mem' := by
    intro c χ hχ
    change Top.IsChar p g a χ at hχ
    constructor
    · intro x y
      simp only [Pi.smul_apply, smul_eq_mul, hχ.mul, mul_add]
    · intro x
      simp only [Pi.smul_apply, smul_eq_mul, hχ.scalar]
      exact mul_left_comm _ _ _

theorem finrank_charSpace (p : ℕ) [Fact p.Prime] [Finite G] (g : MulAut G)
    (a : (ZMod p)ˣ) :
    Module.finrank (ZMod p) (charSpace p g a) = Top.e p g a := by
  have h : Nat.card (charSpace p g a) = p ^ Top.e p g a := Top.card_char p g a
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt h

/-- The shift attaches just one extra copy to the unit eigenvalue. -/
def shifted (p : ℕ) (g : MulAut G) (a : (ZMod p)ˣ) : ℕ :=
  Top.e p g a + if a = 1 then 1 else 0

theorem shifted_eq_finrank (p : ℕ) [Fact p.Prime] [Finite G] (g : MulAut G)
    (a : (ZMod p)ˣ) :
    shifted p g a = Module.finrank (ZMod p) (charSpace p g a) +
      if a = 1 then 1 else 0 := by
  rw [finrank_charSpace, shifted]

theorem shifted_of_equiv (p : ℕ) [Fact p.Prime] (g : MulAut G) (g' : MulAut H)
    (f : G ≃* H) (hf : ∀ x, f (g x) = g' (f x)) (a : (ZMod p)ˣ) :
    shifted p g a = shifted p g' a := by
  have hk : f.toMonoidHom.ker ≤ Top.D p g := by
    intro x hx
    have h : x = 1 := f.injective ((MonoidHom.mem_ker.mp hx).trans f.map_one.symm)
    rw [h]
    exact Subgroup.one_mem _
  unfold shifted
  rw [Top.e_eq a (f := f.toMonoidHom) f.surjective hf hk]

theorem sum_shifted_le (p : ℕ) [Fact p.Prime] (g : MulAut G) {n : ℕ}
    (hG : Nat.card G = p ^ n) :
    ∑ a, shifted p g a ≤ n + 1 := by
  simp only [shifted, sum_add_distrib]
  have h : (∑ a : (ZMod p)ˣ, if a = 1 then 1 else 0 : ℕ) = 1 := by simp
  rw [h]
  exact Nat.add_le_add_right (Top.sum_e_le p g hG) 1

end Characters

section Pairs

variable {X : Type*}

/-- Obtain the actual multiplicative automorphism from the fixed-pair condition. -/
def automorphism (z : FixedPairs X) : @MulAut X z.val.2.toMul :=
  isoOfRelabel z.val.2 z.val.2 z.val.1 z.property

def pairShifted (p : ℕ) (z : FixedPairs X) (a : (ZMod p)ˣ) : ℕ :=
  @shifted X z.val.2 p (automorphism z) a

theorem pairShifted_invariant (p : ℕ) [Fact p.Prime] {z z' : FixedPairs X}
    (f : PairIso z z') (a : (ZMod p)ˣ) :
    pairShifted p z a = pairShifted p z' a := by
  apply @shifted_of_equiv X X z.val.2 z'.val.2 p _ (automorphism z) (automorphism z') f.val
  intro x
  exact DFunLike.congr_fun f.property x

/-- A point of the finite family of isomorphism classes in dimension n. -/
abbrev Object (n p : ℕ) := PairClasses (Fin (p ^ n))

/-- All marked isomorphism classes, with no restriction on the group. -/
def objects (n p : ℕ) : Finset (Object n p) :=
  let _ : Fintype (Object n p) := Fintype.ofFinite _
  univ

@[simp] theorem mem_objects {n p : ℕ} (o : Object n p) : o ∈ objects n p := by
  simp [objects]

/-- On primes the label set consists of every nonzero scalar. -/
def labels (p : ℕ) : Finset (ZMod p)ˣ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    univ
  else ∅

theorem labels_eq_univ (p : ℕ) [Fact p.Prime] : labels p = univ := by
  rw [labels, dite_eq_left (Fact.out : p.Prime)]

theorem labels_card (p : ℕ) [Fact p.Prime] : (labels p).card + 1 = p := by
  rw [labels_eq_univ, card_univ, ZMod.card_units, Nat.sub_add_cancel]
  exact (Fact.out : p.Prime).one_le

def multiplicity (n p : ℕ) (o : Object n p) : (ZMod p)ˣ → ℕ :=
  pairShifted p o.out

theorem multiplicity_mk (n p : ℕ) [Fact p.Prime] (z : FixedPairs (Fin (p ^ n)))
    (a : (ZMod p)ˣ) :
    multiplicity n p (Quotient.mk _ z) a = pairShifted p z a := by
  let o : Object n p := Quotient.mk _ z
  have h : MulAction.orbitRel (Equiv.Perm (Fin (p ^ n))) (FixedPairs (Fin (p ^ n)))
      z o.out := Quotient.exact (Quotient.out_eq o).symm
  obtain ⟨f⟩ := (pair_orbit_iff z o.out).mp h
  exact pairShifted_invariant p f a

/-- Read a multiplicity from any labelled representative using its actual
character dimension. -/
theorem multiplicity_mk_eq_finrank (n p : ℕ) [Fact p.Prime]
    (z : FixedPairs (Fin (p ^ n))) (a : (ZMod p)ˣ) :
    multiplicity n p (Quotient.mk _ z) a =
      Module.finrank (ZMod p) (@charSpace _ z.val.2 p (automorphism z) a) +
        if a = 1 then 1 else 0 := by
  rw [multiplicity_mk]
  exact @shifted_eq_finrank _ z.val.2 p _ _ (automorphism z) a

theorem sum_multiplicity_le (n p : ℕ) [Fact p.Prime] (o : Object n p) :
    ∑ a ∈ labels p, multiplicity n p o a ≤ n + 1 := by
  rw [labels_eq_univ]
  exact @sum_shifted_le (Fin (p ^ n)) o.out.val.2 p _ (automorphism o.out) n
    (Nat.card_fin _)

/-- The automorphisms in this denominator commute with the marked automorphism. -/
def weight (n p : ℕ) (o : Object n p) : ℚ :=
  1 / Nat.card (PairIso o.out o.out)

theorem weight_pos (n p : ℕ) (o : Object n p) : 0 < weight n p o :=
  div_pos one_pos (by exact_mod_cast pairAut_card_pos o.out)

theorem weight_mk (n p : ℕ) (z : FixedPairs (Fin (p ^ n))) :
    weight n p (Quotient.mk _ z) = 1 / (Nat.card (PairIso z z) : ℚ) := by
  let o : Object n p := Quotient.mk _ z
  have h : MulAction.orbitRel (Equiv.Perm (Fin (p ^ n))) (FixedPairs (Fin (p ^ n)))
      z o.out := Quotient.exact (Quotient.out_eq o).symm
  have e : PairIso z z ≃ PairIso o.out o.out :=
    ((pairIsoEquiv z z).trans
      (MulAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv).trans
        (pairIsoEquiv o.out o.out).symm
  rw [Nat.card_congr e]
  rfl

theorem sum_weight (n p : ℕ) : ∑ o ∈ objects n p, weight n p o = counts n p :=
  pairMass_fin (p ^ n)

end Pairs

/-- Mixed moments of the ordered power sums on the split labels. -/
def mixed (n : ℕ) (js : List ℕ) : ℕ → ℚ :=
  Histogram.mixed (objects n) labels (multiplicity n) (weight n) js

/-- Insert one marked label having the specified shifted multiplicity r. -/
def marked (n : ℕ) (js : List ℕ) (r : ℕ) : ℕ → ℚ :=
  Histogram.marked (objects n) labels (multiplicity n) (weight n) js r

/-- Mass at a prescribed histogram of positive shifted multiplicities. -/
def mass {n : ℕ} (v : Histogram.Shape n) : ℕ → ℚ :=
  Histogram.mass (objects n) labels (multiplicity n) (weight n) v

/-- The value at one marked group of the product in a mixed moment. -/
def powerWeight (n p : ℕ) (o : Object n p) (js : List ℕ) : ℚ :=
  (js.map fun j => ∑ a ∈ labels p, (p : ℚ) ^ (j * multiplicity n p o a)).prod

theorem mixed_eq (n p : ℕ) (js : List ℕ) :
    mixed n js p = ∑ o ∈ objects n p, weight n p o * powerWeight n p o js := rfl

theorem marked_eq (n p : ℕ) (js : List ℕ) (r : ℕ) :
    marked n js r p = ∑ o ∈ objects n p,
      ∑ _a ∈ (labels p).filter (fun a => multiplicity n p o a = r),
        weight n p o * powerWeight n p o js := rfl

theorem marked_fiber (n p : ℕ) (js : List ℕ) (r : ℕ) :
    marked n js r p = ∑ o ∈ objects n p,
      (((labels p).filter fun a => multiplicity n p o a = r).card : ℚ) *
        (weight n p o * powerWeight n p o js) := by
  simp only [marked_eq, sum_const, nsmul_eq_mul]

@[simp] theorem mixed_nil (n : ℕ) : mixed n [] = counts n := by
  funext p
  simp only [mixed, Histogram.mixed, List.map_nil, List.prod_nil, mul_one]
  exact sum_weight n p

theorem mass_eq {n p : ℕ} [Fact p.Prime] (v : Histogram.Shape n) :
    mass v p = ∑ o ∈ objects n p with ∀ i : Fin (n+1),
        ((labels p).filter fun a => multiplicity n p o a = i.val + 1).card = (v i).val,
      weight n p o := by
  unfold mass Histogram.mass
  apply sum_congr _ (fun _ _ => rfl)
  exact filter_congr fun o _ => Histogram.ofLabels_eq_iff (sum_multiplicity_le n p o) v

/-- The remaining step for applying the histogram inversion to groups. -/
def MarkStep : Prop :=
  ∀ js : List ℕ, (∃ᶠ n in atTop, Admissible (mixed n js)) →
    ∀ n r, r < n + 2 → Admissible (marked n js r)

/-- Specialize histogram recovery to actual groups, without any cardinality
or representation assumptions beyond the unweighted input and the marking step. -/
theorem recover_from_marks
    (init : ∃ᶠ n in atTop, Admissible (counts n)) (step : MarkStep) :
    ∀ n, ∀ v : Histogram.Shape n, Admissible (mass v) := by
  apply Histogram.recover_from_marks objects (fun _ => labels) multiplicity weight
  · intro n
    exact eventually_iff.mpr ⟨1, one_pos, 0, fun p _ hp _ => @labels_card p ⟨hp⟩⟩
  · intro n
    exact eventually_iff.mpr ⟨1, one_pos, 0, fun p _ hp _ o _ =>
      @sum_multiplicity_le n p ⟨hp⟩ o⟩
  · change ∃ᶠ n in atTop, Admissible (mixed n [])
    simpa only [mixed_nil] using init
  · exact step

#print axioms finrank_charSpace
#print axioms multiplicity_mk_eq_finrank
#print axioms weight_mk
#print axioms sum_multiplicity_le
#print axioms mass_eq
#print axioms mixed_nil
#print axioms recover_from_marks

end Porc.GroupHistogram
