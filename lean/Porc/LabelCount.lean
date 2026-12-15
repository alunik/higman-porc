import Porc.Weights
import Porc.Avoid
import Porc.Monomial

/-!
Counting the ratio assignments of Section 7. Each forbidden equality
is a single equation with an integral exponent vector. The alphabet is
fixed independently of the prime.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Weights

open Filter

/-- Ordered tuples of units whose monomials through degree six are distinct.
There is no free scalar parameter in this count. -/
def labelCount (ι : Type) (p : ℕ) : ℚ :=
  Nat.card {v : ι → (ZMod p)ˣ // SeparatesSix v}

/-- Equivalently one can count product tables with the constant slot fixed. -/
theorem labelCount.normalized (ι : Type) (p : ℕ) :
    labelCount ι p =
      (Nat.card {L : Slot ι → (ZMod p)ˣ // ExactTable L ∧ L base = 1} : ℚ) := by
  unfold labelCount
  rw [Nat.card_congr (normalizedEquiv ι (ZMod p)ˣ)]

theorem labelCount.positive_large_prime (ι : Type) [Finite ι] :
    ∃ B : ℕ, ∀ p > B, p.Prime → 0 < labelCount ι p := by
  obtain ⟨B, hB⟩ := exists_normalized_large_prime ι
  refine ⟨B, ?_⟩
  intro p hbp hp
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L, hL⟩ := hB p hbp hp
  rw [labelCount.normalized, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨⟨L, hL⟩, inferInstance⟩

theorem labelCount.eventually_nonzero (ι : Type) [Finite ι] :
    ∀ᶠ p in onePrimes, labelCount ι p ≠ 0 := by
  obtain ⟨B, hB⟩ := labelCount.positive_large_prime ι
  exact eventually_iff.mpr ⟨1, Nat.zero_lt_one, B + 1,
    fun p hp pp _ => (hB p hp pp).ne'⟩

namespace Collisions

abbrev Word (ι : Type) := {w : Multiset ι // w.card ≤ 6}

instance wordFinite (ι : Type) [Finite ι] : Finite (Word ι) := by
  let combine : Slot ι × Slot ι → Word ι := fun p =>
    ⟨p.1.val + p.2.val, by
      rw [Multiset.card_add]
      exact Nat.add_le_add p.1.property p.2.property⟩
  apply Finite.of_surjective combine
  rintro ⟨w, hw⟩
  obtain ⟨a, b, hab⟩ := split_six w hw
  exact ⟨(a, b), Subtype.ext hab⟩

/-- The forbidden pairs are ordered. Repetition of an event causes no
problem for the covering argument. -/
abbrev Event (ι : Type) := {e : Word ι × Word ι // e.1 ≠ e.2}

variable {ι : Type} {G : Type*} [CommGroup G]

def occurs (c : Event ι) (v : ι → G) : Prop :=
  eval v c.val.1.val = eval v c.val.2.val

theorem avoids_iff (v : ι → G) :
    (∀ c : Event ι, ¬ occurs c v) ↔ SeparatesSix v := by
  constructor
  · intro h w t hw ht e
    by_contra hne
    exact h ⟨(⟨w, hw⟩, ⟨t, ht⟩), fun he => hne (congrArg Subtype.val he)⟩ e
  · intro h c e
    exact c.property (Subtype.ext (h _ _ c.val.1.property c.val.2.property e))

theorem avoid_count_eq (ι : Type) (p : ℕ) :
    (Nat.card {v : ι → (ZMod p)ˣ // ∀ c : Event ι, ¬ occurs c v} : ℚ) =
      labelCount ι p := by
  unfold labelCount
  exact congrArg (fun n : ℕ => (n : ℚ))
    (Nat.card_congr (Equiv.subtypeEquivRight (fun v : ι → (ZMod p)ˣ => avoids_iff v)))

section Exponents
variable [Fintype ι] [DecidableEq ι]

theorem eval_eq_prod (v : ι → G) (w : Multiset ι) :
    eval v w = ∏ i, v i ^ w.count i := by
  rw [eval, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi), pow_zero]

def exponent (c : Event ι) (i : ι) : ℤ :=
  (c.val.1.val.count i : ℤ) - (c.val.2.val.count i : ℤ)

theorem equation_iff (c : Event ι) (v : ι → G) :
    (∏ i, v i ^ exponent c i) = 1 ↔ occurs c v := by
  simp only [exponent, zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib,
    div_eq_one, occurs, eval_eq_prod]

theorem intersection_count_eq (S : Finset (Event ι)) (p : ℕ) :
    (Nat.card {v : ι → (ZMod p)ˣ //
        ∀ k : S, (∏ i, v i ^ exponent k.val i) = 1} : ℚ) =
      (Nat.card {v : ι → (ZMod p)ˣ // ∀ c ∈ S, occurs c v} : ℚ) := by
  apply congrArg (fun n : ℕ => (n : ℚ))
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  constructor
  · intro h c hc
    exact (equation_iff c v).mp (h ⟨c, hc⟩)
  · intro h c
    exact (equation_iff c.val v).mpr (h c.val c.property)

end Exponents
end Collisions

open Collisions in
theorem labelCount.of_intersections (ι : Type) [Finite ι]
    (h : ∀ S : Finset (Event ι), Admissible
      (fun p => (Nat.card {v : ι → (ZMod p)ˣ // ∀ c ∈ S, occurs c v} : ℚ))) :
    Admissible (labelCount ι) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Event ι)
  have hf (p : ℕ) (hp : p.Prime) : Finite (ι → (ZMod p)ˣ) := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    infer_instance
  apply (admissible_avoid (fun p => ι → (ZMod p)ˣ)
    (fun _ (c : Event ι) v => occurs c v) hf h).congr
  exact Eventually.of_forall (avoid_count_eq ι)

open Collisions in
/-- A fixed finite list of simultaneous monomial equalities controls every
intersection of the forbidden conditions. -/
theorem labelCount.admissible (ι : Type) [Finite ι] :
    Admissible (labelCount ι) := by
  classical
  let _ := Fintype.ofFinite ι
  apply labelCount.of_intersections
  intro S
  apply (Porc.Monomial.admissible (fun k : S => exponent k.val)).congr
  exact Eventually.of_forall (intersection_count_eq S)

#print axioms Porc.Weights.labelCount.admissible
#print axioms Porc.Weights.labelCount.eventually_nonzero
#print axioms Porc.Weights.Collisions.intersection_count_eq
#print axioms Porc.Weights.Collisions.avoid_count_eq

end Porc.Weights

