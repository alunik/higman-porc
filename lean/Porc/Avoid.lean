import Porc.Admissible
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

/-! Inclusion-exclusion for a fixed finite list of conditions on a varying finite type. -/

set_option autoImplicit false

namespace Porc

/-- If every intersection of bad conditions has admissible cardinality, then so
does the set of points avoiding all of them. Finiteness is needed only at primes. -/
theorem admissible_avoid {ι : Type} [Fintype ι] (A : ℕ → Type)
    (bad : ∀ p, ι → A p → Prop) (hf : ∀ p, p.Prime → Finite (A p))
    (h : ∀ S : Finset ι, Admissible (fun p =>
      (Nat.card {v : A p // ∀ i ∈ S, bad p i v} : ℚ))) :
    Admissible (fun p => (Nat.card {v : A p // ∀ i, ¬ bad p i v} : ℚ)) := by
  classical
  have hsum : Admissible (fun p => ∑ S ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℚ) ^ S.card * (Nat.card {v : A p // ∀ i ∈ S, bad p i v} : ℚ)) :=
    Admissible.sum _ (fun S _ => (Admissible.const ((-1 : ℚ) ^ S.card)).mul (h S))
  apply hsum.congr
  refine eventually_iff.mpr ⟨1, by decide, 0, ?_⟩
  intro p _ hp _
  have := hf p hp
  let : Fintype (A p) := Fintype.ofFinite _
  let B : ι → Finset (A p) := fun i => Finset.univ.filter (bad p i)
  have hB (S : Finset ι) :
      Nat.card {v : A p // ∀ i ∈ S, bad p i v} = (S.inf B).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun v => by simp [Finset.mem_inf, B])
  have hgood : Nat.card {v : A p // ∀ i, ¬ bad p i v} =
      ((Finset.univ : Finset ι).inf fun i => (B i)ᶜ).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun v => by simp [Finset.mem_inf, B])
  simp only [hB, hgood]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ)
      (Finset.inclusion_exclusion_card_inf_compl Finset.univ B).symm

#print axioms Porc.admissible_avoid

end Porc
