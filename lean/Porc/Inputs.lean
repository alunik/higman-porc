import Porc.Conditional
import Porc.Cutoff
import Porc.Excluded
import Porc.ModelTests

/-! Group-theoretic inputs to the reduction. The conclusions in this file
are implications. The analytic estimates and inversions are proved in Lean. -/
noncomputable section
namespace Porc.Inputs
open Filter Cutoff

/-- Finite identities for marked central extensions. The first indexes the
summands by the exact shifted multiplicity, the others truncate the defect. -/
def Single : Prop :=
  ∀ js : List ℕ, ∃ f : Family, f.Valid js ∧
    (∀ n r, r < n+2 → ∀ᶠ p in onePrimes,
      GroupHistogram.marked n js r p = f.atMark n p (n+1) r) ∧
    ∀ n K, ∀ᶠ p in onePrimes, Excluded.total n p K js = f.total n p K ∧
      Excluded.small n p K js = f.small n p K

theorem enumeration (hs : Single) (ht : Excluded.TailInput) : Extraction.Enumeration := by
  intro js
  obtain ⟨f,hv,hmarked,hcounts⟩ := hs js
  refine ⟨f.tables js, Family.bounded hv, Family.mark_identity hv hmarked,
    Family.estimate hv ?_⟩
  intro A
  obtain ⟨L,hL⟩ := Excluded.bound ht A js
  refine ⟨L, ?_⟩
  intro K hK
  obtain ⟨c,hc⟩ := hL K hK
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  filter_upwards [hn,hcounts n K] with p hp he
  rwa [← he.1, ← he.2]


theorem failure (hs : Single) (ht : Excluded.TailInput)
    (hm : MatrixIdentities) (hr : Surjections.RawClassification) : EventualFailure :=
  failure_of_enumeration (enumeration hs ht) hm (Surjections.classification_of_raw hr)

theorem disproof (hs : Single) (ht : Excluded.TailInput)
    (hm : MatrixIdentities) (hr : Surjections.RawClassification) : ¬ Conjecture :=
  (failure hs ht hm hr).disproof

#print axioms enumeration
#print axioms failure
#print axioms disproof
end Porc.Inputs
