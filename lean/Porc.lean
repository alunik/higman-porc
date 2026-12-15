import Porc.MatrixJoin
import Porc.ProfileCover
import Porc.SmallEncode

/-! Higman's PORC conjecture for the number of isomorphism classes
of groups of order p^n. The proof works with actual finite groups
and gives failure of rationality on every progression 1 mod M,
for every sufficiently large n. -/
set_option autoImplicit false

namespace Porc
open Profiles

theorem small_range : Profiles.SmallRange := by
  intro p n a d w b u hp hnp hn h ho hu hs hr S hf
  exact SmallEncode.small (fun i : S => Carrier i.val) (fun i => mark i.val)
    hnp hn h ho hu hs hr (fun _ => Nat.card_fin _)
    (fun i => (hf i.val i.property).1) (fun i => (hf i.val i.property).2.1)
    (fun i => (hf i.val i.property).2.2.2) (separate S)

theorem excluded_tail : Excluded.TailInput := Profiles.tail_of_small small_range

theorem eventual_failure : EventualFailure := failure_of_tail excluded_tail

theorem finitely_many_PORC : {n | PolynomialOnResidues n}.Finite := eventual_failure.finite

theorem disproof : ¬ Conjecture := eventual_failure.disproof

end Porc

namespace OMA.S_higman_porc_conjecture

/-- The direct negation of the supplied open problem. -/
theorem not_main : ¬ (∀ n : ℕ,
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)) :=
  Porc.disproof

end OMA.S_higman_porc_conjecture

#print axioms Porc.single_count
#print axioms Porc.simultaneous_count
#print axioms Porc.Measurement.not_admissible
#print axioms Porc.excluded_tail
#print axioms Porc.eventual_failure
#print axioms Porc.finitely_many_PORC
#print axioms Porc.disproof
#print axioms OMA.S_higman_porc_conjecture.not_main
#check Porc.eventual_failure
#check Porc.finitely_many_PORC
#check Porc.disproof
#check OMA.S_higman_porc_conjecture.not_main
