module

public import Mathlib.Analysis.Polynomial.Basic

set_option autoImplicit false
public section

open Filter Polynomial

namespace Higman

/-- A smaller degree forces the ratio to tend to zero. This is impossible
if it reaches at least one at arbitrarily large natural arguments. -/
private theorem natDegree_le_of_unbounded_eval (P Q : ℚ[X])
    (h : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ 0 < P.eval (q : ℚ) ∧ P.eval (q : ℚ) ≤ Q.eval (q : ℚ)) :
    P.natDegree ≤ Q.natDegree := by
  by_contra! hlt
  have ht := Q.div_tendsto_atTop_zero_of_degree_lt P (degree_lt_degree hlt)
  have he := (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨q, hq, hp, hle⟩ := h N
  exact (hN q hq).not_ge ((one_le_div hp).mpr hle)

/-- Power bounds on an arbitrary unbounded sample constrain both ends of
the possible degree range. The multiplier is uniform across the sample. -/
theorem degree_window (P : ℚ[X]) (a b : ℕ) (c : ℚ)
    (h : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧
      (q : ℚ) ^ a ≤ P.eval (q : ℚ) ∧ P.eval (q : ℚ) ≤ c * (q : ℚ) ^ b) :
    P ≠ 0 ∧ a ≤ P.natDegree ∧ P.natDegree ≤ b := by
  have samples (N : ℕ) : ∃ q : ℕ, N ≤ q ∧ 0 < (q : ℚ) ^ a ∧
      (q : ℚ) ^ a ≤ P.eval (q : ℚ) ∧ P.eval (q : ℚ) ≤ c * (q : ℚ) ^ b := by
    obtain ⟨q, hq, hb⟩ := h (max N 1)
    obtain ⟨hn, hp⟩ := max_le_iff.mp hq
    exact ⟨q, hn, pow_pos (Nat.cast_pos.mpr hp) _, hb⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, _, hp, hl, _⟩ := samples 0
    intro hz
    simpa [hz] using hp.trans_le hl
  · rw [← natDegree_X_pow (R := ℚ) a]
    apply natDegree_le_of_unbounded_eval
    intro N
    obtain ⟨q, hq, hp, hl, _⟩ := samples N
    exact ⟨q, hq, by simpa using hp, by simpa using hl⟩
  · refine le_trans (natDegree_le_of_unbounded_eval P (C c * X ^ b) ?_)
      (natDegree_C_mul_X_pow_le c b)
    intro N
    obtain ⟨q, hq, hp, hl, hu⟩ := samples N
    exact ⟨q, hq, hp.trans_le hl, by simpa using hu⟩

/-- Two partial polynomial formulas coincide if they agree at arbitrarily
large natural arguments in their common domain. -/
theorem eq_of_unbounded_eval (P Q : ℚ[X])
    (h : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ P.eval (q : ℚ) = Q.eval (q : ℚ)) :
    P = Q := by
  by_contra hne
  have he := tendsto_natCast_atTop_atTop.eventually
    ((P - Q).eventually_atTop_not_isRoot (sub_ne_zero.mpr hne))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨q, hq, heq⟩ := h N
  apply hN q hq
  rw [IsRoot.def, eval_sub, heq, sub_self]

end Higman

#print axioms Higman.degree_window
#print axioms Higman.eq_of_unbounded_eval
