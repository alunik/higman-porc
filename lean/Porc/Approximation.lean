import Porc.ApproxTheorem
import Porc.ApproxAll
import Porc.ApproxCancel
import Porc.ApproxLeading
import Porc.ApproxComparison

/-!
# Polynomial approximation of the number of finite p-groups

Theorem 25 and the comparison with the leading term from Section 14 of
Nilradical, Counting groups of prime-power order. The cutoff need not be
effective. The modulus, polynomial and constant can vary with the requested
precision. No attainment of the infimum is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Polynomial OMA.S_higman_porc_conjecture

/-- The joint choice of the polynomial and the progression in ordinary quantifiers. -/
theorem mem_errors_iff (n : ℕ) (t : ℝ) :
    t ∈ Errors n ↔
      ∃ P : ℚ[X], ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, 0 < M ∧ ∃ B : ℕ,
        ∀ p ≥ B, p.Prime → p ≡ 1 [MOD M] →
          |(groupCount (p^n) : ℝ) - ((P.eval (p:ℚ) : ℚ) : ℝ)| ≤ C * (p:ℝ)^t := by
  simp only [Errors, Set.mem_ofPred_eq, Porc.eventually_iff, counts, Rat.cast_natCast]

/-- Theorem 25 in terms of the joint optimum, with each eventual polynomial written out. -/
theorem theorem25 :
    (∀ᶠ n : ℕ in atTop, (Errors n).Nonempty ∧ IsGLB (Errors n) (E n)) ∧
    (∃ J : ℕ, 0 < J ∧ ∃ b c : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
      E n = 2*(n:ℝ)^3/27 - (2*(J:ℝ)+4)*(n:ℝ)^2/9 + b (n%3)*(n:ℝ) + c (n%3)) ∧
    IsLeast {k : ℕ | 0 < k ∧ ∃ P : ℕ → ℝ[X], ∀ᶠ n : ℕ in atTop,
      E n = (P (n % k)).eval (n : ℝ)} 3 :=
  approximation

/-- A two-sided estimate for each sufficiently large n, valid at all sufficiently
large primes. We use integer exponents and rational absolute values here. -/
theorem leading_term :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℚ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      |counts n p - (p : ℚ) ^ (peak n (n/3+1))| ≤
        C * (p : ℚ) ^ (peak n (n/3+1) - 1) := by
  apply all_classes (J := 0)
  intro a ha
  simp only [zero_add]
  filter_upwards [all_estimate a ha, eventually_ge_atTop 3] with m he hm
  obtain ⟨K,hK⟩ := he
  let n := 3*m+a
  have hdiv : (3*m+a)/3 = m := by omega
  rw [hdiv]
  refine ⟨|K| + (8*(n:ℚ)+4), by positivity, ?_⟩
  filter_upwards [hK,eventually_ge_atTop 3] with p h hp
  intro hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  specialize h hp'
  rw [zero_contribution _ _ hp (zero_value p hp)] at h
  have bound : Shift.H a m ≤ peak (3*m+a) (m+1) - 1 := by
    rw [← peak_center (m := m) ha]
    exact peak_gap ha hm (by omega) (by omega)
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (h.trans ?_) (leading_sum ha hm hp))
  exact mul_le_mul (le_abs_self K)
    (zpow_le_zpow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) bound)
    (by positivity) (abs_nonneg _)

/-- The same J occurs in the error exponent and the quadratic saving. -/
theorem leading_comparison :
    ∃ J : ℕ, 0 < J ∧ FirstLayer J ∧ Cubics J E ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(peak n (n/3+1) : ℝ) - E n - 2*(J:ℝ)*n^2/9| ≤ C*n := by
  obtain ⟨J,hJ,hf,hp,_⟩ := error_profile
  have h := (profile_cubics hp).1
  exact ⟨J,hJ,hf,h,peak_comparison h⟩

#print axioms mem_errors_iff
#print axioms theorem25
#print axioms leading_term
#print axioms leading_comparison
end Porc.Approx
