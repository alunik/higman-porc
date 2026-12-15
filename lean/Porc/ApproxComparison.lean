import Porc.ApproxPeak
import Porc.ApproxPeriod

/-! Comparison of the leading count exponent with a cubic error profile. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter

/-- Moving from the centre to the maximum adds an affine function of m. -/
private theorem peak_profile : Profile 0 (fun n => (peak n (n/3+1) : ℝ)) := by
  intro a ha
  refine ⟨-((a:ℤ)+1), ((a:ℝ)+2)*(a+1)/2-3, Eventually.of_forall ?_⟩
  intro m
  simp only [zero_add, show (3*m+a)/3 = m by omega]
  have hs := peak_step (by omega : m ≤ 3*m+a)
  rw [peak_center ha] at hs
  have hr := congrArg (fun z : ℤ => (z:ℝ)) hs
  push_cast at hr ⊢
  linear_combination hr / 2

theorem peak_comparison {J : ℕ} {u : ℕ → ℝ} (h : Cubics J u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(peak n (n/3+1) : ℝ) - u n - 2*(J:ℝ)*n^2/9| ≤ C*n := by
  obtain ⟨b,c,hu⟩ := h
  obtain ⟨d,e,hp⟩ := (profile_cubics peak_profile).1
  let F := fun r => |d r - b r| + |e r - c r|
  have hF (r) : 0 ≤ F r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let C := F 0 + F 1 + F 2
  refine ⟨C, add_nonneg (add_nonneg (hF 0) (hF 1)) (hF 2), ?_⟩
  filter_upwards [hu, hp, eventually_ge_atTop 1] with n hn hpeak h₁
  let r := n%3
  have hC : F r ≤ C := by
    unfold C
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by unfold r; omega
    rcases hr with h | h | h <;> rw [h] <;> linarith only [hF 0, hF 1, hF 2]
  have hreal : (1:ℝ) ≤ n := by exact_mod_cast h₁
  rw [hn, hpeak]
  calc
    _ = |(d r - b r)*(n:ℝ) + (e r - c r)| := by
      congr 1
      unfold r
      push_cast
      ring
    _ ≤ |(d r - b r)*(n:ℝ)| + |e r - c r| := abs_add_le _ _
    _ ≤ F r * n := by
      unfold F
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n), add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) hreal)
    _ ≤ C * n := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)

#print axioms peak_comparison
end Porc.Approx
