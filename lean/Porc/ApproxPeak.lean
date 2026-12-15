import Porc.ApproxDefs

/-! The unique maximum of the dimension exponent at cutoff zero. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open SingleMark

def peak (n b : ℕ) : ℤ := kernelExp (n+1-b) b

private theorem peak_eq {n b : ℕ} (hb : b ≤ n+1) :
    peak n b = (b:ℤ)*Shift.B ((n:ℤ)-b) - (b:ℤ)^2 - ((n:ℤ)-b)^2 := by
  unfold peak kernelExp
  rw [show D (n+1-b) = (n:ℤ)-b by unfold D; omega]
  rfl

theorem peak_step {n b : ℕ} (hb : b ≤ n) :
    2 * (peak n (b+1) - peak n b) =
      ((n:ℤ)-b+2)*((n:ℤ)+1-3*b) - 6 := by
  rw [peak_eq (by omega : b+1 ≤ n+1), peak_eq (by omega : b ≤ n+1)]
  push_cast
  linear_combination ((b:ℤ)+1) * Shift.twice_B ((n:ℤ)-(b+1)) -
    (b:ℤ) * Shift.twice_B ((n:ℤ)-b)

private theorem chain_lt {f : ℕ → ℤ} {i j : ℕ} (h : i < j)
    (hf : ∀ k, i ≤ k → k < j → f k < f (k+1)) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := hf j (by omega) (by omega)
    by_cases he : i = j
    · rwa [he]
    exact lt_trans (ih (by omega) (fun k hk hk' => hf k hk (by omega))) hs

theorem peak_gap {a m : ℕ} (ha : a ≤ 2) (hm : 3 ≤ m) {b : ℕ}
    (hb : b ≤ 3*m+a) (hne : b ≠ m+1) :
    peak (3*m+a) b ≤ peak (3*m+a) (m+1) - 1 := by
  let n := 3*m+a
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : peak n b < peak n (m+1) := by
      apply chain_lt h
      intro k _ hk
      have hs := peak_step (by unfold n; omega : k ≤ n)
      have hp := mul_le_mul (show (8:ℤ) ≤ (n:ℤ)-k+2 by unfold n; omega)
        (show (1:ℤ) ≤ (n:ℤ)+1-3*k by unfold n; omega)
        (by decide) (by unfold n; omega)
      omega
    exact Int.le_sub_one_of_lt hh
  · have hh : -peak n (m+1) < -peak n b := by
      apply chain_lt (f := fun k => -peak n k) h
      intro k hk hk'
      have hs := peak_step (by unfold n; omega : k ≤ n)
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (show (0:ℤ) ≤ (n:ℤ)-k+2 by unfold n; omega)
        (show (n:ℤ)+1-3*k ≤ 0 by unfold n; omega)
      omega
    exact Int.le_sub_one_of_lt (neg_lt_neg_iff.mp hh)

theorem peak_center {a m : ℕ} (ha : a ≤ 2) :
    peak (3*m+a) m = Shift.H a m := by
  rw [peak_eq (by omega : m ≤ 3*m+a+1)]
  push_cast
  unfold Shift.H
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination (m:ℤ) * Shift.twice_B (3*(m:ℤ)+a-m) - (m:ℤ) * Shift.twice_B a

#print axioms peak_gap
#print axioms peak_center
end Porc.Approx
