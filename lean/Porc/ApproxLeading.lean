import Porc.ApproxPeak

/-! A quantitative leading-term estimate for the cutoff-zero sum. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Finset Euler

private theorem phi_deviation {p : ℕ} (hp : 3 ≤ p) (n : ℕ) :
    1 - Φ p n ≤ n * (p : ℚ)^(-1 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have ht := zpow_le_zpow_right₀ hq (show -((n : ℤ)+1) ≤ -1 by omega)
    have hu := mul_le_of_le_one_left (by positivity : 0 ≤ (p:ℚ)^(-((n : ℤ)+1)))
      (Φ_bounds hp n).2
    rw [Φ_succ, Nat.cast_succ]
    linarith only [ih, hu.trans ht]

private theorem phi_prod_lower {p : ℕ} (hp : 3 ≤ p) (b c : ℕ) :
    1/4 ≤ Φ p b * Φ p c := by
  have h := mul_le_mul (Φ_lower hp b) (Φ_lower hp c) (by norm_num) (Φ_pos hp b).le
  linarith only [h]

private theorem phi_main {p n b : ℕ} (hp : 3 ≤ p) (hb : b ≤ n) (e : ℤ) :
    |(p:ℚ)^e / (Φ p b * Φ p (n-b)) - (p:ℚ)^e| ≤ 4*n*(p:ℚ)^(e-1) := by
  have hq : (0 : ℚ) < p := by positivity
  have hd := mul_pos (Φ_pos hp b) (Φ_pos hp (n-b))
  have hu := mul_le_of_le_one_right (Φ_pos hp b).le (Φ_bounds hp (n-b)).2
  have hv : 1 - Φ p b * Φ p (n-b) ≤ (n:ℚ) * (p:ℚ)^(-1 : ℤ) := by
    have h := mul_nonneg (sub_nonneg.mpr (Φ_bounds hp b).2)
      (sub_nonneg.mpr (Φ_bounds hp (n-b)).2)
    have hc := phi_deviation hp (n-b)
    rw [Nat.cast_sub hb] at hc
    linarith only [h, hc, phi_deviation hp b]
  rw [abs_of_nonneg (sub_nonneg.mpr (le_div_iff₀ hd |>.mpr
    (mul_le_of_le_one_right (zpow_pos hq e).le (hu.trans (Φ_bounds hp b).2)))),
    sub_le_iff_le_add, div_le_iff₀ hd]
  have hx := mul_le_mul_of_nonneg_left hv (zpow_pos hq e).le
  rw [mul_left_comm, ← zpow_add₀ hq.ne', ← sub_eq_add_neg] at hx
  have hy := mul_le_mul_of_nonneg_left (phi_prod_lower hp b (n-b))
    (by positivity : 0 ≤ 4 * (n:ℚ) * (p:ℚ)^(e-1))
  linarith only [hx, hy]

private theorem leading_bound {p n k : ℕ} (hp : 3 ≤ p) (hk : k ≤ n)
    (P : ℕ → ℤ) (gap : ∀ b ≤ n, b ≠ k → P b ≤ P k - 1) :
    |(∑ b ∈ range (n+1), (p:ℚ)^(P b) / (Φ p b * Φ p (n-b))) - (p:ℚ)^(P k)| ≤
      (8*(n:ℚ)+4)*(p:ℚ)^(P k-1) := by
  let f := fun b => (p:ℚ)^(P b) / (Φ p b * Φ p (n-b))
  let I := (range (n+1)).erase k
  have hq : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hf : ∀ b ∈ I, |f b| ≤ 4*(p:ℚ)^(P k-1) := by
    intro b hb
    obtain ⟨hne, hr⟩ := mem_erase.mp hb
    have hgap := gap b (Nat.le_of_lt_succ (mem_range.mp hr)) hne
    have hd := mul_pos (Φ_pos hp b) (Φ_pos hp (n-b))
    unfold f
    rw [abs_of_pos (div_pos (by positivity) hd), div_le_iff₀ hd]
    have hx := mul_le_mul_of_nonneg_left (phi_prod_lower hp b (n-b))
      (by positivity : 0 ≤ 4 * (p:ℚ)^(P k-1))
    linarith only [hx, zpow_le_zpow_right₀ hq hgap]
  have hs : |∑ b ∈ I, f b| ≤ (I.card : ℚ) * (4*(p:ℚ)^(P k-1)) := by
    rw [← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul I _ _ hf)
  have hcard : I.card ≤ n+1 := card_erase_le.trans (card_range _).le
  have hcard' : (I.card : ℚ) ≤ n+1 := by exact_mod_cast hcard
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcard' (by positivity))
  change |(∑ b ∈ range (n+1), f b) - _| ≤ _
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.lt_succ_of_le hk)), add_sub_assoc]
  refine (abs_add_le _ _).trans ((add_le_add hs' (phi_main hp hk (P k))).trans ?_)
  exact le_of_eq (by ring)

/-- The maximal exponent contributes its monomial with coefficient one.
The other terms and the correction from the two Euler products all lose
at least one power of the prime. -/
theorem leading_sum {a m p : ℕ} (ha : a ≤ 2) (hm : 3 ≤ m) (hp : 3 ≤ p) :
    let n := 3*m+a
    |(∑ b ∈ Finset.range (n+1), (p : ℚ)^(peak n b) /
        (SingleMark.Φ p b * SingleMark.Φ p (n-b))) - (p:ℚ)^(peak n (m+1))| ≤
      (8*(n:ℚ)+4)*(p:ℚ)^(peak n (m+1)-1) := by
  intro n
  exact leading_bound (n := n) (k := m+1) hp (by unfold n; omega) (peak n)
    (fun _ hb hne => peak_gap ha hm hb hne)

#print axioms leading_sum
end Porc.Approx
