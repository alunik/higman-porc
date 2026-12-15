import Porc.ApproxDefs

/-! Stability under lower-order errors and finite Euler normalization. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter

private theorem transport_error {a b : ℕ → ℚ} {C e t : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ p in onePrimes, |(a p : ℝ) - b p| ≤ C * (p : ℝ) ^ e)
    (hb : Fits b t) : Fits a (max e t) := by
  obtain ⟨g,hg,D,hD,hb⟩ := hb
  refine ⟨g,hg,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,hb,onePrimes_le (eventually_ge_atTop 1)] with p ha hb hp
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  rw [add_mul]
  exact (abs_sub_le _ (b p : ℝ) _).trans (add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp'
      (le_max_left e t)) hC))
    (hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp'
      (le_max_right e t)) hD)))

private theorem perturb {a b : ℕ → ℚ} {C e γ : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ p in onePrimes, |(a p : ℝ) - b p| ≤ C * (p : ℝ) ^ e)
    (he : e < γ) (hb : Threshold b γ) : Threshold a γ := by
  constructor
  · intro t ht
    have h' : ∀ᶠ p in onePrimes, |(b p : ℝ) - a p| ≤ C * (p : ℝ) ^ e := by
      filter_upwards [h] with p hp
      rwa [abs_sub_comm]
    exact le_of_not_gt fun hlt =>
      (max_lt he hlt).not_ge (hb.1 _ (transport_error hC h' ht))
  · intro t ht
    simpa only [max_eq_right (he.trans ht).le] using transport_error hC h (hb.2 t ht)

private theorem scale_bounds (N : ℕ) (d : ℤ) {p : ℕ} (hp : 3 ≤ p) :
    (p : ℝ) ^ (d : ℝ) / 4 ≤ ((SingleMark.Φ p N ^ 2 * (p : ℚ)^d : ℚ) : ℝ) ∧
    ((SingleMark.Φ p N ^ 2 * (p : ℚ)^d : ℚ) : ℝ) ≤ (p : ℝ) ^ (d : ℝ) := by
  rw [Real.rpow_intCast]
  push_cast
  have hl : (1 : ℝ)/2 ≤ (SingleMark.Φ p N : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (Euler.Φ_lower hp N)
  have hu : (SingleMark.Φ p N : ℝ) ≤ 1 := by
    exact_mod_cast (Euler.Φ_bounds hp N).2
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpos := (zpow_pos hp' d).le
  constructor
  · rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hpos
    nlinarith
  · exact mul_le_of_le_one_left hpos (by nlinarith)

private theorem normalize {f g R w : ℕ → ℚ} {d t : ℝ}
    (hg : Admissible g) (hR : Admissible R) (hw : Admissible w)
    (hw' : ∀ p : ℕ, 3 ≤ p → (p : ℝ)^d / 4 ≤ (w p : ℝ) ∧ (w p : ℝ) ≤ (p : ℝ)^d) :
    Fits f t ↔ Fits (fun p => (f p - g p) * w p - R p) (t+d) := by
  constructor
  · rintro ⟨a,ha,C,hC,h⟩
    refine ⟨_,((ha.sub hg).mul hw).sub hR,C,hC,?_⟩
    filter_upwards [h,onePrimes_le (eventually_ge_atTop 3)] with p h hp
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    obtain ⟨hl,hu⟩ := hw' p hp
    have hw0 : 0 ≤ (w p : ℝ) := le_trans (by positivity) hl
    push_cast
    rw [sub_sub_sub_cancel_right, ← sub_mul, sub_sub_sub_cancel_right,
      abs_mul, abs_of_nonneg hw0, Real.rpow_add hp', ← mul_assoc]
    exact mul_le_mul h hu hw0 (by positivity)
  · rintro ⟨a,ha,C,hC,h⟩
    refine ⟨_,hg.add ((ha.add hR).div hw),4*C,by positivity,?_⟩
    filter_upwards [h,onePrimes_le (eventually_ge_atTop 3)] with p h hp
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hl := (hw' p hp).1
    have hw0 : 0 < (w p : ℝ) := lt_of_lt_of_le (by positivity) hl
    push_cast at h ⊢
    rw [Real.rpow_add hp'] at h
    apply le_of_mul_le_mul_right _ hw0
    rw [← abs_of_pos hw0, ← abs_mul]
    rw [abs_of_pos hw0]
    have eq : ((f p : ℝ) - (g p + ((a p : ℝ) + R p) / w p)) * w p =
        ((f p : ℝ) - g p) * w p - R p - a p := by
      field_simp
      ring
    rw [eq]
    exact h.trans (by
      have hb := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*C*(p : ℝ)^t by positivity)
      linarith only [hb])

theorem threshold_transfer {f g A R : ℕ → ℚ} {γ : ℝ} {d e : ℤ} {K : ℚ} {N : ℕ}
    (hg : Admissible g) (hR : Admissible R) (ha : Threshold A γ) (he : (e : ℝ) < γ)
    (h : ∀ᶠ p in onePrimes, |(f p - g p) * SingleMark.Φ p N ^ 2 * (p:ℚ)^d - R p - A p|
      ≤ K * (p:ℚ)^e) : Threshold f (γ - (d:ℝ)) := by
  let w := fun p : ℕ => SingleMark.Φ p N ^ 2 * (p : ℚ)^d
  have hw : Admissible w :=
    ((SingleMark.Φ_admissible N).pow 2).mul (Admissible.arg.zpow d)
  have hn : Threshold (fun p => (f p - g p) * w p - R p) γ := by
    refine perturb (abs_nonneg (K : ℝ)) ?_ he ha
    filter_upwards [h] with p hp
    have h' := (Rat.cast_le (K := ℝ)).mpr hp
    dsimp [w]
    push_cast at h' ⊢
    rw [Real.rpow_intCast, ← mul_assoc]
    exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hn' (t : ℝ) := normalize (f := f) (t := t) hg hR hw (fun _ hp => scale_bounds N d hp)
  exact ⟨fun t ht => sub_le_iff_le_add.mpr (hn.1 _ ((hn' t).mp ht)),
    fun t ht => (hn' t).mpr (hn.2 _ (sub_lt_iff_lt_add.mp ht))⟩

#print axioms threshold_transfer

end Porc.Approx
