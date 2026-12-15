import Porc.ApproxDefs

set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Polynomial RowExtraction
open scoped Topology

private theorem fits_lower {f : ℕ → ℚ} {D : ℚ[X]} {B : ℕ}
    (hd : Clears D f) (hn : ¬ Admissible f)
    (hb : ∀ᶠ (p : ℕ) in onePrimes, |((D.eval (p : ℚ) : ℚ) : ℝ)| ≤ (p : ℝ)^B)
    {t : ℝ} (ht : Fits f t) : -(B : ℝ) ≤ t := by
  by_contra! h
  obtain ⟨g, hg, c, hc, he⟩ := ht
  apply hn
  apply admissible_of_cleared_error hd ((Admissible.poly D).mul hg)
  have htend : Tendsto (fun x : ℝ => x ^ ((B : ℝ) + t)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -((B : ℝ) + t) by linarith)
  have hp : Tendsto (fun p : ℕ => (p : ℝ)) onePrimes atTop :=
    tendsto_natCast_atTop_atTop.mono_left onePrimes_le
  have hlim := (htend.comp hp).const_mul c
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [he, hb, RowExtraction.eventually_pos] with p he' hb' hp'
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp'
  simp only [Function.comp_apply, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_sub,
    Rat.cast_mul, ← mul_sub, abs_mul, Real.rpow_add hpr, Real.rpow_natCast]
  exact (mul_le_mul hb' he' (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- A polynomial growth bound gives an approximation at some exponent.
Clearing denominators bounds all possible exponents from below. -/
theorem threshold_exists {f : ℕ → ℚ} (hd : RowExtraction.HasDenominator f)
    (hn : ¬ Admissible f) (hg : ∃ B : ℕ, ∀ᶠ p in onePrimes, |f p| ≤ (p:ℚ)^B) :
    ∃ γ : ℝ, Threshold f γ := by
  obtain ⟨B, hB⟩ := hg
  obtain ⟨D, hD⟩ := hd
  obtain ⟨K, hK⟩ := growth_of_admissible (Admissible.poly D)
  let S : Set ℝ := {t | Fits f t}
  have hne : S.Nonempty := by
    refine ⟨(B : ℝ), _, Admissible.const 0, 1, zero_le_one, ?_⟩
    filter_upwards [hB] with p hp
    simp only [Rat.cast_zero, sub_zero, one_mul, Real.rpow_natCast]
    exact_mod_cast hp
  have hb : BddBelow S := ⟨-(K : ℝ), fun _ ht => fits_lower hD hn hK ht⟩
  refine ⟨sInf S, fun _ ht => csInf_le hb ht, ?_⟩
  intro t ht
  obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne ht
  obtain ⟨g, hg, c, hc, he⟩ := hu
  refine ⟨g, hg, c, hc, ?_⟩
  filter_upwards [he, onePrimes_le (eventually_ge_atTop 1)] with p hp hp1
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hut.le) hc)

private theorem error_of_fit {n : ℕ} (hn : ¬ Admissible (counts n))
    {t : ℝ} (ht : Fits (counts n) t) : t ∈ Errors n := by
  have hd : Clears 1 (counts n) := by
    refine ⟨one_ne_zero, Eventually.of_forall fun p => ?_⟩
    refine ⟨(OMA.S_higman_porc_conjecture.groupCount (p ^ n) : ℤ), ?_⟩
    simp [counts]
  have ht0 : 0 ≤ t := by
    simpa using fits_lower (B := 0) hd hn (by simp) ht
  obtain ⟨g, ⟨P, Q, hQ, hg⟩, c, hc, he⟩ := ht
  have hlim := tendsto_eval_div_sub_quotient P Q hQ (x := id)
    (tendsto_id.mono_left onePrimes_le)
  refine ⟨P / Q, c + 1, by positivity, ?_⟩
  filter_upwards [he, hg, hlim.abs.eventually_lt_const (show |(0 : ℚ)| < 1 by simp),
    onePrimes_le (eventually_ge_atTop 1)] with p he' hg' hp hp1
  have hsmall : |(g p : ℝ) - (((P / Q).eval (p : ℚ) : ℚ) : ℝ)| ≤ 1 := by
    rw [hg']
    exact_mod_cast hp.le
  rw [add_mul, one_mul]
  exact (abs_sub_le _ (g p : ℝ) _).trans (add_le_add he'
    (hsmall.trans (Real.one_le_rpow (by exact_mod_cast hp1) ht0)))

/-- For nonadmissible counts the polynomial and rational thresholds agree. -/
theorem errors_glb {n : ℕ} {r : ℝ} (h : Threshold (counts n) r)
    (hn : ¬ Admissible (counts n)) : (Errors n).Nonempty ∧ IsGLB (Errors n) r := by
  refine ⟨⟨r + 1, error_of_fit hn (h.2 _ (by linarith))⟩, ?_, ?_⟩
  · rintro t ⟨P, c, hc, he⟩
    exact h.1 t ⟨_, Admissible.poly P, c, hc, he⟩
  · intro b hb
    by_contra! hbr
    obtain ⟨t, hrt, htb⟩ := exists_between hbr
    exact htb.not_ge (hb (error_of_fit hn (h.2 t hrt)))

#print axioms threshold_exists
#print axioms errors_glb
end Porc.Approx
