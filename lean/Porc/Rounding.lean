import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
The discrete rounding argument in §5.  The sample may follow any filter and
need not contain an entire residue class.  The common denominator argument is
adapted from the earlier Higman formalization, Paper/RationalTail.lean.
-/

set_option autoImplicit false

namespace Porc

open Filter Polynomial
open scoped Topology

/-- A single positive integer clears the values of a rational polynomial
at all natural arguments. -/
theorem scale_eval (R : ℚ[X]) :
    ∃ (D : ℕ) (S : ℤ[X]), 0 < D ∧ ∀ q : ℕ,
      ((S.eval (q : ℤ) : ℤ) : ℚ) = (D : ℚ) * R.eval (q : ℚ) := by
  let T := IsLocalization.integerNormalization (nonZeroDivisors ℤ) R
  obtain ⟨b, hb, hT⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) R
  have hb' := Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨b.natAbs ^ 2, C b * T, pow_pos hb' 2, ?_⟩
  intro q
  have he := eval_map_apply (p := T) (algebraMap ℤ ℚ) (q : ℤ)
  change T.map (algebraMap ℤ ℚ) = b • R at hT
  rw [hT, eval_smul, map_natCast, zsmul_eq_mul] at he
  change _ = ((T.eval (q : ℤ) : ℤ) : ℚ) at he
  rw [eval_mul, eval_C, Int.cast_mul, ← he, Nat.cast_pow, ← Int.cast_natCast (R := ℚ) b.natAbs,
    Int.natCast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]

variable {ι : Type*} {l : Filter ι} {x : ι → ℕ} {f : ι → ℚ}

/-- Once a rational polynomial approximates integers with error tending to zero,
clearing its coefficients leaves an integer of absolute value less than one. -/
theorem eventually_eq_eval_of_integer (R : ℚ[X])
    (hint : ∀ᶠ i in l, ∃ z : ℤ, f i = (z : ℚ))
    (h : Tendsto (fun i => f i - R.eval (x i : ℚ)) l (𝓝 0)) :
    f =ᶠ[l] fun i => R.eval (x i : ℚ) := by
  obtain ⟨D, S, hD, hs⟩ := scale_eval R
  have ht := h.const_mul (D : ℚ)
  rw [mul_zero] at ht
  filter_upwards [hint, ht.eventually
    (Ioo_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one)] with i hi hsmall
  obtain ⟨z, hz⟩ := hi
  have hval : (D : ℚ) * (f i - R.eval (x i : ℚ)) =
      (((D : ℤ) * z - S.eval (x i : ℤ) : ℤ) : ℚ) := by
    rw [hz, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hs, mul_sub]
  change (D : ℚ) * (f i - R.eval (x i : ℚ)) ∈ Set.Ioo (-1 : ℚ) 1 at hsmall
  rw [hval, Set.mem_Ioo] at hsmall
  have hz' : (D : ℤ) * z - S.eval (x i : ℤ) = 0 := by
    norm_cast at hsmall
    omega
  rw [hz', Int.cast_zero] at hval
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left hd)

/-- At infinity a rational function differs from its Euclidean polynomial
quotient by a term tending to zero. -/
theorem tendsto_eval_div_sub_quotient (P Q : ℚ[X]) (hQ : Q ≠ 0) (hx : Tendsto x l atTop) :
    Tendsto (fun i => P.eval (x i : ℚ) / Q.eval (x i : ℚ) - (P / Q).eval (x i : ℚ))
      l (𝓝 0) := by
  have hcast : Tendsto (fun i => (x i : ℚ)) l atTop := tendsto_natCast_atTop_atTop.comp hx
  have ht := (P % Q).div_tendsto_atTop_zero_of_degree_lt Q (degree_mod_lt P hQ)
  apply (ht.comp hcast).congr'
  filter_upwards [hcast.eventually (Q.eventually_atTop_not_isRoot hQ)] with i hne
  change Q.eval (x i : ℚ) ≠ 0 at hne
  have hr := congrArg (eval (x i : ℚ)) (EuclideanDomain.mod_add_div P Q)
  rw [eval_add, eval_mul] at hr
  change (P % Q).eval (x i : ℚ) / Q.eval (x i : ℚ) = _
  rw [eq_sub_of_add_eq hr, sub_div, mul_div_cancel_left₀ _ hne]

/-- The rounding step for an eventually integer-valued function along any
sample of natural arguments tending to infinity. -/
theorem eventually_eq_quotient_of_integer (P Q : ℚ[X]) (hQ : Q ≠ 0)
    (hx : Tendsto x l atTop) (hint : ∀ᶠ i in l, ∃ z : ℤ, f i = (z : ℚ))
    (h : Tendsto (fun i => f i - P.eval (x i : ℚ) / Q.eval (x i : ℚ)) l (𝓝 0)) :
    f =ᶠ[l] fun i => (P / Q).eval (x i : ℚ) := by
  apply eventually_eq_eval_of_integer (P / Q) hint
  simpa only [add_zero, sub_add_sub_cancel] using
    h.add (tendsto_eval_div_sub_quotient P Q hQ hx)

/-- An integer-valued sample differing by o(1) from a rational function
agrees eventually with its polynomial part. -/
theorem rounding (P Q : ℚ[X]) (hQ : Q ≠ 0) (hx : Tendsto x l atTop) (z : ι → ℤ)
    (h : Tendsto (fun i => (z i : ℚ) - P.eval (x i : ℚ) / Q.eval (x i : ℚ)) l (𝓝 0)) :
    ∀ᶠ i in l, (z i : ℚ) = (P / Q).eval (x i : ℚ) :=
  eventually_eq_quotient_of_integer (f := fun i => (z i : ℚ)) P Q hQ hx
    (Eventually.of_forall fun i => ⟨z i, rfl⟩) h

/-- Recover the row before clearing its common denominator. The output
fraction has numerator the polynomial quotient and denominator the original
clearing polynomial. -/
theorem rounding_with_denominator (D P Q : ℚ[X]) (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hx : Tendsto x l atTop)
    (hint : ∀ᶠ i in l, ∃ z : ℤ, D.eval (x i : ℚ) * f i = (z : ℚ))
    (h : Tendsto (fun i => D.eval (x i : ℚ) * f i -
      P.eval (x i : ℚ) / Q.eval (x i : ℚ)) l (𝓝 0)) :
    f =ᶠ[l] fun i => (P / Q).eval (x i : ℚ) / D.eval (x i : ℚ) := by
  have he := eventually_eq_quotient_of_integer (f := fun i => D.eval (x i : ℚ) * f i)
    P Q hQ hx hint h
  have hcast : Tendsto (fun i => (x i : ℚ)) l atTop := tendsto_natCast_atTop_atTop.comp hx
  filter_upwards [he, hcast.eventually (D.eventually_atTop_not_isRoot hD)] with i hi hne
  change D.eval (x i : ℚ) ≠ 0 at hne
  exact (eq_div_iff hne).mpr ((mul_comm _ _).trans hi)

#print axioms scale_eval
#print axioms eventually_eq_eval_of_integer
#print axioms tendsto_eval_div_sub_quotient
#print axioms eventually_eq_quotient_of_integer
#print axioms rounding
#print axioms rounding_with_denominator

end Porc
