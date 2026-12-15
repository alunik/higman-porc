import Porc.Rounding
import Porc.Admissible

/-!
§5, extraction of the successive rows of the asymptotic expansion.
The first potentially nonzero row is indexed by zero, after shifting the
normalization by a power of the argument. All limits are over the filter
of primes used for admissibility.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.RowExtraction
open Filter Polynomial
open scoped Topology

/-- The sum up to, but excluding, row s. -/
def prefixSum (A : ℕ → ℕ → ℚ) (m s p : ℕ) : ℚ :=
  ∑ j ∈ Finset.range s, A j p / (p : ℚ) ^ (j * m)

/-- After specialization at a prime, a fixed nonzero polynomial clears
the values of a row to integers. -/
def Clears (D : ℚ[X]) (f : ℕ → ℚ) : Prop :=
  D ≠ 0 ∧ ∀ᶠ (p : ℕ) in onePrimes, ∃ z : ℤ, D.eval (p : ℚ) * f p = (z : ℚ)

/-- Existence of a common denominator is stable under taking the finite
rational combinations in a row of the interpolation matrix. -/
def HasDenominator (f : ℕ → ℚ) : Prop := ∃ D : ℚ[X], Clears D f

namespace HasDenominator

variable {f g : ℕ → ℚ}

theorem of_admissible (hf : Admissible f) : HasDenominator f := by
  obtain ⟨P, Q, hQ, hf⟩ := hf
  obtain ⟨d, S, hd, hs⟩ := scale_eval P
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨C (d : ℚ) * Q, mul_ne_zero (C_ne_zero.mpr hd') hQ, ?_⟩
  filter_upwards [hf, ev_nonzero hQ] with p hp hq
  refine ⟨S.eval (p : ℤ), ?_⟩
  rw [hp, hs, eval_mul, eval_C, mul_assoc, mul_div_cancel₀ _ hq]

theorem mul (hf : HasDenominator f) (hg : HasDenominator g) :
    HasDenominator (fun p => f p * g p) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  refine ⟨D * E, mul_ne_zero hd he, ?_⟩
  filter_upwards [hf, hg] with p hp hq
  obtain ⟨z, hz⟩ := hp
  obtain ⟨w, hw⟩ := hq
  refine ⟨z * w, ?_⟩
  rw [Int.cast_mul, ← hz, ← hw, eval_mul]
  ring

theorem add (hf : HasDenominator f) (hg : HasDenominator g) :
    HasDenominator (fun p => f p + g p) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  obtain ⟨d, S, hd', hs⟩ := scale_eval D
  obtain ⟨e, T, he', ht⟩ := scale_eval E
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd'.ne'
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he'.ne'
  refine ⟨C (d : ℚ) * C (e : ℚ) * D * E,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hdq) (C_ne_zero.mpr heq)) hd) he, ?_⟩
  filter_upwards [hf, hg] with p hp hq
  obtain ⟨z, hz⟩ := hp
  obtain ⟨w, hw⟩ := hq
  refine ⟨d * T.eval (p : ℤ) * z + e * S.eval (p : ℤ) * w, ?_⟩
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hs, ht, ← hz, ← hw,
    eval_mul, eval_C]
  ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℚ}
    (h : ∀ i ∈ s, HasDenominator (F i)) :
    HasDenominator (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_admissible (Admissible.const 0)
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert ha] using h.1.add (ih h.2)

theorem linear_combination {ι : Type*} (s : Finset ι) {F R : ι → ℕ → ℚ}
    (hf : ∀ i ∈ s, HasDenominator (F i)) (hr : ∀ i ∈ s, Admissible (R i)) :
    HasDenominator (fun p => ∑ i ∈ s, F i p * R i p) :=
  sum s (F := fun i p => F i p * R i p)
    (fun i hi => (hf i hi).mul (of_admissible (hr i hi)))

end HasDenominator


theorem eventually_pos : ∀ᶠ (p : ℕ) in onePrimes, 0 < p :=
  onePrimes_le (eventually_gt_atTop 0)

theorem prefix_admissible {A : ℕ → ℕ → ℚ} (m s : ℕ)
    (h : ∀ j < s, Admissible (A j)) : Admissible (prefixSum A m s) := by
  exact Admissible.sum (Finset.range s)
    (F := fun j p => A j p / (p : ℚ) ^ (j*m))
    (fun j hj => (h j (Finset.mem_range.mp hj)).div (Admissible.arg.pow (j*m)))

/-- A function with a fixed clearing denominator is admissible as soon as
its cleared values admit an admissible approximation with vanishing error. -/
theorem admissible_of_cleared_error {D : ℚ[X]} {f g : ℕ → ℚ} (hD : Clears D f)
    (hg : Admissible g)
    (herr : Tendsto (fun p : ℕ => D.eval (p : ℚ) * f p - g p) onePrimes (𝓝 0)) :
    Admissible f := by
  obtain ⟨P, Q, hQ, hg⟩ := hg
  refine ⟨P / Q, D, hD.1, ?_⟩
  apply rounding_with_denominator D P Q hD.1 hQ (x := id)
    (tendsto_id.mono_left onePrimes_le) hD.2
  apply herr.congr'
  filter_upwards [hg] with p hp
  exact congrArg (D.eval (p : ℚ) * f p - ·) hp

/-- Subtract the known prefix from a normalized approximation, then multiply
by p^(s*m) to isolate the next row. -/
theorem extract_one {A : ℕ → ℕ → ℚ} {D : ℚ[X]} {s m : ℕ} {G : ℕ → ℚ}
    (hD : Clears D (A s)) (hprev : ∀ j < s, Admissible (A j))
    (hG : Admissible G)
    (herr : Tendsto (fun p : ℕ => D.eval (p : ℚ) *
      ((p : ℚ) ^ (s*m) * (G p - prefixSum A m (s+1) p))) onePrimes (𝓝 0)) :
    Admissible (A s) := by
  have hhead := (Admissible.poly D).mul ((Admissible.arg.pow (s*m)).mul
    (hG.sub (prefix_admissible m s hprev)))
  apply admissible_of_cleared_error hD hhead
  have hneg := herr.neg
  rw [neg_zero] at hneg
  apply hneg.congr'
  filter_upwards [eventually_pos] with p hp
  have hpow : (p : ℚ) ^ (s*m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  change -(D.eval (p : ℚ) * ((p : ℚ) ^ (s*m) *
    (G p - prefixSum A m (s+1) p))) =
    D.eval (p : ℚ) * A s p - D.eval (p : ℚ) *
      ((p : ℚ) ^ (s*m) * (G p - prefixSum A m s p))
  rw [prefixSum, Finset.sum_range_succ, ← prefixSum, ← sub_sub, mul_sub,
    mul_div_cancel₀ _ hpow]
  ring

/-- The chosen dimension parameter and the admissible approximating
function can depend on the row being extracted. -/
theorem extract_rows {A : ℕ → ℕ → ℚ} {D : ℕ → ℚ[X]}
    (hD : ∀ s, Clears (D s) (A s))
    (happrox : ∀ s : ℕ, ∃ (m : ℕ) (G : ℕ → ℚ), Admissible G ∧
      Tendsto (fun p : ℕ => (D s).eval (p : ℚ) *
        ((p : ℚ) ^ (s*m) * (G p - prefixSum A m (s+1) p))) onePrimes (𝓝 0)) :
    ∀ s, Admissible (A s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    obtain ⟨m, G, hG, herr⟩ := happrox s
    exact extract_one (hD s) ih hG herr


/-- An O(p^C / p^((s+1)*m)) remainder is negligible even after scaling
for row s and clearing a degree d denominator, once d+C < m. -/
theorem tendsto_cleared_of_power_bound {D : ℚ[X]} {C s m : ℕ} {K : ℚ} {E : ℕ → ℚ}
    (hm : D.natDegree + C < m)
    (hE : ∀ᶠ (p : ℕ) in onePrimes,
      |(p : ℚ) ^ ((s+1)*m) * E p| ≤ K * (p : ℚ) ^ C) :
    Tendsto (fun p : ℕ => D.eval (p : ℚ) * ((p : ℚ) ^ (s*m) * E p))
      onePrimes (𝓝 0) := by
  have hd : (D * X^C).degree < ((X : ℚ[X])^m).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (by simpa using natDegree_mul_le (p := D) (q := X^C)) hm
  have ht : Tendsto (fun p : ℕ =>
      |D.eval (p : ℚ) * (p : ℚ)^C / (p : ℚ)^m| * K) onePrimes (𝓝 0) := by
    have hcast : Tendsto (fun p : ℕ => (p : ℚ)) onePrimes atTop :=
      tendsto_natCast_atTop_atTop.mono_left onePrimes_le
    have hdiv := ((D * X^C).div_tendsto_atTop_zero_of_degree_lt (X^m) hd).comp hcast
    simpa only [Function.comp_apply, eval_mul, eval_pow, eval_X, abs_zero, zero_mul]
      using hdiv.abs.mul_const K
  have hle : ∀ᶠ (p : ℕ) in onePrimes,
      |D.eval (p : ℚ) * ((p : ℚ) ^ (s*m) * E p)| ≤
        |D.eval (p : ℚ) * (p : ℚ)^C / (p : ℚ)^m| * K := by
    filter_upwards [eventually_pos, hE] with p hp h
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    calc
      _ = |D.eval (p : ℚ) / (p : ℚ)^m| * |(p : ℚ)^((s+1)*m) * E p| := by
        rw [← abs_mul, Nat.succ_mul, pow_add]
        congr 1
        field_simp
      _ ≤ |D.eval (p : ℚ) / (p : ℚ)^m| * (K * (p : ℚ)^C) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by
        rw [abs_div, abs_div, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ (p : ℚ)^C by positivity)]
        ring
  have hn := ht.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn ht
    (hle.mono fun _ hp => (abs_le.mp hp).1) (hle.mono fun _ hp => (abs_le.mp hp).2)

/-- An approximation to every fixed inverse-power precision. For a
normalization involving an infinite Euler product, G can use a finite one. -/
def Approximable (F : ℕ → ℚ) : Prop :=
  ∀ k : ℕ, ∃ G : ℕ → ℚ, Admissible G ∧
    ∀ᶠ (p : ℕ) in onePrimes, |(p : ℚ)^k * (G p - F p)| ≤ 1

theorem approximable_of_admissible {F : ℕ → ℚ} (hF : Admissible F) : Approximable F := by
  intro k
  exact ⟨F, hF, Eventually.of_forall fun _ => by simp⟩

/-- In the expansion, the exponent loss C may depend on the desired row,
but is fixed before the dimension parameter m is chosen. The multiplicative
constant K and the normalized function F may depend on both. -/
theorem extract_rows_of_power_bound {A : ℕ → ℕ → ℚ} {D : ℕ → ℚ[X]}
    (hD : ∀ s, Clears (D s) (A s))
    (hexp : ∀ s : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ (F : ℕ → ℚ) (K : ℚ), Approximable F ∧
      ∀ᶠ (p : ℕ) in onePrimes,
        |(p : ℚ)^((s+1)*m) * (F p - prefixSum A m (s+1) p)| ≤ K * (p : ℚ)^C) :
    ∀ s, Admissible (A s) := by
  apply extract_rows hD
  intro s
  obtain ⟨C, hC⟩ := hexp s
  obtain ⟨m, hm, F, K, hF, hbound⟩ := hC ((D s).natDegree + C + 1)
  obtain ⟨G, hG, hclose⟩ := hF ((s+1)*m)
  refine ⟨m, G, hG, tendsto_cleared_of_power_bound
    (C := C) (K := 1 + K) (by omega) ?_⟩
  filter_upwards [eventually_pos, hclose, hbound] with p hp hg hf
  have h1 : 1 ≤ (p : ℚ)^C := one_le_pow₀ (by exact_mod_cast hp)
  calc
    _ = |(p : ℚ)^((s+1)*m) * (G p - F p) +
         (p : ℚ)^((s+1)*m) * (F p - prefixSum A m (s+1) p)| := by
        rw [← mul_add, sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [add_mul (1 : ℚ) K, one_mul]
      exact add_le_add (hg.trans h1) hf)


/-- The actual normalized left hand side may be real-valued because the
Euler product is infinite. Only its finite approximations need be rational. -/
def RealApproximable (F : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ G : ℕ → ℚ, Admissible G ∧
    ∀ᶠ (p : ℕ) in onePrimes, |(p : ℝ)^k * ((G p : ℝ) - F p)| ≤ 1

/-- Multiplying the normalization by a polynomially bounded admissible
factor only increases the required approximation precision. -/
theorem RealApproximable.mul {F : ℕ → ℝ} {f : ℕ → ℚ} (hF : RealApproximable F)
    (hf : Admissible f) {B : ℕ}
    (hb : ∀ᶠ (p : ℕ) in onePrimes, |(f p : ℝ)| ≤ (p : ℝ)^B) :
    RealApproximable (fun p => F p * (f p : ℝ)) := by
  intro k
  obtain ⟨G,hG,h⟩ := hF (k+B)
  refine ⟨_, hG.mul hf, ?_⟩
  filter_upwards [h,hb] with p he hpf
  rw [Rat.cast_mul, ← sub_mul, ← mul_assoc, abs_mul]
  refine (mul_le_mul_of_nonneg_left hpf (abs_nonneg _)).trans ?_
  rw [pow_add, mul_right_comm, abs_mul, abs_of_nonneg (show 0 ≤ (p : ℝ)^B by positivity)] at he
  exact he

/-- Form of §5 accepting real-valued asymptotic expansions. For each row
the dimension parameter can run over any unbounded set. In particular the
constant in the bound may depend on the selected dimension. -/
theorem extract_rows_real {A : ℕ → ℕ → ℚ} (hD : ∀ s, HasDenominator (A s))
    (hexp : ∀ s : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ (F : ℕ → ℝ) (K : ℝ), RealApproximable F ∧
      ∀ᶠ (p : ℕ) in onePrimes,
        |(p : ℝ)^((s+1)*m) * (F p - (prefixSum A m (s+1) p : ℝ))| ≤ K * (p : ℝ)^C) :
    ∀ s, Admissible (A s) := by
  unfold HasDenominator at hD
  choose D hd using hD
  apply extract_rows_of_power_bound hd
  intro s
  obtain ⟨C, hC⟩ := hexp s
  refine ⟨C, ?_⟩
  intro M
  obtain ⟨m, hm, F, K, hF, hbound⟩ := hC M
  obtain ⟨G, hG, hclose⟩ := hF ((s+1)*m)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + K)
  refine ⟨m, hm, G, (N : ℚ), approximable_of_admissible hG, ?_⟩
  filter_upwards [eventually_pos, hclose, hbound] with p hp hg hf
  have h1 : 1 ≤ (p : ℝ)^C := one_le_pow₀ (by exact_mod_cast hp)
  have hreal : |(p : ℝ)^((s+1)*m) * ((G p : ℝ) - (prefixSum A m (s+1) p : ℝ))| ≤
      (N : ℝ) * (p : ℝ)^C := by
    calc
      _ = |(p : ℝ)^((s+1)*m) * ((G p : ℝ) - F p) +
           (p : ℝ)^((s+1)*m) * (F p - (prefixSum A m (s+1) p : ℝ))| := by
          rw [← mul_add, sub_add_sub_cancel]
      _ ≤ (1 + K) * (p : ℝ)^C := (abs_add_le _ _).trans (by
          rw [add_mul (1 : ℝ) K, one_mul]
          exact add_le_add (hg.trans h1) hf)
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.le (by positivity)
  exact_mod_cast hreal



/-- Version for a finite Euler normalization. It is enough to have one
admissible finite approximation at each chosen pair of row and dimension,
with the power error in the signed-exponent notation of §5. -/
theorem extract_finite_rows {A : ℕ → ℕ → ℚ} (hD : ∀ s, HasDenominator (A s))
    (hexp : ∀ s : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ (G : ℕ → ℚ) (K : ℚ), Admissible G ∧
      ∀ᶠ (p : ℕ) in onePrimes, |G p - prefixSum A m (s+1) p| ≤
        K * (p : ℚ)^((C : ℤ) - ((s+1)*m : ℕ))) :
    ∀ s, Admissible (A s) := by
  unfold HasDenominator at hD
  choose D hd using hD
  apply extract_rows_of_power_bound hd
  intro s
  obtain ⟨C, hC⟩ := hexp s
  refine ⟨C, ?_⟩
  intro M
  obtain ⟨m, hm, G, K, hG, hbound⟩ := hC M
  refine ⟨m, hm, G, K, approximable_of_admissible hG, ?_⟩
  filter_upwards [eventually_pos, hbound] with p hp h
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpow : 0 ≤ (p : ℚ)^((s+1)*m) := by positivity
  rw [abs_mul, abs_of_nonneg hpow]
  apply (mul_le_mul_of_nonneg_left h hpow).trans
  rw [mul_left_comm, ← zpow_natCast (p : ℚ) ((s+1)*m), ← zpow_add₀ hp',
    show (((s+1)*m : ℕ) : ℤ) + ((C : ℤ) - ((s+1)*m : ℕ)) = C by omega, zpow_natCast]

private theorem fraction_bound (P Q : ℚ[X]) (B : ℕ)
    (hdeg : P.degree < (Q * X^B).degree) :
    ∀ᶠ (p : ℕ) in onePrimes, |P.eval (p : ℚ) / Q.eval (p : ℚ)| ≤ (p : ℚ)^B := by
  have hcast : Tendsto (fun p : ℕ => (p : ℚ)) onePrimes atTop :=
    tendsto_natCast_atTop_atTop.mono_left onePrimes_le
  have ht : Tendsto (fun q : ℚ => P.eval q / Q.eval q / q^B) atTop (𝓝 0) := by
    simpa only [eval_mul, eval_pow, eval_X, div_mul_eq_div_div] using
      P.div_tendsto_atTop_zero_of_degree_lt (Q * X^B) hdeg
  have hs := (ht.comp hcast).abs.eventually_lt_const (show |(0 : ℚ)| < 1 by simp)
  filter_upwards [eventually_pos, hs] with p hp h
  have hp' : 0 < (p : ℚ)^B := pow_pos (by exact_mod_cast hp) _
  change |P.eval (p : ℚ) / Q.eval (p : ℚ) / (p : ℚ)^B| < 1 at h
  rw [abs_div, abs_of_pos hp'] at h
  exact ((div_lt_one hp').mp h).le

private theorem growth_real {f : ℕ → ℚ} (B : ℕ)
    (h : ∀ᶠ (p : ℕ) in onePrimes, |f p| ≤ (p : ℚ)^B) :
    ∀ᶠ (p : ℕ) in onePrimes, |(f p : ℝ)| ≤ (p : ℝ)^B := by
  filter_upwards [h] with p hp
  exact_mod_cast hp

/-- Admissibility supplies the polynomial growth needed when replacing the
infinite Euler factor by a finite product. -/
theorem growth_of_admissible {f : ℕ → ℚ} (hf : Admissible f) :
    ∃ B : ℕ, ∀ᶠ (p : ℕ) in onePrimes, |(f p : ℝ)| ≤ (p : ℝ)^B := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  let B := P.natDegree + 1
  have hdeg : P.degree < (Q * X^B).degree := by
    apply degree_lt_degree
    rw [natDegree_mul hQ (pow_ne_zero B X_ne_zero), natDegree_X_pow]
    unfold B
    omega
  refine ⟨B, growth_real B ?_⟩
  filter_upwards [hf, fraction_bound P Q B hdeg] with p hfp h
  exact hfp.symm ▸ h

/-- The finite Euler factor in real coordinates. -/
def partialEuler (p n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - ((p : ℝ)^(i+1))⁻¹)

def eulerLimit (p : ℕ) : ℝ := ⨅ n : ℕ, partialEuler p n

theorem partialEuler_succ (p n : ℕ) :
    partialEuler p (n+1) = partialEuler p n * (1 - ((p : ℝ)^(n+1))⁻¹) := by
  rw [partialEuler, Finset.prod_range_succ, partialEuler]

theorem partialEuler_bounds {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 ≤ partialEuler p n ∧ partialEuler p n ≤ 1 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  induction n with
  | zero => simp [partialEuler]
  | succ n ih =>
    have hi : ((p : ℝ)^(n+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp')
    rw [partialEuler_succ]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr hi),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (by positivity))).trans ih.2⟩

theorem antitone_partialEuler {p : ℕ} (hp : 2 ≤ p) : Antitone (partialEuler p) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [partialEuler_succ]
  exact mul_le_of_le_one_right (partialEuler_bounds hp n).1 (sub_le_self _ (by positivity))

theorem partialEuler_bddBelow {p : ℕ} (hp : 2 ≤ p) :
    BddBelow (Set.range (partialEuler p)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (partialEuler_bounds hp n).1

theorem tendsto_partialEuler {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (partialEuler p) atTop (𝓝 (eulerLimit p)) :=
  tendsto_atTop_ciInf (antitone_partialEuler hp) (partialEuler_bddBelow hp)

/-- The loss from truncation is at most p to the negative truncation length.
Subtracting this quantity from each partial product makes the sequence
monotone increasing. -/
theorem partialEuler_error {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 ≤ partialEuler p n - eulerLimit p ∧
    partialEuler p n - eulerLimit p ≤ ((p : ℝ)^n)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : Monotone (fun i => partialEuler p i - ((p : ℝ)^i)⁻¹) := by
    apply monotone_nat_of_le_succ
    intro i
    have hstep : ((p : ℝ)^i)⁻¹ = (p : ℝ) * ((p : ℝ)^(i+1))⁻¹ := by
      have hpos : 0 < (p : ℝ) := by linarith
      rw [pow_succ]
      field_simp
    have hle : partialEuler p i + 1 ≤ (p : ℝ) := by
      linarith [(partialEuler_bounds hp i).2]
    have hmul := mul_le_mul_of_nonneg_right hle
      (show 0 ≤ ((p : ℝ)^(i+1))⁻¹ by positivity)
    change partialEuler p i - ((p : ℝ)^i)⁻¹ ≤ partialEuler p (i+1) - _
    rw [hstep, partialEuler_succ]
    linarith only [hmul]
  refine ⟨sub_nonneg.mpr (ciInf_le (partialEuler_bddBelow hp) n), ?_⟩
  suffices h : partialEuler p n - ((p : ℝ)^n)⁻¹ ≤ eulerLimit p by linarith
  apply le_ciInf
  intro j
  rcases le_total n j with h | h
  · exact (hm h).trans (sub_le_self _ (by positivity))
  · exact (sub_le_self _ (by positivity)).trans (antitone_partialEuler hp h)

theorem euler_square_approximable : RealApproximable (fun p => (eulerLimit p)^2) := by
  intro k
  let G : ℕ → ℚ := fun p =>
    ∏ i ∈ Finset.range (k+1), (1 - ((p : ℚ)^(i+1))⁻¹)
  have hG : Admissible G :=
    Admissible.prod (Finset.range (k+1))
      (F := fun i p => 1 - ((p : ℚ)^(i+1))⁻¹)
      (fun i _ => (Admissible.const 1).sub (Admissible.arg.pow (i+1)).inv)
  refine ⟨_, hG.pow 2, ?_⟩
  have hp2 : ∀ᶠ (p : ℕ) in onePrimes, 2 ≤ p := onePrimes_le (eventually_ge_atTop 2)
  filter_upwards [hp2] with p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hcast : (G p : ℝ) = partialEuler p (k+1) := by
    simp [G, partialEuler]
  have hlo : 0 ≤ eulerLimit p := le_ciInf fun n => (partialEuler_bounds hp n).1
  have he := partialEuler_error hp (k+1)
  have hsum : partialEuler p (k+1) + eulerLimit p ≤ (p : ℝ) := by
    linarith [he.1, (partialEuler_bounds hp (k+1)).2]
  rw [Rat.cast_pow, hcast, sq_sub_sq, mul_comm (partialEuler p (k+1) + eulerLimit p)]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp0.le _)
    (mul_nonneg he.1 (add_nonneg (partialEuler_bounds hp _).1 hlo)))]
  calc
    _ ≤ (p : ℝ)^k * (((p : ℝ)^(k+1))⁻¹ * p) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he.2 hsum (add_nonneg (partialEuler_bounds hp _).1 hlo) (by positivity))
        (by positivity)
    _ = 1 := by rw [pow_succ]; field_simp

/-- The normalized observations are admissible before multiplying by the
square of the Euler limit. An expansion along arbitrarily large available
dimensions recovers each individual coefficient. -/
theorem extract_euler_rows {A : ℕ → ℕ → ℚ} (hD : ∀ s, HasDenominator (A s))
    (hexp : ∀ s : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ (F : ℕ → ℚ) (K : ℝ), Admissible F ∧
      ∀ᶠ (p : ℕ) in onePrimes, |(p : ℝ)^((s+1)*m) *
        ((eulerLimit p)^2 * (F p : ℝ) - (prefixSum A m (s+1) p : ℝ))| ≤ K * (p : ℝ)^C) :
    ∀ s, Admissible (A s) := by
  apply extract_rows_real hD
  intro s
  obtain ⟨C, hC⟩ := hexp s
  refine ⟨C, ?_⟩
  intro M
  obtain ⟨m, hm, F, K, hF, hbound⟩ := hC M
  obtain ⟨B, hB⟩ := growth_of_admissible hF
  exact ⟨m, hm, _, K, euler_square_approximable.mul hF hB, hbound⟩

#print axioms HasDenominator.linear_combination
#print axioms admissible_of_cleared_error
#print axioms extract_one
#print axioms extract_rows
#print axioms tendsto_cleared_of_power_bound
#print axioms extract_rows_of_power_bound
#print axioms RealApproximable.mul
#print axioms extract_rows_real
#print axioms extract_finite_rows
#print axioms growth_of_admissible
#print axioms tendsto_partialEuler
#print axioms partialEuler_error
#print axioms euler_square_approximable
#print axioms extract_euler_rows

end Porc.RowExtraction
