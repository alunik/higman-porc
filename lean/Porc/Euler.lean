import Porc.SingleMark
import Porc.Shift
import Porc.RowRecovery

/-!
Finite Euler normalization in §5. Both the product cutoff and the number
of retained summands are finite. The bounds hold for every integer p ≥ 3.
-/

set_option autoImplicit false

namespace Porc.Euler
open Finset Filter
open scoped Topology

/-- The triangular exponent of §5, definitionally equal to Shift.B. -/
abbrev B := Shift.B

/-- The normalized finite product, definitionally equal to SingleMark.Φ. -/
abbrev Φ := SingleMark.Φ

/-- The summand with v distinct indices larger than j. -/
def term (p j v : ℕ) : ℚ :=
  (-1 : ℚ)^v * (p : ℚ)^(-(j : ℤ)*v - B v) / Φ p v

/-- Euler sum through index t, including the constant term. -/
def trunc (p j t : ℕ) : ℚ :=
  ∑ v ∈ range (t+1), term p j v

variable {p : ℕ}

private theorem one_lt (hp : 3 ≤ p) : 1 < (p : ℚ) := by
  exact_mod_cast (show 1 < p by omega)

private theorem pos (hp : 3 ≤ p) : 0 < (p : ℚ) :=
  zero_lt_one.trans (one_lt hp)

@[simp] theorem Φ_zero (p : ℕ) : Φ p 0 = 1 := by simp [Φ, SingleMark.Φ]

theorem Φ_succ (p n : ℕ) : Φ p (n+1) = Φ p n * (1 - (p : ℚ)^(-((n : ℤ)+1))) := by
  simp only [Φ, SingleMark.Φ, prod_range_succ]

theorem Φ_bounds (hp : 3 ≤ p) (n : ℕ) :
    (1 + (p : ℚ)^(-(n : ℤ))) / 2 ≤ Φ p n ∧ Φ p n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Φ_succ, Nat.cast_succ]
    have hpos := pos hp
    have hsmall := zpow_le_one_of_nonpos₀ (one_lt hp).le
      (show -((n : ℤ)+1) ≤ 0 by omega)
    have hn : 0 ≤ 1 - (p : ℚ)^(-((n : ℤ)+1)) := sub_nonneg.mpr hsmall
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 hn)
      have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp
      have hx := zpow_le_one_of_nonpos₀ (one_lt hp).le (show -(n : ℤ) ≤ 0 by omega)
      have h := mul_nonneg (zpow_pos hpos (-((n : ℤ)+1))).le
        (show 0 ≤ (p : ℚ) - 2 - (p : ℚ)^(-(n : ℤ)) by linarith)
      have he : (p : ℚ)^(-((n : ℤ)+1)) * p = (p : ℚ)^(-(n : ℤ)) := by
        calc
          _ = (p : ℚ)^(-((n : ℤ)+1)) * (p : ℚ)^(1 : ℤ) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add₀ hpos.ne', show -((n : ℤ)+1)+1 = -(n : ℤ) by omega]
      linarith only [h, he]
    · exact (mul_le_mul_of_nonneg_right ih.2 hn).trans
        (by rw [one_mul]; exact sub_le_self _ (zpow_pos hpos _).le)

theorem Φ_lower (hp : 3 ≤ p) (n : ℕ) : 1/2 ≤ Φ p n := by
  linarith only [(Φ_bounds hp n).1, zpow_pos (pos hp) (-(n : ℤ))]

theorem Φ_pos (hp : 3 ≤ p) (n : ℕ) : 0 < Φ p n :=
  lt_of_lt_of_le (by norm_num) (Φ_lower hp n)

private theorem B_step (v : ℕ) : B ((v : ℤ)+1) = B v + (v : ℤ) + 1 := by
  unfold B Shift.B
  rw [show ((v : ℤ)+1)*((v : ℤ)+1+1) = v*((v : ℤ)+1)+2*((v : ℤ)+1) by ring]
  omega

private theorem B_ge (v : ℕ) : (v : ℤ) ≤ B v := by
  induction v with
  | zero => norm_num [B, Shift.B]
  | succ v ih =>
    rw [Nat.cast_succ, B_step]
    omega

@[simp] theorem term_zero (p j : ℕ) : term p j 0 = 1 := by simp [term, B, Shift.B]

theorem term_bound (hp : 3 ≤ p) (j v : ℕ) :
    |term p j v| ≤ 2 * (p : ℚ)^(-(j : ℤ)*v - B v) := by
  unfold term
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (zpow_pos (pos hp) _), abs_of_pos (Φ_pos hp _)]
  apply (div_le_iff₀ (Φ_pos hp v)).mpr
  have h := mul_le_mul_of_nonneg_left (Φ_lower hp v)
    (zpow_pos (pos hp) (-(j : ℤ)*v - B v)).le
  linarith only [h]

private theorem term_step (hp : 3 ≤ p) (j v : ℕ) :
    term p j (v+1) - term p (j+1) (v+1) =
      -(p : ℚ)^(-((j : ℤ)+1)) * term p (j+1) v := by
  let a := -(j : ℤ) * ((v : ℤ)+1) - B ((v : ℤ)+1)
  have he : -((j : ℤ)+1) * ((v : ℤ)+1) - B ((v : ℤ)+1) =
      a + (-((v : ℤ)+1)) := by dsimp only [a]; ring
  have he' : -((j : ℤ)+1) + (-((j : ℤ)+1)*v - B v) = a := by
    dsimp only [a]
    rw [B_step]
    ring
  have hne := (pos hp).ne'
  have hfac : 1 - (p : ℚ)^(-((v : ℤ)+1)) ≠ 0 :=
    (sub_pos.mpr (zpow_lt_one_of_neg₀ (one_lt hp) (by omega))).ne'
  have hΦ := (Φ_pos hp v).ne'
  unfold term
  rw [Nat.cast_succ, Nat.cast_succ, he, zpow_add₀ hne, pow_succ, Φ_succ,
    show -(j : ℤ) * ((v : ℤ)+1) - B ((v : ℤ)+1) = a from rfl]
  have hcombine : (p : ℚ)^(-((j : ℤ)+1)) * (p : ℚ)^(-((j : ℤ)+1)*v - B v) =
      (p : ℚ)^a := by rw [← zpow_add₀ hne, he']
  calc
    _ = -((-1 : ℚ)^v * (p : ℚ)^a) / Φ p v := by field_simp; ring
    _ = _ := by rw [← hcombine]; ring

theorem trunc_step (hp : 3 ≤ p) (j t : ℕ) :
    trunc p j t = (1 - (p : ℚ)^(-((j : ℤ)+1))) * trunc p (j+1) t +
      (p : ℚ)^(-((j : ℤ)+1)) * term p (j+1) t := by
  have hd : trunc p j t - trunc p (j+1) t =
      -(p : ℚ)^(-((j : ℤ)+1)) * (trunc p (j+1) t - term p (j+1) t) := by
    unfold trunc
    rw [← sum_sub_distrib, sum_range_succ', term_zero, term_zero, sub_self, add_zero,
      sum_range_succ, add_sub_cancel_right, mul_sum]
    exact sum_congr rfl (fun v _ => term_step hp j v)
  linarith only [hd]

/-- A uniform bound on all finite partial sums. -/
theorem trunc_bound (hp : 3 ≤ p) (j t : ℕ) :
    |trunc p j t| ≤ ((t : ℚ)+1)*2 := by
  unfold trunc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ range (t+1), (2 : ℚ) := by
      apply sum_le_sum
      intro v _
      refine (term_bound hp j v).trans ?_
      have he : -(j : ℤ)*v - B v ≤ 0 := by
        have := mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg v)
        rw [neg_mul]
        have := B_ge v
        omega
      simpa using mul_le_mul_of_nonneg_left
        (zpow_le_one_of_nonpos₀ (one_lt hp).le he) (show (0 : ℚ) ≤ 2 by norm_num)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]

private theorem trunc_end (hp : 3 ≤ p) {s N : ℕ} (hs : s ≤ N) (t : ℕ) :
    |1 - trunc p N t| ≤ (t : ℚ)* (2 * (p : ℚ)^(-(s : ℤ)-1)) := by
  unfold trunc
  rw [sum_range_succ', term_zero, abs_sub_comm, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ range t, (2 * (p : ℚ)^(-(s : ℤ)-1)) := by
      apply sum_le_sum
      intro v _
      refine (term_bound hp N (v+1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply zpow_le_zpow_right₀ (one_lt hp).le
      have h := B_ge (v+1)
      rw [Nat.cast_succ] at h
      rw [Nat.cast_succ, neg_mul, mul_add, mul_one]
      have := mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg v)
      omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem boundary (hp : 3 ≤ p) {s t : ℕ} (hst : s ≤ t) (j : ℕ) :
    |(p : ℚ)^(-((j : ℤ)+1)) * term p (j+1) t| ≤
      2 * (p : ℚ)^(-(s : ℤ)-1) := by
  have hpos := zpow_pos (pos hp) (-((j : ℤ)+1))
  rw [abs_mul, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left (term_bound hp (j+1) t) hpos.le).trans ?_
  rw [mul_left_comm, ← zpow_add₀ (pos hp).ne']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply zpow_le_zpow_right₀ (one_lt hp).le
  rw [neg_mul]
  have := mul_nonneg (Int.natCast_nonneg (j+1)) (Int.natCast_nonneg t)
  have := B_ge t
  omega

/-- Quantitative finite Euler approximation.  No product at infinity is used.
The error loses one unit of precision at neither endpoint, including j = 0. -/
theorem approx (hp : 3 ≤ p) {j N s t : ℕ} (hj : j ≤ N) (hs : s ≤ N) (ht : s ≤ t) :
    |Φ p N / Φ p j - trunc p j t| ≤
      ((t : ℚ) + N - j) * (2 * (p : ℚ)^(-(s : ℤ)-1)) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [div_self (Φ_pos hp N).ne', add_sub_cancel_right]
    exact trunc_end hp hs _
  | of_succ j hj ih =>
    let x := (p : ℚ)^(-((j : ℤ)+1))
    have hx : 0 < x := zpow_pos (pos hp) _
    have hx1 : x < 1 := zpow_lt_one_of_neg₀ (one_lt hp) (by omega)
    have hfac : Φ p N / Φ p j = (1-x) * (Φ p N / Φ p (j+1)) := by
      rw [Φ_succ]
      change Φ p N / Φ p j = (1-x) * (Φ p N / (Φ p j * (1-x)))
      have h0 := (Φ_pos hp j).ne'
      have h1 := (sub_pos.mpr hx1).ne'
      field_simp
    rw [hfac, trunc_step hp j t]
    let y := Φ p N / Φ p (j+1) - trunc p (j+1) t
    change |(1-x) * _ - ((1-x) * _ + x * _)| ≤ _
    rw [← sub_sub, ← mul_sub]
    refine (abs_sub _ _).trans ?_
    have hb : |(1-x)*y| ≤ |y| := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr hx1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hx.le)
    refine (add_le_add (hb.trans ih) (boundary hp ht j)).trans ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem approx_uniform (hp : 3 ≤ p) {j N s t : ℕ} (hj : j ≤ N) (hs : s ≤ N) (ht : s ≤ t) :
    |Φ p N / Φ p j - trunc p j t| ≤
      2 * ((t : ℚ) + N) * (p : ℚ)^(-(s : ℤ)-1) := by
  refine (approx hp hj hs ht).trans ?_
  have := mul_nonneg (show (0 : ℚ) ≤ j by positivity) (zpow_pos (pos hp) (-(s : ℤ)-1)).le
  linarith only [this]

private theorem ratio_bound (hp : 3 ≤ p) (N j : ℕ) : |Φ p N / Φ p j| ≤ 2 := by
  rw [abs_of_pos (div_pos (Φ_pos hp _) (Φ_pos hp _)), div_le_iff₀ (Φ_pos hp _)]
  linarith only [(Φ_bounds hp N).2, Φ_lower hp j]

/-- The two Euler factors used in the dimension kernel. -/
theorem product_approx (hp : 3 ≤ p) {j b N s t : ℕ} (hj : j ≤ N) (hb : b ≤ N)
    (hs : s ≤ N) (ht : s ≤ t) :
    |Φ p N ^ 2 / (Φ p j * Φ p b) - trunc p j t * trunc p b t| ≤
      4 * ((t : ℚ) + N) * (t+2) * (p : ℚ)^(-(s : ℤ)-1) := by
  have he : Φ p N ^ 2 / (Φ p j * Φ p b) - trunc p j t * trunc p b t =
      (Φ p N / Φ p j - trunc p j t) * (Φ p N / Φ p b) +
      trunc p j t * (Φ p N / Φ p b - trunc p b t) := by
    rw [sq, ← div_mul_div_comm]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (approx_uniform hp hj hs ht) (ratio_bound hp N b)
    (abs_nonneg _) ((abs_nonneg _).trans (approx_uniform hp hj hs ht))
  have h₂ := mul_le_mul (trunc_bound hp j t) (approx_uniform hp hb hs ht)
    (abs_nonneg _) ((abs_nonneg _).trans (trunc_bound hp j t))
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

/-- Euler normalization of a single kernel term, with an arbitrary signed
power of p for the external normalization. -/
theorem kernel_approx (hp : 3 ≤ p) {j b N s t : ℕ} (hj : j ≤ N) (hb : b ≤ N)
    (hs : s ≤ N) (ht : s ≤ t) (e : ℤ) :
    |Φ p N ^ 2 * (p : ℚ)^e / (Φ p j * Φ p b) -
      ∑ u ∈ range (t+1), ∑ v ∈ range (t+1),
        (-1 : ℚ)^(u+v) *
          (p : ℚ)^(e - (j : ℤ)*u - B u - (b : ℤ)*v - B v) /
          (Φ p u * Φ p v)| ≤
      4 * ((t : ℚ) + N) * (t+2) * (p : ℚ)^(e - s - 1) := by
  have he :
      (p : ℚ)^e * (trunc p j t * trunc p b t) =
      ∑ u ∈ range (t+1), ∑ v ∈ range (t+1),
        (-1 : ℚ)^(u+v) *
          (p : ℚ)^(e - (j : ℤ)*u - B u - (b : ℤ)*v - B v) /
          (Φ p u * Φ p v) := by
    unfold trunc
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro v _
    have hex : e - (j : ℤ)*u - B u - (b : ℤ)*v - B v =
        e + (-(j : ℤ)*u - B u) + (-(b : ℤ)*v - B v) := by ring
    unfold term
    rw [hex, zpow_add₀ (pos hp).ne', zpow_add₀ (pos hp).ne', pow_add]
    ring
  rw [← he, mul_comm (Φ p N ^ 2), mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_pos (zpow_pos (pos hp) e)]
  refine (mul_le_mul_of_nonneg_left (product_approx hp hj hb hs ht)
    (zpow_pos (pos hp) e).le).trans ?_
  rw [mul_left_comm, ← zpow_add₀ (pos hp).ne', show e + (-(s : ℤ)-1) = e - s - 1 by ring]

theorem tendsto_scaled_error {j N s t : ℕ} (hj : j ≤ N) (hs : s ≤ N) (ht : s ≤ t)
    {d : ℤ} (hd : d ≤ s) :
    Tendsto (fun p : ℕ => (p : ℚ)^d * (Φ p N / Φ p j - trunc p j t)) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ => (p : ℚ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul (2 * ((t : ℚ) + N))
  rw [mul_zero] at h'
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 3] with p hp
  rw [Function.comp_apply, abs_mul, abs_of_pos (zpow_pos (pos hp) _)]
  refine (mul_le_mul_of_nonneg_left (approx_uniform hp hj hs ht)
    (zpow_pos (pos hp) d).le).trans ?_
  rw [mul_left_comm, ← zpow_add₀ (pos hp).ne', ← zpow_neg_one]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_lt hp).le (by omega))
    (by positivity)

open Shift in
/-- Specialization of the two finite sums to the integer rows of §5. -/
theorem shifted_approx (hp : 3 ≤ p) {j b N s t : ℕ} (hj : j ≤ N) (hb : b ≤ N)
    (hs : s ≤ N) (ht : s ≤ t) {a m k : ℤ} (α β : ℤ)
    (hD : (j : ℤ) = 2*m+a-k+1) (hb' : (b : ℤ) = m+k) :
    |Φ p N ^ 2 * (p : ℚ)^(kernelExponent (2*m+a-k) (m+k) α β - H a m) /
        (Φ p j * Φ p b) -
      ∑ u ∈ range (t+1), ∑ v ∈ range (t+1),
        (p : ℚ)^(-row a α β k u v * m) *
          ((-1 : ℚ)^(u+v) * (p : ℚ)^(rowExponent a α β k u v) /
            (Φ p u * Φ p v))| ≤
      4 * ((t : ℚ) + N) * (t+2) *
      (p : ℚ)^(kernelExponent (2*m+a-k) (m+k) α β - H a m - s - 1) := by
  have hx := kernel_approx hp hj hb hs ht
    (kernelExponent (2*m+a-k) (m+k) α β - H a m)
  rw [hD, hb'] at hx
  refine le_trans (le_of_eq ?_) hx
  congr 2
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he : kernelExponent (2*m+a-k) (m+k) α β - H a m -
      (2*m+a-k+1)*u - B u - (m+k)*v - B v =
      -row a α β k u v * m + rowExponent a α β k u v := by
    unfold B
    linarith only [expanded_shift a m k α β u v]
  rw [he, zpow_add₀ (pos hp).ne']
  ring

section Cutoff
open Shift

/-- Normalized power of the unexpanded kernel. -/
def power (a m k α β : ℤ) : ℤ :=
  kernelExponent (2*m+a-k) (m+k) α β - H a m

/-- The fixed k-window used by the quadratic tail estimate. -/
def window (a α β S : ℤ) : ℤ :=
  5 + 2*a + |2 * Shift.B a + 4*a + 2*ell α β| +
    2*|w α β+S+1| + 2*|β*a+0| + 1

/-- Degree allowance for the finitely many central values of k. This
depends on the column and last row, independently of m and the cutoffs. -/
def loss (a α β S : ℤ) : ℕ :=
  (Finset.Icc (-(window a α β S)) (window a α β S)).sup
    (fun k => (c a k + ell α β * k + β*a + k^2).toNat)

theorem omitted_exponent {a m k α β S u v : ℤ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hk : -m ≤ k) (hk' : k ≤ 2*m+a+1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hS : S < row a α β k u v) :
    -row a α β k u v * m + rowExponent a α β k u v ≤
      (loss a α β S : ℤ) - (S+1)*m := by
  have he := expanded_shift a m k α β u v
  by_cases hfar : window a α β S ≤ |k|
  · have hh := kernel_tail (α := α) (β := β) (s := S) (d := 0) ha hm hk' hfar
    have hu' := mul_nonneg (show 0 ≤ 2*m+a-k+1 by omega) hu
    have hv' := mul_nonneg (show 0 ≤ m+k by omega) hv
    have h1 : 0 ≤ Shift.B u := by
      have := twice_B u
      have := mul_nonneg hu (show 0 ≤ u+1 by omega)
      omega
    have h2 : 0 ≤ Shift.B v := by
      have := twice_B v
      have := mul_nonneg hv (show 0 ≤ v+1 by omega)
      omega
    linarith only [hh, hu', hv', h1, h2, he, Int.natCast_nonneg (loss a α β S)]
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge hfar)
    have hmem : k ∈ Finset.Icc (-(window a α β S)) (window a α β S) :=
      Finset.mem_Icc.mpr ⟨h₁.le,h₂.le⟩
    have hle : (c a k + ell α β * k + β*a + k^2).toNat ≤ loss a α β S :=
      Finset.le_sup (f := fun i => (c a i + ell α β * i + β*a + i^2).toNat) hmem
    have hle' : c a k + ell α β * k + β*a + k^2 ≤ (loss a α β S : ℤ) := by omega
    have ht := expanded_tail ha (show 0 ≤ m by omega) hu hv hS
    linarith only [hle', ht, he, sq_nonneg k]

/-- The finite Euler term, with its row power factored out. -/
def rowTerm (p : ℕ) (a m k α β : ℤ) (u v : ℕ) : ℚ :=
  (p : ℚ)^(-row a α β k u v * m) *
    ((-1 : ℚ)^(u+v) * (p : ℚ)^(rowExponent a α β k u v) /
      (Φ p u * Φ p v))

theorem rowTerm_bound (hp : 3 ≤ p) (a m k α β : ℤ) (u v : ℕ) :
    |rowTerm p a m k α β u v| ≤
      4 * (p : ℚ)^(-row a α β k u v * m + rowExponent a α β k u v) := by
  have h₁ := Φ_lower hp u
  have h₂ := Φ_lower hp v
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (Φ_pos hp u).le
  unfold rowTerm
  rw [abs_mul, abs_of_pos (zpow_pos (pos hp) _), abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos (zpow_pos (pos hp) _),
    abs_of_pos (mul_pos (Φ_pos hp u) (Φ_pos hp v)), ← mul_div_assoc, ← zpow_add₀ (pos hp).ne',
    div_le_iff₀ (mul_pos (Φ_pos hp u) (Φ_pos hp v))]
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (zpow_pos (pos hp) (-row a α β k u v * m + rowExponent a α β k u v)).le
  linarith only [h₄]

/-- The Euler sum after discarding every row above S. -/
def cut (p N : ℕ) (a m k α β S : ℤ) : ℚ :=
  ∑ u ∈ range (N+1), ∑ v ∈ range (N+1),
    if row a α β k u v ≤ S then rowTerm p a m k α β u v else 0

private theorem sum_bound {ι : Type*} (I : Finset ι) (f : ι → ℚ) (C : ℚ)
    (h : ∀ i ∈ I, |f i| ≤ C) :
    |∑ i ∈ I, f i| ≤ (I.card : ℚ) * C := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul I _ _ h)

private theorem cut_error (hp : 3 ≤ p) {a m k : ℤ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hk : -m ≤ k) (hk' : k ≤ 2*m+a+1) (α β S : ℤ) (N : ℕ) :
    |(∑ u ∈ range (N+1), ∑ v ∈ range (N+1), rowTerm p a m k α β u v) -
      cut p N a m k α β S| ≤
      ((N : ℚ)+1)^2 * 4 * (p : ℚ)^((loss a α β S : ℤ) - (S+1)*m) := by
  unfold cut
  rw [← sum_sub_distrib]
  let E := (loss a α β S : ℤ) - (S+1)*m
  let L := (range (N+1)).card
  have he : ((N : ℚ)+1)^2 * 4 * (p : ℚ)^E =
      (L : ℚ) * (L * (4 * (p : ℚ)^E)) := by
    dsimp only [L]
    rw [card_range, Nat.cast_succ]
    ring
  rw [he]
  apply sum_bound
  intro u _
  rw [← sum_sub_distrib]
  apply sum_bound
  intro v _
  by_cases h : row a α β k u v ≤ S
  · rw [ite_eq_left h, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (zpow_pos (pos hp) E).le
  rw [ite_eq_right h, sub_zero]
  refine (rowTerm_bound hp a m k α β u v).trans ?_
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_lt hp).le
    (omitted_exponent ha hm hk hk' (Int.natCast_nonneg u) (Int.natCast_nonneg v)
      (lt_of_not_ge h))) (by norm_num)

/-- The normalized summand in the original single-mark column. -/
def normalized (p N : ℕ) (a m k α β : ℤ) : ℚ :=
  Φ p N ^ 2 * (p : ℚ)^(power a m k α β) /
    (Φ p (2*m+a-k+1).toNat * Φ p (m+k).toNat)

def truncConstant (N : ℕ) : ℚ :=
  4 * ((N : ℚ) + N) * (N+2) + ((N : ℚ)+1)^2 * 4

theorem cut_approx (hp : 3 ≤ p) {a m k α β S : ℤ} {N : ℕ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hk : -m ≤ k) (hk' : k ≤ 2*m+a+1) (hN : 3*m+a+1 ≤ N)
    (hprec : power a m k α β + (S+1)*m ≤ N+1) :
    |normalized p N a m k α β - cut p N a m k α β S| ≤
      truncConstant N * (p : ℚ)^((loss a α β S : ℤ) - (S+1)*m) := by
  let j := (2*m+a-k+1).toNat
  let b := (m+k).toNat
  have hj : j ≤ N := by dsimp only [j]; omega
  have hb : b ≤ N := by dsimp only [b]; omega
  have hj' : (j : ℤ) = 2*m+a-k+1 := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = m+k := Int.toNat_of_nonneg (by omega)
  have hx := shifted_approx hp hj hb (le_refl N) (le_refl N) α β hj' hb'
  let T := ∑ u ∈ range (N+1), ∑ v ∈ range (N+1), rowTerm p a m k α β u v
  refine (abs_sub_le _ T _).trans ?_
  unfold truncConstant
  rw [add_mul]
  refine add_le_add (hx.trans ?_) (cut_error hp ha hm hk hk' α β S N)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply zpow_le_zpow_right₀ (one_lt hp).le
  unfold power at hprec
  omega

theorem normalized_column (hp : 3 ≤ p) (N : ℕ) {a m : ℤ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (α β : ℤ) :
    Φ p N ^ 2 * (p : ℚ)^(-H a m) * SingleMark.T p (3*m+a+1).toNat α β =
      ∑ k ∈ Icc (-m) (2*m+a+1), normalized p N a m k α β := by
  unfold SingleMark.T
  rw [mul_sum]
  refine sum_bij (fun b _ => (b : ℤ) - m) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_range] at hb
    rw [mem_Icc]
    omega
  · intro b hb d hd h
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨(m+k).toNat, mem_range.mpr (by omega), by omega⟩
  · intro b hb
    rw [mem_range] at hb
    have hD : SingleMark.D ((3*m+a+1).toNat-b) = 2*m+a-(b-m) := by
      unfold SingleMark.D
      omega
    have hb' : m + ((b : ℤ)-m) = b := by omega
    have hj : (2*m+a-((b : ℤ)-m)+1).toNat = (3*m+a+1).toNat-b := by omega
    unfold normalized power kernelExponent
    rw [hj, hb', Int.toNat_natCast, ← hD, zpow_sub₀ (pos hp).ne', zpow_neg]
    unfold SingleMark.kernelExp Shift.B SingleMark.B
    ring

/-- Coefficient of the error for one whole column. -/
def columnConstant (a m : ℤ) (N : ℕ) : ℚ :=
  ((Icc (-m) (2*m+a+1)).card : ℚ) * truncConstant N

theorem columnConstant_nonneg (a m : ℤ) (N : ℕ) : 0 ≤ columnConstant a m N := by
  unfold columnConstant truncConstant
  positivity

open RowRecovery in
theorem column_approx (hp : 3 ≤ p) {a m S r₀ : ℤ} {N : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hm : 1 ≤ m) (j : ℤ × ℤ)
    (hr : r₀ ≤ -w j.1 j.2 - 5) (hcut : 2*(S+w j.1 j.2)+12 ≤ m)
    (hN : 3*m+a+1 ≤ N)
    (hprec : ∀ k ∈ Icc (-m) (2*m+a+1), power a m k j.1 j.2 + (S+1)*m ≤ N+1) :
    |Φ p N ^ 2 * (p : ℚ)^(-H a m) * SingleMark.T p (3*m+a+1).toNat j.1 j.2 -
      ∑ s ∈ Icc r₀ S, (p : ℚ)^(-s*m) * numEntry a s j p| ≤
      columnConstant a m N * (p : ℚ)^((loss a j.1 j.2 S : ℤ) - (S+1)*m) := by
  have hcut' : 2*(S+w j.1 j.2)+12 ≤ (N : ℤ) := by omega
  rw [normalized_column hp N ha hm,
    ← box_sum_eq_rows ha ha' j p hr hcut hcut', ← sum_sub_distrib]
  unfold columnConstant
  rw [mul_assoc]
  apply sum_bound
  intro k hk
  have hk' := mem_Icc.mp hk
  simpa only [cut, rowTerm, numSummand, Int.toNat_natCast] using
    cut_approx hp ha hm hk'.1 hk'.2 hN (hprec k hk)


open RowRecovery

/-- Uniform exponent for a fixed finite column set and fixed growth degree. -/
def degreeAllowance (a S : ℤ) (cols : Finset (ℤ × ℤ)) (d : ℕ) : ℤ :=
  (d : ℤ) + (cols.sup fun j => loss a j.1 j.2 S : ℕ)

theorem combination_approx (hp : 3 ≤ p) {a m S l : ℤ} {N d : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hm : 1 ≤ m)
    (cols : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ)
    (hl : ∀ j ∈ cols, l ≤ -w j.1 j.2 - 5)
    (hw : ∀ j ∈ cols, |W j p| ≤ (p : ℚ)^d)
    (hcut : ∀ j ∈ cols, 2*(S+w j.1 j.2)+12 ≤ m)
    (hN : 3*m+a+1 ≤ N)
    (hprec : ∀ j ∈ cols, ∀ k ∈ Icc (-m) (2*m+a+1),
      power a m k j.1 j.2 + (S+1)*m ≤ N+1) :
    |(∑ j ∈ cols, W j p * SingleMark.T p (3*m+a+1).toNat j.1 j.2) *
        Φ p N ^ 2 * (p : ℚ)^(-H a m) -
        ∑ s ∈ Icc l S, (p : ℚ)^(-s*m) * numericalRow a s cols W p| ≤
      ((cols.card : ℚ) * columnConstant a m N) *
        (p : ℚ)^(degreeAllowance a S cols d - (S+1)*m) := by
  have he : (∑ s ∈ Icc l S, (p : ℚ)^(-s*m) * numericalRow a s cols W p) =
      ∑ j ∈ cols, W j p * (∑ s ∈ Icc l S, (p : ℚ)^(-s*m) * numEntry a s j p) := by
    simp only [numericalRow, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl (fun s _ => mul_left_comm _ _ _)
  rw [he, sum_mul, sum_mul, ← sum_sub_distrib, mul_assoc (cols.card : ℚ)]
  apply sum_bound
  intro j hj
  have hx := column_approx hp ha ha' hm j (hl j hj) (hcut j hj) hN (hprec j hj)
  rw [show W j p * SingleMark.T p (3*m+a+1).toNat j.1 j.2 * Φ p N ^ 2 *
      (p : ℚ)^(-H a m) = W j p * (Φ p N ^ 2 * (p : ℚ)^(-H a m) *
        SingleMark.T p (3*m+a+1).toNat j.1 j.2) by ring, ← mul_sub, abs_mul]
  refine (mul_le_mul (hw j hj) hx (abs_nonneg _) (pow_nonneg (pos hp).le _)).trans ?_
  rw [mul_left_comm, ← zpow_natCast (p : ℚ) d, ← zpow_add₀ (pos hp).ne']
  apply mul_le_mul_of_nonneg_left _ (columnConstant_nonneg _ _ _)
  apply zpow_le_zpow_right₀ (one_lt hp).le
  unfold degreeAllowance
  have := Finset.le_sup (f := fun i : ℤ × ℤ => loss a i.1 i.2 S) hj
  omega

/-- Finite Euler approximation of the complete normalized observation.
The degree allowance depends only on the fixed columns, growth and last row.
The product length and the numerical constant may depend additionally on m. -/
theorem expansion {a : ℕ} (ha : a ≤ 2) (cols : Finset (ℤ × ℤ))
    (W : ℤ × ℤ → ℕ → ℚ) {l : ℤ} (hl : ∀ j ∈ cols, l ≤ -w j.1 j.2 - 5)
    (hw : ∃ d : ℕ, ∀ᶠ (p : ℕ) in onePrimes, ∀ j ∈ cols, |W j p| ≤ (p : ℚ)^d) :
    ∀ S : ℤ, l ≤ S → ∃ C : ℤ, ∀ᶠ (m : ℕ) in atTop, ∃ N : ℕ, ∃ K : ℚ,
      ∀ᶠ (p : ℕ) in onePrimes,
        |(∑ j ∈ cols, W j p * SingleMark.T p (3*m+a+1) j.1 j.2) *
          SingleMark.Φ p N ^ 2 * (p : ℚ)^(-H a m) -
          ∑ s ∈ Icc l S, (p : ℚ)^(-s*m) * numericalRow a s cols W p| ≤
          K * (p : ℚ)^(C - (S+1)*m) := by
  obtain ⟨d,hw⟩ := hw
  intro S _
  refine ⟨degreeAllowance a S cols d, ?_⟩
  have hc : ∀ᶠ (m : ℕ) in atTop, ∀ j ∈ cols, 2*(S+w j.1 j.2)+12 ≤ (m : ℤ) := by
    apply (eventually_all_finset cols).mpr
    intro j _
    filter_upwards [eventually_ge_atTop (2*(S+w j.1 j.2)+12).toNat] with m hm
    omega
  filter_upwards [eventually_ge_atTop 1, hc] with m hm hcut
  have hn : ∀ᶠ (N : ℕ) in atTop, ∀ j ∈ cols,
      ∀ k ∈ Icc (-(m : ℤ)) (2*(m : ℤ)+a+1),
        power a m k j.1 j.2 + (S+1)*m ≤ (N : ℤ)+1 := by
    apply (eventually_all_finset cols).mpr
    intro j _
    apply (eventually_all_finset _).mpr
    intro k _
    filter_upwards [eventually_ge_atTop (power a m k j.1 j.2 + (S+1)*m).toNat] with N h
    omega
  obtain ⟨N,hprec,hN⟩ := (hn.and (eventually_ge_atTop (3*m+a+1))).exists
  refine ⟨N, (cols.card : ℚ) * columnConstant a m N, ?_⟩
  have h3 : ∀ᶠ (p : ℕ) in onePrimes, 3 ≤ p := onePrimes_le (eventually_ge_atTop 3)
  filter_upwards [hw,h3] with p hw' hp
  have hx := combination_approx hp (Int.natCast_nonneg a) (by omega : (a : ℤ) ≤ 2)
    (by omega : 1 ≤ (m : ℤ)) cols W hl hw' hcut (by omega : 3*(m : ℤ)+a+1 ≤ N) hprec
  rwa [show (3*(m : ℤ)+a+1).toNat = 3*m+a+1 by omega] at hx

end Cutoff

#print axioms approx
#print axioms kernel_approx
#print axioms tendsto_scaled_error
#print axioms shifted_approx
#print axioms omitted_exponent
#print axioms cut_approx
#print axioms normalized_column
#print axioms column_approx
#print axioms combination_approx
#print axioms expansion

end Porc.Euler

