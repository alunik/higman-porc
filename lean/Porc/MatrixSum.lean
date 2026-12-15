import Porc.Exponential
import Porc.Ordered

/-!
Section 6, equation (8), for the ordered multiplicity mass. A single expansion
at fixed residual dimension works for every positive vector, though the prime
threshold and progression for each equality may depend on that vector.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.MatrixSum
open Finset Filter Exponential

/-- The ordered mass after multiplying by the general linear group orders.
The artificial copy of the unit eigenvalue accounts for the subtraction of one. -/
def normalized {κ : Type} [Fintype κ] (r : ℕ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  Ordered.mass (r + (∑ i, m i) - 1) m p * ∏ i, Gaussian.G p (m i)

/-- The normalized ordered mass has an expansion of the form (8), and its
part at P, evaluated at m and divided by the normalizing product, is f.
The indexing family is allowed to vary with p. Only the possible matrix
entries and linear coefficients must be uniformly bounded. -/
def Realized {κ : Type} [Fintype κ] [LinearOrder κ]
    (r : ℕ) (P : κ → κ → ℕ) (m : κ → ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ (T : ℕ → Type) (A : ∀ p, Finset (T p)) (tag : ∀ p, T p → Column κ)
      (w : ∀ p, T p → ℚ),
    (∃ B : ℕ, ∀ᶠ p in onePrimes, ∀ t ∈ A p,
      (∀ i j, (tag p t).1 i j = (tag p t).1 j i) ∧
      (∀ i j, (tag p t).1 i j ≤ B) ∧ (∀ i, ((tag p t).2 i).natAbs ≤ B)) ∧
    (∀ d : κ → ℕ, (∀ i, 0 < d i) →
      normalized r d =ᶠ[onePrimes] fun p =>
        ∑ t ∈ A p, w p t * (p : ℚ) ^ exponent (tag p t).1 (tag p t).2 d) ∧
    matrixPart A tag w P m =ᶠ[onePrimes] f

theorem normalized_admissible
    (hist : ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v))
    {κ : Type} [Fintype κ] (r : ℕ) (m : κ → ℕ) (hm : ∀ i, 0 < m i) :
    Admissible (normalized r m) := by
  have hG (n : ℕ) : Admissible (fun p => Gaussian.G p n) :=
    Admissible.prod (range n) fun j _ =>
      (Admissible.arg.pow n).sub (Admissible.arg.pow j)
  exact (Ordered.admissible hist (r + (∑ i, m i) - 1) m hm).mul
    (Admissible.prod univ fun i _ => hG (m i))

/-- The histogram and the two enumeration identities in Realized suffice
even when some of the target multiplicities vanish. -/
theorem admissible
    (hist : ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v))
    {κ : Type} [Fintype κ] [LinearOrder κ]
    {r : ℕ} {P : κ → κ → ℕ} {m : κ → ℕ} {f : ℕ → ℚ}
    (h : Realized (κ := κ) r P m f) : Admissible f := by
  obtain ⟨T, A, tag, w, hb, hsum, hf⟩ := h
  exact (matrixPart_admissible A tag w hb
    (fun d hd => (normalized_admissible hist r d hd).congr (hsum d hd)) P m).congr hf

#print axioms normalized_admissible
#print axioms admissible

/-- One term of the normalized sum before the product in (7) is expanded.
The scalar coefficient includes any powers independent of the input vector. -/
structure Row (κ : Type) where
  P : κ → κ → ℕ
  linear : κ → ℤ
  height : κ → ℕ
  weight : ℚ

namespace Row

variable {κ : Type}

def Bounded (R : Row κ) (B : ℕ) : Prop :=
  (∀ i j, R.P i j = R.P j i) ∧ (∀ i j, R.P i j ≤ B) ∧
  (∀ i, (R.linear i).natAbs ≤ B) ∧ (∀ i, R.height i ≤ B)

/-- Each binomial factor has one coordinate and a nonnegative offset. -/
abbrev Factor (κ : Type) := Σ _ : κ, ℕ

variable [Fintype κ]

def factors (R : Row κ) : Finset (Factor κ) :=
  univ.sigma (fun i => range (R.height i))

theorem card_factors {R : Row κ} {B : ℕ} (h : R.Bounded B) :
    R.factors.card ≤ Fintype.card κ * B := by
  rw [factors, card_sigma]
  simpa using (sum_le_sum (s := univ) (f := R.height) (g := fun _ => B)
    (fun i _ => h.2.2.2 i))

variable [LinearOrder κ]

def value (R : Row κ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  R.weight * (p : ℚ) ^ exponent R.P R.linear m *
    ∏ i, ∏ a ∈ range (R.height i), (1 - (p : ℚ) ^ ((a : ℤ) - (m i : ℤ)))

/-- Negative summand multiplicities are excluded by the factor with offset m i. -/
theorem value_zero (R : Row κ) (m : κ → ℕ) (p : ℕ) {i : κ} (h : m i < R.height i) :
    R.value m p = 0 := by
  unfold value
  apply mul_eq_zero_of_right
  refine prod_eq_zero (mem_univ i) ?_
  exact prod_eq_zero (mem_range.mpr h) (by simp)

omit [Fintype κ] in
def loss (s : Finset (Factor κ)) (i : κ) : ℤ :=
  ∑ a ∈ s, if i = a.1 then 1 else 0

def tag (R : Row κ) (s : Finset (Factor κ)) : Column κ :=
  (R.P, fun i => R.linear i - loss s i)

def coeff (R : Row κ) (p : ℕ) (s : Finset (Factor κ)) : ℚ :=
  R.weight * ∏ a ∈ s, (-(p : ℚ) ^ a.2)

theorem tag_bound {R : Row κ} {B : ℕ} (hb : R.Bounded B)
    {s : Finset (Factor κ)} (hs : s ∈ R.factors.powerset) :
    (∀ i j, (R.tag s).1 i j = (R.tag s).1 j i) ∧
    (∀ i j, (R.tag s).1 i j ≤ B + Fintype.card κ * B) ∧
    ∀ i, ((R.tag s).2 i).natAbs ≤ B + Fintype.card κ * B := by
  refine ⟨hb.1, fun i j => (hb.2.1 i j).trans (Nat.le_add_right _ _), ?_⟩
  intro i
  have hn := hb.2.2.1 i
  have hc := ((card_filter_le s (fun a => i = a.1)).trans
    (card_le_card (mem_powerset.mp hs))).trans (card_factors hb)
  simp only [tag, loss, sum_boole]
  omega

theorem exponent_tag (R : Row κ) (s : Finset (Factor κ)) (m : κ → ℕ) :
    exponent (R.tag s).1 (R.tag s).2 m =
      exponent R.P R.linear m - ∑ a ∈ s, (m a.1 : ℤ) := by
  have h : (∑ i, loss s i * (m i : ℤ)) = ∑ a ∈ s, (m a.1 : ℤ) := by
    simp only [loss, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  simp only [tag, exponent, sub_mul, sum_add_distrib, sum_sub_distrib, h]
  ring

omit [Fintype κ] [LinearOrder κ] in
private theorem prod_expansion (s : Finset (Factor κ)) (m : κ → ℕ)
    {p : ℕ} (hp : (p : ℚ) ≠ 0) :
    (∏ a ∈ s, (-(p : ℚ) ^ ((a.2 : ℤ) - (m a.1 : ℤ)))) =
      (∏ a ∈ s, (-(p : ℚ) ^ a.2)) / (p : ℚ) ^ (∑ a ∈ s, (m a.1 : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, zpow_sub₀ hp, zpow_natCast,
      zpow_add₀ hp, ← neg_div, div_mul_div_comm]

theorem expand (R : Row κ) (m : κ → ℕ) {p : ℕ} (hp : (p : ℚ) ≠ 0) :
    R.value m p =
      ∑ s ∈ R.factors.powerset, R.coeff p s *
        (p : ℚ) ^ exponent (R.tag s).1 (R.tag s).2 m := by
  have h : R.value m p = R.weight * (p : ℚ) ^ exponent R.P R.linear m *
      ∏ a ∈ R.factors, (1 + (-(p : ℚ) ^ ((a.2 : ℤ) - (m a.1 : ℤ)))) := by
    simp only [value, factors, prod_sigma, sub_eq_add_neg]
  rw [h, prod_one_add, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_expansion s m hp, coeff, exponent_tag, zpow_sub₀ hp]
  ring

end Row

section Family

open scoped Classical

variable {κ : Type} [Fintype κ] [LinearOrder κ]
  {T : ℕ → Type} (I : ∀ p, Finset (T p)) (R : ∀ p, T p → Row κ)

abbrev Index (T κ : Type) := Σ _ : T, Finset (Row.Factor κ)

def terms (p : ℕ) : Finset (Index (T p) κ) :=
  (I p).sigma fun t => (R p t).factors.powerset

def tag (p : ℕ) (z : Index (T p) κ) : Column κ := (R p z.1).tag z.2

def coeff (p : ℕ) (z : Index (T p) κ) : ℚ := (R p z.1).coeff p z.2

def total (d : κ → ℕ) (p : ℕ) : ℚ :=
  ∑ t ∈ I p, (R p t).value d p

def part (P : κ → κ → ℕ) (d : κ → ℕ) (p : ℕ) : ℚ :=
  (∑ t ∈ I p with (R p t).P = P, (R p t).value d p) / ∏ i, Gaussian.G p (d i)

theorem total_expand (d : κ → ℕ) {p : ℕ} (hp : (p : ℚ) ≠ 0) :
    total I R d p = ∑ z ∈ terms I R p, coeff R p z * (p : ℚ) ^
      exponent (tag R p z).1 (tag R p z).2 d := by
  unfold total terms
  rw [sum_sigma]
  exact sum_congr rfl fun t _ => Row.expand (R p t) d hp

theorem part_expand (P : κ → κ → ℕ) (d : κ → ℕ) {p : ℕ} (hp : (p : ℚ) ≠ 0) :
    part I R P d p = matrixPart (terms I R) (tag R) (coeff R) P d p := by
  unfold part matrixPart terms
  rw [sum_filter, sum_filter, sum_sigma]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (R p t).P = P
  · simp only [tag, Row.tag, h, ite_true]
    simpa only [coeff, Row.tag, h] using Row.expand (R p t) d hp
  · simp [tag, Row.tag, h]

end Family

#print axioms Row.expand
#print axioms part_expand
section Rows

variable {κ : Type} [Fintype κ] [LinearOrder κ]
  {T : ℕ → Type} (I : ∀ p, Finset (T p)) (R : ∀ p, T p → Row κ)

/-- A bounded list of core rows suffices to realize a matrix part. Neither
the height cutoffs nor the polynomial factors need to be expanded by callers. -/
theorem Realized.of_rows {r : ℕ} {P : κ → κ → ℕ} {m : κ → ℕ} {f : ℕ → ℚ}
    (hb : ∃ B : ℕ, ∀ᶠ p in onePrimes, ∀ t ∈ I p, (R p t).Bounded B)
    (h : ∀ d : κ → ℕ, (∀ i, 0 < d i) → normalized r d =ᶠ[onePrimes] total I R d)
    (hf : part I R P m =ᶠ[onePrimes] f) : Realized r P m f := by
  refine ⟨fun p => Index (T p) κ, terms I R, tag R, coeff R, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hb
    refine ⟨B + Fintype.card κ * B, ?_⟩
    filter_upwards [hB] with p hp z hz
    obtain ⟨ht, hs⟩ := mem_sigma.mp hz
    exact Row.tag_bound (hp z.1 ht) hs
  · intro d hd
    apply (h d hd).trans
    filter_upwards [(eventually_gt_atTop 0).filter_mono onePrimes_le] with p hp
    exact total_expand I R d (by exact_mod_cast hp.ne')
  · refine EventuallyEq.trans ?_ hf
    filter_upwards [(eventually_gt_atTop 0).filter_mono onePrimes_le] with p hp
    exact (part_expand I R P m (by exact_mod_cast hp.ne')).symm

#print axioms Realized.of_rows
end Rows


section Normalization

open Gaussian

/-- The reciprocal order contributed by the repeated lines. Here h is the
shifted top dimension of the core and z is the sum of the two dimensions
appearing in the shear exponent in (3). -/
def repeated (p m h z : ℕ) : ℚ :=
  if h ≤ m then 1 / (G p (m-h) * (p : ℚ) ^ ((m-h) * z)) else 0

/-- Separate the first h factors of the general linear group product. -/
theorem split_gl {p : ℕ} (hp : 2 ≤ p) (h s : ℕ) :
    G p (h+s) =
      ((p : ℚ) ^ ((h+s)*h) *
        ∏ a ∈ range h, (1 - (p : ℚ) ^ ((a : ℤ) - ((h+s : ℕ) : ℤ)))) *
      ((p : ℚ) ^ (h*s) * G p s) := by
  have hq := q_ne_zero hp
  have hpow (n u : ℕ) : (p : ℚ) ^ (n*u) = ∏ _a ∈ range u, (p : ℚ)^n := by
    rw [prod_const, card_range, pow_mul]
  unfold G
  rw [prod_range_add]
  congr 1
  · rw [hpow (h+s) h, ← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    rw [mul_sub, mul_one, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
    simp only [mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  · rw [hpow h s, ← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    simp only [mul_sub, pow_add]

/-- Equation (7), including the zero arising when fewer than h copies are
available. The exponent is written as its constant and linear terms. -/
theorem repeated_normalize {p : ℕ} (hp : 2 ≤ p) (m h z : ℕ) :
    repeated p m h z * G p m =
      (p : ℚ) ^ ((h : ℤ) * z - (h : ℤ)^2 + (2 * (h : ℤ) - z) * m) *
      ∏ a ∈ range h, (1 - (p : ℚ) ^ ((a : ℤ) - (m : ℤ))) := by
  by_cases hh : h ≤ m
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [repeated, ite_eq_left hh, Nat.add_sub_cancel_left, split_gl hp h s]
    have he : (h : ℤ) * z - (h : ℤ)^2 + (2 * (h : ℤ) - z) * ((h+s : ℕ) : ℤ) =
        (((h+s)*h : ℕ) : ℤ) + ((h*s : ℕ) : ℤ) - ((s*z : ℕ) : ℤ) := by
      push_cast
      ring
    have hq := q_ne_zero hp
    have hg := G_ne_zero hp s
    rw [he, zpow_sub₀ hq, zpow_add₀ hq, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp
  · have hzero : (∏ a ∈ range h, (1 - (p : ℚ) ^ ((a : ℤ) - (m : ℤ)))) = 0 :=
      prod_eq_zero (mem_range.mpr (not_le.mp hh)) (by simp)
    rw [repeated, ite_eq_right hh, zero_mul, hzero, mul_zero]

end Normalization

#print axioms repeated_normalize

/-- A summand before multiplying by the general linear group orders.
The coordinates of shear are the sums t_i + z_i in (3). -/
structure Core (κ : Type) where
  P : κ → κ → ℕ
  linear : κ → ℤ
  height : κ → ℕ
  shear : κ → ℕ
  weight : ℚ

namespace Core
variable {κ : Type}

def Bounded (c : Core κ) (B : ℕ) : Prop :=
  (∀ i j, c.P i j = c.P j i) ∧ (∀ i j, c.P i j ≤ B) ∧
  (∀ i, (c.linear i).natAbs ≤ B) ∧ (∀ i, c.height i ≤ B) ∧ (∀ i, c.shear i ≤ B)

def shift (c : Core κ) (i : κ) : ℤ := 2 * (c.height i : ℤ) - c.shear i

def offset (c : Core κ) (i : κ) : ℤ :=
  (c.height i : ℤ) * c.shear i - (c.height i : ℤ)^2

variable [Fintype κ]

def row (c : Core κ) (p : ℕ) : Row κ where
  P := c.P
  linear := fun i => c.linear i + c.shift i
  height := c.height
  weight := c.weight * (p : ℚ) ^ (∑ i, c.offset i)

theorem row_bounded {c : Core κ} {B : ℕ} (h : c.Bounded B) (p : ℕ) :
    (c.row p).Bounded (4 * B) := by
  obtain ⟨hP, hp, hl, hh, hs⟩ := h
  refine ⟨hP, fun i j => (hp i j).trans (by omega), ?_, fun i => (hh i).trans (by omega)⟩
  intro i
  have := hl i
  have := hh i
  have := hs i
  simp only [row, shift]
  omega

variable [LinearOrder κ]

def value (c : Core κ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  c.weight * (p : ℚ) ^ exponent c.P c.linear m *
    ∏ i, repeated p (m i) (c.height i) (c.shear i)

/-- Multivariate form of (7). The identity includes every boundary coordinate. -/
theorem normalize (c : Core κ) (m : κ → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    c.value m p * (∏ i, Gaussian.G p (m i)) = (c.row p).value m p := by
  have hq := Gaussian.q_ne_zero hp
  have hprod : (∏ i, repeated p (m i) (c.height i) (c.shear i)) *
      (∏ i, Gaussian.G p (m i)) =
        (p : ℚ) ^ (∑ i, (c.offset i + c.shift i * (m i : ℤ))) *
        ∏ i, ∏ a ∈ range (c.height i), (1 - (p : ℚ) ^ ((a : ℤ) - (m i : ℤ))) := by
    rw [← prod_mul_distrib, ← Exponential.prod_zpow _ hq, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => repeated_normalize hp _ _ _
  have he : exponent c.P c.linear m + (∑ i, (c.offset i + c.shift i * (m i : ℤ))) =
      (∑ i, c.offset i) + exponent (c.row p).P (c.row p).linear m := by
    simp only [row, exponent, add_mul, sum_add_distrib]
    ring
  unfold value
  rw [mul_assoc, hprod, ← mul_assoc, mul_assoc c.weight, ← zpow_add₀ hq, he,
    zpow_add₀ hq, ← mul_assoc c.weight]
  rfl

end Core
#print axioms Core.normalize

section CoreRows
open scoped Classical

variable {κ : Type} [Fintype κ] [LinearOrder κ] {T : ℕ → Type}
  (I : ∀ p, Finset (T p)) (C : ∀ p, T p → Core κ)

/-- Use summands of the original ordered mass, before either the
normalization or the expansion of the factors in (7). -/
theorem Realized.of_cores {r : ℕ} {P : κ → κ → ℕ} {m : κ → ℕ} {f : ℕ → ℚ}
    (hb : ∃ B : ℕ, ∀ᶠ p in onePrimes, ∀ t ∈ I p, (C p t).Bounded B)
    (h : ∀ d : κ → ℕ, (∀ i, 0 < d i) →
      Ordered.mass (r + (∑ i, d i) - 1) d =ᶠ[onePrimes]
        fun p => ∑ t ∈ I p, (C p t).value d p)
    (hf : (fun p => ∑ t ∈ I p with (C p t).P = P, (C p t).value m p)
      =ᶠ[onePrimes] f) : Realized r P m f := by
  refine Realized.of_rows I (fun p t => (C p t).row p) ?_ ?_ ?_
  · obtain ⟨B, hB⟩ := hb
    refine ⟨4 * B, ?_⟩
    filter_upwards [hB] with p hp t ht
    exact Core.row_bounded (hp t ht) p
  · intro d hd
    filter_upwards [h d hd, (eventually_ge_atTop 2).filter_mono onePrimes_le] with p he hp
    unfold normalized total
    rw [he, sum_mul]
    exact sum_congr rfl fun t _ => Core.normalize (C p t) d hp
  · refine EventuallyEq.trans ?_ hf
    filter_upwards [(eventually_ge_atTop 2).filter_mono onePrimes_le] with p hp
    have hG : (∏ i, Gaussian.G p (m i)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _ => Gaussian.G_ne_zero hp _)
    unfold part
    rw [div_eq_iff hG, sum_mul]
    exact sum_congr rfl fun t _ => (Core.normalize (C p t) m hp).symm

#print axioms Realized.of_cores
end CoreRows
end Porc.MatrixSum

