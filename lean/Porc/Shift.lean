import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The integer exponents in the dimension inversion of §5.
Here `a` is the residue in {0,1,2}, and the two offsets are
`D = 2*m+a-k` and `b = m+k`. The formulas include the endpoint D = -1.
-/

namespace Porc.Shift

def B (x : ℤ) : ℤ := x * (x+1) / 2

theorem twice_B (x : ℤ) : 2 * B x = x * (x+1) := by
  unfold B
  obtain ⟨y, hy⟩ : ∃ y : ℤ, x * (x+1) = 2*y := by
    have h : x = 2*(x/2) ∨ x = 2*(x/2)+1 := by omega
    rcases h with h | h
    · refine ⟨(x/2)*(x+1), ?_⟩
      linear_combination (x+1)*h
    · refine ⟨x*(x/2+1), ?_⟩
      linear_combination x*h
  rw [hy]
  omega

def w (α β : ℤ) : ℤ := α + 2*β

def ell (α β : ℤ) : ℤ := α - β

def H (a m : ℤ) : ℤ :=
  2*m^3 + (2*a-4)*m^2 + (B a - 4*a)*m - a^2

def L (a k : ℤ) : ℤ := 3*B k - (4+a)*k

def c (a k : ℤ) : ℤ := k*B k - (3+a)*k^2 + (B a + 2*a)*k

def kernelExponent (D b α β : ℤ) : ℤ :=
  b*B D - b^2 - D^2 + α*b + β*D

def correction (a k u v : ℤ) : ℤ :=
  -k*v - B v + (k-a-1)*u - B u

def row (a α β k u v : ℤ) : ℤ := L a k - w α β + 2*u + v

def rowExponent (a α β k u v : ℤ) : ℤ :=
  c a k + ell α β*k + β*a + correction a k u v

theorem twice_L (a k : ℤ) :
    2 * L a k = 3*k^2 - (5+2*a)*k := by
  unfold L
  linear_combination 3 * twice_B k

theorem twice_c (a k : ℤ) :
    2 * c a k = k^3 - (5+2*a)*k^2 + (a^2 + 5*a)*k := by
  unfold c
  linear_combination k * twice_B k + k * twice_B a

theorem L_formula (a k : ℤ) :
    L a k = (3*k^2 - (5+2*a)*k) / 2 := by
  have := twice_L a k
  omega

theorem c_formula (a k : ℤ) :
    c a k = (k^3 - 5*k^2) / 2 - a*k^2 + (B a + 2*a)*k := by
  have h : 2 * (c a k + a*k^2 - (B a + 2*a)*k) = k^3 - 5*k^2 := by
    unfold c
    linear_combination k * twice_B k
  omega

theorem column_injective {α β α' β' : ℤ}
    (hw : w α β = w α' β') (hl : ell α β = ell α' β') :
    α = α' ∧ β = β' := by
  unfold w at hw
  unfold ell at hl
  omega

/-- The shift identity before the two Euler products are expanded. -/
theorem kernel_shift (a m k α β : ℤ) :
    kernelExponent (2*m+a-k) (m+k) α β =
      H a m - (L a k - w α β)*m + c a k + ell α β*k + β*a := by
  unfold kernelExponent H w ell
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (m+k) * twice_B (2*m+a-k) - m * twice_B a +
    m * twice_L a k - twice_c a k

/-- Both Euler factors, with u from D+1 and v from b. -/
theorem expanded_shift (a m k α β u v : ℤ) :
    kernelExponent (2*m+a-k) (m+k) α β -
        (2*m+a-k+1)*u - B u - (m+k)*v - B v =
      H a m - row a α β k u v * m + rowExponent a α β k u v := by
  rw [kernel_shift]
  unfold row rowExponent correction
  ring

theorem kernel_range (a m k : ℤ) :
    (-1 ≤ 2*m+a-k ∧ 0 ≤ m+k) ↔ -m ≤ k ∧ k ≤ 2*m+a+1 := by
  omega

/-- The negative quadratic bound on the tail before the Euler expansion. -/
theorem quadratic_loss {a m k : ℤ} (ha : 0 ≤ a) (hk : k ≤ 2*m+a+1) :
    2 * (-m*L a k + c a k) ≤
        -m*k^2 + ((5+2*a)*m + 2*B a + 4*a)*k := by
  have h := mul_nonneg (show 0 ≤ 2*m+5+2*a-k by omega) (sq_nonneg k)
  linear_combination h - m * twice_L a k + twice_c a k - k * twice_B a

theorem L_difference (a j k : ℤ) :
    2 * (L a j - L a k) = (j-k)*(3*(j+k) - (5+2*a)) := by
  linear_combination twice_L a j - twice_L a k

theorem c_difference (a j k : ℤ) :
    2 * (c a k - c a j) =
      (k-j)*(k^2 + k*j + j^2 - (5+2*a)*(k+j) + a^2 + 5*a) := by
  linear_combination twice_c a k - twice_c a j

theorem c_step (a k : ℤ) :
    2 * (c a k - c a (k-1)) =
      3*k^2 - (13+4*a)*k + 6 + 7*a + a^2 := by
  rw [c_difference]
  ring

theorem c_step_lower {a k : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hk : 21 ≤ k) :
    k^2 ≤ c a k - c a (k-1) := by
  have hp := mul_nonneg (show 0 ≤ k - (13+4*a) by omega)
    (show 0 ≤ k by omega)
  linarith only [c_step a k, hp, ha, sq_nonneg a]

/-- For large K, c(K) bounds the whole half-line to its left, even
though c need not be monotone on that whole half-line. -/
theorem c_left_bound {a j K : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hK : 9 ≤ K) (hj : j ≤ K) : c a j ≤ c a K := by
  have hsq := mul_nonneg (show 0 ≤ K-(5+2*a) by omega)
    (show 0 ≤ K+(5+2*a) by omega)
  have h : 0 ≤ K^2 + K*j + j^2 - (5+2*a)*(K+j) + a^2 + 5*a := by
    linarith only [hsq, sq_nonneg (K+j-(5+2*a)), sq_nonneg j, sq_nonneg a, ha]
  have h' := mul_nonneg (sub_nonneg.mpr hj) h
  rw [← c_difference] at h'
  omega

theorem L_sublevel {a j k : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hk : 3 ≤ k) (h : L a j ≤ L a k) : -k ≤ j ∧ j ≤ k := by
  have h' : (j-k)*(3*(j+k) - (5+2*a)) ≤ 0 := by
    rw [← L_difference]
    omega
  constructor
  · by_contra! hj
    exact (not_lt.mpr h') (mul_pos_of_neg_of_neg (by omega) (by omega))
  · by_contra! hj
    exact (not_lt.mpr h') (mul_pos (by omega) (by omega))

/-- Complete a single square, valid for both signs of j. -/
theorem correction_loss {a j k u v : ℤ} (ha : 0 ≤ a)
    (hj : -k ≤ j) (hj' : j ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * correction a j u v ≤ k^2 := by
  have h := mul_nonneg (show 0 ≤ k+j by omega) (sub_nonneg.mpr hj')
  unfold correction
  linarith only [h, sq_nonneg (j-u+v), twice_B v, twice_B u,
    mul_nonneg hu hv, mul_nonneg ha hu, hu, hv]

/-- The cost of every smaller k' on the chosen row includes a gap
of at least k²/2 even after both Euler factors are expanded. -/
theorem lower_k_loss {a k j α β u v : ℤ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hk : 21 ≤ k)
    (hj : j < k) (hL : L a j ≤ L a k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * (rowExponent a α β j u v - ell α β*j - β*a) ≤ 2*c a k - k^2 := by
  obtain ⟨hj₁, hj₂⟩ := L_sublevel ha ha' (by omega : 3 ≤ k) hL
  have h₁ := c_left_bound ha ha' (show 9 ≤ k-1 by omega) (show j ≤ k-1 by omega)
  have h₂ := c_step_lower ha ha' hk
  have h₃ := correction_loss ha hj₁ hj₂ hu hv
  unfold rowExponent
  linarith only [h₁, h₂, h₃]

@[simp] theorem correction_zero (a k : ℤ) : correction a k 0 0 = 0 := by
  simp [correction, B]

@[simp] theorem row_zero (a α β k : ℤ) : row a α β k 0 0 = L a k - w α β := by
  simp [row]

/-- Lexicographic selection first by w and then by ell. The additive d
and d₀ are the degrees at infinity of the rational column coefficients. -/
theorem peak_comparison {a k M α₀ β₀ d₀ α β d j u v : ℤ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hk : 21 ≤ k) (hM : 8*M < k)
    (hl₀ : |ell α₀ β₀| ≤ M) (hd₀ : |β₀*a+d₀| ≤ M)
    (hl : |ell α β| ≤ M) (hd : |β*a+d| ≤ M)
    (hw : w α β ≤ w α₀ β₀) (he : w α β = w α₀ β₀ → ell α β ≤ ell α₀ β₀)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : row a α β j u v = L a k - w α₀ β₀) :
    (α = α₀ ∧ β = β₀ ∧ j = k ∧ u = 0 ∧ v = 0) ∨
    d + rowExponent a α β j u v < d₀ + rowExponent a α₀ β₀ k 0 0 := by
  have hk₀ : 0 < k := by omega
  have hM₀ := le_trans (abs_nonneg _) hl
  have h₁ := (abs_le.mp hd₀).1
  have h₂ := (abs_le.mp hd).2
  unfold row at hs
  have hL : L a j ≤ L a k := by omega
  obtain ⟨hj₁, hj₂⟩ := L_sublevel ha ha' (by omega : 3 ≤ k) hL
  rcases lt_or_eq_of_le hj₂ with hj | hj
  · right
    have hlower := lower_k_loss (α := α) (β := β) ha ha' hk hj hL hu hv
    have hlin : ell α β * j ≤ M * k := by
      calc
        _ ≤ |ell α β * j| := le_abs_self _
        _ = |ell α β| * |j| := abs_mul _ _
        _ ≤ M*k := mul_le_mul hl (abs_le.mpr ⟨hj₁, hj₂⟩) (abs_nonneg _) hM₀
    have hlin₀ := mul_le_mul_of_nonneg_right (abs_le.mp hl₀).1 hk₀.le
    have hgap : 4*M*(k+1) < k^2 := by
      linarith only [mul_lt_mul_of_pos_right hM hk₀, mul_nonneg hM₀
        (show 0 ≤ k-1 by omega)]
    unfold rowExponent at hlower ⊢
    rw [correction_zero]
    linarith only [hlower, hlin, hlin₀, hgap, h₁, h₂]
  · subst j
    have hw' : w α β = w α₀ β₀ := by omega
    have he' := he hw'
    have hu' : u = 0 := by omega
    have hv' : v = 0 := by omega
    subst u
    subst v
    rcases lt_or_eq_of_le he' with he' | he'
    · right
      have hp := mul_le_mul_of_nonneg_right
        (show ell α β + 1 ≤ ell α₀ β₀ by omega) hk₀.le
      unfold rowExponent
      linarith only [h₁, h₂, hM, hM₀, hp]
    · obtain ⟨hα, hβ⟩ := column_injective hw' he'
      exact Or.inl ⟨hα, hβ, rfl, rfl, rfl⟩

/-- For any nonempty finite support of a rational relation, and any
assigned degrees of its nonzero coefficients, a single column wins on
every sufficiently late row of the indicated form. -/
theorem exists_dominant_row (a : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) (d : ℤ × ℤ → ℤ) :
    ∃ p ∈ S, ∃ K : ℤ, ∀ k : ℤ, K ≤ k →
      ∀ t ∈ S, ∀ j u v : ℤ, 0 ≤ u → 0 ≤ v →
        row a t.1 t.2 j u v = L a k - w p.1 p.2 →
          (t = p ∧ j = k ∧ u = 0 ∧ v = 0) ∨
          d t + rowExponent a t.1 t.2 j u v <
            d p + rowExponent a p.1 p.2 k 0 0 := by
  obtain ⟨p₁, hp₁, hw⟩ := S.exists_max_image (fun t => w t.1 t.2) hS
  let S' := S.filter (fun t => w t.1 t.2 = w p₁.1 p₁.2)
  have hS' : S'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, rfl⟩⟩
  obtain ⟨p, hp', he⟩ := S'.exists_max_image (fun t => ell t.1 t.2) hS'
  obtain ⟨hp, hpw⟩ := Finset.mem_filter.mp hp'
  let bound := fun t : ℤ × ℤ => max |ell t.1 t.2| |t.2*a + d t|
  obtain ⟨b, _, hb⟩ := S.exists_max_image bound hS
  have hb' (t) (ht : t ∈ S) :
      |ell t.1 t.2| ≤ bound b ∧ |t.2*a+d t| ≤ bound b :=
    max_le_iff.mp (hb t ht)
  refine ⟨p, hp, 21 + 8 * bound b, ?_⟩
  intro k hk t ht j u v hu hv hs
  have hM := le_trans (abs_nonneg _) (hb' p hp).1
  have hw' : w t.1 t.2 ≤ w p.1 p.2 := hpw.symm ▸ hw t ht
  have he' (h : w t.1 t.2 = w p.1 p.2) : ell t.1 t.2 ≤ ell p.1 p.2 :=
    he t (Finset.mem_filter.mpr ⟨ht, h.trans hpw⟩)
  rcases peak_comparison ha ha' (by omega : 21 ≤ k) (by omega : 8 * bound b < k)
    (hb' p hp).1 (hb' p hp).2 (hb' t ht).1 (hb' t ht).2 hw' he' hu hv hs with
      ⟨h₁, h₂, hj, hu', hv'⟩ | h
  · exact Or.inl ⟨Prod.ext h₁ h₂, hj, hu', hv'⟩
  · exact Or.inr h

/-- A uniform lower bound on the row, retaining growth in all three
indices. This is useful both for finiteness and for truncating the tails. -/
theorem row_growth {a k u v : ℤ} (α β : ℤ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) :
    k^2 + 4*u + 2*v ≤ 2 * (row a α β k u v + w α β) + 11 := by
  have hsq := mul_nonneg (show 0 ≤ 9-(5+2*a) by omega)
    (show 0 ≤ 9+(5+2*a) by omega)
  unfold row
  linarith only [hsq, twice_L a k, sq_nonneg (4*k-(5+2*a))]

/-- Finite index set for A_s at one column. -/
def terms (a α β s : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let t := 2 * (s + w α β) + 12
  ((Finset.Icc (-t) t) ×ˢ (Finset.Icc 0 t) ×ˢ (Finset.Icc 0 t)).filter
    (fun p => row a α β p.1 p.2.1 p.2.2 = s)

theorem mem_terms {a α β s k u v : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    (k,u,v) ∈ terms a α β s ↔ 0 ≤ u ∧ 0 ≤ v ∧ row a α β k u v = s := by
  simp only [terms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, ⟨hu, _⟩, hv, _⟩, hs⟩
    exact ⟨hu, hv, hs⟩
  · rintro ⟨hu, hv, hs⟩
    have hh := row_growth (k := k) (u := u) (v := v) α β ha ha'
    rw [hs] at hh
    have hn := sq_nonneg k
    have h₁ : k ≤ k^2 + 1 := by linarith only [hn, sq_nonneg (k-1)]
    have h₂ : -k ≤ k^2 + 1 := by linarith only [hn, sq_nonneg (k+1)]
    omega

/-- A global polynomial majorant for the unshifted kernel, at all
integer values in its summation range. -/
def majorant (n : ℤ) : ℤ := 4*n^3 - 24*n^2 + 57*n + 31

theorem majorant_difference (n t : ℤ) :
    majorant n - majorant t =
      (n-t) * (3*(n+t-4)^2 + (n-t)^2 + 9) := by
  unfold majorant
  ring

theorem majorant_mono {n t : ℤ} (h : t ≤ n) : majorant t ≤ majorant n := by
  rw [← sub_nonneg, majorant_difference]
  exact mul_nonneg (sub_nonneg.mpr h)
    (by linarith only [sq_nonneg (n+t-4), sq_nonneg (n-t)])

theorem majorant_decomposition (D b : ℤ) :
    majorant (D+b) - 54 * kernelExponent D b 0 0 =
      (3*D+15)*(D-2*b)^2 +
      (D+b)*((D-2*b)^2 + 15*(D-2*b)+57) + 31 := by
  unfold majorant kernelExponent
  linear_combination -27*b * twice_B D

theorem kernel_upper {D b : ℤ} (hD : -1 ≤ D) (hb : 0 ≤ b) :
    54 * kernelExponent D b 0 0 ≤ majorant (D+b) := by
  by_cases h : 0 ≤ D+b
  · rw [← sub_nonneg, majorant_decomposition]
    have hl : 0 ≤ (D-2*b)^2 + 15*(D-2*b)+57 := by
      linarith only [sq_nonneg (2*(D-2*b)+15)]
    exact add_nonneg (add_nonneg
      (mul_nonneg (show 0 ≤ 3*D+15 by omega) (sq_nonneg _))
      (mul_nonneg h hl)) (by decide)
  · have h₁ : D = -1 := by omega
    have h₂ : b = 0 := by omega
    subst D
    subst b
    decide

/-- The range R > J admits a uniform bound with loss 2m² up to
explicit lower-order terms. -/
theorem omitted_kernel_bound {a m D b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hm : 0 ≤ m) (hD : -1 ≤ D) (hb : 0 ≤ b) (h : D+b ≤ 3*m+a-1) :
    kernelExponent D b 0 0 ≤ 2*m^3 + (2*a-6)*m^2 + 7*m + 2 := by
  have hu := le_trans (kernel_upper hD hb) (majorant_mono h)
  unfold majorant at hu
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with h₁ | h₁ | h₁ <;>
    subst a <;> linarith only [hu, hm]

/-- Far enough from the centre, all terms are below the desired
truncation precision, even including a fixed additive degree. -/
theorem kernel_tail {a m k α β s d : ℤ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hk : k ≤ 2*m+a+1)
    (hfar : 5 + 2*a + |2*B a+4*a+2*ell α β| + 2*|w α β+s+1| +
      2*|β*a+d| + 1 ≤ |k|) :
    kernelExponent (2*m+a-k) (m+k) α β + d ≤ H a m - (s+1)*m := by
  have hp : 1 ≤ |k| := by
    have h₁ := abs_nonneg (2*B a+4*a+2*ell α β)
    have h₂ := abs_nonneg (w α β+s+1)
    have h₃ := abs_nonneg (β*a+d)
    omega
  have hm' : 0 ≤ m := by omega
  have hmk : 1 ≤ m*|k| := one_le_mul_of_one_le_of_one_le hm hp
  have h₁ : (5+2*a)*m*k ≤ (5+2*a)*m*|k| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by omega) hm')
  have h₂ : (2*B a+4*a+2*ell α β)*k ≤ |2*B a+4*a+2*ell α β| * (m*|k|) := by
    calc
      _ ≤ |(2*B a+4*a+2*ell α β)*k| := le_abs_self _
      _ = |2*B a+4*a+2*ell α β| * |k| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) hm) (abs_nonneg _)
  have h₃ : (w α β+s+1)*m ≤ |w α β+s+1| * (m*|k|) :=
    mul_le_mul (le_abs_self _) (le_mul_of_one_le_right hm' hp) hm' (abs_nonneg _)
  have h₄ : β*a+d ≤ |β*a+d| * (m*|k|) :=
    le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hmk)
  have h₅ := mul_le_mul_of_nonneg_right hfar (show 0 ≤ m*|k| by omega)
  have h₆ : |k| * (m*|k|) = m*k^2 := by
    rw [mul_left_comm, ← sq, sq_abs]
  rw [h₆] at h₅
  rw [kernel_shift]
  linarith only [quadratic_loss ha hk, h₁, h₂, h₃, h₄, h₅, hmk]

/-- At bounded k the row cutoff already gives the desired factor of m.
The Euler correction is uniformly bounded in u and v. -/
theorem expanded_tail {a m k α β u v s : ℤ} (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : s < row a α β k u v) :
    2 * (kernelExponent (2*m+a-k) (m+k) α β -
        (2*m+a-k+1)*u - B u - (m+k)*v - B v) ≤
    2*(H a m - (s+1)*m + c a k + ell α β*k + β*a) + k^2 := by
  have hh := mul_le_mul_of_nonneg_right (show s+1 ≤ row a α β k u v by omega) hm
  have ht := correction_loss ha
    (show -|k| ≤ k by exact neg_abs_le _) (le_abs_self k) hu hv
  rw [sq_abs] at ht
  rw [expanded_shift]
  unfold rowExponent
  linarith only [hh, ht]

section Rank
open RatFunc Finset
noncomputable section

/-- The formal Euler denominator at infinity. -/
def phi (u : ℕ) : RatFunc ℚ :=
  ∏ i ∈ range u, (1 - X ^ (-((i : ℤ)+1)))

private theorem degree_pow {x : RatFunc ℚ} (hx : x ≠ 0) (n : ℕ) :
    intDegree (x^n) = n * intDegree x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, intDegree_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ]
    ring

theorem degree_X_zpow (d : ℤ) :
    intDegree ((X : RatFunc ℚ)^d) = d := by
  cases d with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, degree_pow X_ne_zero, intDegree_X, mul_one]
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, zpow_neg, intDegree_inv,
      zpow_natCast, degree_pow X_ne_zero, intDegree_X, mul_one]

private theorem phi_factor (i : ℕ) :
    let x := (X : RatFunc ℚ)^(-((i : ℤ)+1))
    1-x ≠ 0 ∧ intDegree (1-x) = 0 := by
  intro x
  have hd : intDegree x < 0 := by
    unfold x
    rw [degree_X_zpow]
    omega
  have hn : 1-x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, intDegree_one] at hd
    exact lt_irrefl _ hd
  refine ⟨hn, ?_⟩
  have hx : x ≠ 0 := zpow_ne_zero _ X_ne_zero
  have h₁ := intDegree_add_le (x := 1) (y := -x) (neg_ne_zero.mpr hx)
    (by rwa [← sub_eq_add_neg])
  have h₂ := intDegree_add_le (x := 1-x) (y := x) hx
    (by rw [sub_add_cancel]; exact one_ne_zero)
  rw [← sub_eq_add_neg, intDegree_one, intDegree_neg] at h₁
  rw [sub_add_cancel, intDegree_one] at h₂
  omega

theorem phi_degree (n : ℕ) : phi n ≠ 0 ∧ intDegree (phi n) = 0 := by
  induction n with
  | zero => simp [phi]
  | succ n ih =>
    rw [show phi (n+1) = phi n * (1 - X ^ (-((n : ℤ)+1))) by
      simp only [phi, prod_range_succ]]
    refine ⟨mul_ne_zero ih.1 (phi_factor n).1, ?_⟩
    rw [intDegree_mul ih.1 (phi_factor n).1, ih.2, (phi_factor n).2, add_zero]

/-- The rational function contributed by a single triple (k,u,v). -/
def summand (a : ℤ) (p : ℤ × ℤ) (z : ℤ × ℤ × ℤ) : RatFunc ℚ :=
  (-1 : RatFunc ℚ)^(z.2.1.toNat + z.2.2.toNat) *
    X ^ rowExponent a p.1 p.2 z.1 z.2.1 z.2.2 /
    (phi z.2.1.toNat * phi z.2.2.toNat)

theorem summand_degree (a : ℤ) (p : ℤ × ℤ) (z : ℤ × ℤ × ℤ) :
    summand a p z ≠ 0 ∧ intDegree (summand a p z) =
      rowExponent a p.1 p.2 z.1 z.2.1 z.2.2 := by
  have hs := pow_ne_zero (z.2.1.toNat + z.2.2.toNat) (neg_ne_zero.mpr
    (one_ne_zero : (1 : RatFunc ℚ) ≠ 0))
  have hx := zpow_ne_zero (rowExponent a p.1 p.2 z.1 z.2.1 z.2.2)
    (X_ne_zero : (X : RatFunc ℚ) ≠ 0)
  obtain ⟨hu, hdu⟩ := phi_degree z.2.1.toNat
  obtain ⟨hv, hdv⟩ := phi_degree z.2.2.toNat
  unfold summand
  refine ⟨div_ne_zero (mul_ne_zero hs hx) (mul_ne_zero hu hv), ?_⟩
  rw [intDegree_div (mul_ne_zero hs hx) (mul_ne_zero hu hv),
    intDegree_mul hs hx, intDegree_mul hu hv, hdu, hdv, degree_X_zpow,
    degree_pow (neg_ne_zero.mpr one_ne_zero), intDegree_neg, intDegree_one]
  ring

/-- The row matrix multiplying the unknown coefficients in A_s. -/
def entry (a s : ℤ) (p : ℤ × ℤ) : RatFunc ℚ :=
  ∑ z ∈ terms a p.1 p.2 s, summand a p z

private theorem degree_sum_lt {ι : Type*} (t : Finset ι) (f : ι → RatFunc ℚ)
    (D : ℤ) (hb : ∀ i ∈ t, intDegree (f i) < D)
    (h : ∑ i ∈ t, f i ≠ 0) : intDegree (∑ i ∈ t, f i) < D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h
  | @insert i t hi ih =>
    rw [sum_insert hi] at h ⊢
    have hi' := hb i (mem_insert_self _ _)
    by_cases hz : ∑ j ∈ t, f j = 0
    · rwa [hz, add_zero]
    · exact lt_of_le_of_lt (intDegree_add_le hz h)
        (max_lt hi' (ih (fun j hj => hb j (mem_insert_of_mem hj)) hz))

private theorem sum_ne_of_peak {ι : Type*} (t : Finset ι) (f : ι → RatFunc ℚ)
    (i : ι) (hi : i ∈ t) (h : f i ≠ 0)
    (hb : ∀ j ∈ t, j ≠ i → intDegree (f j) < intDegree (f i)) :
    ∑ j ∈ t, f j ≠ 0 := by
  classical
  intro hz
  have he : ∑ j ∈ t.erase i, f j = -f i := by
    exact eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ hi).trans hz)
  have hl := degree_sum_lt (t.erase i) f (intDegree (f i))
    (fun j hj => hb j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    (he.symm ▸ neg_ne_zero.mpr h)
  rw [he, intDegree_neg] at hl
  exact (lt_irrefl _ hl)

/-- No nonempty support of a rational relation can vanish on all rows.
The proof picks a row with a unique term of maximal degree. -/
theorem nonzero_row {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    (f : ℤ × ℤ → RatFunc ℚ) (hf : ∀ p ∈ S, f p ≠ 0) :
    ∃ s : ℤ, ∑ p ∈ S, f p * entry a s p ≠ 0 := by
  obtain ⟨p, hp, k, hpeak⟩ := exists_dominant_row a ha ha' S hS (fun p => intDegree (f p))
  let s := L a k - w p.1 p.2
  refine ⟨s, ?_⟩
  let I := fun p : ℤ × ℤ => terms a p.1 p.2 s
  let F := fun t : (Σ _ : ℤ × ℤ, ℤ × ℤ × ℤ) => f t.1 * summand a t.1 t.2
  let i : (Σ _ : ℤ × ℤ, ℤ × ℤ × ℤ) := ⟨p,k,0,0⟩
  have hi : i ∈ S.sigma I := mem_sigma.mpr
    ⟨hp, (mem_terms ha ha').mpr ⟨le_rfl, le_rfl, row_zero _ _ _ _⟩⟩
  have hF : F i ≠ 0 := mul_ne_zero (hf p hp) (summand_degree _ _ _).1
  have hs : ∑ p ∈ S, f p * entry a s p = ∑ t ∈ S.sigma I, F t := by
    rw [sum_sigma]
    exact sum_congr rfl (fun p _ => by
      simp only [entry, mul_sum, I, F])
  rw [hs]
  apply sum_ne_of_peak _ F i hi hF
  rintro ⟨t,j,u,v⟩ ht hne
  obtain ⟨ht₁, ht₂⟩ := mem_sigma.mp ht
  obtain ⟨hu,hv,hr⟩ := (mem_terms ha ha').mp ht₂
  rcases hpeak k le_rfl t ht₁ j u v hu hv hr with ⟨rfl,rfl,rfl,rfl⟩ | hl
  · exact False.elim (hne rfl)
  · change intDegree (f t * summand a t (j,u,v)) < intDegree (f p * summand a p (k,0,0))
    rw [intDegree_mul (hf t ht₁) (summand_degree _ _ _).1,
        intDegree_mul (hf p hp) (summand_degree _ _ _).1,
        (summand_degree _ _ _).2, (summand_degree _ _ _).2]
    exact hl

/-- Full column rank of the complete family of rows over ℚ(X). -/
theorem full_rank {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → RatFunc ℚ)
    (h : ∀ s : ℤ, ∑ p ∈ S, f p * entry a s p = 0) :
    ∀ p ∈ S, f p = 0 := by
  classical
  intro p hp
  by_contra hn
  let U := S.filter fun t => f t ≠ 0
  have hU : U.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hn⟩⟩
  obtain ⟨s, hs⟩ := nonzero_row ha ha' U hU f (fun _ ht => (mem_filter.mp ht).2)
  apply hs
  rw [← h s]
  apply sum_subset (filter_subset _ _)
  intro t ht hnt
  have hz : f t = 0 := by
    by_contra ht'
    exact hnt (mem_filter.mpr ⟨ht, ht'⟩)
  rw [hz, zero_mul]

/-- Each column coordinate has an exact finite left inverse over ℚ(X).
This is the form used after the finite-row extraction in §5. -/
theorem finite_inverse {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∈ S) :
    ∃ (T : Finset ℤ) (g : ℤ → RatFunc ℚ), ∀ q ∈ S,
      ∑ s ∈ T, g s * entry a s q = if q = p then 1 else 0 := by
  classical
  let e := fun t q : ℤ × ℤ => if q = t then (1 : RatFunc ℚ) else 0
  let V := fun s => ∑ q ∈ S, entry a s q • e q
  have hV (s : ℤ) (q : ℤ × ℤ) (hq : q ∈ S) : V s q = entry a s q := by
    simp [V, e, Finset.sum_apply, hq]
  have hspan : e p ∈ Submodule.span (RatFunc ℚ) (Set.range V) := by
    by_contra hn
    obtain ⟨f, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hne
    refine full_rank ha ha' S (fun q => f (e q)) ?_ p hp
    intro s
    have hf : f (V s) = 0 := LinearMap.mem_ker.mp (hker
      (Submodule.subset_span (Set.mem_range_self s)))
    simp only [V, map_sum, map_smul, smul_eq_mul] at hf
    simpa only [mul_comm] using hf
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨g.support, g, ?_⟩
  intro q hq
  have hh := congrFun hg q
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hV _ q hq] at hh
  exact hh

end
end Rank

#print axioms kernel_shift
#print axioms expanded_shift
#print axioms quadratic_loss
#print axioms c_step_lower
#print axioms c_left_bound
#print axioms L_sublevel
#print axioms correction_loss
#print axioms lower_k_loss
#print axioms peak_comparison
#print axioms exists_dominant_row
#print axioms mem_terms
#print axioms kernel_upper
#print axioms omitted_kernel_bound
#print axioms kernel_tail
#print axioms expanded_tail
#print axioms summand_degree
#print axioms nonzero_row
#print axioms full_rank
#print axioms finite_inverse

end Porc.Shift
