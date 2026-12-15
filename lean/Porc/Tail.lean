import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Numerical part of the finite-group estimate in notes/DirectTail.md.
All dimensions are coerced to rationals before doing the polynomial estimates.
The cardinality statement below takes explicit per-stratum encoding bounds
as its input. It does not assume a bound for the union of the rejected strata.
-/

set_option autoImplicit false

namespace Porc.Tail

def peak (n : ℚ) : ℚ := 2 * n^3 / 27

def pairs (d : ℚ) : ℚ := d * (d - 1) / 2

/-- Number of triples meeting a fixed set of k of the d coordinates. -/
def rankLoss (d k : ℚ) : ℚ :=
  k*d^2/2 - d*k^2/2 + k^3/6 - d*k + k^2/2 + k/3

theorem rankLoss_eq (d k : ℚ) :
    rankLoss d k = d*(d-1)*(d-2)/6 - (d-k)*(d-k-1)*(d-k-2)/6 := by
  unfold rankLoss
  ring

def Balanced (n d w δ : ℚ) : Prop :=
  n ≤ 2*d ∧ |2*w-d| ≤ d/500000 ∧ δ ≤ d/1000000

/-- Natural parameter restrictions for a group of order p^n, derived subgroup
of order p^w and Frattini quotient of dimension d. -/
structure Size (n d w δ : ℚ) : Prop where
  d0 : 0 ≤ d
  w0 : 0 ≤ w
  δ0 : 0 ≤ δ
  total : d + w + δ = n

namespace Size

variable {n d w δ : ℚ} (h : Size n d w δ)
include h

theorem nonneg : 0 ≤ n := by linarith [h.d0, h.w0, h.δ0, h.total]
theorem d_le : d ≤ n := by linarith [h.w0, h.δ0, h.total]
theorem w_le : w ≤ n := by linarith [h.d0, h.δ0, h.total]

theorem peak_gap :
    w*d^2/2 + 2*δ*n^2/27 + (d - 2*w)^2*(4*d+w)/54 ≤ peak n := by
  have h₀ := h.nonneg
  have h₁ := h.d0
  have h₂ := h.w0
  have h₃ := h.δ0
  have h₄ : 0 ≤ δ*(d+w)*(n+d+w) := by positivity
  unfold peak
  linear_combination (2/27)*(n^2 + n*(d+w) + (d+w)^2)*h.total + (2/27)*h₄

theorem peak_upper : w*d^2/2 + 2*δ*n^2/27 ≤ peak n := by
  have hd := h.d0
  have hw := h.w0
  have h₁ : 0 ≤ (d - 2*w)^2*(4*d+w)/54 := by positivity
  linarith only [h.peak_gap, h₁]

theorem pairs_upper : w*pairs d + 2*δ*n^2/27 ≤ peak n := by
  unfold pairs
  linarith only [h.peak_upper, mul_nonneg h.w0 h.d0]

omit h in
theorem w_bounds (hb : Balanced n d w δ) : 499*d/1000 ≤ w ∧ w ≤ 501*d/1000 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb.2.1
  constructor <;> linarith only [hl,hr]

end Size

/-- The sparse half of the generator range. -/
theorem left_half {n d w : ℚ} (hd : 0 ≤ d) (hd' : 2*d ≤ n) (hw : w ≤ n-d) :
    w*d^2/2 ≤ n^3/16 := by
  have hn : 0 ≤ n := by linarith
  have h₀ : 0 ≤ (n-2*d)*(n^2+2*d*(n-2*d)) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith)))
  linarith only [h₀, mul_le_mul_of_nonneg_right hw (sq_nonneg d)]

theorem Size.off_gap {n d w δ : ℚ} (h : Size n d w δ) (ho : ¬ Balanced n d w δ) :
    w*d^2/2 + n^3/100000000000000 ≤ peak n := by
  have hn := h.nonneg
  have hn3 := pow_nonneg hn 3
  by_cases hd : n ≤ 2*d
  · have hdg := mul_nonneg h.δ0 (sq_nonneg n)
    by_cases hδ : δ ≤ d/1000000
    · have hh : d/500000 < |2*w-d| := lt_of_not_ge fun hf => ho ⟨hd,hf,hδ⟩
      have hs : (n/1000000)^2 ≤ (d-2*w)^2 := by
        rw [← sq_abs (d-2*w), abs_sub_comm]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hmul := mul_le_mul hs (show 2*n ≤ 4*d+w by linarith [h.w0])
        (by positivity) (sq_nonneg _)
      linarith only [h.peak_gap, hdg, hn3, hmul]
    · have hmul := mul_le_mul_of_nonneg_right
        (show n/2000000 ≤ δ by linarith) (sq_nonneg n)
      linarith only [h.peak_upper, hmul, hn3]
  · have hw : w ≤ n-d := by linarith [h.total, h.δ0]
    unfold peak
    linarith only [left_half h.d0 (le_of_not_ge hd) hw, hn3]

/-- Cubic part after the low-rank slots and the cyclic row constraints. -/
def sims (d w s b : ℚ) : ℚ :=
  (w-s)*d^2/2 + s*(w^2-b^2)/2 - (w-b)*s^2/2

private theorem right_sims {n d w δ s b : ℚ} (h : Size n d w δ)
    (hd : n ≤ 2*d) (hs : 0 ≤ s) (hb : b ≤ w) : sims d w s b ≤ w*d^2/2 := by
  have hwd : w ≤ d := by linarith [h.total, h.δ0]
  have h₀ := mul_nonneg hs (sub_nonneg.mpr (pow_le_pow_left₀ h.w0 hwd 2))
  have h₁ := mul_nonneg hs (sq_nonneg b)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg s)
  unfold sims
  linarith only [h₀,h₁,h₂]

private theorem left_vertex {n d s : ℚ} (hn : 0 < n)
    (hd' : 2*d ≤ n) (hs : s ≤ d) :
    (n-d)*d^2/2 + s*(n^2-2*n*d)/2 - s^2*(n-d)/2 ≤ n^3/16 := by
  by_cases h : 7*d ≤ 2*n
  · have h₀ : 0 ≤ n^2-2*n*d-(d+s)*(n-d) := by
      have h₁ := mul_nonneg (show 0 ≤ n-7*d/2 by linarith)
        (show 0 ≤ n-d/2 by linarith)
      have h₂ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ n-d by linarith)
      linarith only [h₁,h₂,sq_nonneg d]
    have h₃ := mul_nonneg (sub_nonneg.mpr hs) h₀
    have h₄ := mul_nonneg hn.le (sq_nonneg (n-4*d))
    linarith only [h₃,h₄]
  · have h₀ : 0 ≤ 4*d^3-6*d^2*n+5*d*n^2-n^3 := by
      have h₁ : 0 ≤ (d-2*n/7)*((2*d-17*n/14)^2+419*n^2/196) :=
        mul_nonneg (by linarith) (by positivity)
      linarith only [h₁,pow_nonneg hn.le 3]
    have h₁ := mul_nonneg (show 0 ≤ n-2*d by linarith) h₀
    have h₂ := sq_nonneg (n^2-2*n*d-2*s*(n-d))
    apply le_of_mul_le_mul_left _ (show 0 < n-d by linarith)
    linarith only [h₁,h₂]

private theorem left_sims {n d w δ s b : ℚ} (h : Size n d w δ)
    (hn : 0 < n) (hd : 2*d ≤ n) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hsb : s ≤ b+4) :
    sims d w s b ≤ n^3/16 + 2*n^2 := by
  have h₀ : sims d w s b ≤ sims d (n-d) s b := by
    have h₁ : 0 ≤ d^2+s*(n-d+w)-s^2 := by
      have hw : 0 ≤ n-d+w := by linarith [h.w0]
      linarith only [pow_le_pow_left₀ hs hsd 2, mul_nonneg hs hw]
    have h₂ := mul_nonneg (show 0 ≤ n-d-w by linarith [h.total,h.δ0]) h₁
    unfold sims
    linarith only [h₂]
  have h₁ := mul_nonneg (mul_nonneg hs hb) (show 0 ≤ 4+b-s by linarith)
  have h₂ := mul_le_mul (hsd.trans h.d_le) (hbw.trans h.w_le) hb hn.le
  have h₃ := left_vertex hn hd hsd
  unfold sims at *
  linarith only [h₀,h₁,h₂,h₃]

/-- Sims' estimate for the two possible generator ranges. -/
theorem sims_gap {n d w δ s b : ℚ} (h : Size n d w δ) (hn : 0 < n)
    (ho : ¬ Balanced n d w δ) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hsb : s ≤ b+4) :
    sims d w s b + n^3/100000000000000 ≤ peak n + 2*n^2 := by
  rcases le_total n (2*d) with hd | hd
  · linarith only [right_sims h hd hs hbw, h.off_gap ho, sq_nonneg n]
  · unfold peak
    linarith only [left_sims h hn hd hs hsd hb hbw hsb, pow_nonneg hn.le 3]

/-- Short-generator norm, central commutator and cyclic equation savings in (8).
The same formula applies to the smaller quotient used for lifting actions. -/
def commLoss (d d₀ x t k : ℚ) : ℚ :=
  x*pairs d + t*pairs d₀ + rankLoss d k

structure Central (n d w δ u d₀ x t k : ℚ) : Prop extends Size n d w δ where
  bal : Balanced n d w δ
  short : d - δ ≤ d₀
  short_le : d₀ ≤ d
  x0 : 0 ≤ x
  t0 : 0 ≤ t
  k0 : 0 ≤ k
  sum : x+t+k = u
  uw : u ≤ w

namespace Central

variable {n d w δ u d₀ x t k : ℚ} (h : Central n d w δ u d₀ x t k)
include h

theorem u0 : 0 ≤ u := by linarith only [h.sum,h.x0,h.t0,h.k0]
theorem ku : k ≤ u := by linarith only [h.sum,h.x0,h.t0]
theorem xu : x ≤ u-k := by linarith only [h.sum,h.t0]
theorem u_le : u ≤ n := h.uw.trans h.toSize.w_le
theorem ud : u ≤ 501*d/1000 := h.uw.trans (Size.w_bounds h.bal).2

theorem du : d*u ≤ n^2 := by
  rw [sq]
  exact mul_le_mul h.toSize.d_le h.u_le h.u0 h.toSize.nonneg

theorem comm_bound :
    u*d^2/2 - d*k^2/2 + k^3/6 - d*u - d^2*u/1000000 ≤ commLoss d d₀ x t k := by
  have hd := h.d0
  have ht := h.t0
  have hk := h.k0
  have hx := h.x0
  have hδ := h.δ0
  have h₀ : d^2/2 - d*δ - d/2 ≤ pairs d₀ := by
    have hv := mul_nonneg (show 0 ≤ d by exact hd)
      (show 0 ≤ d₀-(d-δ) from sub_nonneg.mpr h.short)
    unfold pairs
    linarith only [hv,sq_nonneg (d-d₀),h.short_le]
  have h₁ := mul_le_mul_of_nonneg_left h₀ ht
  have h₂ := mul_nonneg (show 0 ≤ u-t by linarith only [h.sum,h.x0,h.k0])
    (show 0 ≤ d^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h.bal.2.2 (show 0 ≤ d*t by positivity)
  unfold commLoss rankLoss pairs at *
  linear_combination
    (d - d^2/2)*h.sum + h₁ + (1/1000000)*h₂ + h₃ +
    (1/2)*mul_nonneg hd hx + (1/2)*mul_nonneg hd ht +
    (1/2)*sq_nonneg k + (1/3)*hk

/-- The total classified exponent apart from the common quadratic costs.
This corresponds to the uncompressed action arrays in (9). -/
theorem large_bound :
    w*pairs d + w*x^2/2 + d*(u*w-u^2/2) - commLoss d d₀ x t k ≤
      w*pairs d + 2*d^2*u/1000000 - u^3/6 + n^2 := by
  have hu := h.u0
  have hd := h.d0
  have hk := h.k0
  have hw := h.w0
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp h.bal.2.1).2
    (show 0 ≤ d*u by positivity)
  have h₁ : x^2 ≤ u^2-k^2 := by
    linarith only [pow_le_pow_left₀ h.x0 h.xu 2, mul_nonneg hk (sub_nonneg.mpr h.ku)]
  have h₂ : 0 ≤ u^2-k^2 := sub_nonneg.mpr (pow_le_pow_left₀ hk h.ku 2)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hw
  have h₄ := mul_nonneg (show 0 ≤ 2*d-2*w-u by
    linarith only [(Size.w_bounds h.bal).2,h.ud,h.d0]) h₂
  have h₅ : 0 ≤ (u-k)^2*(u+2*k) := by positivity
  linarith only [h.comm_bound,h.du,h₀,h₃,h₄,h₅]

theorem large_gap (hbig : d ≤ 100*u) :
    w*pairs d + w*x^2/2 + d*(u*w-u^2/2) - commLoss d d₀ x t k +
      n^3/100000000 ≤ peak n + n^2 := by
  have hd := h.d0
  have hu := h.u0
  have hn := h.toSize.nonneg
  have h₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hbig 2) hu
  have h₁ := pow_le_pow_left₀ hn (show n ≤ 200*u by linarith only [h.bal.1,hbig]) 3
  linarith only [h.large_bound,h.toSize.pairs_upper,h₀,h₁,pow_nonneg hu 3,
    mul_nonneg h.δ0 (sq_nonneg n)]

/-- Small central quotient followed by the action lifts in Section 5.2. -/
theorem small_gap (hs : 100*u ≤ d) :
    w*pairs d + 2*d*u^2 + w*u^2/2 + w*(u*(u+3)/2) - commLoss d d₀ x t k +
      2*(u+δ)*n^2/27 ≤ peak n + 3*n^2 := by
  have hu := h.u0
  have hd := h.d0
  have hk := h.k0
  have hw := h.w0
  have h₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk h.ku 2) hd
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ d*u by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show w ≤ d by
    linarith only [(Size.w_bounds h.bal).2,hd]) (sq_nonneg u)
  have h₃ := mul_le_mul h.toSize.w_le h.u_le hu h.toSize.nonneg
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.toSize.nonneg h.bal.1 2) hu
  linarith only [h.toSize.pairs_upper,h.comm_bound,h.du,h₀,h₁,h₂,h₃,h₄,
    pow_nonneg hk 3, mul_nonneg (sq_nonneg d) hu,sq_nonneg n]

end Central

/-- Converting the three-coordinate count to the rational polynomial above. -/
theorem cast_choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ)*(n-1)*(n-2)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 2, Nat.cast_add, Nat.cast_choose_two, ih, Nat.cast_succ]
    ring

theorem rankLoss_cast {d k : ℕ} (h : k ≤ d) :
    rankLoss d k = (d.choose 3 : ℚ) - ((d-k).choose 3 : ℚ) := by
  rw [rankLoss_eq, cast_choose_three, cast_choose_three, Nat.cast_sub h]

/-- The exact slots charged to the s-generator subgroup, apart from
power words, marking, and the encodings of the s-4 low-rank matrices. -/
def simsSlots (d w s b : ℚ) : ℚ :=
  (w-(s-4))*pairs d + s*(pairs w-pairs b) -
    (w-b)*((s-4)*(s-2)-pairs (s-4))

theorem simsSlots_gap {n d w δ s b : ℚ} (h : Size n d w δ) (hn : 1 ≤ n)
    (ho : ¬ Balanced n d w δ) (hs : 4 ≤ s) (hsd : s ≤ d)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hsb : s ≤ b+4) :
    simsSlots d w s b + n^3/100000000000000 ≤ peak n + 7*n^2 := by
  have h₀ := sims_gap h (by linarith) ho (by linarith) hsd hb hbw hsb
  have h₁ := mul_nonneg (show 0 ≤ w-s+4 by linarith) h.d0
  have h₂ := pow_le_pow_left₀ h.d0 h.d_le 2
  have h₃ := mul_le_mul (show w-b ≤ n by linarith [h.w_le])
    (show s+2 ≤ 3*n by linarith [h.d_le]) (by linarith) h.nonneg
  unfold sims at h₀
  unfold simsSlots pairs
  linarith only [h₀,h₁,h₂,h₃]

theorem fewSlots_gap {n d w δ s : ℚ} (h : Size n d w δ)
    (ho : ¬ Balanced n d w δ) (hs : 0 ≤ s)
    (hsmall : s ≤ n/100000000000000000+1) :
    w*pairs d + s*w^2 + n^3/1000000000000000 ≤ peak n + n^2 := by
  have h₁ := mul_le_mul hsmall (pow_le_pow_left₀ h.w0 h.w_le 2) (sq_nonneg _)
    (hs.trans hsmall)
  unfold pairs
  linarith only [h.off_gap ho,h₁,mul_nonneg h.w0 h.d0,pow_nonneg h.nonneg 3]

/- The common exponent cost H includes all power and automorphism words.
We allow any nonnegative H to make it possible to use looser encodings. -/
def radius (A H : ℚ) : ℚ := 14*(A+H+10)
def margin (A H : ℚ) : ℚ := A+3*radius A H+H+12
def pairCut (A H : ℚ) : ℚ := 20*margin A H
def defect (A H : ℚ) : ℚ := 2*pairCut A H + radius A H + 64*margin A H
def threshold (A H : ℚ) : ℚ := 1000000000000000*(A+H+20)

structure Range (A H n : ℚ) : Prop where
  A0 : 0 ≤ A
  H0 : 0 ≤ H
  large : threshold A H ≤ n

namespace Range

variable {A H n : ℚ} (h : Range A H n)
include h

theorem one : 1 ≤ n := by
  have h₀ := h.large
  unfold threshold at h₀
  linarith only [h₀,h.A0,h.H0]

theorem gap :
    (A+H+20)*n^2 ≤ n^3/1000000000000000 := by
  have h₀ := mul_le_mul_of_nonneg_right h.large (sq_nonneg n)
  unfold threshold at h₀
  linarith only [h₀]

theorem small_parameters : 100*(pairCut A H + radius A H+1) ≤ n := by
  have h₀ := h.large
  unfold threshold at h₀
  unfold pairCut margin radius
  linarith only [h.A0,h.H0,h₀]

theorem margin_pos : 0 < margin A H := by
  unfold margin radius
  linarith only [h.A0,h.H0]

theorem scale : (A+H+4)*n^2 ≤ 2*radius A H*n^2/27 := by
  have h₀ : A+H+4 ≤ 2*radius A H/27 := by
    unfold radius
    linarith only [h.A0,h.H0]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg n)]

theorem mark_sizes {d w δ c : ℚ} (sc : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A H ≤ c) :
    n/5 ≤ c ∧ n/2 < d-2*pairCut A H ∧ 4 ≤ n := by
  have h₀ := h.small_parameters
  have h₁ := h.margin_pos
  have h₂ := Size.w_bounds hb
  have h₃ : 0 ≤ radius A H := by
    unfold radius
    linarith only [h.A0,h.H0]
  have h₄ : 0 < pairCut A H := by unfold pairCut; linarith only [h₁]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h₀,h₁,h₂.1,h₂.2,h₃,h₄,hc,sc.total,sc.δ0,hb.2.2]

theorem mark_pairs {d w δ c : ℚ} (sc : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A H ≤ c) :
    margin A H*n^2 ≤ c*pairCut A H*(d-2*pairCut A H) := by
  obtain ⟨hc',hd,hn⟩ := h.mark_sizes sc hb hc
  have h₀ := mul_le_mul hc' (show n/4 ≤ d-2*pairCut A H by linarith only [hd,hn])
    (show 0 ≤ n/4 by linarith only [hn]) (show 0 ≤ c by linarith only [hc',hn])
  have h₁ := mul_le_mul_of_nonneg_right h₀ h.margin_pos.le
  unfold pairCut at *
  linarith only [h₁]

theorem mark_rank {d w δ c e r l : ℚ} (sc : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A H ≤ c)
    (he : d-2*pairCut A H ≤ e)
    (hr : r ≤ 2*pairCut A H + radius A H + l)
    (hbad : e ≤ n/2 ∨ defect A H < r) :
    margin A H*n^2 ≤ l*pairs (d-2*pairCut A H) := by
  obtain ⟨_,hd,hn⟩ := h.mark_sizes sc hb hc
  have hl : 64*margin A H ≤ l := by
    unfold defect at hbad
    rcases hbad with he' | hr'
    · linarith only [he',hd,he]
    · linarith only [hr',hr]
  have hd' := mul_le_mul hd.le (show n/4 ≤ d-2*pairCut A H-1 by linarith only [hd,hn])
    (show 0 ≤ n/4 by linarith only [hn])
    (show 0 ≤ d-2*pairCut A H by linarith only [hd,hn])
  have hm := h.margin_pos
  have h₀ : n^2/64 ≤ pairs (d-2*pairCut A H) := by
    unfold pairs
    linarith only [hd',sq_nonneg n]
  linarith only [mul_le_mul hl h₀ (by positivity) (by linarith only [hl,hm])]

end Range

/-- The numerical data supplied by the successive encodings. In the last
constructor, e and r are the parameters at the scalar detected by the
maximal independent-pair argument. The last disjunction is exactly the
failure of that scalar to give a retained mark. -/
inductive Rejected (A H n E : ℚ) : Prop
  | abelian (cost : E ≤ H*n^2)
  | duplicate {d c : ℚ} (hd : 0 ≤ d) (hd' : 2*d ≤ n) (hc : 0 ≤ c)
      (hc' : c ≤ n-d) (cost : E ≤ c*pairs d + H*n^2)
  | few {d w δ s : ℚ} (h : Size n d w δ) (ho : ¬ Balanced n d w δ)
      (hs : 0 ≤ s) (hs' : s ≤ n/100000000000000000 + 1)
      (cost : E ≤ w*pairs d + s*w^2 + H*n^2)
  | sims {d w δ s b : ℚ} (h : Size n d w δ) (ho : ¬ Balanced n d w δ)
      (hs : 4 ≤ s) (hsd : s ≤ d) (hb : 0 ≤ b) (hbw : b ≤ w)
      (hsb : s ≤ b+4) (cost : E ≤ simsSlots d w s b + H*n^2)
  | large {d w δ u d₀ x t k : ℚ} (h : Central n d w δ u d₀ x t k)
      (hbig : d ≤ 100*u)
      (cost : E ≤ w*pairs d + w*x^2/2 + d*(u*w-u^2/2) -
        commLoss d d₀ x t k + H*n^2)
  | small {d w δ u d₀ x t k : ℚ} (h : Central n d w δ u d₀ x t k)
      (hs : 100*u ≤ d) (hr : radius A H ≤ u+δ)
      (cost : E ≤ w*pairs d + 2*d*u^2 + w*u^2/2 + w*(u*(u+3)/2) -
        commLoss d d₀ x t k + H*n^2)
  | manyPairs {d w δ c : ℚ} (h : Size n d w δ) (hb : Balanced n d w δ)
      (hc : n-d-radius A H ≤ c) (hc' : c ≤ n-d)
      (cost : E ≤ c*pairs d + (3*radius A H+H)*n^2 -
        c*pairCut A H*(d-2*pairCut A H))
  | scalar {d w δ c e r l : ℚ} (h : Size n d w δ) (hb : Balanced n d w δ)
      (hc : n-d-radius A H ≤ c) (hc' : c ≤ n-d)
      (he : d-2*pairCut A H ≤ e) (hr : r ≤ 2*pairCut A H+radius A H+l)
      (hbad : e ≤ n/2 ∨ defect A H < r)
      (cost : E ≤ c*pairs d + (3*radius A H+H)*n^2 - l*pairs (d-2*pairCut A H))

private theorem mark_peak {n d w δ c A H : ℚ} (h : Range A H n)
    (sc : Size n d w δ) (hb : Balanced n d w δ)
    (hc : n-d-radius A H ≤ c) (hc' : c ≤ n-d) :
    c*pairs d ≤ peak n := by
  have hc₀ := (h.mark_sizes sc hb hc).1
  have hcpos : 0 ≤ c := by linarith only [hc₀,h.one]
  have h' : Size n d c (n-d-c) := ⟨sc.d0,hcpos,by linarith,by ring⟩
  linarith only [h'.pairs_upper,mul_nonneg h'.δ0 (sq_nonneg n)]

theorem Rejected.loss {A H n E : ℚ} (hr : Rejected A H n E) (h : Range A H n) :
    E + (A+1)*n^2 ≤ peak n := by
  have hn : 0 ≤ n := by linarith only [h.one]
  have hn3 := pow_nonneg hn 3
  have hn2 := sq_nonneg n
  cases hr with
  | abelian cost =>
    have h₀ := h.gap
    unfold peak
    linarith only [cost,h₀,hn3,hn2]
  | duplicate hd hd' hc hc' cost =>
    have h₀ := left_half hd hd' hc'
    unfold pairs at cost
    unfold peak
    linarith only [cost,h₀,h.gap,hn3,hn2,mul_nonneg hc hd]
  | few sc ho hs hs' cost =>
    linarith only [cost,fewSlots_gap sc ho hs hs',h.gap,hn2]
  | sims sc ho hs hsd hb hbw hsb cost =>
    linarith only [cost,simsSlots_gap sc h.one ho hs hsd hb hbw hsb,h.gap,hn2,hn3]
  | large sc hbig cost =>
    linarith only [cost,sc.large_gap hbig,h.gap,hn2,hn3]
  | small sc hs hrad cost =>
    linarith only [cost,sc.small_gap hs,h.scale,mul_le_mul_of_nonneg_right hrad hn2]
  | manyPairs sc hb hc hc' cost =>
    have h₀ := h.mark_pairs sc hb hc
    have h₁ := mark_peak h sc hb hc hc'
    unfold margin at h₀
    linarith only [h₀,h₁,cost,hn2]
  | scalar sc hb hc hc' he hr' hbad cost =>
    have h₀ := h.mark_rank sc hb hc he hr' hbad
    have h₁ := mark_peak h sc hb hc hc'
    unfold margin at h₀
    linarith only [h₀,h₁,cost,hn2]

/-- An integral exponent for the total exceptional mass, rounded down. -/
def cap (A n : ℕ) : ℤ := ⌊peak (n : ℚ) - (A : ℚ)*n^2⌋

theorem Rejected.integral_loss {A H n : ℕ} {E : ℤ}
    (hr : Rejected A H n E) (hn : threshold A H ≤ (n : ℚ)) :
    E + (n : ℤ)^2 ≤ cap A n := by
  apply Int.le_floor.mpr
  push_cast
  linarith only [hr.loss ⟨by positivity, by positivity, hn⟩]

/-- The number of dimension strata is charged separately. Up to p^(n²)
different contributions are allowed. No integrality assumption on the
individual masses is needed. -/
theorem uniform_power_bound {ι : Type*} {A H n p : ℕ} (hp : 2 ≤ p)
    (hn : threshold A H ≤ (n : ℚ)) (I : Finset ι) (f : ι → ℚ)
    (hI : I.card ≤ p^(n^2))
    (hf : ∀ i ∈ I, ∃ E : ℤ, Rejected A H n E ∧ |f i| ≤ (p : ℚ)^E) :
    |∑ i ∈ I, f i| ≤ (p : ℚ) ^ cap A n := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : 0 < (p : ℚ) := zero_lt_one.trans_le hp'
  have hfi : ∀ i ∈ I, |f i| ≤ (p : ℚ) ^ (cap A n - (n : ℤ)^2) := by
    intro i hi
    obtain ⟨E,hr,he⟩ := hf i hi
    exact he.trans (zpow_le_zpow_right₀ hp' (le_sub_iff_add_le.mpr (hr.integral_loss hn)))
  have hI' : (I.card : ℚ) ≤ (p : ℚ)^((n : ℤ)^2) := by
    rw [← Nat.cast_pow, zpow_natCast]
    exact_mod_cast hI
  calc
    |∑ i ∈ I, f i| ≤ ∑ i ∈ I, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ I.card • (p : ℚ) ^ (cap A n - (n : ℤ)^2) :=
      Finset.sum_le_card_nsmul I _ _ hfi
    _ ≤ (p : ℚ)^((n : ℤ)^2) * (p : ℚ) ^ (cap A n - (n : ℤ)^2) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI' (by positivity)
    _ = _ := by rw [← zpow_add₀ hp₀.ne',add_sub_cancel]

/-- An upper bound by a cover of representatives. A representative may
admit more than one encoding. The sets in the cover need not be disjoint. -/
theorem card_of_cover {ι α : Type*} {A H n p : ℕ} (hp : 2 ≤ p)
    (hn : threshold A H ≤ (n : ℚ)) (s : Finset α) (I : Finset ι)
    (family : ι → Finset α) (hI : I.card ≤ p^(n^2))
    (cover : ∀ x ∈ s, ∃ i ∈ I, x ∈ family i)
    (hf : ∀ i ∈ I, ∃ E : ℕ, Rejected A H n E ∧ (family i).card ≤ p^E) :
    (s.card : ℚ) ≤ (p : ℚ) ^ cap A n := by
  classical
  have hs : s ⊆ I.biUnion family := fun x hx => Finset.mem_biUnion.mpr (cover x hx)
  have ht : s.card ≤ ∑ i ∈ I, (family i).card :=
    (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hb := uniform_power_bound hp hn I (fun i => ((family i).card : ℚ)) hI (by
    intro i hi
    obtain ⟨E, he, hc⟩ := hf i hi
    refine ⟨(E : ℤ), by simpa only [Int.cast_natCast] using he, ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ ((family i).card : ℚ)), zpow_natCast]
    exact_mod_cast hc)
  apply le_trans _ ((le_abs_self _).trans hb)
  simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℚ)).mpr ht

/-- The shifted exponent in the truncation argument, with room for any
fixed linear weight k(n+1). -/
theorem trunc_gap {n m J a k : ℚ} (hm : 1 ≤ m) (hj : 0 ≤ J) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (he : n = 3*m+J+a) :
    peak n - (J+2*k+4)*n^2 + k*(n+1) ≤ 2*m^3+(2*a-5)*m^2 := by
  have hn : 1 ≤ n := by linarith
  have hmn : 3*m ≤ n := by linarith
  have h₁ : n^3 - (3*m)^3 ≤ 3*(J+2)*n^2 := by
    have h₀ := mul_nonneg (sq_nonneg (n-3*m)) (show 0 ≤ 2*n+3*m by linarith)
    have h₂ := mul_le_mul_of_nonneg_right (show n-3*m ≤ J+2 by linarith) (sq_nonneg n)
    linarith only [h₀,h₂]
  have h₂ : k*(n+1) ≤ 2*k*n^2 := by
    have h₀ := mul_nonneg (show 0 ≤ n-1 by linarith) (show 0 ≤ 2*n+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_left h₀ hk]
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 3*m by linarith) hmn 2
  unfold peak
  linarith only [h₁,h₂,h₃,mul_nonneg hj (sq_nonneg n),mul_nonneg ha (sq_nonneg m),sq_nonneg m]

theorem cap_gap {n m J a k : ℕ} (hm : 1 ≤ m) (ha : a ≤ 2) (he : n = 3*m+J+a) :
    cap (J+2*k+4) n + (k : ℤ)*(n+1) ≤ 2*(m : ℤ)^3+(2*(a : ℤ)-5)*m^2 := by
  have h₀ := Int.floor_le (peak (n : ℚ) - ((J+2*k+4 : ℕ) : ℚ)*n^2)
  change (cap (J+2*k+4) n : ℚ) ≤ _ at h₀
  push_cast at h₀
  have h₁ := trunc_gap (n := n) (m := m) (J := J) (a := a) (k := k)
    (by exact_mod_cast hm) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast ha) (by exact_mod_cast he)
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  linarith only [h₀,h₁]

/-- The weighted error from the rejected strata in the shifted dimension
n = 3m+J+a, with an explicit m² saving relative to the target cubic. -/
theorem weighted_tail {ι α : Type*} {H n p m J a k : ℕ} (hp : 2 ≤ p)
    (hm : 1 ≤ m) (ha : a ≤ 2) (he : n = 3*m+J+a)
    (hn : threshold ((J+2*k+4 : ℕ) : ℚ) H ≤ (n : ℚ))
    (s : Finset α) (I : Finset ι) (family : ι → Finset α) (hI : I.card ≤ p^(n^2))
    (cover : ∀ x ∈ s, ∃ i ∈ I, x ∈ family i)
    (hf : ∀ i ∈ I, ∃ E : ℕ, Rejected ((J+2*k+4 : ℕ) : ℚ) H n E ∧ (family i).card ≤ p^E)
    (f : α → ℚ) (hw : ∀ x ∈ s, |f x| ≤ (p : ℚ)^((k : ℤ)*(n+1))) :
    |∑ x ∈ s, f x| ≤ (p : ℚ) ^ (2*(m : ℤ)^3+(2*(a : ℤ)-5)*m^2) := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : 0 < (p : ℚ) := zero_lt_one.trans_le hp'
  have hs := card_of_cover hp hn s I family hI cover hf
  calc
    |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ s.card • (p : ℚ)^((k : ℤ)*(n+1)) := Finset.sum_le_card_nsmul s _ _ hw
    _ ≤ (p : ℚ)^cap (J+2*k+4) n * (p : ℚ)^((k : ℤ)*(n+1)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by
      rw [← zpow_add₀ hp₀.ne']
      exact zpow_le_zpow_right₀ hp' (cap_gap hm ha he)

/- Explicit constants for the encoding and incidence estimates. The exponent
allowance is deliberately coarse. The same constants work at all primes. -/

def sampleRank : ℕ := 1200000000000000000
def budget : ℕ := 1000000000000000000000

/-- The allowance for relative orders, the words of the relative powers,
the additional short powers, the powers in W and the automorphism. -/
def wordSlots (n d w : ℚ) : ℚ := n + n*d + d*w + w^2 + n^2

/-- The first s-4 coordinates are given by two rectangular matrices per
coordinate. The inner dimension is twice sampleRank. -/
def matrixSlots (d s : ℚ) : ℚ := 4*(sampleRank : ℚ)*d*(s-4)

theorem Size.words {n d w δ : ℚ} (h : Size n d w δ) (hn : 1 ≤ n) :
    wordSlots n d w ≤ 5*n^2 := by
  have h₀ := mul_le_mul_of_nonneg_left hn h.nonneg
  have h₁ := mul_le_mul_of_nonneg_left h.d_le h.nonneg
  have h₂ := mul_le_mul h.d_le h.w_le h.w0 h.nonneg
  have h₃ := pow_le_pow_left₀ h.w0 h.w_le 2
  unfold wordSlots
  linarith only [h₀,h₁,h₂,h₃]

theorem Size.matrix_words {n d w δ s : ℚ} (h : Size n d w δ)
    (hn : 1 ≤ n) (hs : s ≤ d) :
    wordSlots n d w + matrixSlots d s ≤ (budget : ℚ)*n^2 := by
  have h₀ := mul_le_mul_of_nonneg_left (hs.trans h.d_le) h.d0
  have h₁ := mul_le_mul_of_nonneg_right h.d_le h.nonneg
  unfold matrixSlots budget sampleRank
  push_cast
  linarith only [h.words hn,h₀,h₁,h.d0,sq_nonneg n]

/-- The raw number of free positions before inserting the last central
commutator coordinates. Here v is the codimension of C in the Frattini group. -/
def markSlots (n d v : ℚ) : ℚ :=
  (n-d)*pairs v + (n-d)^2 + d*v*(n-d) + d*(n-d) + v*pairs d + n^2

theorem markSlots_bound {n d v R : ℚ} (hd : 0 ≤ d) (hd' : d ≤ n)
    (hv : 0 ≤ v) (hv' : v ≤ n-d) (hr : v ≤ R) :
    markSlots n d v ≤ (2*R+3)*n^2 := by
  have hn := hd.trans hd'
  have he : 0 ≤ n-d := by linarith
  have he' : n-d ≤ n := by linarith
  have h₀ := mul_le_mul_of_nonneg_right hr (sq_nonneg n)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul he' (hv'.trans he') hv hn) hv
  have h₂ := pow_le_pow_left₀ he he' 2
  have h₃ := mul_le_mul hd' he' he hn
  have h₄ := mul_le_mul_of_nonneg_left h₃ hv
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) hv
  unfold markSlots pairs
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,mul_nonneg he hv,mul_nonneg hd hv]

theorem sample_size {n k A : ℕ} (hn : threshold A budget ≤ (n : ℚ))
    (hk : n ≤ 100000000000000000*k) :
    2*sampleRank ≤ k ∧ k+1+3*n ≤ sampleRank*(k-sampleRank) := by
  have hn' : 1000000000000000000000000000000000000 ≤ n := by
    rw [← Nat.cast_le (α := ℚ)]
    unfold threshold budget at hn
    push_cast at *
    linarith only [hn, Nat.cast_nonneg (α := ℚ) A]
  unfold sampleRank
  omega

theorem high_rank_decay {n k A p : ℕ} (hp : 2 ≤ p) (hn : threshold A budget ≤ (n : ℚ))
    (hk : n ≤ 100000000000000000*k) :
    2^(k+1)*p^(3*n) ≤ p^(sampleRank*(k-sampleRank)) := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp (k+1))) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (sample_size hn hk).2

/-- If the tuples are covered by the low-rank and high-rank incidences
with their respective per-form estimates, the low-rank forms span a space
of dimension at least k-3. With k=s-1, this supplies the s-4 free choices. -/
theorem low_rank_span {n k A p r : ℕ} (hp : 3 ≤ p) (hn : threshold A budget ≤ (n : ℚ))
    (hk : n ≤ 100000000000000000*k) (hk' : k ≤ n)
    (hcover : (1 : ℚ) ≤ (p : ℚ)^n*(2^(k+1)/(p : ℚ)^(sampleRank*(k-sampleRank))) +
      (p : ℚ)^r*(3/(p : ℚ)^(k-1))) : k ≤ r+3 := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hp₁ : (1 : ℚ) ≤ p := by linarith
  have hp₀ : 0 < (p : ℚ) := zero_lt_one.trans_le hp₁
  by_contra h
  have hh : (p : ℚ)^n*(2^(k+1)/(p : ℚ)^(sampleRank*(k-sampleRank))) ≤ 1/3 := by
    have h₁ : (2 : ℚ)^(k+1)*(p : ℚ)^(3*n) ≤ (p : ℚ)^(sampleRank*(k-sampleRank)) := by
      exact_mod_cast high_rank_decay (show 2 ≤ p by omega) hn hk
    have h₂ : (p : ℚ)^n*3 ≤ (p : ℚ)^(3*n) := calc
      _ ≤ (p : ℚ)^n*p := mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = (p : ℚ)^(n+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp₁ (by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2 : ℚ)^(k+1))]
  have hl : (p : ℚ)^r*(3/(p : ℚ)^(k-1)) ≤ 1/3 := by
    have h₂ : (p : ℚ)^r*9 ≤ (p : ℚ)^(k-1) := calc
      _ ≤ (p : ℚ)^r*(p : ℚ)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [hp']) (by positivity)
      _ = (p : ℚ)^(r+2) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp₁ (by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₂]
  linarith only [hl,hh,hcover]

/-- Number of parameters for the action differences in one output column. -/
def pZero (b : ℚ) : ℚ := b*(b+3)/2

theorem pZero_step {a b : ℚ} (ha : 1 ≤ a) (hb : a ≤ b) :
    b + a*(a+1)/2 + pZero (b-a) ≤ pZero b := by
  unfold pZero
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem pZero_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pZero a ≤ pZero b := by
  unfold pZero
  linarith only [pow_le_pow_left₀ ha hab 2,hab]

/-- Adding a new independent row cannot decrease the total number of
constraints below the one-row estimate on the whole span. -/
theorem rankLoss_subadd {a b d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b+2 ≤ 2*d) : rankLoss d (a+b) ≤ rankLoss d a + rankLoss d b := by
  unfold rankLoss
  linarith only [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hd)]

theorem Size.word_budget {n d w δ : ℚ} (h : Size n d w δ) (hn : 1 ≤ n) :
    wordSlots n d w ≤ (budget : ℚ)*n^2 := by
  unfold budget
  push_cast
  linarith only [h.words hn,sq_nonneg n]

/-- The t coordinates need only be supplied for pairs not both short.
The remaining w-x-t coordinates satisfy the cyclic equations. -/
def commSlots (d w d₀ x t k : ℚ) : ℚ :=
  t*(pairs d-pairs d₀) + (w-x-t)*pairs d - rankLoss d k

theorem commSlots_eq (d w d₀ x t k : ℚ) :
    commSlots d w d₀ x t k = w*pairs d - commLoss d d₀ x t k := by
  unfold commSlots commLoss
  ring

namespace Rejected

variable {A n E d w δ u d₀ x t k s b : ℚ}

theorem of_few (h : Size n d w δ) (hn : 1 ≤ n) (ho : ¬ Balanced n d w δ)
    (hs : 0 ≤ s) (hs' : s ≤ n/100000000000000000 + 1)
    (cost : E ≤ wordSlots n d w + w*pairs d + s*pairs w) :
    Rejected A budget n E := by
  apply few h ho hs hs'
  have h₀ : s*pairs w ≤ s*w^2 := by
    unfold pairs
    linarith only [mul_nonneg hs h.w0,mul_nonneg hs (sq_nonneg w)]
  linarith only [h.word_budget hn,cost,h₀]

theorem of_sims (h : Size n d w δ) (hn : 1 ≤ n) (ho : ¬ Balanced n d w δ)
    (hs : 4 ≤ s) (hsd : s ≤ d) (hb : 0 ≤ b) (hbw : b ≤ w) (hsb : s ≤ b+4)
    (cost : E ≤ wordSlots n d w + matrixSlots d s + (w-(s-4))*pairs d +
      s*(pairs w-pairs b) - (w-b)*(s*(s-4)-pZero (s-4))) :
    Rejected A budget n E := by
  apply sims h ho hs hsd hb hbw hsb
  have h₀ : s*(s-4)-pZero (s-4) = (s-4)*(s-2)-pairs (s-4) := by
    unfold pZero pairs
    ring
  rw [h₀] at cost
  unfold simsSlots
  linarith only [h.matrix_words hn hsd,cost]

theorem of_large (h : Central n d w δ u d₀ x t k) (hn : 1 ≤ n)
    (hbig : d ≤ 100*u)
    (cost : E ≤ wordSlots n d w + w*pairs x + d*(u*w-u*(u+1)/2) +
      commSlots d w d₀ x t k) :
    Rejected A budget n E := by
  apply large h hbig
  rw [commSlots_eq] at cost
  unfold pairs at cost ⊢
  linarith only [cost,h.toSize.word_budget hn,mul_nonneg h.w0 h.x0,mul_nonneg h.d0 h.u0]

/-- The dimension w' refers to the derived group in the small quotient.
Parameters x, t and k are measured in that quotient. The final term pays
for the action differences into the kernel of the quotient. -/
theorem of_small {w' l : ℚ} (h : Central n d w δ u d₀ x t k) (hn : 1 ≤ n)
    (hs : 100*u ≤ d) (hr : radius A budget ≤ u+δ)
    (hw' : 0 ≤ w') (hw : w' ≤ w) (hu : w' ≤ 2*u) (hl : 0 ≤ l) (hl' : l ≤ u)
    (cost : E ≤ wordSlots n d w + w*pairs u + d*u*w' + commSlots d w' d₀ x t k +
      (w-w')*pairs d + (w-w')*pZero l) :
    Rejected A budget n E := by
  apply small h hs hr
  rw [commSlots_eq] at cost
  have h₀ := mul_le_mul_of_nonneg_left hu (mul_nonneg h.d0 h.u0)
  have h₁ := mul_le_mul_of_nonneg_left (pZero_mono hl hl') (sub_nonneg.mpr hw)
  have h₂ : 0 ≤ pZero u := by
    have := h.u0
    unfold pZero
    positivity
  have h₃ := mul_nonneg hw' h₂
  unfold pZero at cost h₁ h₃
  unfold pairs at cost ⊢
  linarith only [cost,h.toSize.word_budget hn,h₀,h₁,h₃,mul_nonneg h.w0 h.u0]

private theorem mark_words {c : ℚ} (hr : Range A budget n) (h : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A budget ≤ c) (hc' : c ≤ n-d) :
    markSlots n d (n-d-c) ≤ (3*radius A budget + budget)*n^2 := by
  have h₀ := (hr.mark_sizes h hb hc).1
  have h₁ := markSlots_bound h.d0 h.d_le (sub_nonneg.mpr hc')
    (by linarith only [h₀,hr.one]) (show n-d-c ≤ radius A budget by linarith only [hc])
  have h₂ : 2*radius A budget+3 ≤ 3*radius A budget+budget := by
    unfold radius budget
    push_cast
    linarith only [hr.A0]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg n))

theorem of_manyPairs {c : ℚ} (hr : Range A budget n) (h : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A budget ≤ c) (hc' : c ≤ n-d)
    (cost : E ≤ markSlots n d (n-d-c) +
      c*(pairs d - pairCut A budget*(d-2*pairCut A budget))) :
    Rejected A budget n E := by
  apply manyPairs h hb hc hc'
  linarith only [cost, mark_words hr h hb hc hc']

theorem of_scalar {c e r l : ℚ} (h₀ : Range A budget n) (h : Size n d w δ)
    (hb : Balanced n d w δ) (hc : n-d-radius A budget ≤ c) (hc' : c ≤ n-d)
    (he : d-2*pairCut A budget ≤ e) (hl : 0 ≤ l)
    (hr : r ≤ 2*pairCut A budget+radius A budget+l)
    (hbad : e ≤ n/2 ∨ defect A budget < r)
    (cost : E ≤ markSlots n d (n-d-c) + c*pairs d - l*pairs e) :
    Rejected A budget n E := by
  apply scalar h hb hc hc' he hr hbad
  obtain ⟨_,hd,hn⟩ := h₀.mark_sizes h hb hc
  have h₁ : pairs (d-2*pairCut A budget) ≤ pairs e := by
    unfold pairs
    exact div_le_div_of_nonneg_right
      (mul_le_mul he (sub_le_sub_right he 1) (by linarith only [hd,hn])
        (by linarith only [hd,hn,he])) (by positivity)
  linarith only [cost,mark_words h₀ h hb hc hc',mul_le_mul_of_nonneg_left h₁ hl]

end Rejected

/-- A profile is recorded by at most n² parameters between 0 and n. Within
one profile an encoding of the representatives by E letters in an alphabet
of size p suffices. There is no requirement to decode arbitrary strings. -/
theorem card_of_encodings {ι α : Type*} {A n p t : ℕ} (hp : n+1 < p)
    (hn : threshold A budget ≤ (n : ℚ)) (s : Finset α) (I : Finset ι)
    (family : ι → Finset α) (ht : t ≤ n^2)
    (profile : ↥I ↪ (Fin t → Fin (n+1))) (cover : ∀ x ∈ s, ∃ i ∈ I, x ∈ family i)
    (enc : ∀ i ∈ I, ∃ E : ℕ, Rejected A budget n E ∧
      Nonempty (↥(family i) ↪ (Fin E → Fin p))) :
    (s.card : ℚ) ≤ (p : ℚ) ^ cap A n := by
  have hI : I.card ≤ (n+1)^t := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective profile profile.injective
  have hI' : I.card ≤ p^(n^2) :=
    hI.trans ((Nat.pow_le_pow_left hp.le t).trans (Nat.pow_le_pow_right (by omega) ht))
  apply card_of_cover (by omega : 2 ≤ p) hn s I family hI' cover
  intro i hi
  obtain ⟨E,he,⟨f⟩⟩ := enc i hi
  refine ⟨E,he,?_⟩
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f f.injective

theorem sum_pairs (d : ℕ) :
    ∑ j ∈ Finset.range d, (j : ℚ) = pairs d := by
  induction d with
  | zero => simp [pairs]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pairs
    push_cast
    ring

/-- Each output in the Sims comparison contributes its free coordinates
minus the cyclic restrictions on the first h columns. -/
theorem sum_sims {b w : ℕ} (hb : b ≤ w) (s h : ℚ) :
    (∑ j ∈ Finset.Ico b w, (s*j-(s*h-pZero h))) =
      s*(pairs w-pairs b) - ((w : ℚ)-b)*(s*h-pZero h) := by
  rw [Finset.sum_Ico_eq_sub _ hb]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pairs, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- For the large-u comparison, only the first u letters can move.
The number of possible later letters decreases by one at each step. -/
theorem sum_large (u : ℕ) (d w : ℚ) :
    (∑ j ∈ Finset.range u, d*(w-(j+1 : ℚ))) =
      d*((u : ℚ)*w-u*(u+1)/2) := by
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_pairs]
  unfold pairs
  ring

/-- Natural numbers for the defect and dimension cutoffs, independent of p. -/
def bound (A : ℕ) : ℕ :=
  let R := 14*(A+budget+10)
  104*(A+3*R+budget+12)+R

def minSize (A : ℕ) : ℕ := 1000000000000000*(A+budget+20)

theorem bound_cast (A : ℕ) : (bound A : ℚ) = defect A budget := by
  unfold bound defect pairCut margin radius
  push_cast
  ring

theorem minSize_cast (A : ℕ) : (minSize A : ℚ) = threshold A budget := by
  unfold minSize threshold
  push_cast
  rfl

theorem bound_ge (A : ℕ) : A ≤ bound A := by
  dsimp [bound]
  omega

theorem range_of_minSize {A n : ℕ} (hn : minSize A ≤ n) : Range A budget n := by
  refine ⟨by positivity,by positivity,?_⟩
  rw [← minSize_cast]
  exact_mod_cast hn

end Porc.Tail

#print axioms Porc.Tail.Rejected.loss
#print axioms Porc.Tail.uniform_power_bound
#print axioms Porc.Tail.card_of_cover
#print axioms Porc.Tail.weighted_tail
#print axioms Porc.Tail.low_rank_span
#print axioms Porc.Tail.Rejected.of_sims
#print axioms Porc.Tail.Rejected.of_large
#print axioms Porc.Tail.Rejected.of_small
#print axioms Porc.Tail.Rejected.of_manyPairs
#print axioms Porc.Tail.Rejected.of_scalar
#print axioms Porc.Tail.card_of_encodings
