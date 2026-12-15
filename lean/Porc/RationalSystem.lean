import Porc.Admissible
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Specialization at the prime as a homomorphism up to eventual agreement. -/
noncomputable section
namespace Porc
open Filter

def spec (r : RatFunc ℚ) (p : ℕ) : ℚ := RatFunc.eval (RingHom.id ℚ) (p : ℚ) r

theorem spec_admissible (r : RatFunc ℚ) : Admissible (spec r) :=
  ⟨r.num, r.denom, RatFunc.denom_ne_zero r, EventuallyEq.rfl⟩

@[simp] theorem spec_zero (p : ℕ) : spec 0 p = 0 := by simp [spec]
@[simp] theorem spec_one (p : ℕ) : spec 1 p = 1 := by simp [spec]
@[simp] theorem spec_X (p : ℕ) : spec RatFunc.X p = p := by simp [spec]
@[simp] theorem spec_C (c : ℚ) (p : ℕ) : spec (RatFunc.C c) p = c := by unfold spec; rw [RatFunc.eval_C]; rfl

theorem spec_add (r s : RatFunc ℚ) :
    spec (r + s) =ᶠ[onePrimes] (fun p => spec r p + spec s p) := by
  filter_upwards [ev_nonzero (RatFunc.denom_ne_zero r), ev_nonzero (RatFunc.denom_ne_zero s)]
    with p hr hs
  exact RatFunc.eval_add (f := RingHom.id ℚ) (a := (p : ℚ)) hr hs

theorem spec_mul (r s : RatFunc ℚ) :
    spec (r * s) =ᶠ[onePrimes] (fun p => spec r p * spec s p) := by
  filter_upwards [ev_nonzero (RatFunc.denom_ne_zero r), ev_nonzero (RatFunc.denom_ne_zero s)]
    with p hr hs
  exact RatFunc.eval_mul (f := RingHom.id ℚ) (a := (p : ℚ)) hr hs

theorem spec_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) :
    spec (∑ i ∈ s, f i) =ᶠ[onePrimes] (fun p => ∑ i ∈ s, spec (f i) p) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards with p; simp
  | @insert i s hi ih =>
    filter_upwards [spec_add (f i) (∑ j ∈ s, f j), ih] with p hp h
    simp only [Finset.sum_insert hi, hp, h]

#print axioms spec_admissible
#print axioms spec_mul
#print axioms spec_sum
end Porc

namespace Porc
open Filter

theorem spec_neg (r : RatFunc ℚ) :
    spec (-r) =ᶠ[onePrimes] (fun p => -spec r p) := by
  filter_upwards [spec_add (-r) r] with p h
  simp only [neg_add_cancel, spec_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem spec_sub (r s : RatFunc ℚ) :
    spec (r - s) =ᶠ[onePrimes] (fun p => spec r p - spec s p) := by
  filter_upwards [spec_add r (-s), spec_neg s] with p h h'
  simp only [sub_eq_add_neg, h, h']

theorem spec_pow (r : RatFunc ℚ) (n : ℕ) :
    spec (r ^ n) =ᶠ[onePrimes] (fun p => spec r p ^ n) := by
  induction n with
  | zero => filter_upwards with p; simp
  | succ n ih =>
    filter_upwards [spec_mul (r^n) r, ih] with p h h'
    simp only [pow_succ, h, h']

theorem spec_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) :
    spec (∏ i ∈ s, f i) =ᶠ[onePrimes] (fun p => ∏ i ∈ s, spec (f i) p) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards with p; simp
  | @insert i s hi ih =>
    filter_upwards [spec_mul (f i) (∏ j ∈ s, f j), ih] with p hp h
    simp only [Finset.prod_insert hi, hp, h]

theorem spec_inv (r : RatFunc ℚ) : spec r⁻¹ =ᶠ[onePrimes] (fun p => (spec r p)⁻¹) := by
  by_cases hr : r = 0
  · filter_upwards with p; simp [hr]
  filter_upwards [spec_mul r⁻¹ r] with p h
  rw [inv_mul_cancel₀ hr, spec_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem spec_div (r s : RatFunc ℚ) :
    spec (r / s) =ᶠ[onePrimes] (fun p => spec r p / spec s p) := by
  filter_upwards [spec_mul r s⁻¹, spec_inv s] with p h h'
  simp only [div_eq_mul_inv, h, h']

theorem spec_zpow (r : RatFunc ℚ) (n : ℤ) :
    spec (r ^ n) =ᶠ[onePrimes] (fun p => spec r p ^ n) := by
  cases n with
  | ofNat n => simpa using spec_pow r n
  | negSucc n =>
    filter_upwards [spec_inv (r ^ (n + 1)), spec_pow r (n + 1)] with p h h'
    simp only [zpow_negSucc, h, h']

theorem spec_nonzero {r : RatFunc ℚ} (h : r ≠ 0) :
    ∀ᶠ p in onePrimes, spec r p ≠ 0 := by
  filter_upwards [spec_mul r⁻¹ r] with p hp
  rw [inv_mul_cancel₀ h, spec_one] at hp
  exact right_ne_zero_of_mul (by rw [← hp]; exact one_ne_zero)

#print axioms spec_zpow
#print axioms spec_prod
#print axioms spec_nonzero
end Porc
