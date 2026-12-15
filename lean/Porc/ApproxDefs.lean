import Porc.Peeling

/-! Error exponents for approximation along primes congruent to one. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Polynomial

def Fits (f : ℕ → ℚ) (t : ℝ) : Prop :=
  ∃ g : ℕ → ℚ, Admissible g ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ p in onePrimes, |(f p : ℝ) - (g p : ℝ)| ≤ C * (p : ℝ) ^ t

def Threshold (f : ℕ → ℚ) (r : ℝ) : Prop :=
  (∀ t : ℝ, Fits f t → r ≤ t) ∧ (∀ t : ℝ, r < t → Fits f t)

/-- Both the polynomial and the positive modulus may depend on the requested precision. -/
def Errors (n : ℕ) : Set ℝ :=
  {t | ∃ P : ℚ[X], ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ p in onePrimes, |(counts n p : ℝ) - ((P.eval (p : ℚ) : ℚ) : ℝ)| ≤ C * (p : ℝ) ^ t}

def E (n : ℕ) : ℝ := sInf (Errors n)

def Profile (J : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ a : ℕ, a ≤ 2 → ∃ s : ℤ, ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop,
    u (J+3*m+a) = ((Shift.H a m : ℤ) : ℝ) - (s : ℝ) * m + γ

def Period (u : ℕ → ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ P : ℕ → ℝ[X], ∀ᶠ n : ℕ in atTop, u n = (P (n % k)).eval (n : ℝ)

def Cubics (J : ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ b c : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
    u n = 2*(n:ℝ)^3/27 - (2*(J:ℝ)+4)*(n:ℝ)^2/9 + b (n%3)*(n:ℝ) + c (n%3)

end Porc.Approx
