import Porc.ApproxDefs
import Mathlib.Tactic.Choose

/-! Expansion of the three profiles and minimality of their period. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Polynomial

private def slope (J a : ℕ) (s : ℤ) : ℝ :=
  (2*(J:ℝ)^2 + 8*J)/9 - (a:ℝ)*(a+5)/18 - (s:ℝ)/3

private def intercept (J a : ℕ) (s : ℤ) (γ : ℝ) : ℝ :=
  γ - (a:ℝ)^2 - 2*((J:ℝ)+a)^3/27 + (2*(J:ℝ)+4)*((J:ℝ)+a)^2/9 -
    slope J a s * ((J:ℝ)+a)

private theorem expand_profile (J a m : ℕ) (s : ℤ) (γ : ℝ) :
    ((Shift.H a m : ℤ) : ℝ) - (s:ℝ)*m + γ =
      2*((J+3*m+a : ℕ):ℝ)^3/27 - (2*(J:ℝ)+4)*((J+3*m+a : ℕ):ℝ)^2/9 +
        slope J a s * ((J+3*m+a : ℕ):ℝ) + intercept J a s γ := by
  have hb : 2 * (Shift.B a : ℝ) = (a:ℝ)*(a+1) := by
    exact_mod_cast Shift.twice_B (a : ℤ)
  unfold Shift.H intercept slope
  push_cast
  linear_combination (m:ℝ)/2 * hb

private def cubic (J : ℕ) (b c : ℝ) : ℝ[X] :=
  C (2/27) * X^3 - C ((2*(J:ℝ)+4)/9) * X^2 + C b * X + C c

private theorem eval_cubic (J : ℕ) (b c x : ℝ) :
    (cubic J b c).eval x = 2*x^3/27 - (2*(J:ℝ)+4)*x^2/9 + b*x + c := by
  simp only [cubic, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Periods one and two each use a single polynomial on both progressions
`J + 6*m` and `J + 6*m + 2`. -/
private theorem same_polynomial {J k : ℕ} {P Q : ℕ → ℝ[X]} {u : ℕ → ℝ}
    (hP : ∀ᶠ n : ℕ in atTop, u n = (P (n%3)).eval (n:ℝ))
    (hQ : ∀ᶠ n : ℕ in atTop, u n = (Q (n%k)).eval (n:ℝ))
    (hk : k = 1 ∨ k = 2) (a : ℕ) (ha : a = 0 ∨ a = 2) :
    P ((J+a)%3) = Q (J%k) := by
  by_contra h
  have hn : ∀ᶠ n : ℕ in atTop, ¬(P ((J+a)%3) - Q (J%k)).IsRoot (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (Polynomial.eventually_atTop_not_isRoot _ (sub_ne_zero.mpr h))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.and (hP.and hQ))
  obtain ⟨hne,hp,hq⟩ := hN (J+6*N+a) (by omega)
  rw [show (J+6*N+a)%3 = (J+a)%3 by omega] at hp
  rw [show (J+6*N+a)%k = J%k by rcases hk with rfl | rfl <;> omega] at hq
  exact hne (by rw [IsRoot, eval_sub, ← hp, ← hq, sub_self])

theorem profile_cubics {J : ℕ} {u : ℕ → ℝ} (h : Profile J u) :
    Cubics J u ∧ IsLeast {k | Period u k} 3 := by
  -- Recover the profile index from the residue of n, allowing any offset J.
  let a := fun r : ℕ => (r + 2*J)%3
  choose s γ hs using fun r : ℕ => h (a r) (by unfold a; omega)
  let b := fun r => slope J (a r) (s r)
  let c := fun r => intercept J (a r) (s r) (γ r)
  have he : ∀ᶠ n : ℕ in atTop,
      u n = 2*(n:ℝ)^3/27 - (2*(J:ℝ)+4)*(n:ℝ)^2/9 + b (n%3)*(n:ℝ) + c (n%3) := by
    by_contra hf
    obtain ⟨i, hi, hbad⟩ := Peeling.residue (not_eventually.mp hf) J
    have hi' : a ((J+i)%3) = i := by unfold a; omega
    have hgood := hs ((J+i)%3)
    rw [hi'] at hgood
    obtain ⟨m, hm, hval⟩ := (hbad.and_eventually hgood).exists
    apply hm
    rw [hval, show (J+3*m+i)%3 = (J+i)%3 by omega]
    unfold b c
    rw [hi']
    exact expand_profile _ _ _ _ _
  let P := fun r => cubic J (b r) (c r)
  have hP : ∀ᶠ n : ℕ in atTop, u n = (P (n%3)).eval (n:ℝ) := by
    filter_upwards [he] with n hn
    exact hn.trans (eval_cubic _ _ _ _).symm
  refine ⟨⟨b,c,he⟩, ⟨by decide,P,hP⟩, ?_⟩
  rintro k ⟨hk,Q,hQ⟩
  by_contra hlt
  have hsmall : k = 1 ∨ k = 2 := by omega
  have hE := (same_polynomial (J := J) hP hQ hsmall 0 (.inl rfl)).trans
    (same_polynomial (J := J) hP hQ hsmall 2 (.inr rfl)).symm
  have hb : b ((J+0)%3) = b ((J+2)%3) := by
    have h₀ := congrArg (Polynomial.eval (0:ℝ)) hE
    have h₁ := congrArg (Polynomial.eval (1:ℝ)) hE
    simp only [P, eval_cubic] at h₀ h₁
    linarith only [h₀,h₁]
  unfold b at hb
  rw [show a ((J+0)%3) = 0 by unfold a; omega,
      show a ((J+2)%3) = 2 by unfold a; omega] at hb
  have hi : 3 * ((s ((J+0)%3):ℝ) - (s ((J+2)%3):ℝ)) = 7 := by
    unfold slope at hb
    push_cast at hb
    linarith only [hb]
  have hz : 3 * (s ((J+0)%3) - s ((J+2)%3)) = 7 := by exact_mod_cast hi
  omega

#print axioms profile_cubics
end Porc.Approx
