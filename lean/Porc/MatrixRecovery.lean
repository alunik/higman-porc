import Porc.Admissible

/-! Inverting finite linear systems over the admissible functions. -/
namespace Porc
open Filter Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem admissible_det (A : ℕ → Matrix ι ι ℚ)
    (hA : ∀ i j, Admissible (fun p => A p i j)) :
    Admissible (fun p => (A p).det) := by
  simp only [Matrix.det_apply']
  apply Admissible.sum
  intro σ _
  apply Admissible.mul (Admissible.const _)
  apply Admissible.prod
  exact fun i _ => hA _ _

theorem recover_matrix (A : ℕ → Matrix ι ι ℚ) (w : ℕ → ι → ℚ)
    (hA : ∀ i j, Admissible (fun p => A p i j))
    (hd : ∀ᶠ p in onePrimes, (A p).det ≠ 0)
    (hb : ∀ i, Admissible (fun p => ∑ j, A p i j * w p j)) :
    ∀ i, Admissible (fun p => w p i) := by
  intro i
  let b := fun p => (A p) *ᵥ (w p)
  let B := fun p => (A p).updateCol i (b p)
  have hB : ∀ j k, Admissible (fun p => B p j k) := by
    intro j k
    by_cases hk : k = i
    · subst k
      simp only [B, Matrix.updateCol_self]
      exact hb j
    · simp only [B, Matrix.updateCol_ne hk]
      exact hA j k
  apply ((admissible_det B hB).div (admissible_det A hA)).congr
  filter_upwards [hd] with p hp
  change ((A p).updateCol i (A p *ᵥ w p)).det / (A p).det = w p i
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hp]

#print axioms recover_matrix
end Porc
