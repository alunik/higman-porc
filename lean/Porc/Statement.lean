import Mathlib

/-!
# Higman's PORC conjecture on the number of groups of order pⁿ

Source: https://doi.org/10.1112/plms/s3-10.1.566
Credit: @tushargupta-hy
-/

namespace OMA.S_higman_porc_conjecture

/-- Two group structures on the same finite carrier are identified exactly
when there is a group isomorphism between them. -/
def groupIso (m : ℕ) : Setoid (Group (Fin m)) where
  r G H := Nonempty (@MulEquiv (Fin m) (Fin m) G.toMul H.toMul)
  iseqv := {
    refl := fun G => ⟨@MulEquiv.refl (Fin m) G.toMul⟩
    symm := fun {G H} ⟨e⟩ => ⟨@MulEquiv.symm _ _ G.toMul H.toMul e⟩
    trans := fun {G H K} ⟨e⟩ ⟨f⟩ =>
      ⟨@MulEquiv.trans _ _ _ G.toMul H.toMul K.toMul e f⟩
  }

/-- Number of isomorphism classes of groups of order m. -/
noncomputable def groupCount (m : ℕ) : ℕ := Nat.card (Quotient (groupIso m))

end OMA.S_higman_porc_conjecture

namespace Porc
open OMA.S_higman_porc_conjecture

def PolynomialOnResidues (n : ℕ) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
    ∀ p : ℕ, p.Prime →
      (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

def Conjecture : Prop := ∀ n : ℕ, PolynomialOnResidues n

/-- The target omits the finitely many possible poles of the displayed fraction. -/
def EventualFailure : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, 0 < M → ∀ P Q : Polynomial ℚ, Q ≠ 0 →
    ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD M] ∧ Q.eval (p : ℚ) ≠ 0 ∧
      (groupCount (p ^ n) : ℚ) ≠ P.eval (p : ℚ) / Q.eval (p : ℚ)
end Porc
