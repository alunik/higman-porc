import Porc.OneFiber
import Porc.Support
import Porc.TopBound

/-! The row attached to one marked core and one subspace of its central square weight.
The bounds are uniform in the prime, the mark and the subspace. -/

set_option autoImplicit false
noncomputable section
namespace Porc.RowRecord
open Module GroupHistogram ExactMass SingleMark
open scoped Classical

variable {p d N K : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
variable (g : MulAut G) (a : (ZMod p)ˣ) (Y : OneFiber.Output g a) (js : List ℕ)

def scalar : ℚ :=
  Gaussian.mu p (finrank (ZMod p) Y) / (Nat.card (QuotientAut g) : ℚ)

def row : Row where
  r := Nat.log p (Nat.card (Top.K p g a))
  t := Top.e p g a
  z := Nat.log p (Nat.card (Top.Z p g a))
  δ := if a = 1 then 1 else 0
  δ_le := by split <;> decide
  h₀ := OneFiber.height g a Y
  e₀ := Top.e p g (a^2)
  scalar := scalar g a Y
  marks := OneFiber.marks g a js

omit [Finite G] in
theorem r_eq (hG : Nat.card G = p^d) :
    (row g a Y js).r = d - Top.e p g a := by
  change Nat.log p (Nat.card (Top.K p g a)) = _
  rw [Top.card_K p g a hG, Nat.log_pow (Fact.out : p.Prime).one_lt]

omit [Finite G] in
theorem r_add_t (hG : Nat.card G = p^d) :
    (row g a Y js).r + (row g a Y js).t = d := by
  rw [r_eq g a Y js hG]
  exact Nat.sub_add_cancel (Top.e_le p g a hG)

theorem integral (hG : Nat.card G = p^d) : (row g a Y js).Integral p := by
  have hp := (Fact.out : p.Prime).two_le
  apply Row.integral_of_aut hp _ (labels p) a (shifted p g) js
    (finrank (ZMod p) Y) (Nat.card (QuotientAut g)) _ rfl rfl
  have hdiv : Nat.card (QuotientAut g) ∣ Nat.card (MulAut G) :=
    (Subgroup.centralizer ({g} : Set (MulAut G))).card_subgroup_dvd_card
  obtain ⟨b, hb⟩ := hdiv.trans (Denominator.card_aut_dvd_gl hG)
  exact ⟨b, by rw [r_add_t g a Y js hG, ← Denominator.cast_gl hp, hb, Nat.cast_mul]⟩

theorem height_le (hG : Nat.card G = p^d) :
    OneFiber.height g a Y ≤ Support.degree d + d := by
  unfold OneFiber.height
  refine (Submodule.finrank_le _).trans ?_
  rw [Cocycle.finrank_H_eq, Cocycle.finrank_ker_changes]
  exact Nat.add_le_add ((Submodule.finrank_le _).trans (Support.finrank_E_le hG))
    (Top.e_le p g _ hG)

theorem dim_le (hG : Nat.card G = p^d) : finrank (ZMod p) Y ≤ d := by
  refine Y.finrank_le.trans ?_
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← hG]
  have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Central p g (a^2))
  rw [Nat.card_zmod] at hc
  rw [← hc]
  exact (Top.C p g (a^2)).card_le_card_group

def bound (N : ℕ) := Support.degree N + N + 1 + N.choose 2

theorem parameters (hG : Nat.card G = p^d) (hd : d ≤ N) (hK : bound N ≤ K) :
    (row g a Y js).Parameters p K js := by
  have hp := (Fact.out : p.Prime)
  unfold bound at hK
  have hdK : d ≤ K := by omega
  refine ⟨integral g a Y js hG, ?_, ?_, (Top.e_le p g a hG).trans hdK, ?_, ?_,
    (Top.e_le p g (a^2) hG).trans hdK⟩
  · exact scalar_bound hp.two_le
      ((Nat.choose_le_choose 2 ((dim_le g a Y hG).trans hd)).trans (by omega))
      (Nat.card_pos (α := QuotientAut g))
  · apply markedPowers_bound hp.two_le (labels p) a (shifted p g) js
    · have := labels_card p
      omega
    · intro x _
      have := Top.e_le p g x hG
      unfold shifted
      split <;> omega
  · have hz := Nat.log_mono_right (b := p) (Top.Z p g a).card_le_card_group
    rw [hG, Nat.log_pow hp.one_lt] at hz
    exact hz.trans hdK
  · exact (height_le g a Y hG).trans
      ((Nat.add_le_add (Support.degree_mono hd) hd).trans (by omega))

#print axioms integral
#print axioms parameters
end Porc.RowRecord
