import Porc.RowRecord
import Porc.RepeatWeight
import Porc.SingleLift

/-! The repeated scalar summand converts the one-output fibre sum to a sum
of single-mark rows indexed entirely on the reduced core. -/

set_option autoImplicit false
noncomputable section
namespace Porc.RowRecord
open GroupHistogram ExactMass SingleMark OneFiber
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

theorem marks_repeat (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (s : ℕ) :
    marks (Repeat.mark g a s) a js = marks g a js := by
  apply markedPowers_congr
  intro b _ h
  rw [shifted, Repeat.e_mark, ite_eq_right (Ne.symm h), Nat.add_zero]
  rfl

theorem shifted_repeat (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (s : ℕ)
    (Y : Output g a) :
    shifted p (Repeat.mark g a s) a = s + (row g a Y js).a := by
  rw [shifted, Repeat.e_mark, ite_eq_left rfl, Nat.add_comm (Top.e p g a), Nat.add_assoc]
  rfl

theorem e_repeat (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (s : ℕ)
    (Y : Output g a) :
    Top.e p (Repeat.mark g a s) (a^2) = (row g a Y js).e s := by
  have h : a = a^2 ↔ a = 1 := by
    rw [sq]
    constructor
    · intro he
      exact (mul_left_cancel ((mul_one a).trans he)).symm
    · rintro rfl
      simp
  rw [Repeat.e_mark, if_congr h rfl rfl]
  simp only [Row.e, row]
  split <;> simp

theorem scalar_repeat (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (s : ℕ)
    (hr : Top.Z p g a ≤ Top.K p g a) (Y : Output g a) :
    scalar (Repeat.mark g a s) a (Repeat.submoduleEquiv g a s (a^2) Y) =
      (row g a Y js).scalar *
        ((p : ℚ)^(-((s : ℤ)*(((row g a Y js).t : ℤ)+(row g a Y js).z))) / Gaussian.G p s) := by
  simp only [row, scalar, Repeat.finrank_submoduleEquiv]
  rw [← mul_one_div, Repeat.weight g a s hr, ← mul_assoc, mul_one_div]

theorem rowsum_repeat (hp : 2 < p) (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ)
    (s c : ℕ) (hr : Top.Z p g a ≤ Top.K p g a) :
    rowsum (Repeat.mark g a s) a js c =
      ∑ Y : Output g a, SingleMark.marked (row g a Y js) p s c := by
  have hh (Y : Output g a) : height (Repeat.mark g a s) a
      (Repeat.submoduleEquiv g a s (a^2) Y) = (row g a Y js).h s :=
    OneFiber.height_repeat hp g a s Y
  unfold rowsum
  symm
  apply Fintype.sum_equiv (Repeat.submoduleEquiv g a s (a^2)).toEquiv
  intro Y
  change SingleMark.marked (row g a Y js) p s c =
    scalar (Repeat.mark g a s) a (Repeat.submoduleEquiv g a s (a^2) Y) *
      SingleMark.weight p (shifted p (Repeat.mark g a s) a) (marks (Repeat.mark g a s) a js) *
      ((p : ℚ)^(-((c : ℤ) * (Top.e p (Repeat.mark g a s) (a^2) : ℤ))) *
        Gaussian.coeff p (height (Repeat.mark g a s) a (Repeat.submoduleEquiv g a s (a^2) Y)) c)
  rw [SingleMark.marked, scalar_repeat g a js s hr Y, shifted_repeat g a js s Y, marks_repeat,
    e_repeat g a js s Y, hh Y, mul_right_comm (row g a Y js).scalar]
  rfl

#print axioms rowsum_repeat
end Porc.RowRecord
