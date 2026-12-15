import Porc.Realization
import Porc.SingleMark
import Porc.Excluded

/-! Weighted version of the one-output extension identity, on actual marked groups. -/
noncomputable section
namespace Porc.OneFiber
open Module Finset GroupHistogram ExactMass Endpoint
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

abbrev Output (g : MulAut G) (a : (ZMod p)ˣ) :=
  Submodule (ZMod p) (Central p g (a^2))

def height (g : MulAut G) (a : (ZMod p)ˣ) (Y : Output g a) : ℕ :=
  finrank (ZMod p) (simultaneous g (fun _ : Unit => a^2) (fun _ => Y) ())

def marks (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) :=
  SingleMark.markedPowers p (labels p) a (shifted p g) js

def rowsum (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (c : ℕ) : ℚ :=
  ∑ Y : Output g a,
    (Gaussian.mu p (finrank (ZMod p) Y) / (Nat.card (QuotientAut g) : ℚ)) *
      SingleMark.weight p (shifted p g a) (marks g a js) *
      ((p : ℚ)^(-((c : ℤ) * (Top.e p g (a^2) : ℤ))) *
        Gaussian.coeff p (height g a Y) c)

def members (g : MulAut G) (a : (ZMod p)ˣ) (n c : ℕ) :=
  fiber g (fun _ : Unit => a^2) (fun _ => c) n

theorem weighted (g : MulAut G) (a : (ZMod p)ˣ) (js : List ℕ) (n c : ℕ)
    (hs : Nat.card G * p^c = p^n) :
    (∑ o ∈ members g a n c, weight n p o * powerWeight n p o js) =
      rowsum g a js c := by
  let w : Unit → (ZMod p)ˣ := fun _ => a^2
  let m : Unit → ℕ := fun _ => c
  have hw : Fact (Function.Injective w) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  have hp : a ∈ labels p := by rw [labels_eq_univ]; simp
  let F := SingleMark.weight p (shifted p g a) (marks g a js)
  have hF (o : Object n p) (ho : o ∈ members g a n c) : powerWeight n p o js = F := by
    have hh : multiplicity n p o = shifted p g := funext fun b =>
      multiplicity_of_mem_fiber (g := g) (w := w) (m := m) ho b
    unfold powerWeight F marks
    rw [hh, SingleMark.markedPowers_eq _ _ _ _ _ hp]
  have hsize : Nat.card G * p ^ (∑ i, m i) = p^n := by simpa [m] using hs
  rw [sum_congr rfl (fun o ho => congrArg (weight n p o * ·) (hF o ho)), ← sum_mul]
  change (∑ o ∈ fiber g w m n, weight n p o) * F = _
  rw [fiber_mass g w m hsize, mul_sum, sum_mul]
  unfold rowsum
  apply Fintype.sum_equiv (Equiv.funUnique Unit (Output g a))
  intro Y
  change _ = Gaussian.mu p (finrank (ZMod p) (Y ())) / ↑(Nat.card (QuotientAut g)) * F *
    ((p : ℚ)^(-((c : ℤ) * (Top.e p g (a^2) : ℤ))) * Gaussian.coeff p (height g a (Y ())) c)
  have hy : Y = fun _ : Unit => Y () := funext fun i => by cases i; rfl
  simp only [Fintype.prod_unique, show (default : Unit) = () by rfl]
  rw [hy]
  unfold height
  simp only [w,m]
  ring

#print axioms weighted
end Porc.OneFiber
