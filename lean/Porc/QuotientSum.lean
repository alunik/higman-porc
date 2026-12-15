import Porc.OneFiber
import Porc.SingleQuotient
import Porc.Fibers

/-! Sum the one-output identity over actual marked quotients, retaining
the defect and the unit-label shift. -/
noncomputable section
namespace Porc.OneFiber
open Finset GroupHistogram Endpoint Excluded
open Cutoff.Family (unitShift multiplicity_eq)
open scoped Classical

variable {n k c p r m δ : ℕ} [Fact p.Prime]

def baseSum (b : Object k p) (a : (ZMod p)ˣ) (js : List ℕ) (c : ℕ) : ℚ :=
  let _ : Group (Fin (p^k)) := b.out.val.2
  rowsum (automorphism b.out) a js c

theorem sum_weighted (hn : n = k+c) (a : (ZMod p)ˣ) (b : Object k p) (js : List ℕ) :
    (∑ o ∈ baseFiber p n k c a b, weight n p o * powerWeight n p o js) =
      baseSum b a js c := by
  let _ : Group (Fin (p^k)) := b.out.val.2
  apply weighted (automorphism b.out) a js n c
  rw [Nat.card_fin, ← pow_add, hn]

def fixed (n p r m : ℕ) (a : (ZMod p)ˣ) (js : List ℕ) : ℚ :=
  ∑ o ∈ (objects n p).filter (fun o => multiplicity n p o a = m ∧ defect n p o a = r),
    weight n p o * powerWeight n p o js

theorem fixed_eq (a : (ZMod p)ˣ) (js : List ℕ)
    (_hm : unitShift a ≤ m) (hk : k = r + (m - unitShift a)) (hn : n = k+c) :
    fixed n p r m a js =
      ∑ b ∈ (objects k p).filter (fun b => multiplicity k p b a = m), baseSum b a js c := by
  have hf : (objects n p).filter (fun o => multiplicity n p o a = m ∧ defect n p o a = r) =
      ((objects n p).filter fun o => centralDim n p o a = c).filter
        (fun o => multiplicity n p o a = m) := by
    apply Finset.ext
    intro o
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, multiplicity_eq]
    simp only [mem_objects, true_and]
    have := defect_split o a
    omega
  unfold fixed
  rw [hf, sum_filter, sum_baseFiber hn a, sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases hb : multiplicity k p b a = m
  · rw [ite_eq_left hb, ← sum_weighted hn a b js]
    exact sum_congr rfl (fun o ho => ite_eq_left ((multiplicity_of_mem_baseFiber ho a).trans hb))
  · rw [ite_eq_right hb]
    exact sum_eq_zero fun o ho => ite_eq_right (by rw [multiplicity_of_mem_baseFiber ho a]; exact hb)

#print axioms fixed_eq

theorem fixed_zero (a : (ZMod p)ˣ) (js : List ℕ)
    (h : ¬(unitShift a ≤ m ∧ r + (m - unitShift a) ≤ n)) : fixed n p r m a js = 0 := by
  apply sum_eq_zero
  intro o ho
  obtain ⟨hm,hr⟩ := (mem_filter.mp ho).2
  rw [multiplicity_eq] at hm
  have := defect_split o a
  omega

theorem sum_labels (p : ℕ) (n r m δ : ℕ) (js : List ℕ) :
    Cutoff.Family.fiber n p r m δ js =
      ∑ a ∈ (labels p).filter (fun a => unitShift a = δ), fixed n p r m a js := by
  unfold Cutoff.Family.fiber fixed
  simp only [sum_filter]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hu : unitShift a = δ
  · rw [ite_eq_left hu]
    apply sum_congr rfl
    intro o _
    by_cases hh : multiplicity n p o a = m <;> simp [hh, hu]
  · simp [hu]

end Porc.OneFiber
