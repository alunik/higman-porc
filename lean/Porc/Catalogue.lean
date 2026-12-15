import Porc.Denominator
import Porc.ExactMass
import Porc.GroupHistogram

/-!
Counting cores of bounded length in the one-mark sum. Each core is a marked
isomorphism class. We retain every subspace separately, including subspaces
in the same automorphism orbit.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Catalogue
open Finset GroupHistogram ExactMass

variable {p n N : ℕ} [Fact p.Prime]

/-- A subspace of a central weight is determined by its multiplicative subgroup. -/
theorem card_central_tests_le {G : Type*} [Group G] [Finite G] (g : MulAut G)
    (b : (ZMod p)ˣ) (hG : Nat.card G = p^n) :
    Nat.card (Submodule (ZMod p) (Central p g b)) ≤ p^(n*n) := by
  let C := Top.C p g b
  let f : Submodule (ZMod p) (Central p g b) → Subgroup C := fun Y =>
    { carrier := {x | Additive.ofMul x ∈ Y}
      one_mem' := Y.zero_mem
      mul_mem' := fun hx hy => Y.add_mem hx hy
      inv_mem' := fun hx => Y.neg_mem hx }
  have hf : Function.Injective f := by
    intro Y W h
    ext x
    change x.toMul ∈ f Y ↔ x.toMul ∈ f W
    rw [h]
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp ((IsPGroup.of_card hG).to_subgroup C)
  have hc := C.card_le_card_group
  rw [hd,hG] at hc
  have hdn := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hc
  exact (Nat.card_le_card_of_injective f hf).trans ((Denominator.card_subgroups_le hd).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul hdn hdn)))

abbrev Tests (o : Object n p) (a : (ZMod p)ˣ) :=
  let _ : Group (Fin (p^n)) := o.out.val.2
  Submodule (ZMod p) (Central p (automorphism o.out) (a^2))

/-- The dimension, the core, the marked scalar and the Möbius subspace. -/
abbrev Entry (N p : ℕ) [Fact p.Prime] :=
  Σ n : Fin (N+1), Σ o : Object n.val p, Σ a : (ZMod p)ˣ, Tests o a

def all (N p : ℕ) [Fact p.Prime] : Finset (Entry N p) :=
  univ.sigma fun n => (objects n.val p).sigma fun o =>
    univ.sigma fun a => (univ : Finset (Tests o a))

@[simp] theorem mem_all (i : Entry N p) : i ∈ all N p := by
  simp [all]

def exponent (N : ℕ) := N + ((N^3 + N*N) + (1 + N*N))

omit [Fact p.Prime] in
private theorem sigma_bound {α : Type*} {β : α → Type*} {x y : ℕ}
    (s : Finset α) (t : ∀ i, Finset (β i)) (hs : s.card ≤ p^x)
    (ht : ∀ i, (t i).card ≤ p^y) : (s.sigma t).card ≤ p^(x+y) := by
  rw [card_sigma, pow_add]
  apply (sum_le_sum (s := s) (fun i _ => ht i)).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

theorem card_all_le (N p : ℕ) [Fact p.Prime] : (all N p).card ≤ p^(exponent N) := by
  have hp := (Fact.out : p.Prime)
  unfold all exponent
  apply sigma_bound
  · rw [card_univ, Fintype.card_fin]
    exact (show N < 2^N from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le N)
  intro n
  have hn : n.val ≤ N := Nat.le_of_lt_succ n.isLt
  apply sigma_bound
  · let _ : Fintype (Object n.val p) := Fintype.ofFinite _
    unfold objects
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact (Denominator.pairClasses_le (Nat.card_fin (p^n.val))).trans
      (Nat.pow_le_pow_right hp.pos (Nat.add_le_add (Nat.pow_le_pow_left hn 3)
        (Nat.mul_le_mul hn hn)))
  intro o
  apply sigma_bound
  · rw [card_univ, ZMod.card_units, pow_one]
    exact Nat.sub_le _ _
  intro a
  let _ : Group (Fin (p^n.val)) := o.out.val.2
  rw [card_univ, ← Nat.card_eq_fintype_card]
  exact (card_central_tests_le (automorphism o.out) (a^2) (Nat.card_fin (p^n.val))).trans
    (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul hn hn))

theorem card_filter_le (P : Entry N p → Prop) [DecidablePred P] :
    ((all N p).filter P).card ≤ p^(exponent N) :=
  (Finset.card_filter_le _ _).trans (card_all_le N p)

#print axioms card_central_tests_le
#print axioms card_all_le
#print axioms card_filter_le
end Porc.Catalogue
