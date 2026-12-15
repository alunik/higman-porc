import Porc.Moments

/-!
# Recovering shifted multiplicities from moments

In dimension n, at most n + 1 labels have positive multiplicity. Give
each of the p - 1 labels weight one. A label of positive multiplicity i
then contributes the correction p^i - 1 to the first power sum.
The coefficients in positive degrees now give the histogram itself.
Consequently the powers of the first power sum alone suffice in §5.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Histogram

open Filter Polynomial Finset

/-- Coordinate i counts labels of shifted multiplicity i + 1. -/
abbrev Shape (n : ℕ) := Fin (n + 1) → Fin (n + 2)

variable {n : ℕ}

/-- Subtract the common contribution of all labels counted at weight one. -/
def poly (v : Shape n) : ℚ[X] :=
  ∑ i, C ((v i).val : ℚ) * (X ^ (i.val + 1) - 1)

theorem coeff_poly (v : Shape n) (i : Fin (n + 1)) :
    (poly v).coeff (i.val + 1) = ((v i).val : ℚ) := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · simp [coeff_one]
  · intro j _ hji
    have h : i.val ≠ j.val := by omega
    simp [coeff_X_pow, coeff_one, h]
  · simp

theorem poly_injective : Function.Injective (poly (n := n)) := by
  intro v w h
  funext i
  apply Fin.ext
  have e := calc
    ((v i).val : ℚ) = (poly v).coeff (i.val + 1) := (coeff_poly v i).symm
    _ = (poly w).coeff (i.val + 1) := by rw [h]
    _ = ((w i).val : ℚ) := coeff_poly w i
  exact_mod_cast e

/-- The node at this histogram is the full first power sum. -/
def node (v : Shape n) (p : ℕ) : ℚ := (p : ℚ) - 1 + (poly v).eval (p : ℚ)

theorem node_admissible (v : Shape n) : Admissible (node v) :=
  (Admissible.arg.sub (Admissible.const 1)).add (Admissible.poly (poly v))

theorem node_separates {v w : Shape n} (hne : v ≠ w) :
    ∀ᶠ p in onePrimes, node v p ≠ node w p := by
  filter_upwards [ev_nonzero (sub_ne_zero.mpr (poly_injective.ne hne))] with p hp
  intro h
  exact hp (by rw [eval_sub, sub_eq_zero]; exact add_left_cancel h)

/-- Invert moments of arbitrary masses grouped by their positive histograms. -/
theorem recover (s : Finset (Shape n)) (w : Shape n → ℕ → ℚ)
    (h : ∀ d < s.card, Admissible (fun p => ∑ v ∈ s, w v p * node v p ^ d)) :
    ∀ v ∈ s, Admissible (w v) :=
  moment_inversion s node w (fun v _ => node_admissible v)
    (fun _ _ _ _ hne => node_separates hne) h

section Labels

variable {β : Type*}

/-- The truncation is inactive when the sum of multiplicities is at most n + 1. -/
def ofLabels (n : ℕ) (t : Finset β) (m : β → ℕ) : Shape n := fun i =>
  ⟨min (t.filter fun a => m a = i.val + 1).card (n + 1), by omega⟩

theorem ofLabels_val {t : Finset β} {m : β → ℕ}
    (hm : ∑ a ∈ t, m a ≤ n + 1) (i : Fin (n + 1)) :
    (ofLabels n t m i).val = (t.filter fun a => m a = i.val + 1).card := by
  apply min_eq_left
  refine le_trans ?_ hm
  rw [card_filter]
  apply sum_le_sum
  intro a _
  split <;> omega

theorem ofLabels_eq_iff {t : Finset β} {m : β → ℕ}
    (hm : ∑ a ∈ t, m a ≤ n + 1) (v : Shape n) :
    ofLabels n t m = v ↔
      ∀ i : Fin (n + 1), (t.filter fun a => m a = i.val + 1).card = (v i).val := by
  constructor
  · intro he i
    rw [← ofLabels_val hm i, he]
  · intro he
    exact funext fun i => Fin.ext ((ofLabels_val hm i).trans (he i))

theorem node_ofLabels {t : Finset β} {m : β → ℕ} {p : ℕ}
    (ht : t.card + 1 = p) (hm : ∑ a ∈ t, m a ≤ n + 1) :
    node (ofLabels n t m) p = ∑ a ∈ t, (p : ℚ) ^ m a := by
  have hb : (p : ℚ) - 1 = ∑ _a ∈ t, (1 : ℚ) := by
    simp [← ht]
  rw [node, hb, poly, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_sub, eval_X_pow, eval_one, ofLabels_val hm]
  have hrow (i : Fin (n + 1)) :
      ((t.filter fun a => m a = i.val + 1).card : ℚ) * ((p : ℚ) ^ (i.val + 1) - 1) =
        ∑ a ∈ t, if m a = i.val + 1 then (p : ℚ) ^ (i.val + 1) - 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hrow]
  rw [sum_comm (s := univ), ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hzero : m a = 0
  · simp [hzero]
  have hle : m a ≤ n + 1 := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha).trans hm
  let i : Fin (n + 1) := ⟨m a - 1, by omega⟩
  have hi : i.val + 1 = m a := by dsimp [i]; omega
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    rw [ite_eq_right (show m a ≠ j.val + 1 by omega)]
  · simp

end Labels

section Families

variable {α β : ℕ → Type*}
    (s : ∀ p, Finset (α p)) (t : ∀ p, Finset (β p))
    (m : ∀ p, α p → β p → ℕ) (w : ∀ p, α p → ℚ)

/-- For each p we may have a different set of objects and a different set of labels. -/
def mass (v : Shape n) (p : ℕ) : ℚ :=
  ∑ i ∈ s p with ofLabels n (t p) (m p i) = v, w p i

/-- Group the first-power-sum moments by shifted histogram. Only the two
cardinality bounds need to hold eventually. -/
theorem recover_first
    (ht : ∀ᶠ p in onePrimes, (t p).card + 1 = p)
    (hm : ∀ᶠ p in onePrimes, ∀ i ∈ s p, ∑ a ∈ t p, m p i a ≤ n + 1)
    (h : ∀ d < Fintype.card (Shape n), Admissible (fun p =>
      ∑ i ∈ s p, w p i * (∑ a ∈ t p, (p : ℚ) ^ m p i a) ^ d)) :
    ∀ v : Shape n, Admissible (mass s t m w v) := by
  intro v
  refine recover univ (mass s t m w) ?_ v (mem_univ v)
  intro d hd
  apply (h d (by simpa using hd)).congr
  filter_upwards [ht, hm] with p hp hn
  let g := fun i => ofLabels n (t p) (m p i)
  rw [← sum_fiberwise (s p) g (fun i => w p i * (∑ a ∈ t p, (p : ℚ) ^ m p i a) ^ d)]
  apply sum_congr rfl
  intro u _
  rw [mass, sum_mul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi, hu⟩ := mem_filter.mp hi
  change ofLabels n (t p) (m p i) = u at hu
  rw [← node_ofLabels hp (hn i hi), hu]

/-- The exact fibers can also be specified using the cardinalities of
the sets of labels of each positive multiplicity, without truncation. -/
theorem mass_eq_eventually
    (hm : ∀ᶠ p in onePrimes, ∀ i ∈ s p, ∑ a ∈ t p, m p i a ≤ n + 1)
    (v : Shape n) :
    mass s t m w v =ᶠ[onePrimes] fun p =>
      ∑ i ∈ s p with ∀ r : Fin (n + 1),
        ((t p).filter fun a => m p i a = r.val + 1).card = (v r).val, w p i := by
  filter_upwards [hm] with p hp
  unfold mass
  apply sum_congr _ (fun _ _ => rfl)
  exact filter_congr fun i hi => ofLabels_eq_iff (hp i hi) v

/-- The product of the power sums indexed by a list in §5. -/
def mixed (js : List ℕ) (p : ℕ) : ℚ :=
  ∑ i ∈ s p, w p i * (js.map fun j => ∑ a ∈ t p, (p : ℚ) ^ (j * m p i a)).prod

/-- Every prescribed positive histogram has admissible mass if the mixed
moments do. In fact only lists consisting of ones are used. -/
theorem recover_mixed
    (ht : ∀ᶠ p in onePrimes, (t p).card + 1 = p)
    (hm : ∀ᶠ p in onePrimes, ∀ i ∈ s p, ∑ a ∈ t p, m p i a ≤ n + 1)
    (h : ∀ js : List ℕ, Admissible (mixed s t m w js)) :
    ∀ v : Shape n, Admissible (mass s t m w v) := by
  refine recover_first s t m w ht hm ?_
  intro d _
  apply (h (List.replicate d 1)).congr
  exact Eventually.of_forall fun _ => by
    simp only [mixed, List.map_replicate, List.prod_replicate, one_mul]

/-- Mark one label with prescribed shifted multiplicity. Each possible label
is counted, so that summing over the mark recovers a power sum. -/
def marked (js : List ℕ) (r p : ℕ) : ℚ :=
  ∑ i ∈ s p, ∑ _a ∈ (t p).filter (fun a => m p i a = r),
    w p i * (js.map fun j => ∑ a ∈ t p, (p : ℚ) ^ (j * m p i a)).prod

theorem mixed_cons_eq (js : List ℕ) (j p : ℕ)
    (hm : ∀ i ∈ s p, ∑ a ∈ t p, m p i a ≤ n + 1) :
    mixed s t m w (j :: js) p =
      ∑ r ∈ range (n + 2), (p : ℚ) ^ (j * r) * marked s t m w js r p := by
  simp only [mixed, marked, List.map_cons, List.prod_cons, mul_sum]
  rw [sum_comm (s := range (n + 2))]
  apply sum_congr rfl
  intro i hi
  let rest := (js.map fun j => ∑ a ∈ t p, (p : ℚ) ^ (j * m p i a)).prod
  have le (a) (ha : a ∈ t p) : m p i a ≤ n + 1 :=
    (single_le_sum (f := m p i) (fun _ _ => Nat.zero_le _) ha).trans (hm i hi)
  have hmap : ∀ a ∈ t p, m p i a ∈ range (n+2) := fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (le a ha))
  trans ∑ a ∈ t p, (p : ℚ) ^ (j * m p i a) * (w p i * rest)
  · rw [← sum_mul]
    change w p i * ((∑ a ∈ t p, (p : ℚ) ^ (j * m p i a)) * rest) = _
    exact mul_left_comm _ _ _
  · rw [← sum_fiberwise_of_maps_to hmap
      (fun a => (p : ℚ) ^ (j * m p i a) * (w p i * rest))]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]

theorem mixed_cons (js : List ℕ) (j : ℕ)
    (hm : ∀ᶠ p in onePrimes, ∀ i ∈ s p, ∑ a ∈ t p, m p i a ≤ n + 1)
    (h : ∀ r < n + 2, Admissible (marked s t m w js r)) :
    Admissible (mixed s t m w (j :: js)) := by
  apply (Admissible.sum (range (n + 2))
    (F := fun r p => (p : ℚ) ^ (j * r) * marked s t m w js r p)
    (fun r hr => (Admissible.arg.pow _).mul (h r (mem_range.mp hr)))).congr
  filter_upwards [hm] with p hp
  exact (mixed_cons_eq s t m w js j p hp).symm

theorem mixed_nil (ht : ∀ᶠ p in onePrimes, (t p).card + 1 = p)
    (h : Admissible (mixed s t m w [0])) : Admissible (mixed s t m w []) := by
  apply (h.div (Admissible.arg.sub (Admissible.const 1))).congr
  filter_upwards [ht, (eventually_gt_atTop 1).filter_mono onePrimes_le] with p hp hgt
  have hp' : (p : ℚ) - 1 = ((t p).card : ℚ) := by simp [← hp]
  have hne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hgt))
  apply (div_eq_iff hne).mpr
  simp [mixed, hp', sum_mul]

end Families

section Dimensions

variable {α β : ℕ → ℕ → Type*}
    (s : ∀ n p, Finset (α n p)) (t : ∀ n p, Finset (β n p))
    (m : ∀ n p, α n p → β n p → ℕ) (w : ∀ n p, α n p → ℚ)

/-- The last induction of §5. The single-mark implication is the input from
the earlier asymptotic inversion. Admissibility of the unweighted input
on an unbounded set of dimensions suffices. -/
theorem recover_from_marks
    (ht : ∀ n, ∀ᶠ p in onePrimes, (t n p).card + 1 = p)
    (hm : ∀ n, ∀ᶠ p in onePrimes, ∀ i ∈ s n p, ∑ a ∈ t n p, m n p i a ≤ n + 1)
    (init : ∃ᶠ n in atTop, Admissible (mixed (s n) (t n) (m n) (w n) []))
    (step : ∀ js : List ℕ,
      (∃ᶠ n in atTop, Admissible (mixed (s n) (t n) (m n) (w n) js)) →
      ∀ n r, r < n + 2 → Admissible (marked (s n) (t n) (m n) (w n) js r)) :
    ∀ n, ∀ v : Shape n, Admissible (mass (s n) (t n) (m n) (w n) v) := by
  have hall : ∀ js : List ℕ, ∀ n,
      Admissible (mixed (s n) (t n) (m n) (w n) js) := by
    intro js
    induction js with
    | nil =>
      intro n
      exact mixed_nil _ _ _ _ (ht n)
        (mixed_cons _ _ _ _ [] 0 (hm n) (step [] init n))
    | cons j js ih =>
      intro n
      exact mixed_cons _ _ _ _ js j (hm n) (step js (Frequently.of_forall ih) n)
  intro n
  exact recover_mixed _ _ _ _ (ht n) (hm n) (fun js => hall js n)

end Dimensions

#print axioms recover
#print axioms node_ofLabels
#print axioms mass_eq_eventually
#print axioms recover_first
#print axioms recover_mixed
#print axioms recover_from_marks

end Porc.Histogram

