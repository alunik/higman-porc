import Porc.GroupHistogram

/-!
Ordered tuples for the unconditioned mass in Section 6.
The positive slots biject onto the positive labels. The remaining slots
inject into the zero labels, giving a falling factorial in the prime.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.Ordered

open Finset Filter GroupHistogram

variable {κ β : Type}

/-- A prescribed ordered tuple uses every label of positive multiplicity. -/
def Matches (m : κ → ℕ) (M : β → ℕ) (l : κ → β) : Prop :=
  Function.Injective l ∧ (∀ i, M (l i) = m i) ∧ ∀ a ∉ Set.range l, M a = 0

/-- All ordered tuples on the given group pair, with the given multiplicities. -/
def tuples [Fintype κ] (n : ℕ) (m : κ → ℕ) (p : ℕ) (o : Object n p) :
    Finset (κ → (ZMod p)ˣ) := by
  classical
  exact if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    univ.filter (Matches m (multiplicity n p o))
  else ∅

theorem mem_tuples [Fintype κ] {n : ℕ} {m : κ → ℕ} {p : ℕ} [Fact p.Prime]
    {o : Object n p} {l : κ → (ZMod p)ˣ} :
    l ∈ tuples n m p o ↔ Function.Injective l ∧ (∀ i, multiplicity n p o (l i) = m i) ∧
      ∀ a ∉ Set.range l, multiplicity n p o a = 0 := by
  classical
  simp only [tuples, dite_eq_left (Fact.out : p.Prime), mem_filter, mem_univ, true_and, Matches]

theorem one_mem_range [Fintype κ] {n : ℕ} {m : κ → ℕ} {p : ℕ} [Fact p.Prime]
    {o : Object n p} {l : κ → (ZMod p)ˣ} (hl : l ∈ tuples n m p o) :
    1 ∈ Set.range l := by
  by_contra h
  have hz := (mem_tuples.mp hl).2.2 1 h
  unfold GroupHistogram.multiplicity pairShifted shifted at hz
  simp at hz

theorem sum_eq_of_mem [Fintype κ] {n : ℕ} {m : κ → ℕ} {p : ℕ} [Fact p.Prime]
    {o : Object n p} {l : κ → (ZMod p)ˣ} (hl : l ∈ tuples n m p o) :
    ∑ i, m i = ∑ a ∈ labels p, multiplicity n p o a := by
  have h := mem_tuples.mp hl
  rw [labels_eq_univ]
  calc
    ∑ i, m i = ∑ i, multiplicity n p o (l i) :=
      sum_congr rfl fun i _ => (h.2.1 i).symm
    _ = ∑ a ∈ univ.image l, multiplicity n p o a := (sum_image h.1.injOn).symm
    _ = _ := sum_subset (subset_univ _) fun a _ ha =>
      h.2.2 a fun ⟨i, hi⟩ => ha (mem_image.mpr ⟨i, mem_univ _, hi⟩)

/-- The unconditioned mass, summing over actual group pairs and ordered labels. -/
def mass [Fintype κ] (n : ℕ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  ∑ o ∈ objects n p, ∑ _l ∈ tuples n m p o, weight n p o

theorem mass_eq [Fintype κ] (n : ℕ) (m : κ → ℕ) (p : ℕ) :
    mass n m p = ∑ o ∈ objects n p, ((tuples n m p o).card : ℚ) * weight n p o := by
  simp only [mass, sum_const, nsmul_eq_mul]

section Assignments

abbrev Pos (m : κ → ℕ) := {i // 0 < m i}
abbrev Zeros (m : κ → ℕ) := {i // ¬ 0 < m i}

/-- The data of a matching tuple, split into positive slots and extra slots. -/
abbrev Parts (m : κ → ℕ) (M : β → ℕ) :=
  {e : Pos m ≃ Pos M // ∀ i, M (e i).val = m i.val} × (Zeros m ↪ Zeros M)

variable {m : κ → ℕ} {M : β → ℕ}

private def put (x : Parts m M) (i : κ) : β :=
  if h : 0 < m i then (x.1.val ⟨i, h⟩).val else (x.2 ⟨i, h⟩).val

private theorem put_eq (x : Parts m M) (i : κ) : M (put x i) = m i := by
  by_cases h : 0 < m i
  · rw [put, dite_eq_left h]
    exact x.1.property ⟨i, h⟩
  · rw [put, dite_eq_right h]
    exact (Nat.eq_zero_of_not_pos (x.2 ⟨i,h⟩).property).trans (Nat.eq_zero_of_not_pos h).symm

private theorem put_matches (x : Parts m M) : Matches m M (put x) := by
  refine ⟨?_, put_eq x, ?_⟩
  · intro i j hij
    have hm : m i = m j := (put_eq x i).symm.trans ((congrArg M hij).trans (put_eq x j))
    by_cases h : 0 < m i
    · have h' : 0 < m j := hm ▸ h
      rw [put, dite_eq_left h, put, dite_eq_left h'] at hij
      exact congrArg Subtype.val (x.1.val.injective (Subtype.ext hij))
    · have h' : ¬ 0 < m j := hm ▸ h
      rw [put, dite_eq_right h, put, dite_eq_right h'] at hij
      exact congrArg Subtype.val (x.2.injective (Subtype.ext hij))
  · intro a ha
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨i, hi⟩ := x.1.val.surjective ⟨a,h⟩
    apply ha
    refine ⟨i.val, ?_⟩
    rw [put, dite_eq_left i.property, hi]

private def posMap (l : {l // Matches m M l}) (i : Pos m) : Pos M :=
  ⟨l.val i.val, by rw [l.property.2.1]; exact i.property⟩

private theorem posMap_bijective (l : {l // Matches m M l}) :
    Function.Bijective (posMap l) := by
  constructor
  · intro i j hij
    exact Subtype.ext (l.property.1 (congrArg Subtype.val hij))
  · intro a
    have ha : a.val ∈ Set.range l.val := by
      by_contra h
      exact a.property.ne' (l.property.2.2 a.val h)
    obtain ⟨i, hi⟩ := ha
    have hp : 0 < m i := by rw [← l.property.2.1, hi]; exact a.property
    exact ⟨⟨i, hp⟩, Subtype.ext hi⟩

private def splitTuple (l : {l // Matches m M l}) : Parts m M :=
  (⟨Equiv.ofBijective (posMap l) (posMap_bijective l), fun i => l.property.2.1 i.val⟩,
   ⟨fun i => ⟨l.val i.val, by rw [l.property.2.1]; exact i.property⟩,
    fun _ _ hij => Subtype.ext (l.property.1 (congrArg Subtype.val hij))⟩)

/-- Exact factorization of the choices of labels. -/
def partsEquiv (m : κ → ℕ) (M : β → ℕ) : {l // Matches m M l} ≃ Parts m M where
  toFun := splitTuple
  invFun x := ⟨put x, put_matches x⟩
  left_inv l := by
    apply Subtype.ext
    funext i
    change put (splitTuple l) i = l.val i
    by_cases h : 0 < m i
    · rw [put, dite_eq_left h]; rfl
    · rw [put, dite_eq_right h]; rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change put x i.val = (x.1.val i).val
      rw [put, dite_eq_left i.property]
    · apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      change put x i.val = (x.2 i).val
      rw [put, dite_eq_right i.property]

end Assignments

section Spectrum

variable {n : ℕ}

/-- A fixed model for the positive labels realizing a histogram. -/
abbrev Spectrum (v : Histogram.Shape n) := Σ i, Fin (v i).val

/-- Number of ways to order the positive labels. This is independent of p. -/
def positiveCount (m : κ → ℕ) (v : Histogram.Shape n) : ℕ :=
  Nat.card {e : Pos m ≃ Spectrum v // ∀ i, (e i).1.val + 1 = m i.val}

variable [Fintype β] {M : β → ℕ}

private def indexOf (hM : ∑ a, M a ≤ n + 1) (a : Pos M) : Fin (n+1) :=
  ⟨M a.val - 1, by
    have ha := a.property
    have h := (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ a.val)).trans hM
    omega⟩

private theorem indexOf_eq (hM : ∑ a, M a ≤ n + 1) (a : Pos M) :
    (indexOf hM a).val + 1 = M a.val :=
  Nat.sub_add_cancel a.property

private def indexFiber (hM : ∑ a, M a ≤ n + 1) (i : Fin (n+1)) :
    {a : Pos M // indexOf hM a = i} ≃ {a // M a = i.val + 1} where
  toFun a := ⟨a.val.val, by rw [← indexOf_eq hM a.val, a.property]⟩
  invFun a := ⟨⟨a.val, by rw [a.property]; omega⟩, by
    apply Fin.ext
    change M a.val - 1 = i.val
    rw [a.property, Nat.add_sub_cancel]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_spectrum_equiv (hM : ∑ a, M a ≤ n + 1) {v : Histogram.Shape n}
    (hv : Histogram.ofLabels n univ M = v) :
    ∃ e : Pos M ≃ Spectrum v, ∀ a, (e a).1.val + 1 = M a.val := by
  have hc (i : Fin (n+1)) :
      Fintype.card {a : Pos M // indexOf hM a = i} = (v i).val := by
    rw [Fintype.card_congr (indexFiber hM i), Fintype.card_subtype]
    exact (Histogram.ofLabels_eq_iff hM v).mp hv i
  refine ⟨(Equiv.sigmaFiberEquiv (indexOf hM)).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (hc i)), ?_⟩
  exact indexOf_eq hM

end Spectrum

section Counting

variable [Fintype κ] {n : ℕ}

/-- Exact count of tuple assignments, including the extra zero slots. -/
theorem matches_card [Fintype β] (m : κ → ℕ) {M : β → ℕ}
    (hM : ∑ a, M a ≤ n + 1) {v : Histogram.Shape n} (hv : Histogram.ofLabels n univ M = v) :
    Nat.card {l // Matches m M l} =
      positiveCount m v *
        (Fintype.card β - Fintype.card (Spectrum v)).descFactorial (Fintype.card (Zeros m)) := by
  classical
  obtain ⟨e, he⟩ := exists_spectrum_equiv hM hv
  rw [Nat.card_congr (partsEquiv m M), Parts, Nat.card_prod]
  congr 1
  · unfold positiveCount
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ((Equiv.refl (Pos m)).equivCongr e) ?_
    intro f
    change (∀ i : Pos m, M (f i).val = m i.val) ↔ ∀ i : Pos m, (e (f i)).1.val + 1 = m i.val
    simp only [he]
  · rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_subtype_compl, Fintype.card_congr e]

/-- The ordering factor for one histogram. -/
def factor (m : κ → ℕ) (v : Histogram.Shape n) (p : ℕ) : ℚ :=
  (positiveCount m v : ℚ) *
    ((p - 1 - Fintype.card (Spectrum v)).descFactorial (Fintype.card (Zeros m)) : ℚ)

theorem tuples_card (m : κ → ℕ) {p : ℕ} [Fact p.Prime] (o : Object n p)
    {v : Histogram.Shape n} (hv : Histogram.ofLabels n (labels p) (multiplicity n p o) = v) :
    ((tuples n m p o).card : ℚ) = factor m v p := by
  classical
  have hM := sum_multiplicity_le n p o
  rw [labels_eq_univ] at hM hv
  have hc : (tuples n m p o).card = Nat.card {l // Matches m (multiplicity n p o) l} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (p := Matches m (multiplicity n p o))
      (tuples n m p o) (fun _ => mem_tuples)).symm
  rw [hc, matches_card m hM hv, ZMod.card_units, Nat.cast_mul, factor]

theorem mass_by_histogram (n : ℕ) (m : κ → ℕ) (p : ℕ) [Fact p.Prime] :
    mass n m p = ∑ v : Histogram.Shape n, factor m v p * GroupHistogram.mass v p := by
  let g := fun o : Object n p => Histogram.ofLabels n (labels p) (multiplicity n p o)
  rw [mass_eq, ← sum_fiberwise (objects n p) g
    (fun o => ((tuples n m p o).card : ℚ) * weight n p o)]
  apply sum_congr rfl
  intro v _
  rw [GroupHistogram.mass, Histogram.mass, mul_sum]
  apply sum_congr rfl
  intro o ho
  rw [tuples_card m o (v := v) (mem_filter.mp ho).2]

theorem factor_admissible (m : κ → ℕ) (v : Histogram.Shape n) :
    Admissible (factor m v) := by
  let b := Fintype.card (Spectrum v)
  let d := Fintype.card (Zeros m)
  have ha : Admissible (fun p => (positiveCount m v : ℚ) *
      ∏ i ∈ range d, ((p : ℚ) - 1 - b - i)) := by
    apply (Admissible.const _).mul
    exact Admissible.prod _ fun i _ =>
      ((Admissible.arg.sub (Admissible.const 1)).sub (Admissible.const b)).sub
        (Admissible.const i)
  apply ha.congr
  filter_upwards [(eventually_ge_atTop (1+b+d)).filter_mono onePrimes_le] with p hp
  change _ = (positiveCount m v : ℚ) * ((p - 1 - b).descFactorial d : ℚ)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ p-1-b), Nat.cast_sub (by omega : b ≤ p-1),
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

/-- Admissibility holds with an arbitrary number of additional zero labels. -/
theorem admissible_all
    (hist : ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v))
    (n : ℕ) (m : κ → ℕ) : Admissible (mass n m) := by
  have h : Admissible (fun p =>
      ∑ v : Histogram.Shape n, factor m v p * GroupHistogram.mass v p) :=
    Admissible.sum _ fun v _ => (factor_admissible m v).mul (hist n v)
  apply h.congr
  exact eventually_iff.mpr ⟨1, one_pos, 0, fun p _ hp _ =>
    (@mass_by_histogram κ _ n m p ⟨hp⟩).symm⟩

end Counting

/-- The positive inputs used for recovery of the product matrix. -/
theorem admissible
    (hist : ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v))
    {κ : Type} [Fintype κ] (n : ℕ) (m : κ → ℕ) (_hm : ∀ i, 0 < m i) :
    Admissible (mass n m) :=
  admissible_all hist n m

#print axioms mem_tuples
#print axioms one_mem_range
#print axioms sum_eq_of_mem
#print axioms partsEquiv
#print axioms matches_card
#print axioms mass_by_histogram
#print axioms admissible_all
#print axioms admissible

end Porc.Ordered
