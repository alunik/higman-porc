import Porc.ModelTests
import Porc.Elementary

/-! The linear and quadratic dimensions entering the incidence tests.
The unit can be any positive slot in the shifted histogram at this stage. -/

set_option autoImplicit false
noncomputable section

namespace Porc.LabelDimensions

open Weights Measurement GroupHistogram

private def supportSlot : Option Alphabet → I
  | none => base
  | some i => letter i

private theorem supportSlot_injective : Function.Injective supportSlot := by
  intro i j h
  cases i <;> cases j <;>
    simp [supportSlot, base, letter, Subtype.ext_iff] at h ⊢
  exact h

theorem low_degree {s : I} (hs : mult s ≠ 0) : s.val.card ≤ 1 := by
  by_cases h : s = x
  · subst s
    simp [x, letter]
  by_contra hn
  exact hs (by rw [mult, ite_eq_right h, ite_eq_right hn])

theorem positive_slot {s : I} (hs : mult s ≠ 0) : s = base ∨ ∃ i, s = letter i := by
  rcases Nat.eq_zero_or_pos s.val.card with h0 | h1
  · exact .inl (Subtype.ext (Multiset.card_eq_zero.mp h0))
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (le_antisymm (low_degree hs) h1)
  exact .inr ⟨i, Subtype.ext hi⟩

theorem mult_x : mult x = 3 := by simp [mult]

theorem mult_y (i : Surjections.Index) : mult (y i) = 1 := by
  simp [mult, y, x, letter, Subtype.ext_iff]

theorem mult_base : mult base = 1 := by
  simp [mult, x, letter, base, Subtype.ext_iff]

theorem sum_mult : ∑ i, mult i = 34 := by
  have h : ∑ i, mult (supportSlot i) = ∑ i, mult i := by
    refine Fintype.sum_of_injective supportSlot supportSlot_injective _ _ ?_ (fun _ => rfl)
    intro s hs
    by_contra hh
    rcases positive_slot hh with rfl | ⟨i, rfl⟩
    · exact hs ⟨none, rfl⟩
    · exact hs ⟨some i, rfl⟩
  rw [← h, Fintype.sum_option, Fintype.sum_option]
  change mult base + (mult x + ∑ i : Surjections.Index, mult (y i)) = 34
  simp [mult_base, mult_x, mult_y, Surjections.Index, Fintype.card_sum]

variable {p : ℕ} [Fact p.Prime] (z : Item p)

omit [Fact p.Prime] in
theorem e_add_extra (ht : chooseTop z) (i : I) :
    @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) (z.labels i) +
      (if z.labels i = 1 then 1 else 0) = mult i :=
  ht.2.1 i

theorem e_outside (ht : chooseTop z) (a : (ZMod p)ˣ) (ha : a ∉ Set.range z.labels) :
    @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) a = 0 :=
  (Nat.add_eq_zero_iff.mp (ht.2.2 a ha)).1

theorem sum_e (ht : chooseTop z) :
    ∑ a, @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) a = 33 := by
  have h : ∑ a, multiplicity _ p z.obj a = 34 :=
    (Fintype.sum_of_injective z.labels ht.1 mult (multiplicity _ p z.obj)
      ht.2.2 (fun i => (ht.2.1 i).symm)).symm.trans sum_mult
  unfold GroupHistogram.multiplicity pairShifted shifted at h
  simp only [Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact Nat.succ.inj h

theorem one_in_range (ht : chooseTop z) : 1 ∈ Set.range z.labels := by
  by_contra hh
  have h := ht.2.2 1 hh
  unfold GroupHistogram.multiplicity pairShifted shifted at h
  simp at h

theorem identity (ht : chooseTop z) :
    z.labels base = 1 ∨ ∃ b, z.labels (letter b) = 1 := by
  obtain ⟨s,hs⟩ := one_in_range z ht
  have hm : mult s ≠ 0 := by
    rw [← e_add_extra z ht, hs, ite_eq_left rfl]
    exact Nat.succ_ne_zero _
  rcases positive_slot hm with rfl | ⟨b, rfl⟩
  · exact .inl hs
  · exact .inr ⟨b,hs⟩

#print axioms sum_e
#print axioms identity

/-- In an ordered alphabet, a unique distinct pair contributes its product
exactly once to the shifted expression. -/
private theorem M_ordered {A S : Type} [CommMonoid A] [DecidableEq A]
    [LinearOrder S] [Fintype S] (w : S → A) (a : A) (m : S → ℕ) (r s : S)
    (hrs : r < s) (hw : w r * w s = a)
    (h : ∀ i j, i ≤ j → m i ≠ 0 → m j ≠ 0 → w i * w j = a → i = r ∧ j = s) :
    Elementary.M w a m = m r * m s := by
  have hd : ∀ i, (if w i * w i = a then (m i).choose 2 else 0) = 0 := by
    intro i
    split
    next hi =>
      by_cases hm : m i = 0
      · simp [hm]
      obtain ⟨hir, his⟩ := h i i le_rfl hm hm hi
      exact (hrs.ne (hir.symm.trans his)).elim
    next => rfl
  have hz (i j : S) (hij : ¬(i = r ∧ j = s)) :
      (if i < j ∧ w i * w j = a then m i * m j else 0) = 0 := by
    split
    next hh =>
      by_contra hn
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hn
      exact hij (h i j hh.1.le hi hj hh.2)
    next => rfl
  simp only [Elementary.M, hd, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · exact ite_eq_left ⟨hrs,hw⟩
    · exact fun j _ hj => hz _ _ (fun hj' => hj hj'.2)
    · simp
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ => hz _ _ (fun hi' => hi hi'.1)
  · simp

private theorem M_distinct {A S : Type} [CommMonoid A] [DecidableEq A]
    [LinearOrder S] [Fintype S] (w : S → A) (m : S → ℕ) (r s : S) (hrs : r ≠ s)
    (h : ∀ i j, m i ≠ 0 → m j ≠ 0 → w i * w j = w r * w s →
      i = r ∧ j = s ∨ i = s ∧ j = r) :
    Elementary.M w (w r * w s) m = m r * m s := by
  rcases lt_or_gt_of_ne hrs with hl | hl
  · refine M_ordered w _ m r s hl rfl ?_
    intro i j hij hi hj hw
    rcases h i j hi hj hw with h' | ⟨rfl,rfl⟩
    · exact h'
    · exact (hl.not_ge hij).elim
  · rw [mul_comm (m r)]
    refine M_ordered w _ m s r hl (mul_comm _ _) ?_
    intro i j hij hi hj hw
    rcases h i j hi hj hw with ⟨rfl,rfl⟩ | h'
    · exact (hl.not_ge hij).elim
    · exact h'

private theorem M_zero {A S : Type} [CommMonoid A] [DecidableEq A]
    [LinearOrder S] [Fintype S] (w : S → A) (a : A) (m : S → ℕ)
    (h : ∀ i j, m i ≠ 0 → m j ≠ 0 → w i * w j ≠ a) :
    Elementary.M w a m = 0 := by
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    next hij =>
      by_contra hn
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hn
      exact h i j hi hj hij.2
    next => rfl
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hm : m i = 0
    · simp [hm]
    · exact ite_eq_right (h i i hm hm)

theorem x_ne_y (i : Surjections.Index) : x ≠ y i := by
  simp [x, y, letter, Subtype.ext_iff]

theorem y_injective : Function.Injective y := by
  intro i j h
  simpa [y, letter, Subtype.ext_iff] using h

omit [Fact p.Prime] in
theorem quadratic_injective (he : ExactTable z.labels) :
    Function.Injective (fun i => z.labels x * z.labels (y i)) := by
  intro i j h
  exact y_injective (he.injective (mul_left_cancel h))

private theorem x_of_mem {s : I} (hs : mult s ≠ 0) (h : none ∈ s.val) : s = x := by
  rcases positive_slot hs with rfl | ⟨a,rfl⟩
  · simp [base] at h
  · have ha : none = a := Multiset.mem_singleton.mp h
    rw [← ha, x]

/-- In the shifted count, the only positive pair with product xyᵢ
is x and yᵢ, in either order. This includes x = 1 and yᵢ = 1. -/
theorem quadratic (he : ExactTable z.labels) (i : Surjections.Index) :
    Elementary.M z.labels (z.labels x * z.labels (y i)) mult = 3 := by
  have h (s t : I) (hs : mult s ≠ 0) (ht : mult t ≠ 0)
      (hp : z.labels s * z.labels t = z.labels x * z.labels (y i)) :
      s = x ∧ t = y i ∨ s = y i ∧ t = x := by
    have hm : none ∈ s.val + t.val := by
      rw [(he _ _ _ _).mp hp]
      simp [x, letter]
    rcases Multiset.mem_add.mp hm with hl | hr
    · obtain rfl := x_of_mem hs hl
      exact .inl ⟨rfl, he.injective (mul_left_cancel hp)⟩
    · obtain rfl := x_of_mem ht hr
      rw [mul_comm] at hp
      exact .inr ⟨he.injective (mul_left_cancel hp), rfl⟩
  rw [M_distinct _ _ _ _ (x_ne_y i) h, mult_x, mult_y, mul_one]

/-- A cubic probe is too long to arise in the shifted quadratic count. -/
theorem cubic (he : ExactTable z.labels) (i j : Fin 15) :
    Elementary.M z.labels (z.labels x * z.labels (pair (some (.inl i)) (some (.inr j))))
      mult = 0 := by
  apply M_zero
  intro s t hs ht hp
  have hc := congrArg Multiset.card ((he _ _ _ _).mp hp)
  simp [x,letter,pair] at hc
  have h₁ := low_degree hs
  have h₂ := low_degree ht
  omega

#print axioms quadratic
#print axioms cubic


omit [Fact p.Prime] in
/-- Once the base is known to be one, the shift has been removed from
the three kinds of slots and the unshifted top has the stated dimensions. -/
theorem e_x (ht : chooseTop z) (h1 : z.labels base = 1) :
    @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) (z.labels x) = 3 := by
  have hn : z.labels x ≠ 1 := by
    rw [← h1]
    exact ht.1.ne (by simp [x, letter, base, Subtype.ext_iff])
  have h := e_add_extra z ht x
  rwa [ite_eq_right hn, add_zero, mult_x] at h

omit [Fact p.Prime] in
theorem e_y (ht : chooseTop z) (h1 : z.labels base = 1) (i : Surjections.Index) :
    @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) (z.labels (y i)) = 1 := by
  have hn : z.labels (y i) ≠ 1 := by
    rw [← h1]
    exact ht.1.ne (by simp [y, letter, base, Subtype.ext_iff])
  have h := e_add_extra z ht (y i)
  rwa [ite_eq_right hn, add_zero, mult_y] at h

theorem e_other (ht : chooseTop z) (h1 : z.labels base = 1) (a : (ZMod p)ˣ)
    (hx : a ≠ z.labels x) (hy : ∀ i, a ≠ z.labels (y i)) :
    @Top.e _ z.obj.out.val.2 p (automorphism z.obj.out) a = 0 := by
  by_cases hh : a ∈ Set.range z.labels
  · obtain ⟨i, rfl⟩ := hh
    have h := e_add_extra z ht i
    by_cases hm : mult i = 0
    · exact (Nat.add_eq_zero_iff.mp (h.trans hm)).1
    rcases positive_slot hm with rfl | ⟨b, rfl⟩
    · rw [mult_base, h1, ite_eq_left rfl] at h
      rw [h1]
      exact Nat.succ.inj h
    · cases b with
      | none => exact (hx rfl).elim
      | some i => exact (hy i rfl).elim
  · exact e_outside z ht a hh

#print axioms e_x
#print axioms e_y
#print axioms e_other

end Porc.LabelDimensions

