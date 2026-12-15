import Porc.Moments
import Porc.Gaussian
/-!
Product partitions and elimination of the lower residuals in §6, equations (10)–(11).

The domain S indexes entries of the product matrix, including diagonal entries.
The desired classes C and the observed products Ω are the images of maps from S.
Taking the actual images is important, since the argument uses both surjections.
-/

open Finset Function

namespace Porc.Product

variable {S C Ω : Type*}

/-- Equality of the two partitions of the matrix entries. -/
def SamePattern (π : S → C) (σ : S → Ω) : Prop :=
  ∀ x y, π x = π y ↔ σ x = σ y

/-- Exact agreement identifies the two sets of classes. -/
theorem samePattern_iff_equiv {π : S → C} {σ : S → Ω}
    (hπ : Surjective π) (hσ : Surjective σ) :
    SamePattern π σ ↔ ∃ e : C ≃ Ω, ∀ x, e (π x) = σ x := by
  constructor
  · intro h
    let f : C → Ω := fun c => σ (surjInv hπ c)
    have hf (x : S) : f (π x) = σ x :=
      (h _ _).mp (surjInv_eq hπ (π x))
    have hi : Injective f := by
      intro c d hcd
      have hh := (h (surjInv hπ c) (surjInv hπ d)).mpr hcd
      simpa only [surjInv_eq] using hh
    have hs : Surjective f := by
      intro a
      obtain ⟨x, rfl⟩ := hσ a
      exact ⟨π x, hf x⟩
    exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩
  · rintro ⟨e, he⟩ x y
    rw [← he x, ← he y, e.injective.eq_iff]

/-- Every observed product must occur, so a vector prescribed on matrix
entries can have at most one descent to the product set. -/
theorem vector_unique {σ : S → Ω} (hσ : Surjective σ) {p : S → ℕ}
    {b b' : Ω → ℕ} (hb : ∀ i, b (σ i) = p i) (hb' : ∀ i, b' (σ i) = p i) :
    b = b' := by
  funext a
  obtain ⟨i, rfl⟩ := hσ a
  exact (hb i).trans (hb' i).symm

section Isolation

variable [Fintype C] [Fintype Ω]

/-- A proper refinement requires at least one extra weight, larger than
the entire residual allowance. This estimate does not assume a budget. -/
theorem proper_refinement_cost {π : S → C} {σ : S → Ω}
    (hπ : Surjective π) (hσ : Surjective σ) {R : ℕ} {v : C → ℕ}
    (hv : Injective v) (hR : ∀ c, R < v c) {b : Ω → ℕ}
    (hP : ∀ x, b (σ x) = v (π x)) (hne : ¬ SamePattern π σ) :
    R + ∑ c, v c < ∑ a, b a := by
  classical
  let f : C → Ω := fun c => σ (surjInv hπ c)
  have hf (c : C) : b (f c) = v c := by
    simp only [f, hP, surjInv_eq]
  have hi : Injective f := by
    intro c d hcd
    apply hv
    rw [← hf, ← hf, hcd]
  have hs : ¬ Surjective f := by
    intro hf'
    apply hne
    apply (samePattern_iff_equiv hπ hσ).mpr
    refine ⟨Equiv.ofBijective f ⟨hi, hf'⟩, ?_⟩
    intro x
    change f (π x) = σ x
    obtain ⟨c, hc⟩ := hf' (σ x)
    have he : c = π x := hv (by rw [← hf, hc, hP])
    exact he ▸ hc
  obtain ⟨a, ha⟩ : ∃ a, ∀ c, f c ≠ a := by
    simpa only [Surjective, not_forall, not_exists] using hs
  have ha' : a ∉ univ.image f := by
    simpa only [mem_image, mem_univ, true_and, not_exists] using ha
  have hsum : ∑ o ∈ univ.image f, b o = ∑ c, v c := by
    rw [sum_image hi.injOn]
    exact sum_congr rfl (fun c _ => hf c)
  have hlarge : R < b a := by
    obtain ⟨x, rfl⟩ := hσ a
    rw [hP]
    exact hR _
  calc
    R + ∑ c, v c < b a + ∑ c, v c := Nat.add_lt_add_right hlarge _
    _ = ∑ o ∈ insert a (univ.image f), b o := by rw [sum_insert ha', hsum]
    _ ≤ ∑ o, b o := sum_le_sum_of_subset (subset_univ _)

/-- The full budget test of (10), including the unmarked correction vector.
It forces an exact equivalence of colors and recovers the residual of the quotient. -/
theorem isolate {π : S → C} {σ : S → Ω}
    (hπ : Surjective π) (hσ : Surjective σ) {R : ℕ} {v : C → ℕ}
    (hv : Injective v) (hR : ∀ c, R < v c) {b j : Ω → ℕ}
    (hP : ∀ x, b (σ x) = v (π x))
    (hbudget : (∑ a, b a) + (∑ a, j a) ≤ R + ∑ c, v c) :
    SamePattern π σ ∧
    (∃ e : C ≃ Ω, (∀ x, e (π x) = σ x) ∧ ∀ c, b (e c) = v c) ∧
    (∑ a, b a) = (∑ c, v c) ∧
    (∑ a, j a) ≤ R ∧
    R + (∑ c, v c) - (∑ a, b a) - (∑ a, j a) = R - ∑ a, j a := by
  have he : SamePattern π σ := by
    by_contra hne
    have := proper_refinement_cost hπ hσ hv hR hP hne
    omega
  obtain ⟨e, he'⟩ := (samePattern_iff_equiv hπ hσ).mp he
  have hbe (c : C) : b (e c) = v c := by
    obtain ⟨x, rfl⟩ := hπ c
    rw [he', hP]
  have hb : ∑ a, b a = ∑ c, v c := by rw [← e.sum_comp b]; simp only [hbe]
  exact ⟨he, ⟨e, he', hbe⟩, hb, by omega, by omega⟩


noncomputable section
open scoped Classical

/-- All nonnegative vectors on a finite type with total at most R. -/
def vectors (C : Type*) [Fintype C] (R : ℕ) : Finset (C → ℕ) :=
  (Fintype.piFinset (fun _ : C => range (R+1))).filter fun j => (∑ c, j c) ≤ R

@[simp] theorem mem_vectors {R : ℕ} {j : C → ℕ} :
    j ∈ vectors C R ↔ (∑ c, j c) ≤ R := by
  rw [vectors, mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr ?_, h⟩⟩
  intro c
  have h' : j c ≤ ∑ d, j d := single_le_sum (fun d _ => Nat.zero_le (j d)) (mem_univ c)
  exact mem_range.mpr (by omega)

/-- Pairs of vectors in the inner sum of (10). -/
def choices (π : S → C) (σ : S → Ω) (v : C → ℕ) (R : ℕ) :
    Finset ((Ω → ℕ) × (Ω → ℕ)) :=
  let r := R + ∑ c, v c
  ((vectors Ω r) ×ˢ (vectors Ω r)).filter fun z =>
    (∀ x, z.1 (σ x) = v (π x)) ∧ (∑ a, z.1 a) + (∑ a, z.2 a) ≤ r

@[simp] theorem mem_choices {π : S → C} {σ : S → Ω} {v : C → ℕ} {R : ℕ}
    {z : (Ω → ℕ) × (Ω → ℕ)} :
    z ∈ choices π σ v R ↔
      (∀ x, z.1 (σ x) = v (π x)) ∧ (∑ a, z.1 a) + (∑ a, z.2 a) ≤ R + ∑ c, v c := by
  simp only [choices, mem_filter, mem_product, mem_vectors]
  exact ⟨And.right, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩

theorem choices_empty {π : S → C} {σ : S → Ω} (hπ : Surjective π) (hσ : Surjective σ)
    {R : ℕ} {v : C → ℕ} (hv : Injective v) (hR : ∀ c, R < v c)
    (hne : ¬ SamePattern π σ) :
    choices π σ v R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hP, hb⟩ := mem_choices.mp hz
  exact hne (isolate hπ hσ hv hR hP hb).1

/-- In the exact pattern, reindex (10) by just the correction vector on C.
The zero vector appears once. The statement permits an arbitrary summand. -/
theorem choices_sum {π : S → C} {σ : S → Ω} (hσ : Surjective σ)
    (e : C ≃ Ω) (he : ∀ x, e (π x) = σ x) (v : C → ℕ) (R : ℕ)
    {A : Type*} [AddCommMonoid A] (F : (Ω → ℕ) → (Ω → ℕ) → ℕ → A) :
    (∑ z ∈ choices π σ v R,
      F z.1 z.2 (R + (∑ c, v c) - (∑ a, z.1 a) - ∑ a, z.2 a)) =
    ∑ j ∈ vectors C R, F (v ∘ e.symm) (j ∘ e.symm) (R - ∑ c, j c) := by
  have hv (x : S) : (v ∘ e.symm) (σ x) = v (π x) := by
    rw [← he x, comp_apply, e.symm_apply_apply]
  symm
  refine sum_bij (fun j _ => (v ∘ e.symm, j ∘ e.symm)) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_choices.mpr ⟨hv, ?_⟩
    simp only [comp_apply, Equiv.sum_comp]
    have h := mem_vectors.mp hj
    omega
  · intro j _ k _ heq
    have h := congrArg Prod.snd heq
    change j ∘ e.symm = k ∘ e.symm at h
    funext c
    simpa using congrFun h (e c)
  · rintro ⟨b, j⟩ h
    obtain ⟨hP, hb⟩ := mem_choices.mp h
    have hbe : b = v ∘ e.symm := vector_unique hσ hP hv
    subst b
    simp only [comp_apply, Equiv.sum_comp] at hb
    refine ⟨j ∘ e, mem_vectors.mpr ?_, ?_⟩
    · simp only [comp_apply, Equiv.sum_comp]
      omega
    · simp [Function.comp_def]
  · intro j _
    simp only [comp_apply, Equiv.sum_comp, Nat.add_sub_cancel]

end
end Isolation


section Elimination

variable {K : Type*} [Field K] [Fintype C]

/-- The scalar in (10) after reindexing. The exponent is an integer,
including the correction −b j. -/
def factor (q : K) (μ G : ℕ → K) (b j : C → ℕ) (θ : C → ℤ) : K :=
  ∏ c, (μ (j c) * q ^ (((b c : ℤ) + (j c : ℤ)) * θ c - (b c : ℤ) * (j c : ℤ))) /
    (G (b c) * G (j c))

theorem factor_equiv [Fintype Ω] (e : C ≃ Ω) (q : K) (μ G : ℕ → K)
    (v j : C → ℕ) (θ : Ω → ℤ) :
    factor q μ G (v ∘ e.symm) (j ∘ e.symm) θ = factor q μ G v j (θ ∘ e) := by
  unfold factor
  rw [← e.prod_comp]
  simp only [comp_apply, e.symm_apply_apply]

/-- The uncorrected term in (10) is the moment summand divided by a constant. -/
theorem factor_zero {q : K} (hq : q ≠ 0) {μ G : ℕ → K}
    (hμ : μ 0 = 1) (hG : G 0 = 1) (v : C → ℕ) (θ : C → ℤ) :
    factor q μ G v 0 θ = q ^ (∑ c, (v c : ℤ) * θ c) / ∏ c, G (v c) := by
  classical
  have hp (s : Finset C) :
      (∏ c ∈ s, q ^ ((v c : ℤ) * θ c)) = q ^ (∑ c ∈ s, (v c : ℤ) * θ c) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hq]
  simp only [factor, Pi.zero_apply, hμ, hG, Nat.cast_zero, add_zero, mul_zero,
    sub_zero, one_mul, mul_one, prod_div_distrib, hp]

/-- The correction indices in (10), expressed in terms of the desired classes. -/
noncomputable def corrections (C : Type*) [Fintype C] (R : ℕ) : Finset (C → ℕ) := by
  classical
  exact (vectors C R).erase 0

theorem correction_smaller {R : ℕ} {j : C → ℕ} (hj : j ∈ corrections C R) :
    (∑ c, j c) ≤ R ∧ R - (∑ c, j c) < R := by
  classical
  have h := mem_erase.mp hj
  have hle := mem_vectors.mp h.2
  have hpos : (∑ c, j c) ≠ 0 := by
    intro hz
    apply h.1
    funext c
    have : j c ≤ ∑ d, j d := single_le_sum (fun d _ => Nat.zero_le (j d)) (mem_univ c)
    change j c = 0
    omega
  exact ⟨hle, by omega⟩

/-- Inner sum with a prescribed extension multiplicity vector θ. Any finite
support containing the possible θ vectors at residuals ≤ R suffices. -/
def slice (q : K) (μ G : ℕ → K) (v : C → ℕ) (R : ℕ)
    (Θ : Finset (C → ℤ)) (mass : ℕ → (C → ℤ) → K) (j : C → ℕ) : K :=
  ∑ θ ∈ Θ, mass (R - ∑ c, j c) θ * factor q μ G v j θ

/-- Algebraic extraction of (11) from (10), using only the terms at lower
residuals and multiplying by the nonzero normalizing factor. -/
theorem extract_moment {q : K} (hq : q ≠ 0) {μ G : ℕ → K}
    (hμ : μ 0 = 1) (hG : G 0 = 1) (hG' : ∀ i, G i ≠ 0)
    (v : C → ℕ) (R : ℕ) (Θ : Finset (C → ℤ)) (mass : ℕ → (C → ℤ) → K) :
    ((∑ j ∈ vectors C R, slice q μ G v R Θ mass j) -
     (∑ j ∈ corrections C R, slice q μ G v R Θ mass j)) * (∏ c, G (v c)) =
    ∑ θ ∈ Θ, mass R θ * q ^ (∑ c, (v c : ℤ) * θ c) := by
  classical
  have h0 : (0 : C → ℕ) ∈ vectors C R := by simp
  have hne : (∏ c, G (v c)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hG' _
  let F := slice q μ G v R Θ mass
  have hsplit : (∑ j ∈ vectors C R, F j) - (∑ j ∈ corrections C R, F j) = F 0 :=
    sub_eq_of_eq_add (add_sum_erase _ F h0).symm
  rw [hsplit]
  simp only [F, slice, Pi.zero_apply, sum_const_zero, Nat.sub_zero, sum_mul,
    factor_zero hq hμ hG]
  exact sum_congr rfl (fun θ _ => by rw [mul_assoc, div_mul_cancel₀ _ hne])

end Elimination

#print axioms proper_refinement_cost
#print axioms isolate
#print axioms choices_sum
#print axioms factor_equiv
#print axioms correction_smaller
#print axioms extract_moment

end Porc.Product


namespace Porc.Product

section Aggregate
open scoped Classical
noncomputable section

variable {S C T : Type*} [Fintype C] {Ω : T → Type*} [∀ t, Fintype (Ω t)]
variable {K : Type*} [Field K]

/-- For each table t (with its own set of output weights), fix one integer
per output, as in (10). At the target partition each representative of the
same class gives the same result. -/
def coordinates {π : S → C} (hπ : Surjective π)
    (σ : ∀ t, S → Ω t) (θ : ∀ t, Ω t → ℤ) (t : T) (c : C) : ℤ :=
  θ t (σ t (surjInv hπ c))

/-- The individual joint mass at residual d in the desired partition.
The finite family L may contain objects at all residuals. Their weights can
simply vanish at the other residuals. -/
def jointMass {π : S → C} (hπ : Surjective π)
    (σ : ∀ t, S → Ω t) (θ : ∀ t, Ω t → ℤ)
    (L : Finset T) (w : T → ℕ → K) (d : ℕ) (u : C → ℤ) : K :=
  ∑ t ∈ L.filter (fun t => SamePattern π (σ t)) with coordinates hπ σ θ t = u, w t d

/-- The ungrouped sum (10) for a finite family with possibly different
output sets. The table, the weights and the correction indices are all
summed before selecting an equality pattern. -/
def rawSum (π : S → C) (σ : ∀ t, S → Ω t) (θ : ∀ t, Ω t → ℤ)
    (L : Finset T) (w : T → ℕ → K) (q : K) (μ G : ℕ → K) (v : C → ℕ) (R : ℕ) : K :=
  ∑ t ∈ L, ∑ z ∈ choices π (σ t) v R,
    w t (R + (∑ c, v c) - (∑ a, z.1 a) - (∑ a, z.2 a)) * factor q μ G z.1 z.2 (θ t)

/-- Only the target partition contributes, and its full sum is the sum of
slices indexed by nonnegative correction vectors of size at most R. -/
theorem rawSum_eq_slices {π : S → C} (hπ : Surjective π) {σ : ∀ t, S → Ω t}
    (hσ : ∀ t, Surjective (σ t)) (θ : ∀ t, Ω t → ℤ)
    (L : Finset T) (w : T → ℕ → K) (q : K) (μ G : ℕ → K)
    {v : C → ℕ} {R : ℕ} (hv : Injective v) (hR : ∀ c, R < v c)
    (Θ : Finset (C → ℤ))
    (hΘ : ∀ t ∈ L, SamePattern π (σ t) → coordinates hπ σ θ t ∈ Θ) :
    rawSum π σ θ L w q μ G v R =
      ∑ j ∈ vectors C R, slice q μ G v R Θ (jointMass hπ σ θ L w) j := by
  let U := L.filter (fun t => SamePattern π (σ t))
  let a := coordinates hπ σ θ
  let f := fun (t : T) (j : C → ℕ) =>
    w t (R - ∑ c, j c) * factor q μ G v j (a t)
  have hU : ∀ t ∈ U, a t ∈ Θ := by
    intro t ht
    exact hΘ t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  calc
    rawSum π σ θ L w q μ G v R =
        ∑ t ∈ U, ∑ j ∈ vectors C R, f t j := by
      unfold rawSum
      dsimp only [U]
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases hp : SamePattern π (σ t)
      · rw [ite_eq_left hp]
        obtain ⟨e, he⟩ := (samePattern_iff_equiv hπ (hσ t)).mp hp
        have hcoord : θ t ∘ e = a t := by
          funext c
          change θ t (e c) = θ t (σ t (surjInv hπ c))
          rw [← he, surjInv_eq hπ c]
        rw [choices_sum (hσ t) e he v R
             (fun b j d => w t d * factor q μ G b j (θ t))]
        refine sum_congr rfl fun j _ => ?_
        rw [factor_equiv, hcoord]
      · rw [ite_eq_right hp, choices_empty hπ (hσ t) hv hR hp, sum_empty]
    _ = ∑ j ∈ vectors C R, ∑ t ∈ U, f t j := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_fiberwise_of_maps_to hU (fun t => f t j)]
      unfold slice jointMass
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have htu : a t = u := (mem_filter.mp ht).2
      change w t (R - ∑ c, j c) * factor q μ G v j (a t) = _
      rw [htu]

/-- Equation (11) from (10). By correction_smaller, every occurrence of
jointMass on the left is at a strictly smaller residual, for the very same
partition and support of integer vectors. -/
theorem recover_joint_moment {π : S → C} (hπ : Surjective π) {σ : ∀ t, S → Ω t}
    (hσ : ∀ t, Surjective (σ t)) (θ : ∀ t, Ω t → ℤ)
    (L : Finset T) (w : T → ℕ → K)
    {q : K} (hq : q ≠ 0) {μ G : ℕ → K}
    (hμ : μ 0 = 1) (hG : G 0 = 1) (hG' : ∀ i, G i ≠ 0)
    {v : C → ℕ} {R : ℕ} (hv : Injective v) (hR : ∀ c, R < v c)
    (Θ : Finset (C → ℤ))
    (hΘ : ∀ t ∈ L, SamePattern π (σ t) → coordinates hπ σ θ t ∈ Θ) :
    (rawSum π σ θ L w q μ G v R -
      ∑ j ∈ corrections C R, slice q μ G v R Θ (jointMass hπ σ θ L w) j)
      * (∏ c, G (v c)) =
    ∑ u ∈ Θ, jointMass hπ σ θ L w R u * q ^ (∑ c, (v c : ℤ) * u c) := by
  rw [rawSum_eq_slices hπ hσ θ L w q μ G hv hR Θ hΘ]
  exact extract_moment hq hμ hG hG' v R Θ _

end
end Aggregate

#print axioms rawSum_eq_slices
#print axioms recover_joint_moment

end Porc.Product

namespace Porc.Product

/-- Distinct integral weights above R can also separate all dot products on
a fixed finite set of signed vectors. Grow one coordinate at a time so that
the possible total change in all preceding coordinates is smaller than the
weight of the new coordinate. -/
theorem separating_vector {C : Type*} [Fintype C] (R : ℕ) (Θ : Finset (C → ℤ)) :
    ∃ v : C → ℕ, Injective v ∧ (∀ c, R < v c) ∧
      Set.InjOn (fun u : C → ℤ => ∑ c, (v c : ℤ) * u c) (↑Θ : Set (C → ℤ)) := by
  classical
  have aux (s : Finset C) : ∃ v : C → ℕ,
      Set.InjOn v (↑s : Set C) ∧ (∀ c ∈ s, R < v c) ∧
      ∀ x ∈ Θ, ∀ y ∈ Θ,
        (∑ c ∈ s, (v c : ℤ) * x c) = (∑ c ∈ s, (v c : ℤ) * y c) →
        ∀ c ∈ s, x c = y c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v, hv, hR, hsep⟩ := ih
      let score : (C → ℤ) → ℤ := fun x => ∑ c ∈ s, (v c : ℤ) * x c
      let M := ∑ x ∈ Θ, (score x).natAbs
      let k := R + (∑ c ∈ s, v c) + M + M + 1
      let w : C → ℕ := fun c => if c = i then k else v c
      have hwi : w i = k := ite_eq_left rfl
      have hw (c : C) (hc : c ∈ s) : w c = v c :=
        ite_eq_right (by intro h; apply hi; rwa [← h])
      have hk (c : C) (hc : c ∈ s) : w c < k := by
        have hh : v c ≤ ∑ d ∈ s, v d := single_le_sum (fun d _ => Nat.zero_le (v d)) hc
        rw [hw c hc]
        dsimp only [k]
        omega
      have hsum (x : C → ℤ) :
          (∑ c ∈ insert i s, (w c : ℤ) * x c) = (k : ℤ) * x i + score x := by
        rw [sum_insert hi, hwi]
        exact congrArg (_ + ·) (sum_congr rfl fun c hc => by rw [hw c hc])
      have hlt (x : C → ℤ) (hx : x ∈ Θ) (y : C → ℤ) (hy : y ∈ Θ)
          (hxy : x i < y i) :
          (k : ℤ) * x i + score x < (k : ℤ) * y i + score y := by
        have hx' : (score x).natAbs ≤ M :=
          single_le_sum (fun z _ => Nat.zero_le (score z).natAbs) hx
        have hy' : (score y).natAbs ≤ M :=
          single_le_sum (fun z _ => Nat.zero_le (score z).natAbs) hy
        have hm := mul_le_mul_of_nonneg_left (show x i + 1 ≤ y i by omega)
          (show (0 : ℤ) ≤ (k : ℤ) by omega)
        rw [mul_add, mul_one] at hm
        have hk' : M + M < k := by dsimp only [k]; omega
        omega
      refine ⟨w, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | haS
        · rcases mem_insert.mp hb with rfl | hb
          · rfl
          · exact False.elim ((hk b hb).ne (hab.symm.trans hwi))
        · rcases mem_insert.mp hb with rfl | hb
          · exact False.elim ((hk a haS).ne (hab.trans hwi))
          · exact hv haS hb ((hw a haS).symm.trans (hab.trans (hw b hb)))
      · intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · rw [hwi]; dsimp only [k]; omega
        · rw [hw c hc]; exact hR c hc
      · intro x hx y hy he
        rw [hsum, hsum] at he
        have hxy : x i = y i := by
          rcases lt_trichotomy (x i) (y i) with h | h | h
          · exact False.elim ((hlt x hx y hy h).ne he)
          · exact h
          · exact False.elim ((hlt y hy x hx h).ne he.symm)
        rw [hxy] at he
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact hxy
        · exact hsep x hx y hy (add_left_cancel he) c hc
  obtain ⟨v, hv, hR, hsep⟩ := aux univ
  refine ⟨v, fun a b => hv (mem_univ a) (mem_univ b), fun c => hR c (mem_univ c), ?_⟩
  intro x hx y hy hxy
  exact funext fun c => hsep x hx y hy hxy c (mem_univ c)

#print axioms separating_vector

end Porc.Product

namespace Porc.Product

open Filter

section Arithmetic

variable {C : Type*} [Fintype C]

theorem admissible_factor {μ G : ℕ → ℕ → ℚ}
    (hμ : ∀ i, Admissible fun p => μ p i)
    (hG : ∀ i, Admissible fun p => G p i)
    (v j : C → ℕ) (θ : C → ℤ) :
    Admissible fun p => factor (p : ℚ) (μ p) (G p) v j θ := by
  unfold factor
  exact Admissible.prod univ fun c _ =>
    ((hμ (j c)).mul (Admissible.arg.zpow _)).div ((hG (v c)).mul (hG (j c)))

/-- The only arithmetic inputs for (11) are the grouped sum of (10),
the scalar factors, and admissibility of joint masses at lower residuals. -/
theorem admissible_moment {μ G : ℕ → ℕ → ℚ}
    (hμ : ∀ i, Admissible fun p => μ p i)
    (hG : ∀ i, Admissible fun p => G p i)
    (v : C → ℕ) (R : ℕ) (Θ : Finset (C → ℤ))
    (mass : ℕ → ℕ → (C → ℤ) → ℚ)
    (hlower : ∀ d < R, ∀ θ ∈ Θ, Admissible fun p => mass p d θ)
    {k : ℕ → ℚ} (hk : Admissible k)
    (heq : ∀ᶠ (p : ℕ) in onePrimes, (p : ℚ) ≠ 0 ∧ μ p 0 = 1 ∧ G p 0 = 1 ∧
       (∀ i, G p i ≠ 0) ∧
       k p = ∑ j ∈ vectors C R, slice (p : ℚ) (μ p) (G p) v R Θ (mass p) j) :
    Admissible fun p =>
      ∑ θ ∈ Θ, mass p R θ * (p : ℚ) ^ (∑ c, (v c : ℤ) * θ c) := by
  have hden : Admissible (fun p => ∏ c, G p (v c)) :=
    Admissible.prod univ fun c _ => hG (v c)
  have hcorr : Admissible (fun p =>
      ∑ j ∈ corrections C R, slice (p : ℚ) (μ p) (G p) v R Θ (mass p) j) := by
    unfold slice
    refine Admissible.sum _ ?_
    intro j hj
    refine Admissible.sum _ ?_
    intro θ hθ
    exact (hlower _ (correction_smaller hj).2 θ hθ).mul
      (admissible_factor hμ hG v j θ)
  apply ((hk.sub hcorr).mul hden).congr
  filter_upwards [heq] with p hp
  obtain ⟨hq, hμ0, hG0, hn, he⟩ := hp
  rw [he]
  exact extract_moment hq hμ0 hG0 hn v R Θ (mass p)

end Arithmetic

#print axioms admissible_moment

end Porc.Product

namespace Porc.Product
open Filter

/-- With a common finite support up to residual N, admissibility of all
matrix sums from (10) determines every joint mass at those residuals.
The hypothesis on K is written in the grouped form of rawSum_eq_slices,
allowing the finite tables and actual output sets to vary with p. -/
theorem admissible_joint {C : Type*} [Fintype C] {μ G : ℕ → ℕ → ℚ}
    (hμ : ∀ i, Admissible fun p => μ p i)
    (hG : ∀ i, Admissible fun p => G p i)
    (hscalar : ∀ᶠ (p : ℕ) in onePrimes, (p : ℚ) ≠ 0 ∧ μ p 0 = 1 ∧ G p 0 = 1 ∧
      ∀ i, G p i ≠ 0)
    (N : ℕ) (Θ : Finset (C → ℤ)) (mass : ℕ → ℕ → (C → ℤ) → ℚ)
    (hrow : ∀ R ≤ N, ∀ v : C → ℕ, Injective v → (∀ c, R < v c) →
      ∃ K : ℕ → ℚ, Admissible K ∧ ∀ᶠ (p : ℕ) in onePrimes,
        K p = ∑ j ∈ vectors C R, slice (p : ℚ) (μ p) (G p) v R Θ (mass p) j) :
    ∀ R ≤ N, ∀ θ ∈ Θ, Admissible fun p => mass p R θ := by
  intro R
  induction R using Nat.strong_induction_on with
  | h R ih =>
    intro hR
    obtain ⟨v, hv, hlarge, hsep⟩ := separating_vector R Θ
    apply Porc.invert_positive_moments Θ
      (fun θ => ∑ c, (v c : ℤ) * θ c) hsep (fun θ p => mass p R θ)
    intro d _
    let a : C → ℕ := fun c => v c * (d+1)
    have ha : Injective a := by
      intro x y hxy
      exact hv (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) hxy)
    have hbig (c : C) : R < a c :=
      lt_of_lt_of_le (hlarge c) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    obtain ⟨K, hK, he⟩ := hrow R hR a ha hbig
    have hlow : ∀ m < R, ∀ θ ∈ Θ, Admissible fun p => mass p m θ :=
      fun m hm => ih m hm (hm.le.trans hR)
    have hmoment := admissible_moment hμ hG a R Θ mass hlow hK (by
      filter_upwards [hscalar, he] with p hp he'
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, he'⟩)
    apply hmoment.congr
    apply Eventually.of_forall
    intro p
    dsimp only
    refine sum_congr rfl fun θ _ => ?_
    have exp_eq : (∑ c, (a c : ℤ) * θ c) =
        (∑ c, (v c : ℤ) * θ c) * ((d+1 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro c _
      dsimp only [a]
      rw [Nat.cast_mul, mul_right_comm]
    rw [exp_eq, zpow_mul, zpow_natCast]

#print axioms admissible_joint

end Porc.Product

namespace Porc.Product
open Filter Gaussian

/-- Final arithmetic implication of (10). The table and its outputs may
vary with p. The exact-pattern support Θ only needs to be uniform beyond
a threshold. The coefficients here are the actual Gaussian and Möbius
factors, and the only admissibility inputs are the ungrouped sums. -/
theorem admissible_from_raw
    {S C : Type*} [Fintype C] {π : S → C} (hπ : Surjective π)
    {T : ℕ → Type*} {Ω : ∀ p, T p → Type*} [∀ p t, Fintype (Ω p t)]
    {σ : ∀ p, ∀ t, S → Ω p t} (hσ : ∀ p t, Surjective (σ p t))
    (θ : ∀ p, ∀ t, Ω p t → ℤ) (L : ∀ p, Finset (T p)) (w : ∀ p, T p → ℕ → ℚ)
    (N : ℕ) (Θ : Finset (C → ℤ))
    (hΘ : ∀ᶠ (p : ℕ) in onePrimes, ∀ t ∈ L p, SamePattern π (σ p t) →
        coordinates hπ (σ p) (θ p) t ∈ Θ)
    (hK : ∀ R ≤ N, ∀ v : C → ℕ, Injective v → (∀ c, R < v c) →
       Admissible fun p =>
         rawSum π (σ p) (θ p) (L p) (w p) (p : ℚ) (mu p) (G p) v R) :
    ∀ R ≤ N, ∀ u ∈ Θ, Admissible fun p =>
      jointMass hπ (σ p) (θ p) (L p) (w p) R u := by
  have hmu (i : ℕ) : Admissible (fun p => mu p i) :=
    (Admissible.const ((-1 : ℚ)^i)).mul (Admissible.arg.pow _)
  have hG (i : ℕ) : Admissible (fun p => G p i) :=
    Admissible.prod (range i) fun j _ => (Admissible.arg.pow i).sub (Admissible.arg.pow j)
  have hs : ∀ᶠ (p : ℕ) in onePrimes, (p : ℚ) ≠ 0 ∧ mu p 0 = 1 ∧ G p 0 = 1 ∧
      ∀ i, G p i ≠ 0 := by
    filter_upwards [(eventually_ge_atTop 2).filter_mono onePrimes_le] with p hp
    exact ⟨q_ne_zero hp, mu_zero p, G_zero p, G_ne_zero hp⟩
  refine admissible_joint hmu hG hs N Θ
    (fun p => jointMass hπ (σ p) (θ p) (L p) (w p)) ?_
  intro R hR v hv hlarge
  refine ⟨_, hK R hR v hv hlarge, ?_⟩
  filter_upwards [hΘ] with p hp
  exact rawSum_eq_slices hπ (hσ p) (θ p) (L p) (w p) _ _ _ hv hlarge Θ hp

#print axioms admissible_from_raw

end Porc.Product
