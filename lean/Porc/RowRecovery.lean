import Porc.RowRank
import Porc.RationalSystem
import Porc.SingleMark
import Porc.RowExtraction
import Mathlib.Order.Filter.Finite

/-! Section 5. Recover the unknown column coefficients from the admissible
rows. Each coordinate only uses finitely many rational functions. Thus the
specializations and row formulas may each have their own finite exceptional
sets and moduli. -/

set_option autoImplicit false
noncomputable section
namespace Porc.RowRecovery
open Filter Shift

theorem spec_dot {ι : Type*} (T : Finset ι) (f g : ι → RatFunc ℚ) :
    spec (∑ s ∈ T, f s * g s) =ᶠ[onePrimes]
      (fun p => ∑ s ∈ T, spec (f s) p * spec (g s) p) := by
  have h : ∀ᶠ p in onePrimes, ∀ s ∈ T, spec (f s * g s) p =
      spec (f s) p * spec (g s) p :=
    (eventually_all_finset T).mpr (fun s _ => spec_mul _ _)
  filter_upwards [spec_sum T (fun s => f s * g s), h] with p hp hmul
  exact hp.trans (Finset.sum_congr rfl hmul)

/-- A finite left inverse that acts correctly at every sufficiently
large prime in a single progression. -/
theorem specialized_inverse {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) {i : ℤ × ℤ} (hi : i ∈ S) :
    ∃ (T : Finset ℤ) (g : ℤ → RatFunc ℚ), ∀ᶠ p in onePrimes, ∀ j ∈ S,
      (∑ s ∈ T, spec (g s) p * spec (entry a s j) p) =
        if j = i then 1 else 0 := by
  obtain ⟨T, g, hg⟩ := finite_inverse ha ha' S i hi
  refine ⟨T, g, (eventually_all_finset S).mpr ?_⟩
  intro j hj
  filter_upwards [spec_dot T g (fun s => entry a s j)] with p hp
  rw [← hp, hg j hj]
  by_cases he : j = i <;> simp [he]

/-- The unknown functions W have no prior regularity assumption. -/
theorem recover {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ)
    (h : ∀ s : ℤ, Admissible (fun p => ∑ j ∈ S, W j p * spec (entry a s j) p)) :
    ∀ i ∈ S, Admissible (W i) := by
  intro i hi
  obtain ⟨T, g, hg⟩ := specialized_inverse ha ha' S hi
  refine (Admissible.sum T
    (F := fun s p => spec (g s) p * ∑ j ∈ S, W j p * spec (entry a s j) p)
    (fun s _ => (spec_admissible (g s)).mul (h s))).congr ?_
  filter_upwards [hg] with p hp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ S, W j p * (∑ s ∈ T, spec (g s) p * spec (entry a s j) p) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => mul_left_comm _ _ _)
    _ = ∑ j ∈ S, W j p * (if j = i then 1 else 0) :=
      Finset.sum_congr rfl (fun j hj => by rw [hp j hj])
    _ = W i p := by simp [hi]

/-- The same recovery after reindexing at the first possible row. -/
theorem recover_nat {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) {l : ℤ} (hl : ∀ j ∈ S, l ≤ -w j.1 j.2 - 5)
    (W : ℤ × ℤ → ℕ → ℚ)
    (h : ∀ t : ℕ, Admissible
      (fun p => ∑ j ∈ S, W j p * spec (entry a (l + (t : ℤ)) j) p)) :
    ∀ i ∈ S, Admissible (W i) := by
  apply recover ha ha' S W
  intro s
  rcases lt_or_ge s l with hs | hs
  · apply (Admissible.const 0).congr
    apply Eventually.of_forall
    intro p
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp [entry, RowRank.terms_eq_empty ha ha' j (hs.trans_le (hl j hj))]
  · simpa only [show l + ((s-l).toNat : ℤ) = s by omega] using h (s-l).toNat


/-- A single term in the numerical Euler row. -/
def numSummand (a : ℤ) (j : ℤ × ℤ) (z : ℤ × ℤ × ℤ) (p : ℕ) : ℚ :=
  (-1 : ℚ)^(z.2.1.toNat + z.2.2.toNat) *
    (p : ℚ)^rowExponent a j.1 j.2 z.1 z.2.1 z.2.2 /
    (SingleMark.Φ p z.2.1.toNat * SingleMark.Φ p z.2.2.toNat)

def numEntry (a s : ℤ) (j : ℤ × ℤ) (p : ℕ) : ℚ :=
  ∑ z ∈ terms a j.1 j.2 s, numSummand a j z p

theorem spec_phi (n : ℕ) :
    spec (phi n) =ᶠ[onePrimes] (fun p => SingleMark.Φ p n) := by
  let f := fun i : ℕ => (1 - RatFunc.X ^ (-((i : ℤ) + 1)) : RatFunc ℚ)
  have h : ∀ᶠ p in onePrimes, ∀ i ∈ Finset.range n,
      spec (f i) p = 1 - (p : ℚ)^(-((i : ℤ)+1)) := by
    refine (eventually_all_finset _).mpr ?_
    intro i _
    filter_upwards [spec_sub 1 (RatFunc.X ^ (-((i : ℤ)+1))),
      spec_zpow RatFunc.X (-((i : ℤ)+1))] with p hs hz
    simp only [f, hs, hz, spec_X, spec_one]
  filter_upwards [spec_prod (Finset.range n) f, h] with p hp hi
  exact hp.trans (Finset.prod_congr rfl hi)

theorem spec_summand (a : ℤ) (j : ℤ × ℤ) (z : ℤ × ℤ × ℤ) :
    spec (summand a j z) =ᶠ[onePrimes] numSummand a j z := by
  let u := z.2.1.toNat
  let v := z.2.2.toNat
  let e := rowExponent a j.1 j.2 z.1 z.2.1 z.2.2
  filter_upwards [spec_div ((-1)^(u+v) * RatFunc.X ^ e) (phi u * phi v),
      spec_mul ((-1)^(u+v)) (RatFunc.X ^ e), spec_mul (phi u) (phi v),
      spec_phi u, spec_phi v, spec_pow (-1) (u+v), spec_neg 1,
      spec_zpow RatFunc.X e] with p hd hm hn hu hv hp hneg hz
  change spec ((-1)^(u+v) * RatFunc.X ^ e / (phi u * phi v)) p =
    (-1 : ℚ)^(u+v) * (p : ℚ)^e / (SingleMark.Φ p u * SingleMark.Φ p v)
  rw [hd, hm, hn, hu, hv, hp, hneg, spec_one, hz, spec_X]

theorem spec_entry (a s : ℤ) (j : ℤ × ℤ) :
    spec (entry a s j) =ᶠ[onePrimes] numEntry a s j := by
  have h : ∀ᶠ p in onePrimes, ∀ z ∈ terms a j.1 j.2 s,
      spec (summand a j z) p = numSummand a j z p :=
    (eventually_all_finset _).mpr (fun z _ => spec_summand a j z)
  filter_upwards [spec_sum (terms a j.1 j.2 s) (summand a j), h] with p hp hi
  exact hp.trans (Finset.sum_congr rfl hi)

theorem admissible_numEntry (a s : ℤ) (j : ℤ × ℤ) : Admissible (numEntry a s j) :=
  (spec_admissible _).congr (spec_entry a s j)

/-- The linear combination of row entries after specializing at p. -/
def numericalRow (a s : ℤ) (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ j ∈ S, W j p * numEntry a s j p

theorem numericalRow_eq (a s : ℤ) (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ) :
    numericalRow a s S W =ᶠ[onePrimes]
      (fun p => ∑ j ∈ S, W j p * spec (entry a s j) p) := by
  have h : ∀ᶠ p in onePrimes, ∀ j ∈ S, spec (entry a s j) p = numEntry a s j p :=
    (eventually_all_finset _).mpr (fun j _ => spec_entry a s j)
  filter_upwards [h] with p hp
  exact Finset.sum_congr rfl (fun j hj => congrArg (W j p * ·) (hp j hj).symm)

theorem recover_numerical {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ)
    (h : ∀ s : ℤ, Admissible (numericalRow a s S W)) :
    ∀ i ∈ S, Admissible (W i) :=
  recover ha ha' S W (fun s => (h s).congr (numericalRow_eq _ _ _ _))

theorem recover_numerical_nat {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) {l : ℤ} (hl : ∀ j ∈ S, l ≤ -w j.1 j.2 - 5)
    (W : ℤ × ℤ → ℕ → ℚ)
    (h : ∀ t : ℕ, Admissible (numericalRow a (l + (t : ℤ)) S W)) :
    ∀ i ∈ S, Admissible (W i) :=
  recover_nat ha ha' S hl W (fun t => (h t).congr (numericalRow_eq _ _ _ _))


section Box
open Finset

private def box (a m : ℤ) (t : ℕ) : Finset (ℤ × ℕ × ℕ) :=
  (Icc (-m) (2*m+a+1)) ×ˢ (range (t+1)) ×ˢ (range (t+1))

private def liftTerm (z : ℤ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  (z.1, z.2.1, z.2.2)

private def boxRow (a : ℤ) (j : ℤ × ℤ) (z : ℤ × ℕ × ℕ) : ℤ :=
  row a j.1 j.2 z.1 z.2.1 z.2.2

private theorem numEntry_eq_box {a m s : ℤ} {t : ℕ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (j : ℤ × ℤ) (p : ℕ)
    (hm : 2*(s + w j.1 j.2) + 12 ≤ m)
    (ht : 2*(s + w j.1 j.2) + 12 ≤ (t : ℤ)) :
    numEntry a s j p =
      ∑ z ∈ box a m t, if boxRow a j z = s then numSummand a j (liftTerm z) p else 0 := by
  rw [← sum_filter]
  symm
  unfold numEntry
  refine sum_bij (fun z _ => liftTerm z) ?_ ?_ ?_ ?_
  · rintro ⟨k,u,v⟩ hz
    exact (mem_terms ha ha').mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, (mem_filter.mp hz).2⟩
  · rintro ⟨k,u,v⟩ _ ⟨k',u',v'⟩ _ h
    simpa [liftTerm] using h
  · rintro ⟨k,u,v⟩ hz
    simp only [terms, mem_filter, mem_product, mem_Icc] at hz
    refine ⟨(k,u.toNat,v.toNat), ?_, ?_⟩
    · refine mem_filter.mpr ⟨?_, ?_⟩
      · simp only [box, mem_product, mem_range, mem_Icc]
        omega
      · change row a j.1 j.2 k u.toNat v.toNat = s
        rw [Int.toNat_of_nonneg hz.1.2.1.1, Int.toNat_of_nonneg hz.1.2.2.1]
        exact hz.2
    · simp only [liftTerm, Int.toNat_of_nonneg hz.1.2.1.1,
        Int.toNat_of_nonneg hz.1.2.2.1]
  · exact fun _ _ => rfl

/-- Group the finite rectangular truncation of the Euler expansion by
row. The explicit two cutoff inequalities include every contributing triple
through S, even when m or the starting row is near a boundary. -/
theorem box_sum_eq_rows {a m r0 S : ℤ} {t : ℕ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (j : ℤ × ℤ) (p : ℕ) (hr : r0 ≤ -w j.1 j.2 - 5)
    (hm : 2*(S + w j.1 j.2) + 12 ≤ m)
    (ht : 2*(S + w j.1 j.2) + 12 ≤ (t : ℤ)) :
    (∑ k ∈ Icc (-m) (2*m+a+1), ∑ u ∈ range (t+1), ∑ v ∈ range (t+1),
      if row a j.1 j.2 k u v ≤ S then (p : ℚ)^(-row a j.1 j.2 k u v * m) *
        numSummand a j (k,u,v) p else 0) =
      ∑ s ∈ Icc r0 S, (p : ℚ)^(-s*m) * numEntry a s j p := by
  symm
  calc
    _ = ∑ s ∈ Icc r0 S, ∑ z ∈ box a m t,
        (p : ℚ)^(-s*m) * (if boxRow a j z = s then numSummand a j (liftTerm z) p else 0) := by
      apply sum_congr rfl
      intro s hs
      have hs' := (mem_Icc.mp hs).2
      rw [numEntry_eq_box ha ha' j p (by omega) (t := t) (m := m) (by omega), mul_sum]
    _ = ∑ z ∈ box a m t, if boxRow a j z ≤ S then
        (p : ℚ)^(-boxRow a j z * m) * numSummand a j (liftTerm z) p else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      rintro ⟨k,u,v⟩ _
      have hlow : r0 ≤ boxRow a j (k,u,v) := by
        change r0 ≤ row a j.1 j.2 k u v
        have hh := row_growth (k := k) (u := (u : ℤ)) (v := (v : ℤ)) j.1 j.2 ha ha'
        have := sq_nonneg k
        omega
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_Icc, hlow, true_and]
    _ = _ := by simp only [box, sum_product]; rfl

end Box

section Expansion

open RowExtraction

/-- Every numerical row admits a denominator when each individual
column coefficient does. -/
theorem numericalRow_denominator (a s : ℤ) (cols : Finset (ℤ × ℤ))
    (W : ℤ × ℤ → ℕ → ℚ) (hW : ∀ j ∈ cols, HasDenominator (W j)) :
    HasDenominator (numericalRow a s cols W) :=
  HasDenominator.linear_combination cols (F := W) (R := numEntry a s) hW
    (fun j _ => admissible_numEntry a s j)

/-- Translate an arbitrary lower row bound to the nonnegative indexing
used in the coefficient extraction. -/
theorem rows_to_prefix (A : ℤ → ℕ → ℚ) (l : ℤ) (m t : ℕ) {p : ℕ} (hp : 0 < p) :
    (p : ℚ)^(l * m) * (∑ s ∈ Finset.Icc l (l + (t : ℤ)), (p : ℚ)^(-s*m) * A s p) =
      prefixSum (fun i => A (l + (i : ℤ))) m (t+1) p := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Finset.mul_sum, prefixSum]
  symm
  refine Finset.sum_bij (fun i _ => l + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    refine ⟨(s-l).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  · intro i _
    rw [← mul_assoc, ← zpow_add₀ hp',
      show l * (m : ℤ) + -(l + (i : ℤ)) * m = -((i * m : ℕ) : ℤ) by
        push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]

/-- Section 5 inversion from a power-accurate expansion in any unbounded
set of dimensions. The approximation is required only on finite Euler
sums and the error constant may depend on the truncation and dimension. -/
theorem recover_expansion {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (cols : Finset (ℤ × ℤ)) {l : ℤ} (hl : ∀ j ∈ cols, l ≤ -w j.1 j.2 - 5)
    (W : ℤ × ℤ → ℕ → ℚ) (hW : ∀ j ∈ cols, HasDenominator (W j))
    (hexp : ∀ S : ℤ, l ≤ S → ∃ C : ℤ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ (G : ℕ → ℚ) (K : ℚ), Admissible G ∧
        ∀ᶠ p in onePrimes, |G p -
          ∑ s ∈ Finset.Icc l S, (p : ℚ)^(-s*m) * numericalRow a s cols W p| ≤
            K * (p : ℚ)^(C - (S+1)*m)) :
    ∀ j ∈ cols, Admissible (W j) := by
  apply recover_numerical_nat ha ha' cols hl W
  apply extract_finite_rows
    (A := fun t => numericalRow a (l + (t : ℤ)) cols W)
    (fun _ => numericalRow_denominator _ _ _ _ hW)
  intro t
  obtain ⟨C, hC⟩ := hexp (l + (t : ℤ)) (by omega)
  refine ⟨C.toNat, ?_⟩
  intro M
  obtain ⟨m, hm, G, K, hG, hK⟩ := hC M
  refine ⟨m, hm, _, |K|, (Admissible.arg.zpow (l * m)).mul hG, ?_⟩
  filter_upwards [eventually_pos, hK] with p hp h
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans_le hp'
  change |(p : ℚ)^(l*m) * G p -
      prefixSum (fun t => numericalRow a (l + (t : ℤ)) cols W) m (t+1) p| ≤ _
  rw [← rows_to_prefix (fun s => numericalRow a s cols W) l m t hp, ← mul_sub,
    abs_mul, abs_of_pos (zpow_pos hp0 _)]
  refine (mul_le_mul_of_nonneg_left h (zpow_pos hp0 _).le).trans ?_
  rw [mul_left_comm, ← zpow_add₀ hp0.ne']
  apply mul_le_mul (le_abs_self _) _ (zpow_pos hp0 _).le (abs_nonneg _)
  apply zpow_le_zpow_right₀ hp'
  push_cast
  linarith [Int.self_le_toNat C]

end Expansion

#print axioms specialized_inverse
#print axioms recover
#print axioms recover_nat
#print axioms spec_entry
#print axioms recover_numerical
#print axioms recover_numerical_nat
#print axioms box_sum_eq_rows
#print axioms numericalRow_denominator
#print axioms rows_to_prefix
#print axioms recover_expansion
end Porc.RowRecovery
