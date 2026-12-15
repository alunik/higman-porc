import Porc.ApproxDefs

/-! Isolate the first inadmissible numerical row at a fixed residue. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Finset Peeling RowRecovery RowExtraction SingleMark

private theorem row_growth (a s : ℤ) (cols : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ)
    (hw : ∃ d : ℕ, ∀ᶠ p in onePrimes, ∀ j ∈ cols, |W j p| ≤ (p : ℚ)^d) :
    ∃ B : ℕ, ∀ᶠ p in onePrimes, |numericalRow a s cols W p| ≤ (p : ℚ)^B := by
  obtain ⟨d, hd⟩ := hw
  choose e he using fun j => growth_of_admissible (admissible_numEntry a s j)
  have hall : ∀ᶠ p in onePrimes, ∀ j ∈ cols, |numEntry a s j p| ≤ (p : ℚ)^(cols.sup e) := by
    apply (eventually_all_finset cols).mpr
    intro j hj
    filter_upwards [he j, eventually_pos] with p hp hp'
    have hj' : |numEntry a s j p| ≤ (p : ℚ)^(e j) := by exact_mod_cast hp
    exact hj'.trans (pow_le_pow_right₀ (by exact_mod_cast hp') (Finset.le_sup hj))
  refine ⟨d + cols.sup e + 1, ?_⟩
  filter_upwards [hd, hall, onePrimes_le (eventually_ge_atTop cols.card)] with p h h' hp
  rw [pow_succ, mul_comm, pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (cols.card : ℚ) ≤ p by exact_mod_cast hp)
    (by positivity))
  rw [← nsmul_eq_mul]
  unfold numericalRow
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul cols _ _ ?_)
  intro j hj
  rw [abs_mul]
  exact mul_le_mul (h j hj) (h' j hj) (abs_nonneg _) (by positivity)

/-- Transport the tail bound through the same normalization as the Euler expansion. -/
private theorem scaled {p : ℕ} (hp : 3 ≤ p) (N : ℕ) {x y z K L : ℚ}
    {H U V : ℤ} (hu : U ≤ V) (hx : |x-y| ≤ K * (p : ℚ)^(H+U))
    (hy : |y * Φ p N ^ 2 * (p : ℚ)^(-H) - z| ≤ L * (p : ℚ)^V) :
    |x * Φ p N ^ 2 * (p : ℚ)^(-H) - z| ≤ (|K|+L) * (p : ℚ)^V := by
  have hq : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hq0 : 0 < (p : ℚ) := by linarith
  have hφ : Φ p N ^ 2 ≤ 1 := by
    nlinarith [(Euler.Φ_bounds hp N).2, Euler.Φ_pos hp N]
  rw [add_mul]
  refine (abs_sub_le _ (y * Φ p N ^ 2 * (p : ℚ)^(-H)) _).trans (add_le_add ?_ hy)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Φ p N)),
    abs_of_pos (by positivity : 0 < (p : ℚ)^(-H))]
  calc
    _ ≤ |x-y| * (p : ℚ)^(-H) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hφ) (by positivity)
    _ ≤ |K| * (p : ℚ)^(H+U) * (p : ℚ)^(-H) :=
      mul_le_mul_of_nonneg_right (hx.trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))) (by positivity)
    _ = |K| * (p : ℚ)^U := by
      rw [mul_assoc, ← zpow_add₀ hq0.ne', show H+U+ -H = U by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq hu) (abs_nonneg K)

private theorem isolate {p : ℕ} (hp : 3 ≤ p) (l s m H C : ℤ) (hls : l ≤ s)
    (A : ℤ → ℕ → ℚ) (x K : ℚ)
    (h : |x * (p : ℚ)^(-H) - ∑ i ∈ Icc l s, (p : ℚ)^(-i*m) * A i p| ≤
      K * (p : ℚ)^(C - (s+1)*m)) :
    |x * (p : ℚ)^(s*m-H) -
        (∑ i ∈ (Icc l s).erase s, (p : ℚ)^(-i*m) * A i p) * (p : ℚ)^(s*m) - A s p| ≤
      K * (p : ℚ)^(C-m) := by
  have hq : (0 : ℚ) < p := by positivity
  have hh := mul_le_mul_of_nonneg_right h (zpow_pos hq (s*m)).le
  rw [← sum_erase_add _ _ (mem_Icc.mpr ⟨hls, le_rfl⟩),
    ← abs_of_pos (zpow_pos hq (s*m))] at hh
  rw [← abs_mul, sub_mul, add_mul, mul_assoc x, ← zpow_add₀ hq.ne',
    show -H + s*m = s*m-H by ring, mul_right_comm _ (A s p),
    ← zpow_add₀ hq.ne', show -s*m+s*m = 0 by ring, zpow_zero, one_mul,
    ← sub_sub, abs_of_pos (zpow_pos hq (s*m)), mul_assoc K, ← zpow_add₀ hq.ne',
    show C-(s+1)*m+s*m = C-m by ring] at hh
  exact hh

/-- The first inadmissible row is independent of the dimension parameter.
Earlier rows give the admissible correction, while the normalized remainder
gains one power of the prime per increment of the parameter. -/
theorem find_row {b : ℕ → ℕ → ℚ} {S : Columns} {W : Coefficients} {J a : ℕ}
    (ha : a ≤ 2) (hd : ∀ j ∈ S J, HasDenominator (W J j)) (hg : Growth S W)
    (ht : TailBound b S W) (bad : ¬ ∀ j ∈ S J, Admissible (W J j)) :
    ∃ (s : ℤ) (A : ℕ → ℚ) (C : ℤ), HasDenominator A ∧ ¬ Admissible A ∧
      (∃ B : ℕ, ∀ᶠ p in onePrimes, |A p| ≤ (p:ℚ)^B) ∧
      ∀ᶠ m : ℕ in atTop, ∃ (N : ℕ) (K : ℚ) (R : ℕ → ℚ), Admissible R ∧
        ∀ᶠ p in onePrimes,
          |(b (J+3*m+a) p - prefixTerms S W (J+3*m+a) J p) * SingleMark.Φ p N ^ 2 *
            (p:ℚ)^(s*m - Shift.H a m) - R p - A p| ≤ K * (p:ℚ)^(C-(m:ℤ)) := by
  classical
  obtain ⟨l, hl⟩ := RowRank.exists_lower_bound (S J)
  let A := fun i => numericalRow a i (S J) (W J)
  have hex : ∃ t : ℕ, ¬ Admissible (A (l+t)) :=
    not_forall.mp (fun h => bad (recover_numerical_nat (a := a) (by omega) (by omega)
      (S J) hl (W J) h))
  let s : ℤ := l + Nat.find hex
  have hls : l ≤ s := by unfold s; omega
  have hearly : ∀ i ∈ (Icc l s).erase s, Admissible (A i) := by
    intro i hi
    obtain ⟨hne, h⟩ := mem_erase.mp hi
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
    unfold s at h₂ hne
    have had := not_not.mp (Nat.find_min hex (m := (i-l).toNat) (by omega))
    rwa [show l + ((i-l).toNat : ℤ) = i by omega] at had
  obtain ⟨C, hC⟩ := Euler.expansion ha _ _ hl (hg J) s hls
  refine ⟨s, A s, C, numericalRow_denominator _ _ _ _ hd, Nat.find_spec hex,
    row_growth _ _ _ _ (hg J), ?_⟩
  filter_upwards [hC, ht J a ha (s+2), eventually_ge_atTop (-C).toNat] with m hm htail hm'
  obtain ⟨N, L, hL⟩ := hm
  obtain ⟨K, hK⟩ := htail
  have hR := Admissible.sum ((Icc l s).erase s)
    (F := fun i p => (p:ℚ)^(-i*m) * A i p)
    (fun i hi => (Admissible.arg.zpow _).mul (hearly i hi))
  refine ⟨N, |K|+L, _, hR.mul (Admissible.arg.zpow (s*m)), ?_⟩
  filter_upwards [hL, hK, onePrimes_le (eventually_ge_atTop 3)] with p hLp hKp hp
  have hu : -((s+2)*m) ≤ C - (s+1)*m := by
    have : -C ≤ m := by omega
    linarith
  apply isolate hp l s m (Shift.H a m) C hls A
  apply scaled hp N hu _ hLp
  unfold prefixTerms at hKp
  rw [sum_range_succ, show J+3*m+a+1-J = 3*m+a+1 by omega, ← sub_sub] at hKp
  exact hKp

#print axioms find_row
end Porc.Approx
