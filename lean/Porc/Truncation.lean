import Porc.Peeling
import Porc.Tail

/-!
Fixed-cutoff reduction in §5.  A finite number of higher-index dimension
columns can be removed at once with a quadratic saving in the exponent.
The growth bound is only required at each fixed index.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Truncation
open Filter Finset Peeling SingleMark

/-- The explicit loss before absorbing a column's fixed growth degree. -/
theorem exponent_bound {a m D₀ b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hm : 1 ≤ m) (hD : -1 ≤ D₀) (hb : 0 ≤ b) (h : D₀+b ≤ 3*m+a-1)
    (α β : ℤ) :
    Shift.kernelExponent D₀ b α β ≤
      2*m^3 + (2*a-6)*m^2 + (7+5*(|α|+|β|))*m + 2 := by
  have hx := Shift.omitted_kernel_bound ha ha' (by omega : 0 ≤ m) hD hb h
  have h₁ : α*b ≤ |α| * (5*m) :=
    mul_le_mul (le_abs_self _) (by omega) hb (abs_nonneg _)
  have hd : |D₀| ≤ 5*m := abs_le.mpr ⟨by omega, by omega⟩
  have h₂ : β*D₀ ≤ |β| * (5*m) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  unfold Shift.kernelExponent at hx ⊢
  linarith only [hx,h₁,h₂]

/-- Uniformity in the available length M includes the boundary M = 0. -/
theorem eventual_exponent {a : ℕ} (ha : a ≤ 2) (d α β : ℤ) (e : ℕ) :
    ∀ᶠ (m : ℕ) in atTop, ∀ M ≤ 3*m+a, ∀ b ≤ M,
      kernelExp (M-b) b + α*b + β*D (M-b) + e ≤ Shift.H a m - d*m := by
  let c := 7 + 5*(|α|+|β|) + d - (Shift.B a - 4*a)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c.toNat,
    eventually_ge_atTop (2+e+a^2)] with m hm hc he
  intro M hM b hb
  have h₁ := exponent_bound (a := (a : ℤ)) (m := (m : ℤ)) (D₀ := D (M-b)) (b := b)
    (by omega) (by omega) (by omega) (by unfold D; omega) (by omega)
    (by unfold D; omega) α β
  have h₂ := mul_le_mul_of_nonneg_right
    (show c ≤ (m : ℤ) by omega) (Int.natCast_nonneg m)
  have h₃ : 2 + (e : ℤ) + (a : ℤ)^2 ≤ (m : ℤ)^2 := by
    have hsq : (m : ℤ) ≤ (m : ℤ)^2 := by
      rw [sq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ (m : ℤ) by omega) (Int.natCast_nonneg m)
    refine le_trans ?_ hsq
    exact_mod_cast he
  unfold c at h₂
  unfold Shift.kernelExponent Shift.B at h₁
  unfold kernelExp B Shift.H
  linarith only [h₁,h₂,h₃]

private theorem bounded_sum {ι : Type*} (I : Finset ι) (f : ι → ℚ) (C : ℚ)
    (h : ∀ i ∈ I, |f i| ≤ C) :
    |∑ i ∈ I, f i| ≤ (I.card : ℚ) * C := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul I _ _ h)

/-- A weighted column, including both normalized GL denominators. -/
theorem weighted_T_bound {p M e : ℕ} {α β h : ℤ} {w : ℚ} (hp : 3 ≤ p)
    (hw : |w| ≤ (p : ℚ)^e)
    (he : ∀ b ≤ M, kernelExp (M-b) b + α*b + β*D (M-b) + e ≤ h) :
    |w * T p M α β| ≤ ((M : ℚ) + 1) * (4 * (p : ℚ)^h) := by
  have hp' : 1 ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : 0 < (p : ℚ) := zero_lt_one.trans_le hp'
  unfold T
  rw [mul_sum, show (M : ℚ)+1 = ((range (M+1)).card : ℚ) by simp]
  apply bounded_sum
  intro b hb
  have h₀ := he b (Nat.le_of_lt_succ (mem_range.mp hb))
  have hd := mul_le_mul (Euler.Φ_lower hp b) (Euler.Φ_lower hp (M-b))
    (by norm_num) (Euler.Φ_pos hp b).le
  have hpos := mul_pos (Euler.Φ_pos hp b) (Euler.Φ_pos hp (M-b))
  rw [← mul_div_assoc, abs_div, abs_mul, abs_of_pos (zpow_pos hp0 _),
    abs_of_pos hpos, div_le_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_right hw (zpow_pos hp0 _).le).trans ?_
  rw [mul_comm ((p : ℚ)^e), ← zpow_natCast (p : ℚ) e, ← zpow_add₀ hp0.ne']
  refine (zpow_le_zpow_right₀ hp' h₀).trans ?_
  have := mul_le_mul_of_nonneg_left hd (zpow_pos hp0 h).le
  linarith only [this]


variable {S : Columns} {W : Coefficients} {b : ℕ → ℕ → ℚ}

/-- The implicit constant may depend on m. -/
theorem higher_layer (hg : Growth S W) {a : ℕ} (ha : a ≤ 2) (d : ℤ)
    {R i : ℕ} (hi : R < i) :
    ∀ᶠ (m : ℕ) in atTop, ∃ A : ℚ, ∀ᶠ p in onePrimes,
      |layer (S i) (W i) (R+3*m+a+1-i) p| ≤ A * (p : ℚ)^(Shift.H a m - d*m) := by
  obtain ⟨e,he⟩ := hg i
  have hexp : ∀ᶠ (m : ℕ) in atTop, ∀ j ∈ S i, ∀ M ≤ 3*m+a, ∀ c ≤ M,
      kernelExp (M-c) c + j.1*c + j.2*D (M-c) + e ≤ Shift.H a m - d*m :=
    (eventually_all_finset _).mpr (fun j _ => eventual_exponent ha d j.1 j.2 e)
  filter_upwards [hexp] with m hm
  let M := R+3*m+a+1-i
  have hM : M ≤ 3*m+a := by dsimp only [M]; omega
  refine ⟨((S i).card : ℚ) * (((M : ℚ)+1) * 4), ?_⟩
  filter_upwards [he, (eventually_ge_atTop 3).filter_mono onePrimes_le] with p hw hp
  unfold layer
  rw [mul_assoc, mul_assoc]
  apply bounded_sum
  intro j hj
  exact weighted_T_bound hp (hw j hj) (hm j hj M hM)

/-- Subtracting exactly the fixed indices R+1 through K incurs an error
of the required size, even if K is much larger than R. -/
theorem fixed_layers (hg : Growth S W) {a : ℕ} (ha : a ≤ 2) (d : ℤ)
    {R K : ℕ} (hK : R ≤ K) :
    ∀ᶠ (m : ℕ) in atTop, ∃ A : ℚ, ∀ᶠ p in onePrimes,
      |prefixTerms S W (R+3*m+a) (K+1) p - prefixTerms S W (R+3*m+a) (R+1) p| ≤
        A * (p : ℚ)^(Shift.H a m - d*m) := by
  induction K, hK using Nat.le_induction with
  | base =>
    exact Eventually.of_forall fun _ => ⟨0, Eventually.of_forall fun _ => by simp⟩
  | succ K hK ih =>
    filter_upwards [ih, higher_layer hg ha d (Nat.lt_succ_of_le hK)] with m h₀ h₁
    obtain ⟨A,hA⟩ := h₀
    obtain ⟨B,hB⟩ := h₁
    refine ⟨A+B, ?_⟩
    filter_upwards [hA,hB] with p ha' hb'
    have eq : prefixTerms S W (R+3*m+a) (K+1+1) p =
        prefixTerms S W (R+3*m+a) (K+1) p + layer (S (K+1)) (W (K+1))
          (R+3*m+a+1-(K+1)) p := by
      unfold prefixTerms
      rw [sum_range_succ]
    rw [eq, add_sub_right_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha' hb')

/-- A bound at a larger fixed truncation. The index K is independent of m
and p, but may depend on the target index R. -/
def CutoffBound (b : ℕ → ℕ → ℚ) (S : Columns) (W : Coefficients) : Prop :=
  ∀ R : ℕ, ∃ K : ℕ, R ≤ K ∧ ∀ a : ℕ, a ≤ 2 → ∀ d : ℤ,
    ∀ᶠ m : ℕ in atTop, ∃ A : ℚ, ∀ᶠ p in onePrimes,
      |b (R+3*m+a) p - prefixTerms S W (R+3*m+a) (K+1) p| ≤
        A * (p : ℚ)^(Shift.H a m - d*m)

theorem tailBound_of_variable_cutoff (hg : Growth S W)
    (hc : ∀ R a : ℕ, a ≤ 2 → ∀ d : ℤ, ∃ K : ℕ, R ≤ K ∧
      ∀ᶠ m : ℕ in atTop, ∃ A : ℚ, ∀ᶠ p in onePrimes,
        |b (R+3*m+a) p - prefixTerms S W (R+3*m+a) (K+1) p| ≤
          A * (p : ℚ)^(Shift.H a m - d*m)) :
    TailBound b S W := by
  intro R a ha d
  obtain ⟨K,hK,hκ⟩ := hc R a ha d
  filter_upwards [hκ, fixed_layers hg ha d hK] with m h₀ h₁
  obtain ⟨A,hA⟩ := h₀
  obtain ⟨B,hB⟩ := h₁
  refine ⟨A+B, ?_⟩
  filter_upwards [hA,hB] with p ha' hb'
  rw [add_mul]
  exact (abs_sub_le _ (prefixTerms S W (R+3*m+a) (K+1) p) _).trans
    (add_le_add ha' hb')

theorem tailBound (hg : Growth S W) (hc : CutoffBound b S W) : TailBound b S W := by
  apply tailBound_of_variable_cutoff hg
  intro R a ha d
  obtain ⟨K,hK,h⟩ := hc R
  exact ⟨K,hK,h a ha d⟩


/-- A mass lost at degree 2 n³/27 - A n² can carry an arbitrary fixed
linear weight. For a target layer R we only need 9 A ≥ 2 R + 5. -/
theorem eventual_cap {A R : ℕ} (hA : 2*R+5 ≤ 9*A) (a : ℕ) (c d : ℤ) :
    ∀ᶠ m : ℕ in atTop,
      Tail.cap A (R+3*m+a) + c * ((R : ℤ)+3*m+a+1) ≤ Shift.H a m - d*m := by
  let u : ℚ := R + (a : ℚ)
  let c₀ : ℚ := 2*u^3/27 - A*u^2 + c*(u+1) + (a : ℚ)^2
  let c₁ : ℚ := 2*u^2/3 - 6*A*u + 3*c - (Shift.B a : ℚ) + 4*a + d
  have ht : ∀ᶠ m : ℕ in atTop, c₁ + |c₀| ≤ (m : ℚ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht,eventually_ge_atTop 1] with m hm hm'
  have hM : (1 : ℚ) ≤ m := by exact_mod_cast hm'
  have h₂ : c₁*m + c₀ ≤ (m : ℚ)^2 := by
    have h₃ := mul_le_mul_of_nonneg_right hm (show (0 : ℚ) ≤ m by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hM (abs_nonneg c₀)
    linarith only [h₃,h₄,le_abs_self c₀]
  have h₅ := mul_le_mul_of_nonneg_right
    (show 2*(R : ℚ)+5 ≤ 9*A by exact_mod_cast hA) (sq_nonneg (m : ℚ))
  have h₆ : (Tail.cap A (R+3*m+a) : ℚ) ≤
      Tail.peak ((R+3*m+a : ℕ) : ℚ) - A*((R+3*m+a : ℕ) : ℚ)^2 := Int.floor_le _
  unfold Tail.peak at h₆
  dsimp only [c₁,c₀,u] at h₂
  apply (Int.cast_le (R := ℚ)).mp
  unfold Shift.H
  push_cast at h₆ ⊢
  linarith only [h₂,h₅,h₆]

/-- The small-mark bound n³/16 + O(n²) lies below any prescribed cap. -/
theorem small_mark_cap {A H n : ℕ} {E : ℤ} (hn : 432*(A+H) ≤ n)
    (hE : (E : ℚ) ≤ (n : ℚ)^3/16 + H*(n : ℚ)^2) : E ≤ Tail.cap A n := by
  apply Int.le_floor.mpr
  unfold Tail.peak
  have hn' : 432*((A : ℚ)+H) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℚ))
  linarith only [h, hE, pow_nonneg (show (0 : ℚ) ≤ n by positivity) 3]

/-- A larger cutoff controlled directly by the exceptional-mass cap. -/
def CapBound (b : ℕ → ℕ → ℚ) (S : Columns) (W : Coefficients) : Prop :=
  ∀ R : ℕ, ∃ K A : ℕ, R ≤ K ∧ 2*R+5 ≤ 9*A ∧ ∃ c : ℤ,
    ∀ᶠ n : ℕ in atTop, ∃ B : ℚ, ∀ᶠ p in onePrimes,
      |b n p - prefixTerms S W n (K+1) p| ≤
        B * (p : ℚ)^(Tail.cap A n + c*((n : ℤ)+1))

theorem cutoffBound_of_capBound (hc : CapBound b S W) : CutoffBound b S W := by
  intro R
  obtain ⟨K,A,hK,hA,c,hc⟩ := hc R
  refine ⟨K,hK,?_⟩
  intro a _ d
  have ht : Tendsto (fun m : ℕ => R+3*m+a) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  filter_upwards [ht.eventually hc, eventual_cap hA a c d] with m h hpow
  obtain ⟨B,hB⟩ := h
  refine ⟨|B|,?_⟩
  filter_upwards [hB,(eventually_ge_atTop 3).filter_mono onePrimes_le] with p hp hp'
  have h₁ : 1 ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  refine hp.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
  apply zpow_le_zpow_right₀ h₁
  push_cast
  exact hpow

theorem tailBound_of_capBound (hg : Growth S W) (hc : CapBound b S W) :
    TailBound b S W :=
  tailBound hg (cutoffBound_of_capBound hc)

#print axioms exponent_bound
#print axioms eventual_exponent
#print axioms weighted_T_bound
#print axioms higher_layer
#print axioms fixed_layers
#print axioms tailBound
#print axioms eventual_cap
#print axioms small_mark_cap
#print axioms tailBound_of_capBound

end Porc.Truncation
