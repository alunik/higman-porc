import Porc.Euler
import Porc.RowRecovery
import Porc.RowExtraction

/-! Subtract the lower cutoff terms at each of the available dimensions.
All eventual bounds have their quantifiers in the order needed for rounding. -/
noncomputable section
namespace Porc.Peeling
open Filter Finset SingleMark RowRecovery RowExtraction

theorem residue {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (R : ℕ) :
    ∃ a : ℕ, a ≤ 2 ∧ ∃ᶠ m in atTop, P (R+3*m+a) := by
  have hf : ∃ᶠ m in atTop, P (R+3*m+0) ∨ P (R+3*m+1) ∨ P (R+3*m+2) := by
    rw [frequently_atTop] at h ⊢
    intro M
    obtain ⟨n, hn, hp⟩ := h (R+3*M)
    refine ⟨(n-R)/3, by omega, ?_⟩
    have hall : n = R+3*((n-R)/3)+0 ∨ n = R+3*((n-R)/3)+1 ∨ n = R+3*((n-R)/3)+2 := by omega
    rcases hall with h|h|h
    · exact Or.inl (h ▸ hp : P (R + 3*((n-R)/3)+0))
    · exact Or.inr (Or.inl (h ▸ hp : P (R + 3*((n-R)/3)+1)))
    · exact Or.inr (Or.inr (h ▸ hp : P (R + 3*((n-R)/3)+2)))
  rw [frequently_or_distrib, frequently_or_distrib] at hf
  rcases hf with h|h|h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩

theorem T_admissible (M : ℕ) (α β : ℤ) : Admissible (fun p => T p M α β) := by
  apply Admissible.sum (range (M+1)) (F := fun b p =>
    (p : ℚ)^(kernelExp (M-b) b + α*b + β*D (M-b)) / (Φ p b * Φ p (M-b)))
  exact fun b _ => (Admissible.arg.zpow _).div ((Φ_admissible b).mul (Φ_admissible (M-b)))

abbrev Columns := ℕ → Finset (ℤ × ℤ)
abbrev Coefficients := ℕ → ℤ × ℤ → ℕ → ℚ

def layer (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ) (M p : ℕ) : ℚ :=
  ∑ j ∈ S, W j p * T p M j.1 j.2

def prefixTerms (S : Columns) (W : Coefficients) (n R p : ℕ) : ℚ :=
  ∑ i ∈ range R, layer (S i) (W i) (n+1-i) p

theorem prefixTerms_admissible (S : Columns) (W : Coefficients) (n R : ℕ)
    (h : ∀ i < R, ∀ j ∈ S i, Admissible (W i j)) : Admissible (prefixTerms S W n R) := by
  apply Admissible.sum (range R) (F := fun i => layer (S i) (W i) (n+1-i))
  intro i hi
  apply Admissible.sum (S i) (F := fun j p => W i j p * T p (n+1-i) j.1 j.2)
  exact fun j hj => (h i (mem_range.mp hi) j hj).mul (T_admissible _ _ _)

/-- Every fixed linear loss is eventually absorbed by the cutoff error.
Constants may depend on the dimension. -/
def TailBound (b : ℕ → ℕ → ℚ) (S : Columns) (W : Coefficients) : Prop :=
  ∀ R a : ℕ, a ≤ 2 → ∀ d : ℤ, ∀ᶠ m : ℕ in atTop, ∃ K : ℚ,
    ∀ᶠ p in onePrimes,
      |b (R+3*m+a) p - prefixTerms S W (R+3*m+a) (R+1) p| ≤
        K * (p : ℚ)^(Shift.H a m - d*m)

def Expansion (a : ℕ) (cols : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℕ → ℚ) (l : ℤ) : Prop :=
  ∀ S : ℤ, l ≤ S → ∃ C : ℤ, ∀ᶠ (m : ℕ) in atTop,
    ∃ N : ℕ, ∃ K : ℚ, ∀ᶠ p in onePrimes,
      |layer cols W (3*m+a+1) p * Φ p N ^ 2 * (p:ℚ)^(-Shift.H a m) -
          ∑ s ∈ Icc l S, (p:ℚ)^(-s*m)*numericalRow a s cols W p| ≤
        K * (p:ℚ)^(C-(S+1)*m)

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


theorem recover_of_expansion {b : ℕ → ℕ → ℚ} {S : Columns} {W : Coefficients}
    (hb : ∃ᶠ n in atTop, Admissible (b n))
    (hd : ∀ R, ∀ j ∈ S R, HasDenominator (W R j))
    (ht : TailBound b S W)
    (he : ∀ R (a : ℕ), a ≤ 2 → ∀ l : ℤ, (∀ j ∈ S R, l ≤ -Shift.w j.1 j.2 - 5) →
      Expansion a (S R) (W R) l) :
    ∀ R, ∀ j ∈ S R, Admissible (W R j) := by
  intro R
  induction R using Nat.strong_induction_on with
  | h R ih =>
    obtain ⟨a, ha, hf⟩ := residue hb R
    obtain ⟨l, hl⟩ := RowRank.exists_lower_bound (S R)
    apply recover_expansion (a := a) (by omega) (by omega) (S R) hl (W R) (hd R)
    intro t ht'
    obtain ⟨C, hC⟩ := he R a ha l hl t ht'
    refine ⟨C, ?_⟩
    intro M
    obtain ⟨m, hm, hm', hm'', ⟨N, L, hL⟩, K, hK⟩ :=
      (hf.and_eventually ((eventually_ge_atTop M).and
        ((eventually_ge_atTop (-C).toNat).and (hC.and (ht R a ha (t+2)))))).exists
    let n := R+3*m+a
    let G := fun p => (b n p - prefixTerms S W n R p) * Φ p N ^ 2 * (p : ℚ)^(-Shift.H a m)
    refine ⟨m, hm', G, |K| + L,
      ((hm.sub (prefixTerms_admissible S W n R ih)).mul
        ((Φ_admissible N).pow 2)).mul (Admissible.arg.zpow _), ?_⟩
    filter_upwards [hL, hK, (eventually_ge_atTop 3).filter_mono onePrimes_le] with p hLp hKp hp
    have hu : -((t+2)*m) ≤ C - (t+1)*m := by
      have : -C ≤ m := by omega
      linarith
    apply scaled hp N hu _ hLp
    unfold prefixTerms at hKp
    rw [sum_range_succ, show R+3*m+a+1-R = 3*m+a+1 by omega, ← sub_sub] at hKp
    exact hKp

#print axioms residue
#print axioms recover_of_expansion
end Porc.Peeling

namespace Porc.Peeling
open Filter Finset SingleMark RowExtraction

def Growth (S : Columns) (W : Coefficients) : Prop :=
  ∀ R, ∃ d : ℕ, ∀ᶠ p in onePrimes, ∀ j ∈ S R, |W R j p| ≤ (p : ℚ)^d

/-- Recover every Laurent coefficient from an unbounded set of admissible input
dimensions, given denominator, growth and truncation bounds. -/
theorem recover {b : ℕ → ℕ → ℚ} {S : Columns} {W : Coefficients}
    (hb : ∃ᶠ n in atTop, Admissible (b n))
    (hd : ∀ R, ∀ j ∈ S R, HasDenominator (W R j))
    (hg : Growth S W)
    (ht : TailBound b S W) :
    ∀ R, ∀ j ∈ S R, Admissible (W R j) :=
  recover_of_expansion hb hd ht
    (fun R _ ha _ hl => Euler.expansion ha _ _ hl (hg R))

#print axioms recover
end Porc.Peeling
