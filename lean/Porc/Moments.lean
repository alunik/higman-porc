import Porc.Admissible

/-! Finite moment inversion used twice, in §§5 and 6.
The values being recovered may be arbitrary arithmetic functions. -/
set_option autoImplicit false
namespace Porc
open Filter

/-- Eliminate one node by taking first differences of consecutive moments.
We only use a finite number of moments at any fixed size. -/
theorem moment_inversion {ι : Type*} (s : Finset ι) (x w : ι → ℕ → ℚ)
    (hx : ∀ i ∈ s, Admissible (x i))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ᶠ p in onePrimes, x i p ≠ x j p)
    (h : ∀ d < s.card, Admissible (fun p => ∑ j ∈ s, w j p * x j p ^ d)) :
    ∀ i ∈ s, Admissible (w i) := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    intro i hi
    by_cases hs : s = {i}
    · subst s
      simpa using h 0 (by simp)
    obtain ⟨j,hj,hij⟩ : ∃ j ∈ s, i ≠ j := by
      by_contra! hn
      apply hs
      ext j
      exact ⟨fun hj => Finset.mem_singleton.mpr (hn _ hj).symm,
        fun hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩
    let a : ι → ℕ → ℚ := fun k p => w k p * (x k p - x j p)
    have hsmall : ∀ d < (s.erase j).card,
        Admissible (fun p => ∑ k ∈ s.erase j, a k p * x k p ^ d) := by
      intro d hd
      rw [Finset.card_erase_of_mem hj] at hd
      apply ((h (d+1) (by omega)).sub ((hx j hj).mul (h d (by omega)))).congr
      apply Eventually.of_forall
      intro p
      dsimp only
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Eq.trans (b := ∑ k ∈ s, a k p * x k p ^ d) ?_ ?_
      · apply Finset.sum_congr rfl
        intro k _
        dsimp [a]
        ring
      · rw [Finset.sum_erase_eq_sub hj]
        simp [a]
    have ha := ih (s.erase j) (Finset.erase_ssubset hj) a
      (fun k hk => hx k (Finset.mem_of_mem_erase hk))
      (fun k hk l hl => hsep k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl))
      hsmall i (Finset.mem_erase.mpr ⟨hij,hi⟩)
    apply (ha.div ((hx i hi).sub (hx j hj))).congr
    filter_upwards [hsep i hi j hj hij] with p hp
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hp)


/-- Positive powers suffice, as used after the correction terms in (11). -/
theorem invert_positive_moments {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    (he : Set.InjOn e s) (w : ι → ℕ → ℚ)
    (h : ∀ d < s.card, Admissible (fun p =>
      ∑ j ∈ s, w j p * ((p : ℚ) ^ e j) ^ (d+1))) :
    ∀ i ∈ s, Admissible (w i) := by
  let x : ι → ℕ → ℚ := fun i p => (p : ℚ) ^ e i
  have hx (i : ι) : Admissible (x i) := Admissible.arg.zpow _
  have hp : ∀ᶠ (p : ℕ) in onePrimes, 1 < (p : ℚ) := by
    filter_upwards [(eventually_gt_atTop 1).filter_mono onePrimes_le] with p hp
    exact_mod_cast hp
  have hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ᶠ p in onePrimes, x i p ≠ x j p := by
    intro i hi j hj hne
    filter_upwards [hp] with p hq
    exact fun eq => hne (he hi hj ((zpow_right_strictMono₀ hq).injective eq))
  have hm := moment_inversion s x (fun j p => w j p * x j p) (fun i _ => hx i) hs
    (fun d hd => by simpa only [x,pow_succ',mul_assoc] using h d hd)
  intro i hi
  apply ((hm i hi).div (hx i)).congr
  filter_upwards [hp] with p hq
  exact mul_div_cancel_right₀ _ (zpow_ne_zero _ (ne_of_gt (zero_lt_one.trans hq)))

#print axioms moment_inversion
#print axioms invert_positive_moments
end Porc
