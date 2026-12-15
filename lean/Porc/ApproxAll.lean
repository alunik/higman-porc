import Porc
import Porc.ApproxDefs
import Porc.ApproxTotals

/-! The cutoff at zero for the empty list of moments.
The profile cover and row estimates apply pointwise to every prime above n+1. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Finset SingleMark

private theorem missing_bound {n p : ℕ} [Fact p.Prime] (hp : n+1 < p)
    (hn : Tail.minSize 1 ≤ n) (hn' : 2 ≤ n) :
    ((Excluded.missing n p (Tail.bound 1)).card : ℚ) ≤ (p : ℚ)^Tail.cap 1 n := by
  open Profiles in
    apply Tail.card_of_cover (Fact.out : p.Prime).two_le (Tail.range_of_minSize hn).large
      (Excluded.missing n p (Tail.bound 1)) (keys n) (family n p (Tail.bound 1))
      (keys_card hp hn') covered
  intro i hi
  obtain ⟨E,he,hc⟩ := Profiles.per_key small_range hp hn le_rfl i hi
  exact ⟨E,he,by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc⟩

private theorem all_cutoff (f : Cutoff.Family) (K a : ℕ) (ha : a ≤ 2) :
    ∀ᶠ m : ℕ in atTop, ∃ B : ℚ, ∀ p : ℕ, 2 ≤ p →
    (f.ids K p).card ≤ p^(f.bound K) →
    (∀ i ∈ f.ids K p, (f.rows p i).Parameters p (f.bound K) []) →
    f.ids 0 p = (f.ids K p).filter (fun i => (f.rows p i).r ≤ 0) →
    let n := 3*m+a
    |f.total n p K - (f.tables []).contribute 0 (n+1) p| + |f.small n p K| ≤
      B * (p : ℚ)^Shift.H a m := by
  filter_upwards [eventual_truncation (ι := ℕ) (f.bound K) 0 a ha [] 0,
    eventual_large_mark (ι := ℕ) (f.bound K) 0 a ha [] 0] with m ht hl
  let n := 3*m+a
  let B : ℚ := ((n+2 : ℕ) : ℚ)^2
  refine ⟨4*B, ?_⟩
  intro p hp hc hr h0
  let large := ∑ r ∈ range (n+2), ∑ i ∈ (f.ids K p).filter
    (fun i => n < 2*(r-(f.rows p i).δ)), direct (f.rows p i) p r (n+1-r)
  let main := (f.tables []).contribute 0 (n+1) p
  have ht' : |f.total n p K - main| ≤ B * (p : ℚ)^Shift.H a m := by
    simpa only [main, Cutoff.Family.total, Cutoff.Family.atMark, Extraction.Tables.contribute, Extraction.Tables.value, Cutoff.Family.tables,
      h0, C_filter _ _ _ 0 0 le_rfl, zero_add, sum_range_one, Nat.sub_zero, zero_mul, sub_zero]
      using ht p hp (f.ids K p) (f.rows p) hc hr
  have hl' : |large - main| ≤ 2*B * (p : ℚ)^Shift.H a m := by
    simpa only [main, Extraction.Tables.contribute, Extraction.Tables.value, Cutoff.Family.tables,
      h0, C_filter _ _ _ 0 0 le_rfl, zero_add, sum_range_one, Nat.sub_zero, zero_mul, sub_zero]
      using hl p hp (f.ids K p) (f.rows p) hc hr
  have hsum : f.total n p K = large + f.small n p K := by
    unfold Cutoff.Family.total Cutoff.Family.atMark large Cutoff.Family.small
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    simpa only [not_lt] using
      (sum_filter_add_sum_filter_not (f.ids K p) (fun i => n < 2*(r-(f.rows p i).δ))
        (fun i => direct (f.rows p i) p r (n+1-r))).symm
  have hh := abs_sub_le (f.total n p K) main large
  rw [abs_sub_comm main large,
    show f.total n p K - large = f.small n p K by rw [hsum, add_sub_cancel_left]] at hh
  change |f.total n p K - main| + |f.small n p K| ≤ _
  linarith only [ht', hl', hh]

/-- The implied constant may depend on the dimension, but the estimate
holds for every sufficiently large prime, with no congruence condition. -/
theorem all_estimate (a : ℕ) (ha : a ≤ 2) :
    ∀ᶠ m : ℕ in atTop, ∃ K : ℚ, ∀ᶠ p : ℕ in atTop, p.Prime →
      |counts (3*m+a) p - ((RowCatalogue.family []).tables []).contribute 0 (3*m+a+1) p|
        ≤ K * (p : ℚ)^(Shift.H a m) := by
  let f := RowCatalogue.family []
  let L := Tail.bound 1
  filter_upwards [all_cutoff f L a ha,
    Truncation.eventual_cap (R := 0) (A := 1) (by decide) a 0 0,
    eventually_ge_atTop (Tail.minSize 1), eventually_ge_atTop 2] with m hm hcap hn hn'
  obtain ⟨B,hB⟩ := hm
  refine ⟨1+B, ?_⟩
  let n := 3*m+a
  filter_upwards [eventually_gt_atTop (n+1)] with p hp
  intro hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  have hn2 : 2 ≤ n := by unfold n; omega
  have hcard := missing_bound hp (by unfold n; omega) hn2
  have hc : Tail.cap 1 n ≤ Shift.H a m := by
    simpa only [n, zero_add, zero_mul, add_zero, sub_zero] using hcap
  have hmissing := hcard.trans (zpow_le_zpow_right₀ (q_gt_one hprime.two_le).le hc)
  obtain ⟨ht,hs⟩ := all_totals n p L (by omega)
  have herr := Excluded.discrepancy n p L []
  rw [GroupHistogram.mixed_nil, ht, hs] at herr
  simp only [Excluded.degree, Nat.cast_zero, zero_mul, zpow_zero, mul_one] at herr
  obtain ⟨hsize,hr,hfilter⟩ := all_valid L p
  have hcut := hB p hprime.two_le hsize hr (hfilter 0 (Nat.zero_le _))
  dsimp only at hcut
  apply (abs_sub_le _ (f.total n p L) _).trans
  rw [add_mul, one_mul]
  exact (add_le_add_left herr _).trans (by
    rw [add_assoc, add_comm |f.small n p L|]
    exact add_le_add hmissing hcut)

#print axioms all_estimate
end Porc.Approx
