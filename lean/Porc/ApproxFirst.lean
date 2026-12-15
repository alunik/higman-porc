import Porc
import Porc.ApproxDefs

/-! The first layer with a non-admissible Laurent coefficient. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Finset SingleMark Peeling Extraction Extraction.Tables

private theorem by_values {r : ℕ} {d : Tables} {W : Coefficients}
    (hw : d.Represents W)
    (hz : ∀ X V : ℚ, X ≠ 0 → V ≠ 0 → Admissible (fun p => d.value r p X V)) :
    ∀ j ∈ d.support r, Admissible (W r j) := by
  let b := d.radius r
  apply moment_inversion (d.support r) (fun j _ => node b j) (W r)
    (fun j _ => Admissible.const _)
  · intro i hi j hj hij
    exact Eventually.of_forall fun _ he => hij (node_injective b hi hj he)
  intro k _
  apply (hz ((2 : ℚ)^k) ((2 : ℚ)^(-(((2*b+1)*k : ℕ) : ℤ)))
    (by positivity) (by positivity)).congr
  filter_upwards [hw r] with p hp
  rw [hp _ _ (by positivity) (by positivity)]
  apply sum_congr rfl
  intro j _
  rw [node_eval, mul_assoc]

private theorem by_coefficients {r : ℕ} {d : Tables} {W : Coefficients}
    (hw : d.Represents W) (h : ∀ j ∈ d.support r, Admissible (W r j)) :
    ∀ X V : ℚ, X ≠ 0 → V ≠ 0 → Admissible (fun p => d.value r p X V) := by
  intro X V hx hv
  apply (Admissible.sum (d.support r) (F := fun j p => W r j p * X^j.1 * V^(-j.2))
    (fun j hj => ((h j hj).mul (Admissible.const _)).mul (Admissible.const _))).congr
  exact (hw r).mono (fun _ he => (he X V hx hv).symm)

/-- For every Laurent representation of the unweighted catalogue, J is the
first index having a coefficient with no rational formula. -/
def FirstLayer (J : ℕ) : Prop :=
  let d := (RowCatalogue.family []).tables []
  (∃ W, d.Represents W) ∧ ∀ W, d.Represents W →
    IsLeast {r : ℕ | ¬ ∀ j ∈ d.support r, Admissible (W r j)} J

private theorem counts_of_marked (n : ℕ)
    (h : ∀ r < n+2, Admissible (GroupHistogram.marked n [] r)) :
    Admissible (counts n) := by
  open GroupHistogram in
    rw [← mixed_nil n]
    apply Histogram.mixed_nil (objects n) labels (multiplicity n) (weight n)
    · exact eventually_iff.mpr ⟨1, one_pos, 0, fun p _ hp _ => @labels_card p ⟨hp⟩⟩
    apply Histogram.mixed_cons (objects n) labels (multiplicity n) (weight n) [] 0 _ h
    exact eventually_iff.mpr ⟨1, one_pos, 0, fun p _ hp _ o _ =>
      @sum_multiplicity_le n p ⟨hp⟩ o⟩

private theorem bad_layer {d : Tables} {W : Coefficients}
    (hw : d.Represents W) (hm : d.MarkIdentity []) :
    ∃ i, ¬ ∀ j ∈ d.support i, Admissible (W i j) := by
  by_contra hn
  have had : ∀ i, ∀ j ∈ d.support i, Admissible (W i j) :=
    fun i => by_contra fun h => hn ⟨i,h⟩
  obtain ⟨b,hb⟩ := (failure_iff_finite.mp eventual_failure).bddAbove
  apply (Nat.not_succ_le_self b)
  apply hb
  apply counts_of_marked
  intro r hr
  apply (Admissible.sum (range (b+1+1-r+1)) (F := fun R p =>
    kernel p r (b+1+1-r-R) * d.value R p ((p : ℚ)^(b+1+1-r-R)) ((p : ℚ)^(-D r)))
    (fun R _ => (kernel_admissible _ _).mul (eval_admissible hw had R r (b+1+1-r-R)))).congr
  exact Filter.EventuallyEq.symm (hm (b+1) r hr)

private theorem empty_estimate : ((RowCatalogue.family []).tables []).Estimate [] := by
  have hv := RowCatalogue.valid []
  have hcounts := (OneFiber.fibers []).totals hv
  apply Cutoff.Family.estimate hv
  intro A
  obtain ⟨L,hL⟩ := Excluded.bound excluded_tail A []
  refine ⟨L, ?_⟩
  intro K hK
  obtain ⟨c,hc⟩ := hL K hK
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  filter_upwards [hn,hcounts n K] with p hp he
  rwa [← he.1, ← he.2]

theorem first_layer
    (hz : ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      Admissible (fun p => ((RowCatalogue.family []).tables []).value 0 p X V)) :
    ∃ (S : Peeling.Columns) (W : Peeling.Coefficients) (J : ℕ), 0 < J ∧ FirstLayer J ∧
      (∀ R, ∀ j ∈ S R, RowExtraction.HasDenominator (W R j)) ∧
      Peeling.Growth S W ∧ Peeling.TailBound counts S W ∧
      (∀ i < J, ∀ j ∈ S i, Admissible (W i j)) ∧ ¬ ∀ j ∈ S J, Admissible (W J j) := by
  classical
  have hv := RowCatalogue.valid []
  have hb := Cutoff.Family.bounded hv
  have hm := Cutoff.Family.mark_identity hv ((OneFiber.fibers []).marked hv)
  obtain ⟨W,hw⟩ := representation hb
  have h := bad_layer hw hm
  refine ⟨_, W, Nat.find h, ?_, ?_, denominators hb hw, growth hb hw, ?_, ?_, Nat.find_spec h⟩
  · exact Nat.pos_of_ne_zero (fun he => (Nat.find_spec h) (he.symm ▸ by_values hw hz))
  · refine ⟨⟨W,hw⟩, ?_⟩
    intro V hv'
    constructor
    · intro hvj
      exact Nat.find_spec h (by_values hw (by_coefficients hv' hvj))
    · intro i hi
      apply le_of_not_gt
      intro hlt
      have hgood := not_not.mp (Nat.find_min h (show i < Nat.find h from hlt))
      exact hi (by_values hv' (by_coefficients hw hgood))
  · simpa only [GroupHistogram.mixed_nil] using tail empty_estimate hw
  · intro i hi
    exact not_not.mp (Nat.find_min h hi)

#print axioms first_layer
end Porc.Approx
