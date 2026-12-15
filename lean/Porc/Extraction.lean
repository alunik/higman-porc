import Porc.GroupHistogram
import Porc.Peeling

/-! Application of numerical inversion to the actual group multiplicity statistics.
The inputs below are group enumeration identities and size bounds on their rows. -/
noncomputable section
namespace Porc.Extraction
open Filter Finset SingleMark Peeling

/-- Index the finite list at each cutoff and prime by natural numbers. -/
structure Tables where
  ids : ℕ → ℕ → Finset ℕ
  row : ℕ → ℕ → ℕ → Row
  radius : ℕ → ℕ

namespace Tables
variable (d : Tables)

def value (R p : ℕ) (X V : ℚ) := C (d.ids R p) (d.row R p) p R X V

def contribute (R M p : ℕ) : ℚ :=
  ∑ b ∈ range (M+1), kernel p (M-b) b *
    d.value R p ((p : ℚ)^b) ((p : ℚ)^(-D (M-b)))

def Bounded (js : List ℕ) : Prop :=
  ∀ R, ∃ K : ℕ, ∃ s : Finset Shape,
    ∀ᶠ p in onePrimes, (d.ids R p).card ≤ p^K ∧
      ∀ i ∈ d.ids R p, (d.row R p i).ρ ≤ R →
        (d.row R p i).Integral p ∧
        (d.row R p i).Bounded (R-(d.row R p i).ρ) p K s js ∧
        width (d.row R p i) (R-(d.row R p i).ρ) ≤ d.radius R

def MarkIdentity (js : List ℕ) : Prop :=
  ∀ n r, r < n+2 → ∀ᶠ p in onePrimes,
    GroupHistogram.marked n js r p = ∑ R ∈ range (n+1-r+1), kernel p r (n+1-r-R) *
      d.value R p ((p : ℚ)^(n+1-r-R)) ((p : ℚ)^(-D r))

def Estimate (js : List ℕ) : Prop :=
  ∀ J a : ℕ, a ≤ 2 → ∀ t : ℤ, ∀ᶠ m : ℕ in atTop, ∃ K : ℚ, ∀ᶠ p in onePrimes,
    |GroupHistogram.mixed (J+3*m+a) js p -
      ∑ i ∈ range (J+1), d.contribute i (J+3*m+a+1-i) p| ≤
      K * (p : ℚ)^(Shift.H a m - t*m)

def support : Columns := fun R => SingleMark.box (d.radius R)

def Represents (W : Coefficients) : Prop :=
  ∀ R, ∀ᶠ p in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
    d.value R p X V = ∑ j ∈ d.support R, W R j p * X^j.1 * V^(-j.2)

variable {d} {js : List ℕ} {W : Coefficients}

theorem representation (h : d.Bounded js) : ∃ W, d.Represents W := by
  classical
  have all (R p : ℕ) : ∃ c : ℤ × ℤ → ℚ, Laurent (d.radius R) (d.value R p) →
      ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      d.value R p X V = ∑ j ∈ d.support R, c j * X^j.1 * V^(-j.2) := by
    by_cases hv : Laurent (d.radius R) (d.value R p)
    · exact ⟨hv.choose, fun _ => hv.choose_spec⟩
    · exact ⟨0, fun hh => (hv hh).elim⟩
  choose c hc using all
  refine ⟨fun R j p => c R p j, ?_⟩
  intro R
  obtain ⟨K, s, hh⟩ := h R
  filter_upwards [hh] with p hp
  exact hc R p (C_laurent (fun i hi hρ => (hp.2 i hi hρ).2.2) p)

theorem denominators (h : d.Bounded js) (hw : d.Represents W) (R : ℕ) :
    ∀ j ∈ d.support R, RowExtraction.HasDenominator (W R j) := by
  obtain ⟨K,s,hh⟩ := h R
  apply coefficient_denominator (d.ids R) (d.row R) R s _ (d.radius R) (W R) (hw R)
  filter_upwards [hh] with p hp i hi hr
  exact ⟨(hp.2 i hi hr).1, (hp.2 i hi hr).2.1.shape_mem⟩

theorem growth (h : d.Bounded js) (hw : d.Represents W) : Growth d.support W := by
  intro R
  obtain ⟨K,s,hh⟩ := h R
  have hg := coefficient_growth (d.ids R) (d.row R) R K s js
    (hh.mono fun p hp => ⟨hp.1, fun i hi hr => (hp.2 i hi hr).2.1⟩)
    (d.radius R) (W R) (hw R)
  choose! B hB using hg
  refine ⟨(d.support R).sup B, ?_⟩
  apply (eventually_all_finset _).mpr
  intro j hj
  filter_upwards [hB j hj, (eventually_ge_atTop 1).filter_mono onePrimes_le] with p hp hp1
  have hp' : |W R j p| ≤ (p : ℚ)^(B j) := by exact_mod_cast hp
  exact hp'.trans (pow_le_pow_right₀ (by exact_mod_cast hp1) (Finset.le_sup (f := B) hj))


theorem tail (h : d.Estimate js) (hw : d.Represents W) :
    TailBound (fun n => GroupHistogram.mixed n js) d.support W := by
  intro J a ha t
  filter_upwards [h J a ha t] with m hm
  obtain ⟨K,hK⟩ := hm
  refine ⟨K, ?_⟩
  have he : ∀ᶠ p in onePrimes, ∀ i ∈ range (J+1), ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      d.value i p X V = ∑ j ∈ d.support i, W i j p * X^j.1 * V^(-j.2) :=
    (eventually_all_finset _).mpr (fun i _ => hw i)
  filter_upwards [hK, he, (eventually_ge_atTop 2).filter_mono onePrimes_le] with p hp hp' hp2
  have eq : (∑ i ∈ range (J+1), d.contribute i (J+3*m+a+1-i) p) =
      prefixTerms d.support W (J+3*m+a) (J+1) p := by
    apply sum_congr rfl
    intro i hi
    exact kernel_with_table (I := d.ids i p) (rows := d.row i p) (R := i)
      (W := d.radius i) (c := fun j => W i j p) hp2 (hp' i hi) _
  rwa [eq] at hp


theorem eval_admissible (hw : d.Represents W)
    (had : ∀ R, ∀ j ∈ d.support R, Admissible (W R j)) (R m b : ℕ) :
    Admissible (fun p => d.value R p ((p : ℚ)^b) ((p : ℚ)^(-D m))) := by
  apply (Admissible.sum (d.support R) (F := fun j p =>
    W R j p * ((p : ℚ)^b)^j.1 * ((p : ℚ)^(-D m))^(-j.2)) (fun j hj =>
      ((had R j hj).mul ((Admissible.arg.pow b).zpow _)).mul
        ((Admissible.arg.zpow _).zpow _))).congr
  filter_upwards [hw R, (eventually_ge_atTop 2).filter_mono onePrimes_le] with p hp hp2
  exact (hp _ _ (pow_ne_zero _ (q_ne hp2)) (zpow_ne_zero _ (q_ne hp2))).symm

theorem mark (h : d.Bounded js) (he : d.Estimate js) (hm : d.MarkIdentity js)
    (hb : ∃ᶠ n in atTop, Admissible (GroupHistogram.mixed n js)) :
    ∀ n r, r < n+2 → Admissible (GroupHistogram.marked n js r) := by
  obtain ⟨W,hw⟩ := representation h
  have had := Peeling.recover hb (denominators h hw) (growth h hw) (tail he hw)
  intro n r hr
  apply (Admissible.sum (range (n+1-r+1)) (F := fun R p =>
    kernel p r (n+1-r-R) * d.value R p ((p : ℚ)^(n+1-r-R)) ((p : ℚ)^(-D r)))
    (fun R _ => (kernel_admissible _ _).mul (eval_admissible hw had R r (n+1-r-R)))).congr
  exact Filter.EventuallyEq.symm (hm n r hr)

end Tables

def Enumeration : Prop :=
  ∀ js : List ℕ, ∃ d : Tables, d.Bounded js ∧ d.MarkIdentity js ∧ d.Estimate js

theorem markStep (h : Enumeration) : GroupHistogram.MarkStep := by
  intro js
  obtain ⟨d,hb,hm,he⟩ := h js
  exact Tables.mark hb he hm

theorem recover_histogram (h : Enumeration) (hi : ∃ᶠ n in atTop, Admissible (counts n)) :
    ∀ n, ∀ v : Histogram.Shape n, Admissible (GroupHistogram.mass v) :=
  GroupHistogram.recover_from_marks hi (markStep h)

#print axioms markStep
#print axioms recover_histogram
end Porc.Extraction
