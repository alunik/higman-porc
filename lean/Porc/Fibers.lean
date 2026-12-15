import Porc.Excluded
import Porc.Cutoff

/-!
A single comparison of marked groups and rows at exact defect, shifted
multiplicity, and unit-label indicator implies all three required sums.
All cutoff, dimension and moment parameters are fixed before varying p.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Cutoff.Family
open Filter Finset GroupHistogram

def unitShift {p : ℕ} (a : (ZMod p)ˣ) : ℕ := if a = 1 then 1 else 0

theorem unitShift_lt {p : ℕ} (a : (ZMod p)ˣ) : unitShift a < 2 := by
  unfold unitShift
  split <;> decide

theorem multiplicity_eq (n p : ℕ) (o : Object n p) (a : (ZMod p)ˣ) :
    GroupHistogram.multiplicity n p o a = Excluded.d n p o a + unitShift a := rfl

/-- The contribution at exact defect r, shifted multiplicity m and unit
indicator δ. The row formula must match the sum over all labels of this kind. -/
def fiber (n p r m δ : ℕ) (js : List ℕ) : ℚ :=
  ∑ o ∈ objects n p,
    ∑ _a ∈ ((labels p).filter (fun a => GroupHistogram.multiplicity n p o a = m)).filter
      (fun a => Excluded.defect n p o a = r ∧ unitShift a = δ),
      weight n p o * powerWeight n p o js

def rowFiber (f : Family) (n p r m δ : ℕ) : ℚ :=
  ∑ i ∈ (f.ids r p).filter (fun i => (f.rows p i).r = r ∧ (f.rows p i).δ = δ),
    SingleMark.direct (f.rows p i) p m (n+1-m)

/-- The only comparisons of actual group masses with coefficient rows
needed for the marked, total and small sums. -/
def Fibers (f : Family) (js : List ℕ) : Prop :=
  ∀ n r m δ : ℕ, m < n+2 → δ < 2 → ∀ᶠ p in onePrimes,
    fiber n p r m δ js = f.rowFiber n p r m δ

variable {f : Family} {js : List ℕ}

private theorem split_two {α : Type*} (s : Finset α) (r δ : α → ℕ) (w : α → ℚ)
    (K : ℕ) (Δ : Finset ℕ) :
    (∑ x ∈ s.filter (fun x => r x ≤ K ∧ δ x ∈ Δ), w x) =
      ∑ j ∈ range (K+1), ∑ e ∈ Δ,
        ∑ x ∈ s.filter (fun x => r x = j ∧ δ x = e), w x := by
  have hm : ∀ x ∈ s.filter (fun x => r x ≤ K ∧ δ x ∈ Δ),
      (r x, δ x) ∈ (range (K+1)) ×ˢ Δ := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),h.2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun x => (r x,δ x)) hm w, sum_product]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro e he
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hx,rfl,rfl⟩
    exact ⟨⟨hx,Nat.le_of_lt_succ (mem_range.mp hj),he⟩,rfl,rfl⟩

private def sectionMass (n p K m : ℕ) (Δ : Finset ℕ) (js : List ℕ) : ℚ :=
  ∑ o ∈ objects n p,
    ∑ _a ∈ ((labels p).filter (fun a => GroupHistogram.multiplicity n p o a = m)).filter
      (fun a => Excluded.defect n p o a ≤ K ∧ unitShift a ∈ Δ),
      weight n p o * powerWeight n p o js

private theorem sectionMass_eq (n p K m : ℕ) (Δ : Finset ℕ) (js : List ℕ) :
    sectionMass n p K m Δ js = ∑ r ∈ range (K+1), ∑ δ ∈ Δ, fiber n p r m δ js := by
  unfold sectionMass
  simp_rw [split_two]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  rfl

private theorem sectionRows_eq (n p K m : ℕ) (Δ : Finset ℕ)
    (h : ∀ R ≤ K, f.ids R p = (f.ids K p).filter (fun i => (f.rows p i).r ≤ R)) :
    (∑ i ∈ (f.ids K p).filter (fun i => (f.rows p i).δ ∈ Δ),
      SingleMark.direct (f.rows p i) p m (n+1-m)) =
      ∑ r ∈ range (K+1), ∑ δ ∈ Δ, f.rowFiber n p r m δ := by
  have ht (i : ℕ) (hi : i ∈ f.ids K p) : (f.rows p i).r ≤ K := by
    rw [h K le_rfl] at hi
    exact (mem_filter.mp hi).2
  have he : (f.ids K p).filter (fun i => (f.rows p i).δ ∈ Δ) =
      (f.ids K p).filter (fun i => (f.rows p i).r ≤ K ∧ (f.rows p i).δ ∈ Δ) := by
    apply filter_congr
    intro i hi
    exact (and_iff_right (ht i hi)).symm
  rw [he,split_two]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro δ _
  rw [rowFiber,h r (Nat.le_of_lt_succ (mem_range.mp hr))]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter]
  exact ⟨fun hh => ⟨⟨hh.1,hh.2.1.le⟩,hh.2⟩,fun hh => ⟨hh.1.1,hh.2⟩⟩

private theorem Fibers.byShift (h : f.Fibers js) (hv : f.Valid js)
    (n K m : ℕ) (hm : m < n+2) (Δ : Finset ℕ) (hΔ : ∀ δ ∈ Δ, δ < 2) :
    ∀ᶠ p in onePrimes, sectionMass n p K m Δ js =
      ∑ i ∈ (f.ids K p).filter (fun i => (f.rows p i).δ ∈ Δ),
        SingleMark.direct (f.rows p i) p m (n+1-m) := by
  have hall : ∀ᶠ p in onePrimes, ∀ r ∈ range (K+1), ∀ δ ∈ Δ,
      fiber n p r m δ js = f.rowFiber n p r m δ := by
    exact (eventually_all_finset _).mpr fun r _ =>
      (eventually_all_finset _).mpr fun δ hδ => h n r m δ hm (hΔ δ hδ)
  filter_upwards [hall,hv K] with p hp hvp
  rw [sectionMass_eq,sectionRows_eq n p K m Δ hvp.2.2]
  exact sum_congr rfl fun r hr => sum_congr rfl (hp r hr)

private def markedSum (n p m : ℕ) (js : List ℕ) (s : Object n p → Finset (ZMod p)ˣ) : ℚ :=
  ∑ o ∈ objects n p, ∑ _a ∈ (s o).filter (fun a => GroupHistogram.multiplicity n p o a = m),
    weight n p o * powerWeight n p o js

private def short (n p K : ℕ) (o : Object n p) : Finset (ZMod p)ˣ :=
  (Excluded.retained n p K o).filter (fun a => 2*Excluded.d n p o a ≤ n)

private theorem sectionMass_full (n p K m : ℕ) (js : List ℕ) :
    sectionMass n p K m (range 2) js = markedSum n p m js (Excluded.retained n p K) := by
  apply sum_congr rfl
  intro o _
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Excluded.retained,mem_filter,mem_range,unitShift_lt,and_true]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

private theorem sectionMass_small (n p K m : ℕ) (js : List ℕ) :
    sectionMass n p K m ((range 2).filter fun δ => 2*(m-δ) ≤ n) js =
      markedSum n p m js (short n p K) := by
  apply sum_congr rfl
  intro o _
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [short,Excluded.retained,mem_filter,mem_range,unitShift_lt,true_and]
  have hadd := multiplicity_eq n p o a
  constructor
  · rintro ⟨⟨ha,hm⟩,hr,hd⟩
    exact ⟨⟨⟨ha,hr⟩,by omega⟩,hm⟩
  · rintro ⟨⟨⟨ha,hr⟩,hd⟩,hm⟩
    exact ⟨⟨ha,hm⟩,hr,by omega⟩

private theorem Fibers.full (h : f.Fibers js) (hv : f.Valid js)
    (n K m : ℕ) (hm : m < n+2) :
    ∀ᶠ p in onePrimes, markedSum n p m js (Excluded.retained n p K) = f.atMark n p K m := by
  filter_upwards [h.byShift hv n K m hm (range 2) (fun _ hδ => mem_range.mp hδ)] with p hp
  have he : (f.ids K p).filter (fun i => (f.rows p i).δ ∈ range 2) = f.ids K p :=
    filter_true_of_mem fun i _ => mem_range.mpr (Nat.lt_succ_of_le (f.rows p i).δ_le)
  rw [sectionMass_full,he] at hp
  exact hp

private theorem Fibers.short_eq (h : f.Fibers js) (hv : f.Valid js)
    (n K m : ℕ) (hm : m < n+2) :
    ∀ᶠ p in onePrimes, markedSum n p m js (short n p K) =
      ∑ i ∈ (f.ids K p).filter (fun i => 2*(m-(f.rows p i).δ) ≤ n),
        SingleMark.direct (f.rows p i) p m (n+1-m) := by
  filter_upwards [h.byShift hv n K m hm ((range 2).filter fun δ => 2*(m-δ) ≤ n)
    (fun _ hδ => mem_range.mp (mem_filter.mp hδ).1)] with p hp
  rw [sectionMass_small] at hp
  refine hp.trans (sum_congr ?_ fun _ _ => rfl)
  apply filter_congr
  intro i _
  simp only [mem_filter,mem_range,Nat.lt_succ_iff, (f.rows p i).δ_le,true_and]

private theorem sum_markedSum (n p : ℕ) [Fact p.Prime] (js : List ℕ)
    (s : Object n p → Finset (ZMod p)ˣ) (hs : ∀ o, s o ⊆ labels p) :
    (∑ o ∈ objects n p, ∑ _a ∈ s o, weight n p o * powerWeight n p o js) =
      ∑ m ∈ range (n+2), markedSum n p m js s := by
  unfold markedSum
  rw [sum_comm (s := range (n+2))]
  apply sum_congr rfl
  intro o _
  symm
  apply sum_fiberwise_of_maps_to
  intro a ha
  have hm := (single_le_sum (f := GroupHistogram.multiplicity n p o)
    (fun _ _ => Nat.zero_le _) (hs o ha)).trans (sum_multiplicity_le n p o)
  exact mem_range.mpr (Nat.lt_succ_of_le hm)

theorem Fibers.marked (h : f.Fibers js) (hv : f.Valid js) :
    ∀ n r, r < n+2 → ∀ᶠ p in onePrimes,
      GroupHistogram.marked n js r p = f.atMark n p (n+1) r := by
  intro n r hr
  filter_upwards [h.full hv n (n+1) r hr] with p hp
  have he : Excluded.retained n p (n+1) = fun _ => labels p := by
    funext o
    apply filter_true_of_mem
    intro a _
    unfold Excluded.defect
    omega
  rw [he] at hp
  exact hp

theorem Fibers.totals (h : f.Fibers js) (hv : f.Valid js) :
    ∀ n K, ∀ᶠ p in onePrimes,
      Excluded.total n p K js = f.total n p K ∧ Excluded.small n p K js = f.small n p K := by
  intro n K
  have prime : ∀ᶠ p in onePrimes, Nat.Prime p :=
    eventually_iff.mpr ⟨1,one_pos,0,fun _ _ hp _ => hp⟩
  filter_upwards [prime, (eventually_all_finset (range (n+2))).mpr
    (fun m hm => (h.full hv n K m (mem_range.mp hm)).and
      (h.short_eq hv n K m (mem_range.mp hm)))] with p hp hall
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · exact (sum_markedSum n p js (Excluded.retained n p K) (fun _ => filter_subset _ _)).trans
      (sum_congr rfl fun m hm => (hall m hm).1)
  · exact (sum_markedSum n p js (short n p K)
      (fun _ => (filter_subset _ _).trans (filter_subset _ _))).trans
      (sum_congr rfl fun m hm => (hall m hm).2)

end Porc.Cutoff.Family

#print axioms Porc.Cutoff.Family.Fibers.marked
#print axioms Porc.Cutoff.Family.Fibers.totals
