import Porc.ApproxDefs
import Porc.RowAssembly

/-! Pointwise forms of the catalogue bounds and fibre sums for the empty
moment list. The prefix and its cutoff can vary with the prime. The finite
reindexing below follows the private lemmas of Porc.Fibers. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Finset GroupHistogram Cutoff Cutoff.Family RowCatalogue

theorem all_valid (K p : ℕ) [Fact p.Prime] :
    ((family []).ids K p).card ≤ p^((family []).bound K) ∧
    (∀ i ∈ (family []).ids K p, ((family []).rows p i).Parameters p ((family []).bound K) []) ∧
    (∀ R ≤ K, (family []).ids R p =
      ((family []).ids K p).filter (fun i => ((family []).rows p i).r ≤ R)) := by
  classical
  have hp := (Fact.out : p.Prime)
  refine ⟨?_,?_,fun _ hr => ids_filter [] p hr⟩
  · rw [ids_eq,card_map]
    exact (Finset.card_filter_le _ _).trans ((card_full_le (limit K) p).trans
      (Nat.pow_le_pow_right hp.pos (le_max_left _ _)))
  intro i hi
  rw [ids_eq] at hi
  obtain ⟨⟨d,o,a,Y⟩,hx,rfl⟩ := mem_map.mp hi
  rw [rows_eq]
  have hd : d ≤ limit K := (mem_full _ _).mp (mem_filter.mp hx).1
  let _ : Group (Fin (p^d)) := o.out.val.2
  exact RowRecord.parameters (automorphism o.out) a Y [] (Nat.card_fin (p^d)) hd
    (le_max_right _ _)

variable {f : Family}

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

private theorem section_eq (n p K m : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hm : m < n+2) (Δ : Finset ℕ) :
    sectionMass n p K m Δ [] =
      ∑ i ∈ ((family []).ids K p).filter (fun i => ((family []).rows p i).δ ∈ Δ),
        SingleMark.direct ((family []).rows p i) p m (n+1-m) := by
  rw [sectionMass_eq, sectionRows_eq (f := family []) n p K m Δ (all_valid K p).2.2]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro δ _
  rw [OneFiber.sum_labels, rowFiber_eq, sum_comm]
  exact sum_congr rfl (fun a _ => OneFiber.fixed_sum hp a [] hm r)

theorem all_totals (n p K : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Excluded.total n p K [] = (RowCatalogue.family []).total n p K ∧
    Excluded.small n p K [] = (RowCatalogue.family []).small n p K := by
  let F := family []
  constructor
  · refine (sum_markedSum n p [] (Excluded.retained n p K) (fun _ => filter_subset _ _)).trans ?_
    unfold total
    apply sum_congr rfl
    intro m hm
    have h := section_eq n p K m hp (mem_range.mp hm) (range 2)
    have he : (F.ids K p).filter (fun i => (F.rows p i).δ ∈ range 2) = F.ids K p :=
      filter_true_of_mem fun i _ => mem_range.mpr (Nat.lt_succ_of_le (F.rows p i).δ_le)
    dsimp only [F] at he
    rw [sectionMass_full, he] at h
    exact h
  · refine (sum_markedSum n p [] (short n p K)
      (fun _ => (filter_subset _ _).trans (filter_subset _ _))).trans ?_
    unfold small
    apply sum_congr rfl
    intro m hm
    have h := section_eq n p K m hp (mem_range.mp hm) ((range 2).filter fun δ => 2*(m-δ) ≤ n)
    rw [sectionMass_small] at h
    refine h.trans (sum_congr ?_ fun _ _ => rfl)
    apply filter_congr
    intro i _
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, ((family []).rows p i).δ_le, true_and]

#print axioms all_valid
#print axioms all_totals
end Porc.Approx
