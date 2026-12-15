import Porc.Catalogue
import Porc.RowRecord
import Porc.Fibers

/-!
The finite one-mark catalogue in each defect range. Codes are assigned
once for all lengths at a fixed prime, so changing a cutoff just filters
the list. Length bounds in the filter use each core's own defect.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.RowCatalogue
open Finset GroupHistogram Catalogue Cutoff Cutoff.Family SingleMark
open scoped Classical

variable {p d r K : ℕ} [Fact p.Prime]

def limit (r : ℕ) := r + 2*r*(r+1)^2

theorem limit_mono : Monotone limit := by
  intro a b h
  exact Nat.add_le_add h (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h)
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2))

def ofCore (o : Object d p) (a : (ZMod p)ˣ) (Y : Tests o a) (js : List ℕ) : Row :=
  let _ : Group (Fin (p^d)) := o.out.val.2
  RowRecord.row (automorphism o.out) a Y js

def reduced (o : Object d p) (a : (ZMod p)ˣ) : Prop :=
  let _ : Group (Fin (p^d)) := o.out.val.2
  Top.Z p (automorphism o.out) a ≤ Top.K p (automorphism o.out) a

def defect (o : Object d p) (a : (ZMod p)ˣ) : ℕ :=
  let _ : Group (Fin (p^d)) := o.out.val.2
  Nat.log p (Nat.card (Top.K p (automorphism o.out) a))

def core (o : Object d p) (a : (ZMod p)ˣ) (r : ℕ) : Prop :=
  reduced o a ∧ defect o a = r

abbrev Data (p : ℕ) [Fact p.Prime] :=
  Σ d : ℕ, Σ o : Object d p, Σ a : (ZMod p)ˣ, Tests o a

def full (N p : ℕ) [Fact p.Prime] : Finset (Data p) :=
  (range (N+1)).sigma fun d => (objects d p).sigma fun o =>
    univ.sigma fun a => (univ : Finset (Tests o a))

theorem mem_full (N : ℕ) (x : Data p) : x ∈ full N p ↔ x.1 ≤ N := by
  simp [full]

theorem card_full_le (N p : ℕ) [Fact p.Prime] :
    (full N p).card ≤ p^(Catalogue.exponent N) := by
  let f : Entry N p → Data p := fun x => ⟨x.1.val,x.2⟩
  apply le_trans _ (card_all_le N p)
  apply le_trans _ (card_image_le (s := Catalogue.all N p) (f := f))
  apply card_le_card
  intro x hx
  exact mem_image.mpr ⟨⟨⟨x.1, Nat.lt_succ_of_le ((mem_full N x).mp hx)⟩,x.2⟩,mem_all _,rfl⟩

def keep (K : ℕ) (x : Data p) : Prop :=
  reduced x.2.1 x.2.2.1 ∧ x.1 ≤ limit (defect x.2.1 x.2.2.1) ∧ defect x.2.1 x.2.2.1 ≤ K

def records (K p : ℕ) [Fact p.Prime] := (full (limit K) p).filter (keep K)

theorem mem_records (K : ℕ) (x : Data p) : x ∈ records K p ↔ keep K x := by
  rw [records, mem_filter, mem_full]
  exact and_iff_right_of_imp fun h => h.2.1.trans (limit_mono h.2.2)

def code (p : ℕ) [Fact p.Prime] : Data p ↪ ℕ :=
  ⟨(Countable.exists_injective_nat (Data p)).choose,
    (Countable.exists_injective_nat (Data p)).choose_spec⟩

def value (js : List ℕ) (x : Data p) := ofCore x.2.1 x.2.2.1 x.2.2.2 js

private def blank : Row := ⟨0,0,0,0,by decide,0,0,0,[]⟩

def size (K : ℕ) := max (Catalogue.exponent (limit K)) (RowRecord.bound (limit K))

def family (js : List ℕ) : Family where
  ids K p := if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (records K p).map (code p)
    else ∅
  rows p := if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    Function.extend (code p) (value js) (fun _ => blank)
    else fun _ => blank
  bound := size

theorem ids_eq (js : List ℕ) (K p : ℕ) [Fact p.Prime] :
    (family js).ids K p = (records K p).map (code p) := by
  simp only [family, dite_eq_left (Fact.out : p.Prime)]

theorem rows_eq (js : List ℕ) (x : Data p) :
    (family js).rows p (code p x) = value js x := by
  simp only [family, dite_eq_left (Fact.out : p.Prime)]
  exact (code p).injective.extend_apply _ _ _

theorem ids_filter (js : List ℕ) (p : ℕ) [Fact p.Prime] (hr : r ≤ K) :
    (family js).ids r p =
      ((family js).ids K p).filter (fun i => ((family js).rows p i).r ≤ r) := by
  rw [ids_eq, ids_eq, filter_map]
  congr 1
  ext x
  rw [mem_records, mem_filter, mem_records, Function.comp_apply, rows_eq]
  change keep r x ↔ keep K x ∧ defect x.2.1 x.2.2.1 ≤ r
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hr⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩

theorem valid (js : List ℕ) : (family js).Valid js := by
  intro K
  refine Porc.eventually_iff.mpr ⟨1, by decide, 0, ?_⟩
  intro p _ hp _
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,?_,fun _ hr => ids_filter js p hr⟩
  · rw [ids_eq,card_map]
    exact (Finset.card_filter_le _ _).trans ((card_full_le (limit K) p).trans
      (Nat.pow_le_pow_right hp.pos (le_max_left _ _)))
  intro i hi
  rw [ids_eq] at hi
  obtain ⟨⟨d,o,a,Y⟩,hx,rfl⟩ := mem_map.mp hi
  rw [rows_eq]
  have hd : d ≤ limit K := (mem_full _ _).mp (mem_filter.mp hx).1
  let _ : Group (Fin (p^d)) := o.out.val.2
  exact RowRecord.parameters (automorphism o.out) a Y js (Nat.card_fin (p^d)) hd
    (le_max_right _ _)

private theorem slice (js : List ℕ) (r p δ : ℕ) [Fact p.Prime] :
    (records r p).filter (fun x => (value js x).r = r ∧ (value js x).δ = δ) =
    (full (limit r) p).filter (fun x =>
      core x.2.1 x.2.2.1 r ∧ unitShift x.2.2.1 = δ) := by
  ext x
  rw [mem_filter, mem_records, mem_filter, mem_full]
  change keep r x ∧ defect x.2.1 x.2.2.1 = r ∧ unitShift x.2.2.1 = δ ↔ _
  constructor
  · rintro ⟨h,hr,hδ⟩
    exact ⟨hr ▸ h.2.1, ⟨h.1,hr⟩,hδ⟩
  · rintro ⟨hx,⟨h,hr⟩,hδ⟩
    exact ⟨⟨h, hr.symm ▸ hx, hr.le⟩,hr,hδ⟩

/-- A row fiber enumerates precisely the reduced cores of defect r with the
specified unit indicator. The sum over the subspaces is unrestricted. -/
theorem rowFiber_eq (js : List ℕ) (n p r m δ : ℕ) [Fact p.Prime] :
    (family js).rowFiber n p r m δ =
      ∑ d ∈ range (limit r + 1), ∑ a ∈ (labels p).filter (fun a => unitShift a = δ),
        ∑ o ∈ (objects d p).filter (fun o => core o a r),
          ∑ Y : Tests o a, direct (ofCore o a Y js) p m (n+1-m) := by
  rw [rowFiber, ids_eq, filter_map, sum_map, labels_eq_univ]
  simp only [Function.comp_def, rows_eq]
  rw [slice]
  simp only [full, sum_filter, sum_sigma]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : unitShift a = δ
  · simp only [ha, and_true, ↓reduceIte]
    apply sum_congr rfl
    intro o _
    by_cases ho : core o a r <;> simp [ho,value]
  · simp [ha]

#print axioms valid
#print axioms rowFiber_eq
end Porc.RowCatalogue
