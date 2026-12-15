import Porc.SimsLine
import Porc.Reconstruct
import Porc.CyclicRank
import Mathlib.Algebra.BigOperators.Intervals

/-! DirectTail §3.1. Record outputs in increasing order. At output l first
record the entries on inputs b through l-1. Within each fiber the cyclic
equations only charge s(b-h)+P₀(h). -/

set_option autoImplicit false
noncomputable section
namespace Porc.SimsActions

open Finset Reconstruct
open scoped Classical commutatorElement
variable {p n d w s b h : ℕ}

private abbrev Table (p s w b : ℕ) := Fin s → ActionSlots w b → Fin p

private def row (l : Fin w) (hl : b ≤ l.val) (a : Table p s w b) :
    Fin s → Fin l.val → Fin p :=
  fun k j => a k ⟨⟨l,j⟩,not_lt.mpr hl⟩

private def high (b : ℕ) {m : ℕ} (r : Fin s → Fin m → Fin p) :
    Fin s → Fin (m-b) → Fin p :=
  fun k j => r k ⟨b+j.val,by omega⟩

private theorem row_entry (l : Fin w) (hl : b ≤ l.val) (a a' : Table p s w b)
    (he : row l hl a = row l hl a') (k : Fin s) (z : ActionSlots w b)
    (hz : z.val.1 = l) : a k z = a' k z := by
  rcases z with ⟨⟨i,j⟩,hi⟩
  change i = l at hz
  subst i
  exact congrFun (congrFun he k) j

private theorem high_entry (l : Fin w) (hl : b ≤ l.val) (a a' : Table p s w b)
    (he : high b (row l hl a) = high b (row l hl a')) (k : Fin s) (z : ActionSlots w b)
    (hz : z.val.1 = l) (hj : b ≤ z.val.2.val) : a k z = a' k z := by
  rcases z with ⟨⟨i,j⟩,hi⟩
  change i = l at hz
  subst i
  change b ≤ j.val at hj
  let t : Fin (l.val-b) := ⟨j.val-b,by omega⟩
  have eq := congrFun (congrFun he k) t
  have hidx : (⟨b + t.val, by omega⟩ : Fin l.val) = j := Fin.ext (Nat.add_sub_of_le hj)
  unfold high at eq
  rw [hidx] at eq
  exact eq

private theorem count_fibers {D R : Type*} [DecidableEq R] {C B : ℕ}
    (J : Finset D) (f : D → R)
    (hc : (J.image f).card ≤ C) (hb : ∀ y, (J.filter fun a => f a = y).card ≤ B) :
    J.card ≤ C * B := by
  rw [card_eq_sum_card_image f J]
  refine (sum_le_sum (fun y _ => hb y)).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

private def LayerBound (R : Set (Table p s w b)) (B : ℕ) : Prop :=
  ∀ (l : Fin w), b ≤ l.val → ∀ (I : Type) [Finite I] (a : I → Table p s w b),
    (∀ i, a i ∈ R) →
    (∀ i j k (z : ActionSlots w b), z.val.1 < l ∨ z.val.1 = l ∧ b ≤ z.val.2.val →
      a i k z = a j k z) →
    (∀ i j, (∀ k (z : ActionSlots w b), z.val.1 = l → a i k z = a j k z) → i = j) →
    Nat.card I ≤ B

private theorem count_row {R : Set (Table p s w b)} {B : ℕ} (H : LayerBound R B)
    (l : Fin w) (hl : b ≤ l.val) (J : Finset (Table p s w b)) (hJ : ∀ a ∈ J, a ∈ R)
    (hprev : ∀ a ∈ J, ∀ a' ∈ J, ∀ k (z : ActionSlots w b), z.val.1.val < l.val →
      a k z = a' k z) :
    (J.image (row l hl)).card ≤ p ^ (s*(l.val-b)) * B := by
  apply count_fibers _ (high b)
  · refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm s, pow_mul]
  intro r
  let F := (J.image (row l hl)).filter fun t => high b t = r
  have pre (t : F) : ∃ a ∈ J, row l hl a = t.val :=
    mem_image.mp (mem_filter.mp t.property).1
  choose a ha he using pre
  rw [show (J.image (row l hl)).filter (fun t => high b t = r) = F from rfl,
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply H l hl F a (fun i => hJ _ (ha i))
  · intro i j k z hz
    rcases hz with hz | ⟨hz,hb⟩
    · exact hprev _ (ha i) _ (ha j) k z hz
    · apply high_entry l hl _ _ _ k z hz hb
      rw [he, he, (mem_filter.mp i.property).2, (mem_filter.mp j.property).2]
  · intro i j hij
    apply Subtype.ext
    rw [← he, ← he]
    funext k t
    exact hij k ⟨⟨l,t⟩,not_lt.mpr hl⟩ rfl

private theorem count_table {R : Set (Table p s w b)} {r : ℕ}
    (H : LayerBound R (p^r)) (hb : b ≤ w) :
    Nat.card R ≤ p ^ (∑ j ∈ Ico b w, (s*(j-b) + r)) := by
  have aux (m : ℕ) (hm : m ≤ w) (hbm : b ≤ m)
      (J : Finset (Table p s w b)) (hJ : ∀ a ∈ J, a ∈ R)
      (he : ∀ a ∈ J, ∀ a' ∈ J, ∀ k (z : ActionSlots w b), z.val.1.val < m →
        a k z = a' k z) :
      J.card ≤ p ^ (∑ j ∈ Ico m w, (s*(j-b) + r)) := by
    induction hm using Nat.decreasingInduction generalizing J with
    | self =>
      rw [Ico_self, sum_empty, pow_zero]
      apply card_le_one.mpr
      intro a ha a' ha'
      funext k z
      exact he _ ha _ ha' k z z.val.1.isLt
    | of_succ m hm ih =>
      let l : Fin w := ⟨m,hm⟩
      rw [sum_eq_sum_Ico_succ_bot hm, pow_add, pow_add]
      apply count_fibers J (row l hbm) (count_row H l hbm J hJ he)
      intro t
      apply ih (Nat.le.step hbm) _ (fun a ha => hJ a (mem_filter.mp ha).1)
      intro a ha a' ha' k z hz
      obtain ⟨ha,ht⟩ := mem_filter.mp ha
      obtain ⟨ha',ht'⟩ := mem_filter.mp ha'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hlt | heq
      · exact he _ ha _ ha' k z hlt
      · exact row_entry l hbm _ _ (ht.trans ht'.symm) k z (Fin.ext heq)
  let J := R.toFinite.toFinset
  rw [show Nat.card R = J.card by simp [J]]
  exact aux b hb le_rfl J (fun a ha => by simpa [J] using ha)
    (fun _ _ _ _ _ z hz => False.elim (z.property hz))

variable {ι : Type*}

/-- Only tables realized by the family are needed. The input bound
concerns any selection of representatives, one per new output row. -/
theorem exists_T_of_layers (t : ι → SparseRecord p n d w w s b) (hb : b ≤ w)
    (layer : ∀ (I : Type) [Finite I] (i : I → ι),
      (∀ a a', (t (i a)).2.1.1 = (t (i a')).2.1.1) →
      (∀ a a', (t (i a)).2.2.1 = (t (i a')).2.2.1) →
      ∀ l : Fin w, b ≤ l.val →
      (∀ a a' k (z : ActionSlots w b), z.val.1 < l ∨ z.val.1 = l ∧ b ≤ z.val.2.val →
        (t (i a)).2.2.2 k z = (t (i a')).2.2.2 k z) →
      (∀ a a', (∀ k (z : ActionSlots w b), z.val.1 = l →
        (t (i a)).2.2.2 k z = (t (i a')).2.2.2 k z) → a = a') →
      Nat.card I ≤ p^(s*(b-h) + CyclicRank.pZero h)) :
    ∃ T : OuterRecords p n d w → (Fin w → Fin w → Fin p) →
        (PairSlots d → Fin w → Fin p) → Set (Fin s → ActionSlots w b → Fin p),
      (∀ i, (t i).2.2.2 ∈ T (t i).1 (t i).2.1.1 (t i).2.2.1) ∧
      ∀ o v c, Nat.card (T o v c) ≤
        p ^ (∑ j ∈ Ico b w, (s*(j-b) + (s*(b-h) + CyclicRank.pZero h))) := by
  refine ⟨fun _ v c => {a | ∃ i, (t i).2.1.1 = v ∧ (t i).2.2.1 = c ∧ (t i).2.2.2 = a},
    fun i => ⟨i,rfl,rfl,rfl⟩, ?_⟩
  intro o v c
  apply count_table _ hb
  intro l hl I _ a ha he hi
  change ∀ j, ∃ i, (t i).2.1.1 = v ∧ (t i).2.2.1 = c ∧ (t i).2.2.2 = a j at ha
  choose i hv hc ht using ha
  apply layer I i (fun j k => (hv j).trans (hv k).symm)
    (fun j k => (hc j).trans (hc k).symm) l hl
  · simpa only [ht] using he
  · simpa only [ht] using hi

/-- Conditional action-table bound for marked reconstruction. -/
theorem exists_T [Fact p.Prime]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (u : ∀ i, Fin w → A i)
    (hs : s ≤ d) (t : ι → SparseRecord p n d w w s b)
    (hn : ∀ i, Nat.card (A i) = p ^ n) (hw : ∀ i, Nat.card (commutator (A i)) = p ^ w)
    (_hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hu : ∀ i, CentralCoordinates p (commutator (A i)) (u i))
    (hspan : ∀ i, commutator (A i) ≤
      ⁅Subgroup.closure (x i '' Set.range (Fin.castLE hs)), Subgroup.closure (x i '' Set.range (Fin.castLE hs))⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (ht : ∀ i, SparseRealizes le_rfl (Fin.castLE hs) (t i) (x i) (u i))
    (hcut : ∀ i, tail (u i) b = relativeFrattini p (commutator (A i)))
    (hh : h ≤ b) (hb : b ≤ w) :
    ∃ T : OuterRecords p n d w → (Fin w → Fin w → Fin p) →
        (PairSlots d → Fin w → Fin p) → Set (Fin s → ActionSlots w b → Fin p),
      (∀ i, (t i).2.2.2 ∈ T (t i).1 (t i).2.1.1 (t i).2.2.1) ∧
      ∀ o v c, Nat.card (T o v c) ≤
        p ^ (∑ j ∈ Ico b w, (s*(j-b) + (s*(b-h) + CyclicRank.pZero h))) := by
  apply exists_T_of_layers t hb
  intro I _ i hpows hcomm l hl heq hinj
  exact SimsLayer.card (fun a => A (i a)) (fun a => x (i a)) (fun a => u (i a))
    (Fin.castLE hs) (fun a => t (i a)) (fun a => hn (i a)) (fun a => hw (i a))
    (fun a => hu (i a)) (fun a => hcut (i a)) (fun a => hspan (i a)) (fun a => ht (i a))
    hpows hcomm l hl heq hinj hh

#print axioms exists_T
end Porc.SimsActions
