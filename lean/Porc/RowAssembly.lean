import Porc.CoreSum
import Porc.QuotientSum
import Porc.RowCatalogue
import Porc.InvariantHeight
import Porc.SmallCore
import Porc.RepeatRow

/-! Reindex the actual one-output extension counts by their reduced cores. -/
noncomputable section
namespace Porc.OneFiber
open Finset GroupHistogram RowCatalogue SingleMark
open Cutoff.Family (unitShift)
open scoped Classical

variable {p n k c d m r : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} {b : Object d p}

def contribution (a : (ZMod p)ˣ) (js : List ℕ) (n m d : ℕ) (b : Object d p) : ℚ :=
  ∑ Y : Catalogue.Tests b a, direct (ofCore b a Y js) p m (n+1-m)

theorem row_data (hc : core b a r) (Y : Catalogue.Tests b a) (js : List ℕ) :
    (ofCore b a Y js).r = r ∧ (ofCore b a Y js).δ = unitShift a ∧
      (ofCore b a Y js).r + (ofCore b a Y js).t = d := by
  let _ : Group (Fin (p^d)) := b.out.val.2
  exact ⟨hc.2,rfl,RowRecord.r_add_t (automorphism b.out) a Y js (Nat.card_fin _)⟩

theorem contribution_zero (hc : core b a r) (js : List ℕ)
    (hm : m < n+2) (h : ¬(unitShift a ≤ m ∧ r+(m-unitShift a) ≤ n ∧ d ≤ r+(m-unitShift a))) :
    contribution a js n m d b = 0 := by
  apply sum_eq_zero
  intro Y _
  obtain ⟨hr,hδ,hd⟩ := row_data hc Y js
  have hδ' := Cutoff.Family.unitShift_lt a
  unfold direct
  apply ite_eq_right
  unfold Row.a Row.ρ
  omega

def repeatSum (a : (ZMod p)ˣ) (js : List ℕ) (k c d : ℕ) (b : Object d p) :=
  let _ : Group (Fin (p^d)) := b.out.val.2
  rowsum (Repeat.mark (automorphism b.out) a (k-d)) a js c

theorem contribution_eq (hp : 2 < p) (hc : core b a r) (js : List ℕ)
    (hm : unitShift a ≤ m) (hk : k = r+(m-unitShift a)) (hn : n = k+c) (hd : d ≤ k) :
    contribution a js n m d b = repeatSum a js k c d b := by
  let _ : Group (Fin (p^d)) := b.out.val.2
  unfold repeatSum
  rw [RowRecord.rowsum_repeat hp _ _ _ _ _ hc.1]
  apply sum_congr rfl
  intro Y _
  obtain ⟨hr,hδ,hd'⟩ := row_data hc Y js
  have hδ' := Cutoff.Family.unitShift_lt a
  have h₁ : (ofCore b a Y js).a ≤ m := by unfold Row.a; omega
  have h₂ : (ofCore b a Y js).ρ ≤ n+1-m := by unfold Row.ρ; omega
  rw [direct, ite_eq_left ⟨h₁,h₂⟩,
    show m - (ofCore b a Y js).a = k-d by unfold Row.a; omega,
    show n+1-m - (ofCore b a Y js).ρ = c by unfold Row.ρ; omega]
  rfl


theorem repeat_zero (hp : 2 < p) (hc : core b a r) (js : List ℕ)
    (hd : d ≤ k) (h : limit r < d) (c : ℕ) : repeatSum a js k c d b = 0 := by
  let _ : Group (Fin (p^d)) := b.out.val.2
  let g := automorphism b.out
  have hg : Nat.card (Top.K p g a) = p^r := by
    have hr : Nat.log p (Nat.card (Top.K p g a)) = r := hc.2
    rw [Top.card_K p g a (Nat.card_fin _), Nat.log_pow (Fact.out : p.Prime).one_lt] at hr
    rw [Top.card_K p g a (Nat.card_fin _),hr]
  have hz : members (Repeat.mark g a (k-d)) a (k+c) c = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hne
    exact (Nat.not_le_of_gt h) (small hp g a (Nat.card_fin _) hc.1 hg hne)
  have hsize : Nat.card (Fin (p^d) × Repeat.Lines p (k-d)) * p^c = p^(k+c) := by
    rw [CoreClass.product_card, Nat.add_sub_of_le hd, pow_add]
  exact (weighted (Repeat.mark g a (k-d)) a js (k+c) c hsize).symm.trans (by rw [hz,sum_empty])


theorem base_eq_repeat (a : (ZMod p)ˣ) (js : List ℕ) (c : ℕ)
    {o : Object k p} (e : CoreClass.ProductLabel a b (k-d) o) :
    baseSum o a js c = repeatSum a js k c d b := by
  let _ : Group (Fin (p^d)) := b.out.val.2
  let _ : Group (Fin (p^k)) := o.out.val.2
  exact (rowsum_of_equiv (g := Repeat.mark (automorphism b.out) a (k-d))
    (h := automorphism o.out) e a js c).symm

theorem fixed_sum (hp : 2 < p) (a : (ZMod p)ˣ) (js : List ℕ) (hm : m < n+2) (r : ℕ) :
    fixed n p r m a js =
      ∑ d ∈ range (limit r + 1), ∑ b ∈ (objects d p).filter (fun b => core b a r),
        contribution a js n m d b := by
  by_cases hok : unitShift a ≤ m ∧ r+(m-unitShift a) ≤ n
  · let k := r+(m-unitShift a)
    let c := n-k
    have hn : n = k+c := (Nat.add_sub_of_le hok.2).symm
    rw [fixed_eq a js hok.1 (show k = r+(m-unitShift a) from rfl) hn]
    rw [CoreClass.sum_cores a hok.1 (show k = r+(m-unitShift a) from rfl)
      (fun b => baseSum b a js c) (repeatSum a js k c)
      (fun _ _ _ _ e => base_eq_repeat a js c e)]
    let common := range (min k (limit r) + 1)
    calc
      _ = ∑ d ∈ common, ∑ b ∈ (objects d p).filter (fun b => core b a r),
            repeatSum a js k c d b := by
        symm
        apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left k (limit r))))
        intro d hd hd'
        simp only [mem_range] at hd hd'
        exact sum_eq_zero fun b hb => repeat_zero hp (mem_filter.mp hb).2 js (by omega) (by omega) c
      _ = ∑ d ∈ common, ∑ b ∈ (objects d p).filter (fun b => core b a r),
            contribution a js n m d b := by
        apply sum_congr rfl
        intro d hd
        simp only [common, mem_range] at hd
        exact sum_congr rfl (fun b hb => (contribution_eq hp (mem_filter.mp hb).2 js
          hok.1 rfl hn (by omega)).symm)
      _ = _ := by
        apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right k (limit r))))
        intro d hd hd'
        simp only [mem_range,k] at hd hd'
        exact sum_eq_zero fun b hb => contribution_zero (mem_filter.mp hb).2 js hm (by omega)
  · rw [fixed_zero a js hok]
    symm
    exact sum_eq_zero fun d hd => sum_eq_zero fun b hb =>
      contribution_zero (mem_filter.mp hb).2 js hm (by omega)

theorem fibers (js : List ℕ) : (RowCatalogue.family js).Fibers js := by
  intro n r m δ hm _
  refine eventually_iff.mpr ⟨1, by decide, 3, ?_⟩
  intro p hp hpr _
  have : Fact p.Prime := ⟨hpr⟩
  rw [sum_labels, rowFiber_eq, sum_comm]
  exact sum_congr rfl (fun a _ => fixed_sum hp a js hm r)

#print axioms repeat_zero
#print axioms fixed_sum
#print axioms fibers
end Porc.OneFiber
