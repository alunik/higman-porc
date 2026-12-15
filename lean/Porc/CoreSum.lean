import Porc.CoreClass
import Porc.Repeat
import Porc.RowCatalogue

/-! Reindex the marked quotient by the unique reduced core. -/
set_option autoImplicit false
noncomputable section
namespace Porc.CoreClass
open Finset GroupHistogram Cutoff.Family
open scoped Classical

variable {k r m p d s : ℕ} [Fact p.Prime]
  {a : (ZMod p)ˣ} {b : Object d p} {o : Object k p}

/-- The defect of a reduced core can be recovered from any product with
repeated scalar lines, with the unit shift included. -/
theorem product_multiplicity (e : ProductLabel a b s o) :
    RowCatalogue.defect b a + multiplicity k p o a = k + unitShift a := by
  let _ : Group (Fin (p^d)) := b.out.val.2
  let g := automorphism b.out
  have h : multiplicity k p o a = shifted p (Repeat.mark g a s) a := by
    exact (@shifted_of_equiv _ _ _ o.out.val.2 p _ (Repeat.mark g a s)
      (automorphism o.out) e.val e.property a).symm
  rw [h,shifted,Repeat.e_mark,ite_eq_left rfl]
  change Nat.log p (Nat.card (Top.K p g a)) + (Top.e p g a + s + unitShift a) =
    k + unitShift a
  rw [Top.card_K p g a (Nat.card_fin (p^d)), Nat.log_pow (Fact.out : p.Prime).one_lt]
  have := product_length e
  have := Top.e_le p g a (Nat.card_fin (p^d))
  omega

theorem sum_cores (a : (ZMod p)ˣ) (hm : unitShift a ≤ m)
    (hk : k = r + (m - unitShift a)) (F : Object k p → ℚ)
    (H : ∀ d, Object d p → ℚ)
    (h : ∀ d (b : Object d p) (o : Object k p), RowCatalogue.core b a r →
      ProductLabel a b (k-d) o → F o = H d b) :
    (∑ o ∈ (objects k p).filter (fun o => multiplicity k p o a = m), F o) =
      ∑ d ∈ range (k+1), ∑ b ∈ (objects d p).filter (fun b => RowCatalogue.core b a r),
        H d b := by
  let I := (range (k+1)).sigma fun d =>
    (objects d p).filter (fun b => RowCatalogue.core b a r)
  have core_mem (x : Σ d, Object d p) (hx : x ∈ I) : RowCatalogue.core x.2 a r :=
    (mem_filter.mp (mem_sigma.mp hx).2).2
  have hex (x : Σ d, Object d p) (hx : x ∈ I) :
      ∃ o : Object k p, Nonempty (ProductLabel a x.2 (k-x.1) o) :=
    exists_product a x.2 (k-x.1)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hx).1)))
  let f := fun x hx => (hex x hx).choose
  have E (x : Σ d, Object d p) (hx : x ∈ I) : ProductLabel a x.2 (k-x.1) (f x hx) :=
    Classical.choice (hex x hx).choose_spec
  symm
  trans ∑ x ∈ I, H x.1 x.2
  · unfold I; rw [sum_sigma]
  refine sum_bij f ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_objects _, ?_⟩
    have ht := product_multiplicity (E x hx)
    rw [(core_mem x hx).2] at ht
    omega
  · intro x hx y hy he
    have hy' : Nonempty (ProductLabel a y.2 (k-y.1) (f x hx)) := by
      rw [he]
      exact ⟨E y hy⟩
    obtain ⟨hd,_,hb⟩ := unique_core (core_mem x hx).1 (core_mem y hy).1
      (E x hx) (Classical.choice hy')
    exact Sigma.ext hd hb
  · intro o ho
    obtain ⟨d,b,s,hs,hr,⟨e⟩⟩ := exists_core a o
    have hd : RowCatalogue.defect b a = r := by
      have ht := product_multiplicity e
      rw [(mem_filter.mp ho).2] at ht
      omega
    have hx : (⟨d,b⟩ : Σ d, Object d p) ∈ I :=
      mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),mem_filter.mpr ⟨mem_objects _,hr,hd⟩⟩
    have hs' : s = k-d := by omega
    subst s
    exact ⟨⟨d,b⟩,hx,unique_product (E _ hx) e⟩
  · intro x hx
    exact (h _ _ _ (core_mem x hx) (E x hx)).symm

#print axioms product_multiplicity
#print axioms sum_cores
end Porc.CoreClass
