import Porc.SimsTrunc

/-! Paired outer commutators belong to the common truncated inner group. -/
set_option autoImplicit false
namespace Porc.SimsLayer
open Reconstruct
open scoped commutatorElement

theorem comm_pair {p n s d w b : ℕ}
    {G H : Type*} [Group G] [Group H] {x : Fin d → G} {u : Fin w → G}
    {y : Fin d → H} {v : Fin w → H} {f : Fin s → Fin d}
    {t t' : SparseRecord p n d w w s b} (ht : SparseRealizes le_rfl f t x u)
    (ht' : SparseRealizes le_rfl f t' y v) (hc : t.2.2.1 = t'.2.2.1)
    (l : Fin w) [(tail u (l.val+1)).Normal] [(tail v (l.val+1)).Normal] (i j : Fin d) :
    (⁅SimsTrunc.q u l (x i), SimsTrunc.q u l (x j)⁆,
      ⁅SimsTrunc.q v l (y i), SimsTrunc.q v l (y j)⁆) ∈
        tail (fun k => (SimsTrunc.v u l k, SimsTrunc.v v l k)) 0 := by
  have step (i j : Fin d) (hij : i < j) :
      (⁅SimsTrunc.q u l (x i), SimsTrunc.q u l (x j)⁆,
        ⁅SimsTrunc.q v l (y i), SimsTrunc.q v l (y j)⁆) ∈
          tail (fun k => (SimsTrunc.v u l k, SimsTrunc.v v l k)) 0 := by
    rw [← map_commutatorElement, ← map_commutatorElement, ht.comm _ _ hij, ht'.comm _ _ hij,
      hc, SimsTrunc.map_word, SimsTrunc.map_word, ← pair_word]
    exact word_mem_tail (fun _ h => False.elim (Nat.not_lt_zero _ h))
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact step i j hij
  · rw [commutatorElement_self, commutatorElement_self]; exact (tail _ _).one_mem
  · rw [← commutatorElement_inv, ← commutatorElement_inv (SimsTrunc.q v l (y j)) (SimsTrunc.q v l (y i))]
    exact (tail _ _).inv_mem (step j i hji)

#print axioms comm_pair
end Porc.SimsLayer
