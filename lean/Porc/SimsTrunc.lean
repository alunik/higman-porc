import Porc.Reconstruct
import Mathlib.Data.List.OfFn

/-! Truncate an actual central series immediately after a chosen output
letter. Ordered words descend by dropping their suffix. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SimsTrunc
open Reconstruct
open scoped commutatorElement

variable {p w : ℕ} {G : Type*} [Group G]
  (u : Fin w → G) (l : Fin w) [hn : (tail u (l.val+1)).Normal]

abbrev q := QuotientGroup.mk' (tail u (l.val+1))

def v : Fin (l.val+1) → G ⧸ tail u (l.val+1) :=
  fun i => q u l (u (Fin.castLE l.isLt i))

theorem map_tail (k : ℕ) : (tail u k).map (q u l) = tail (v u l) k := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, hi, rfl⟩
    change q u l (u i) ∈ tail (v u l) k
    by_cases hj : i.val < l.val+1
    · exact mem_tail (w := v u l) (j := ⟨i.val,hj⟩) hi
    · have he : q u l (u i) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (mem_tail (le_of_not_gt hj))
      rw [he]
      exact (tail _ _).one_mem
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, mem_tail (w := u) (j := Fin.castLE l.isLt i) hi, rfl⟩

theorem coords (hu : CentralCoordinates p (commutator G) u) :
    CentralCoordinates p (tail (v u l) 0) (v u l) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    rw [← map_tail]
    exact ⟨_, hu.power (Fin.castLE l.isLt i), map_pow _ _ _⟩
  · intro i g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (tail u (l.val+1)) g
    rw [← map_tail]
    exact ⟨_, hu.action (Fin.castLE l.isLt i) x, map_commutatorElement _ _ _⟩

theorem card [Finite G] [Fact p.Prime] (hu : CentralCoordinates p (commutator G) u)
    (hw : Nat.card (commutator G) = p^w) :
    Nat.card (tail (v u l) 0) = p^(l.val+1) := by
  have hp := (Fact.out : p.Prime).pos
  have ht := card_lift_subgroup (tail u (l.val+1)) ((tail u 0).map (q u l))
  have hk : (q u l).ker ≤ tail u 0 := by
    rw [q, QuotientGroup.ker_mk']
    exact tail_anti (Nat.zero_le _)
  rw [Subgroup.comap_map_eq_self hk, map_tail, hu.generate, hw, hu.tail_card hp hw] at ht
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp (w - (l.val+1)))
  rw [← ht, ← pow_add, Nat.add_sub_of_le l.isLt]

private theorem prod_prefix {k : ℕ} (hk : k ≤ w) (a : Fin w → G)
    (ha : ∀ i, k ≤ i.val → a i = 1) :
    (List.ofFn a).prod = (List.ofFn (fun i => a (Fin.castLE hk i))).prod := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [List.ofFn_add, List.prod_append]
  have he : (List.ofFn fun i : Fin r => a (Fin.natAdd k i)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ha _ (Nat.le_add_right _ _)
  rw [he, mul_one]

theorem map_word (a : Fin w → Fin p) :
    q u l (word (m := fun _ => p) u a) =
      word (m := fun _ => p) (v u l) (fun i => a (Fin.castLE l.isLt i)) := by
  rw [Reconstruct.map_word]
  simp only [word, ← List.ofFn_eq_map]
  apply prod_prefix l.isLt
  intro i hi
  have he : q u l (u i) = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_tail hi)
  rw [he, one_pow]

#print axioms coords
#print axioms card
#print axioms map_word
end Porc.SimsTrunc
