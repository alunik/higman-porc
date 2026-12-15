import Porc.BoundedCore
import Porc.OneFiber
import Porc.Repeat

/-! A nonempty extension fiber after adding scalar lines bounds the length
of the original reduced group. -/
set_option autoImplicit false
noncomputable section
namespace Porc.OneFiber
open Endpoint GroupHistogram Repeat

variable {p d r : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

theorem small (hp : 2 < p) (g : MulAut G) (a : (ZMod p)ˣ)
    (hG : Nat.card G = p^d) (hr : Top.Z p g a ≤ Top.K p g a)
    (hk : Nat.card (Top.K p g a) = p^r) {s n c : ℕ}
    (hne : (members (mark g a s) a n c).Nonempty) :
    d ≤ r + 2*r*(r+1)^2 := by
  obtain ⟨o,ho⟩ := hne
  let _ : Group (Fin (p ^ n)) := o.out.val.2
  have hm : IsMiddle (mark g a s) (fun _ : Unit => a^2) (fun _ => c)
      (automorphism o.out) := (mem_fiber o).mp ho
  obtain ⟨S,hker,_,he⟩ := hm
  rw [iSup_const, pow_two] at hker
  have hprod : Nat.card (G × Lines p s) = p^(d+s) := by
    rw [Nat.card_prod, hG, pow_add, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hk' : Nat.card (Top.K p (mark g a s) a) = p^r := by
    rw [Top.card_K p _ a hprod, e_mark, ite_eq_left rfl, Nat.add_sub_add_right,
      ← Top.card_K p g a hG, hk]
  obtain ⟨R⟩ := Top.CentralSplit.exists_split p (mark g a s) {a}
  have hbound := (Top.CoreBound.single (mark g a s) hprod hp (automorphism o.out)
    S.rightHom_surjective he a hker hk' R).1
  let f := MonoidHom.fst G (Lines p s)
  have hf : Function.Surjective f := fun y => ⟨(y,1),rfl⟩
  have hle : Top.K p (mark g a s) a ⊔ Top.Z p (mark g a s) a ≤
      (Top.K p g a).comap f := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [mark, K_prod, Subgroup.mem_prod] at hx
      exact hx.1
    · intro x hx
      exact hr (Top.map_Z_le p a (f := f) (g := mark g a s) (g' := g)
        hf (fun _ => rfl) ⟨x,hx,rfl⟩)
  have hi : (Top.K p g a).index ≤ p ^ (2*r*(r+1)^2) := by
    rw [← Subgroup.index_comap_of_surjective _ hf]
    exact (Subgroup.index_antitone hle).trans hbound
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← hG, ← (Top.K p g a).card_mul_index, hk, pow_add]
  exact Nat.mul_le_mul_left _ hi

#print axioms small
end Porc.OneFiber
