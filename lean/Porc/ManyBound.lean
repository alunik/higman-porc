import Porc.BoundedCore
import Porc.CoreFormula

/-!
Section 6. Bound the reduced core of an actual quotient by the exact
central kernel. The output labels need only contain all products, and
the bound is independent of the tuple used in the cutoff.
-/

set_option autoImplicit false

namespace Porc.ManyBound

open Endpoint Finset

variable {p n r : ℕ} [Fact p.Prime] {G Q : Type*} [Group G] [Group Q] [Finite Q]
  {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem small (hp : 2 < p) (g : MulAut G) (q : MulAut Q) (l : κ → (ZMod p)ˣ)
    (w : ι → (ZMod p)ˣ) (c : ι → ℕ) (hm : IsMiddle q w c g)
    (hQ : Nat.card Q = p^n) (hD : Nat.card (Top.D p q) = p^r)
    (hs : ∀ a ∉ Set.range l, Top.e p q a = 0)
    (hw : ∀ i j, l i * l j ∈ Set.range w)
    (R : Top.CentralSplit p q (univ.image l)) :
    Nat.card R.core ≤ p ^ (r + 2*r*(r+1)^2) := by
  obtain ⟨S, hk, _, he⟩ := hm
  have hom : ∀ a ∈ univ.image l, ∀ b ∈ univ.image l, a * b ∈ univ.image w := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    obtain ⟨u, hu⟩ := hw i j
    exact mem_image.mpr ⟨u, mem_univ _, hu⟩
  have ker : S.rightHom.ker = ⨆ a ∈ univ.image w, Top.C p g a := by
    rw [hk]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup₂_of_le (w i) (mem_image_of_mem _ (mem_univ i)) le_rfl
    · refine iSup₂_le fun a ha => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact le_iSup (fun j => Top.C p g (w j)) i
  have supp : ∀ a ∉ univ.image l, Top.e p q a = 0 := by
    intro a ha
    apply hs a
    rintro ⟨i, rfl⟩
    exact ha (mem_image_of_mem _ (mem_univ i))
  exact (Top.CoreBound.several q hQ hp g S.rightHom_surjective he
    (univ.image l) (univ.image w) hom ker hD supp R).2.2

/-- Increasing the residual budget and adding the target tuple preserves
the bound. No relation between the target and the observed tuple is required. -/
theorem cutoff {α : Type} [Fintype α] (m : α → ℕ) {d t : ℕ}
    (hd : d ≤ p ^ (t + 2*t*(t+1)^2)) (ht : t ≤ r) :
    d ≤ p ^ CoreFormula.cutoff r m := by
  refine hd.trans ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mpr ?_)
  unfold CoreFormula.cutoff
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact Nat.add_le_add ht (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht)
    (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) _))

#print axioms small
#print axioms cutoff

end Porc.ManyBound
