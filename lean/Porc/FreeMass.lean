import Porc.FreeTest
import Porc.FreeQuotient
import Porc.Regroup

/-!
The mass of independent frames without a maximality condition.

Count pairs consisting of a frame and an identification of its marked
middle group with a chosen representative. For a fixed frame the
identifications form a torsor under the automorphisms of its unique
representative. For a fixed representative, partition the pairs by the
image of the frame kernel. Each allowable image contributes one copy of
the endpoint and shear factors.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Porc.FreeFrame

open ExactMass Endpoint LiftCriterion Finset Module

private def isoTorsor {A B : Type*} [Group A] [Group B] {g : MulAut A} {h : MulAut B}
    (e : MarkedIso g h) : MarkedIso g h ≃ QuotientAut h :=
  Equiv.trans (β := MarkedIso h h)
    { toFun := fun f => e.symm.trans f
      invFun := fun a => e.trans a
      left_inv := fun f => by
        refine Subtype.ext (MulEquiv.ext fun a => ?_)
        change f.val (e.val.symm (e.val a)) = _
        rw [e.val.symm_apply_apply]
      right_inv := fun a => by
        refine Subtype.ext (MulEquiv.ext fun b => ?_)
        change a.val (e.val (e.val.symm b)) = _
        rw [e.val.apply_symm_apply] }
    (autEquivMarkedIso h).symm

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G B : Type*} [Group G] [Group B] [Finite G] [Finite B]
  (g : MulAut G) (w : ι → (ZMod p)ˣ) [hw : Fact (Function.Injective w)] (y : ι → ℕ)

private abbrev Identifications (b : MulAut B) :=
  Σ x : Data g w y, MarkedIso (model x).lift b

omit [DecidableEq ι] in
private theorem count_by_frame {α : Type*} {L : α → Type*}
    [∀ i, Group (L i)] [∀ i, Finite (L i)] (s : Finset α) (h : ∀ i, MulAut (L i))
    (hcover : ∀ x : Data g w y, ∃! i, i ∈ s ∧ Nonempty (MarkedIso (model x).lift (h i))) :
    (Nat.card (Data g w y) : ℚ) = ∑ i ∈ s,
      (1 / (Nat.card (QuotientAut (h i)) : ℚ)) * Nat.card (Identifications g w y (h i)) := by
  let _ := Fintype.ofFinite (Data g w y)
  have step (x : Data g w y) :
      (∑ i ∈ s, (1 / (Nat.card (QuotientAut (h i)) : ℚ)) *
        Nat.card (MarkedIso (model x).lift (h i))) = 1 := by
    obtain ⟨i,⟨hi,⟨e⟩⟩,hu⟩ := hcover x
    rw [sum_eq_single_of_mem i hi]
    · rw [Nat.card_congr (isoTorsor e)]
      have hn : (Nat.card (QuotientAut (h i)) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := QuotientAut (h i))).ne'
      exact div_mul_cancel₀ _ hn
    · intro j hj hji
      have : IsEmpty (MarkedIso (model x).lift (h j)) :=
        ⟨fun f => hji (hu j ⟨hj,⟨f⟩⟩)⟩
      simp
  simp only [Identifications, Nat.card_sigma, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  simp only [step]
  simp [Nat.card_eq_fintype_card]

private abbrev Family (b : MulAut B) (w : ι → (ZMod p)ˣ) :=
  ∀ i, Submodule (ZMod p) (Central p b (w i))

private def dimension (b : MulAut B) (w : ι → (ZMod p)ˣ) (y : ι → ℕ)
    (Y : Family b w) : Prop := ∀ i, finrank (ZMod p) (Y i) = y i

private def belongs (b : MulAut B) (Y : Family b w) (u : Identifications g w y b) : Prop :=
  (model u.1).proj.ker.map u.2.val.toMonoidHom = joint b w Y

private def imageEquiv (b : MulAut B) (Y : Family b w) :
    {u : Identifications g w y b // belongs g w y b Y u} ≃ Place g w y b (joint b w Y) where
  toFun u := ⟨u.val.1,u.val.2,u.property⟩
  invFun u := ⟨⟨u.1,u.2.val⟩,u.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem count_by_image (b : MulAut B)
    (htest : ∀ u : Identifications g w y b, ∃! Y : Family b w,
      dimension b w y Y ∧ belongs g w y b Y u) :
    (Nat.card (Identifications g w y b) : ℚ) =
      ∑ Y : Family b w, if dimension b w y Y then
        (Nat.card (Place g w y b (joint b w Y)) : ℚ) else 0 := by
  let _ := Fintype.ofFinite (Identifications g w y b)
  have step (u : Identifications g w y b) :
      (∑ Y : Family b w, if dimension b w y Y ∧ belongs g w y b Y u then (1 : ℚ) else 0) = 1 := by
    obtain ⟨Y,hY,hU⟩ := htest u
    rw [sum_eq_single_of_mem Y (mem_univ _), ite_eq_left hY]
    exact fun Z _ h => ite_eq_right fun e => h (hU Z e)
  trans ∑ u : Identifications g w y b,
    ∑ Y : Family b w, if dimension b w y Y ∧ belongs g w y b Y u then (1 : ℚ) else 0
  · simp [step, Nat.card_eq_fintype_card]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : dimension b w y Y
  · rw [ite_eq_left h, ← Nat.card_congr (imageEquiv g w y b Y),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [h]
  · simp [h]

private theorem identification_mass (b : MulAut B) :
    ((Nat.card (Identifications g w y b) : ℚ) / Nat.card (BlockEnds g w y)) /
       Nat.card (Shears (Shear g w) y) =
      ∑ Y : ∀ i, Submodule (ZMod p) (Central p b (w i)),
        if (∀ i, finrank (ZMod p) (Y i) = y i) ∧
          Nonempty (MarkedIso g (quotientAction b w Y)) then (1 : ℚ) else 0 := by
  rw [count_by_image g w y b (fun u => unique_test u.1 u.2), sum_div, sum_div]
  apply sum_congr rfl
  intro Y _
  by_cases hd : ∀ i, finrank (ZMod p) (Y i) = y i
  · rw [ite_eq_left (show dimension b w y Y from hd)]
    by_cases he : Nonempty (MarkedIso g (quotientAction b w Y))
    · rw [ite_eq_left ⟨hd,he⟩, card_place ((place_iff (g := g) Y hd).mpr he), Nat.cast_mul]
      have ha : (Nat.card (BlockEnds g w y) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := BlockEnds g w y)).ne'
      have hb : (Nat.card (Shears (Shear g w) y) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := Shears (Shear g w) y)).ne'
      rw [mul_div_cancel_left₀ _ ha, div_self hb]
    · have : IsEmpty (Place g w y b (joint b w Y)) :=
        ⟨fun u => he ((place_iff (g := g) Y hd).mp ⟨u⟩)⟩
      simp [he]
  · simp [dimension, hd]

/-- An arbitrary finite cover unique up to marked isomorphism suffices.
It may include middle groups with no placement of a frame. -/
theorem unrestricted_mass {α : Type*} {L : α → Type*}
    [∀ i, Group (L i)] [∀ i, Finite (L i)] (s : Finset α) (h : ∀ i, MulAut (L i))
    (hcover : ∀ x : Data g w y, ∃! i, i ∈ s ∧ Nonempty (MarkedIso (model x).lift (h i))) :
    Regroup.unrestricted (QuotientAut g) g w y =
      ∑ i ∈ s, (1 / (Nat.card (QuotientAut (h i)) : ℚ)) *
        ∑ Y : ∀ j, Submodule (ZMod p) (Central p (h i) (w j)),
          if (∀ j, finrank (ZMod p) (Y j) = y j) ∧
            Nonempty (MarkedIso g (quotientAction (h i) w Y)) then (1 : ℚ) else 0 := by
  have he : Nat.card (Endpoints (ZMod p) (QuotientAut g) y) =
      Nat.card (BlockEnds g w y) := by
    rw [Nat.card_prod, Nat.card_prod, card_kernelAut hw.out y]
  rw [Regroup.unrestricted, he, count_by_frame g w y s h hcover, sum_div, sum_div]
  apply sum_congr rfl
  intro i _
  rw [← identification_mass g w y (h i), mul_div_assoc, mul_div_assoc]

#print axioms unrestricted_mass
end Porc.FreeFrame
