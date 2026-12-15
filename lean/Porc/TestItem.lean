import Porc.CoreFormula
import Porc.DimensionIso
import Porc.LabelDimensions

/-! At the selected matrix, the remaining budget is at most 45. Every
simultaneous lift test on a padded group then gives exactly one item. -/
noncomputable section
set_option autoImplicit false
namespace Porc.TestItem
open Finset Measurement GroupHistogram CoreFormula Endpoint LiftCriterion ExactMass
open scoped Classical

variable {p B : ℕ} [Fact p.Prime]

theorem mem_items (z : Item p) : z ∈ items p ↔ chooseTop z := by
  simp [items, (Fact.out : p.Prime)]

abbrev Tests (A : Base I p B) := Blocks.Tests (A.padded mult) A.outputs
abbrev rank (A : Base I p B) (Y : Tests A) (a : A.Out) :=
  Module.finrank (ZMod p) (Y a)
abbrev quot (A : Base I p B) (Y : Tests A) :=
  quotientAction (A.padded mult) A.outputs Y

def matchesItem (A : Base I p B) (Y : Tests A) (z : Item p) : Prop :=
  A.labels = z.labels ∧ Nonempty (OnLabel (quot A Y) z.obj.out)

variable (A : Base I p B) (hs : A.Supported) (hm : A.h ≤ mult)

include hs hm in
theorem size :
    Nat.card (A.Carrier × Blocks.Lines p (A.added mult)) = p^(A.residual + 33) := by
  have h := A.padded_card hs hm (r := A.residual) (fun _ => 0) (by simp)
  rw [LabelDimensions.sum_mult] at h
  simpa only [sum_const_zero, pow_zero, mul_one,
    show A.residual + 34 - 1 = A.residual + 33 by omega] using h

include hs hm in
theorem top_sum : ∑ a, Top.e p (A.padded mult) a = 33 := by
  have h : ∑ a, shifted p (A.padded mult) a = 34 :=
    (Fintype.sum_of_injective A.labels hs.1 mult (shifted p (A.padded mult))
      (A.padded_shifted_outside hs mult) (fun i => (A.padded_shifted hs hm i).symm)).symm.trans
      LabelDimensions.sum_mult
  simp only [shifted, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
  omega

variable (Y : Tests A)

include hs hm in
theorem rank_le : (∑ a, rank A Y a) ≤ A.residual := by
  have hi := joint_le_D (A.padded mult) A.outputs Y
  have hc := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hi)
  rw [card_joint _ _ _ Subtype.val_injective, Top.card_D p _ (size A hs hm),
    top_sum A hs hm, Nat.add_sub_cancel] at hc
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hc

include hs hm in
theorem quotient_card :
    Nat.card (_ ⧸ joint (A.padded mult) A.outputs Y) =
      p ^ (A.residual - (∑ a, rank A Y a) + 33) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(joint (A.padded mult) A.outputs Y)))
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, size A hs hm,
    card_joint _ _ _ Subtype.val_injective, ← pow_add]
  have h := rank_le A hs hm Y
  change p ^ (A.residual + 33) = p ^ (A.residual - (∑ a, rank A Y a) + 33 + ∑ a, rank A Y a)
  congr 1
  omega

theorem label_card {G X : Type} [Group G] {g : MulAut G} {z : GroupCount.FixedPairs X}
    (e : OnLabel g z) : Nat.card G = Nat.card X := by
  let _ : Group X := z.val.2
  exact Nat.card_congr e.val.toEquiv

include hs hm in
theorem residual {z : Item p} (hz : matchesItem A Y z) :
    z.r.val + ∑ a, rank A Y a = A.residual := by
  let _ : Group (Fin (p ^ (z.r.val + 33))) := z.obj.out.val.2
  obtain ⟨e⟩ := hz.2
  have h := label_card e
  rw [quotient_card A hs hm Y, Nat.card_fin] at h
  have he := Nat.pow_right_injective (Fact.out : p.Prime).one_lt h
  have := rank_le A hs hm Y
  omega

include hs hm in
theorem unique (hr : A.residual ≤ 45) :
    ∃! z : Item p, z ∈ items p ∧ matchesItem A Y z := by
  let r : Fin 46 := ⟨A.residual - ∑ a, rank A Y a, by omega⟩
  obtain ⟨o,⟨e⟩⟩ := exists_label (quot A Y) (quotient_card A hs hm Y)
  let z : Item p := ⟨r,o,A.labels⟩
  have hmz : matchesItem A Y z := ⟨rfl,⟨e⟩⟩
  refine ⟨z, ⟨(mem_items z).mpr ?_, hmz⟩, ?_⟩
  · let _ : Group (Fin (p ^ (r.val + 33))) := z.obj.out.val.2
    have he (a : (ZMod p)ˣ) : multiplicity _ p z.obj a = shifted p (A.padded mult) a := by
      change shifted p (automorphism z.obj.out) a = _
      rw [← shifted_of_equiv p (quot A Y) (automorphism z.obj.out) e.val e.property a]
      simp only [shifted, quot, quotient_e]
    exact ⟨hs.1, fun i => (he _).trans (A.padded_shifted hs hm i),
      fun a ha => (he a).trans (A.padded_shifted_outside hs mult a ha)⟩
  · rintro ⟨r',o',l'⟩ ⟨_,h'⟩
    have ha := residual A hs hm Y hmz
    have hb := residual A hs hm Y h'
    have hr' : r' = r := Fin.ext (Nat.add_right_cancel (hb.trans ha.symm))
    subst r'
    obtain ⟨hl,⟨e'⟩⟩ := h'
    have he : o' = o := obj_eq_of_label e' e
    change A.labels = l' at hl
    subst l'
    subst o'
    rfl

#print axioms unique
#print axioms residual
end Porc.TestItem
