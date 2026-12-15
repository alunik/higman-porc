import Porc.FreeFrame
import Porc.ManySplit
import Porc.ManyUnique
import Porc.LabelDimensions

/-! Every independent extension frame over the measured group has a
unique reduced base. The order of the extension fixes the base residual
independently of the chosen marked isomorphism. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Porc.FreeFrame
open Cocycle ExactMass Endpoint GroupHistogram CoreFormula Measurement

variable {p B : ℕ} [Fact p.Prime]

section Model
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
  {g : MulAut G} {w : ι → (ZMod p)ˣ}
  [Fact (Function.Injective w)] {y : ι → ℕ}

theorem model_card (x : Data g w y) :
    Nat.card (model x).Total = Nat.card G * p ^ (∑ i, y i) := by
  rw [Pair.card_total, Nat.card_fun, Nat.card_zmod, Nat.card_sigma]
  simp only [Nat.card_fin]

theorem model_shifted (x : Data g w y) :
    shifted p (model x).lift = shifted p g := by
  funext a
  unfold shifted
  rw [Top.e_eq a (f := (model x).proj) (g' := g)
    (model x).seq.rightHom_surjective (fun _ => rfl) (model_ker_le_D x)]

end Model

theorem cover (z : Item p) (y : Out z → ℕ) (ht : chooseTop z)
    (hB : z.r.val + 33 + ∑ a, y a ≤ B) :
    letI : Group (Fin (p ^ (z.r.val+33))) := z.obj.out.val.2
    letI : Fact (Function.Injective (Subtype.val : Out z → (ZMod p)ˣ)) :=
      ⟨Subtype.val_injective⟩
    ∀ x : Data (automorphism z.obj.out) (Subtype.val : Out z → (ZMod p)ˣ) y,
      ∃! A : Base I p B, (A.Supported ∧ A.h ≤ mult ∧ A.labels = z.labels) ∧
        Nonempty (MarkedIso (model x).lift (A.padded mult)) := by
  let _ : Group (Fin (p ^ (z.r.val+33))) := z.obj.out.val.2
  let _ : Fact (Function.Injective (Subtype.val : Out z → (ZMod p)ˣ)) :=
    ⟨Subtype.val_injective⟩
  intro x
  have hcard : Nat.card (model x).Total = p ^ (z.r.val + 33 + ∑ a, y a) := by
    rw [model_card, Nat.card_fin, ← pow_add]
  have hm : Ordered.Matches mult (shifted p (model x).lift) z.labels := by
    rw [model_shifted]
    exact ht
  obtain ⟨A,hs,hl,hle,⟨e⟩,_⟩ := exists_base_of_le (model x).lift z.labels mult hcard hm hB
  refine ⟨A,⟨⟨hs,hle,hl⟩,⟨e.symm⟩⟩,?_⟩
  rintro A' ⟨⟨hs',_,hl'⟩,⟨e'⟩⟩
  exact Base.eq_of_padded_iso hs' hs (hl'.trans hl.symm) (e'.symm.trans e.symm)

theorem cover_residual (z : Item p) (y : Out z → ℕ) (A : Base I p B)
    (hs : A.Supported) (hm : A.h ≤ mult) :
    letI : Group (Fin (p ^ (z.r.val+33))) := z.obj.out.val.2
    letI : Fact (Function.Injective (Subtype.val : Out z → (ZMod p)ˣ)) :=
      ⟨Subtype.val_injective⟩
    ∀ x : Data (automorphism z.obj.out) (Subtype.val : Out z → (ZMod p)ˣ) y,
      Nonempty (MarkedIso (model x).lift (A.padded mult)) →
      A.residual = z.r.val + ∑ a, y a := by
  let _ : Group (Fin (p ^ (z.r.val+33))) := z.obj.out.val.2
  let _ : Fact (Function.Injective (Subtype.val : Out z → (ZMod p)ˣ)) :=
    ⟨Subtype.val_injective⟩
  intro x h
  obtain ⟨e⟩ := h
  have hc : Nat.card (model x).Total =
      Nat.card (A.Carrier × Blocks.Lines p (A.added mult)) := Nat.card_congr e.val.toEquiv
  have ha : Nat.card A.Carrier = p ^ A.n.val := Nat.card_fin _
  rw [model_card, Nat.card_fin, Nat.card_prod, ha, Nat.card_congr Multiplicative.toAdd,
    Nat.card_fun, Nat.card_zmod, Nat.card_sigma, ← pow_add, ← pow_add] at hc
  simp only [Nat.card_fin] at hc
  have he := Nat.pow_right_injective (Fact.out : p.Prime).one_lt hc
  change z.r.val + 33 + (∑ a : Out z, y a) = A.n.val + (∑ i : I, A.added mult i) at he
  have h1 := A.residual_size hs
  have h2 := A.added_size hm
  rw [LabelDimensions.sum_mult] at h2
  omega

#print axioms model_card
#print axioms model_shifted
#print axioms cover
#print axioms cover_residual

end Porc.FreeFrame
