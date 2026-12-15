import Porc.TestItem
import Porc.PaddedSum
import Porc.FreeCover
import Porc.FreeMass
import Porc.ManyExists

/-! Double counting the summands indexed by the selected matrix. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameJoin
open Finset Measurement GroupHistogram CoreFormula Endpoint LiftCriterion ExactMass
  Gaussian PaddedSum TestItem
open scoped Classical

theorem decomposition : Decomposition := by
  apply decomposition_of_partition
  intro p hp h r d hd o l hl
  obtain ⟨x,hx,he,ho⟩ := exists_fitting h mult d hd o l hl
  refine ⟨x,⟨hx,he,ho⟩,?_⟩
  rintro y ⟨hy,he',ho'⟩
  exact unique_fitting hy hx (he'.trans he.symm) ho' ho

variable {p B : ℕ} [Fact p.Prime] (r : ℕ) (v : Target → ℕ)
abbrev budget := r + ∑ i, v i
abbrev Triple (z : Item p) := (Out z → ℕ) × (Out z → ℕ) × (Out z → ℕ)
def triples (z : Item p) : Finset (Triple z) :=
  (Regroup.preChoices π (σ p z) v r).filter fun t =>
    z.r.val + (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) = budget r v

theorem mem_triples {z : Item p} {t : Triple z} : t ∈ triples r v z ↔
    (∀ i j, t.1 (σ p z (i,j)) = selected v i j) ∧
      z.r.val + (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) = budget r v := by
  rw [triples, mem_filter, Regroup.mem_preChoices]
  unfold budget selected
  exact ⟨fun h => ⟨fun i j => h.1.1 (i,j),h.2⟩, fun h =>
    ⟨⟨fun x => h.1 x.1 x.2,by have := h.2; omega⟩, h.2⟩⟩

variable (A : Base I p B) (z : Item p)
abbrev outputs : Out z → (ZMod p)ˣ := Subtype.val
abbrev TestsAt := Blocks.Tests (A.padded mult) (outputs z)

def belongs (t : Triple z) (Y : TestsAt A z) : Prop :=
  (∀ j, Module.finrank (ZMod p) (Y j) = t.2.2 j) ∧
    Nonempty (OnLabel (quotientAction (A.padded mult) (outputs z) Y) z.obj.out)

def correction (t : Triple z) : ℚ :=
  ∏ a, mu p (t.2.2 a) * expanded p (θ p z a - (t.2.2 a : ℤ))
    (Regroup.e p z a) (t.1 a) (t.2.1 a)

def autWeight : ℚ := 1 / (Nat.card (QuotientAut (A.padded mult)) : ℚ)

def portion (t : Triple z) : ℚ :=
  autWeight A * (∑ Y : TestsAt A z, if belongs A z t Y then (1:ℚ) else 0) * correction z t

private def iso_refl {G : Type} [Group G] (g : MulAut G) : MarkedIso g g :=
  ⟨MulEquiv.refl _, fun _ => rfl⟩

theorem frame_eq (hz : z ∈ items p) (t : Triple z)
    (ht : t ∈ triples r v z) (hB : budget r v + 33 ≤ B) :
    Regroup.frameTerm z t.1 t.2.1 t.2.2 =
      ∑ A ∈ (bases p B mult).filter (fun A => A.labels = z.labels), portion A z t := by
  let _ : Group (Fin (p ^ (z.r.val + 33))) := z.obj.out.val.2
  let _ : Fact (Function.Injective (outputs z)) := ⟨Subtype.val_injective⟩
  let g := automorphism z.obj.out
  have h : z.r.val + 33 + (∑ a, t.2.2 a) ≤ B := by
    have := ((mem_triples r v).mp ht).2
    omega
  have hc := FreeFrame.cover (B := B) z t.2.2 ((TestItem.mem_items z).mp hz) h
  let s := (bases p B mult).filter (fun A => A.labels = z.labels)
  have ha : Nat.card (GroupCount.PairIso z.obj.out z.obj.out) = Nat.card (QuotientAut g) :=
    (Nat.card_congr (markedAutEquiv (g := g) (z := z.obj.out)
      (iso_refl g))).symm
  have hu := FreeFrame.unrestricted_mass g (outputs z) t.2.2 s (fun A => A.padded mult)
    (by simpa only [s, mem_filter, mem_bases, and_assoc] using hc)
  unfold Regroup.frameTerm Regroup.frameMass Regroup.unrestricted
  rw [Nat.card_prod,ha, ← Nat.card_prod]
  change Regroup.unrestricted (QuotientAut g) g (outputs z) t.2.2 * correction z t = _
  rw [hu, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  refine congrArg (· * correction z t) (congrArg (autWeight i * ·) ?_)
  refine sum_congr rfl fun Y _ => ?_
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ => ⟨MarkedIso.symm e⟩⟩

#print axioms decomposition
#print axioms frame_eq
end Porc.FrameJoin
