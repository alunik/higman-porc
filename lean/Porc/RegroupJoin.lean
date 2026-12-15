import Porc.FrameJoin

/-! Reindex the lift tests by the actual quotient and its recorded labels. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameJoin
open Finset Measurement GroupHistogram CoreFormula Endpoint LiftCriterion ExactMass
  Gaussian PaddedSum TestItem
open scoped Classical
variable {p B : ℕ} [Fact p.Prime] (r : ℕ) (v : Target → ℕ)
  (A : Base I p B)

def perTest (Y : Tests A) : ℚ :=
  ∑ t ∈ choices (budget r v) A (selected v), term A mult Y t.1 t.2

def assigned (z : Item p) : ℚ :=
  ∑ Y : Tests A, if matchesItem A Y z then perTest r v A Y else 0

variable (k : Fin 46) (o : Object (k.val+33) p)
abbrev dest : Item p := ⟨k,o,A.labels⟩
abbrev pack (Y : Tests A) (t : (A.Out → ℕ) × (A.Out → ℕ)) : Triple (dest A k o) :=
  (t.1,t.2,TestItem.rank A Y)

theorem compare_term (Y : Tests A) (h : matchesItem A Y (dest A k o))
    (t : (A.Out → ℕ) × (A.Out → ℕ)) :
    term A mult Y t.1 t.2 = autWeight A * correction (dest A k o) (pack A k o Y t) := by
  let _ : Group (Fin (p^(k.val+33))) := o.out.val.2
  obtain ⟨e⟩ := h.2
  have E : MarkedIso (automorphism o.out) (quot A Y) := MarkedIso.symm e
  unfold term correction
  refine congrArg (autWeight A * ·) (prod_congr rfl fun a _ => ?_)
  simp only [θ, dite_eq_left (Fact.out : p.Prime), Regroup.e, dest]
  have he := DimensionIso.corrected (A.padded mult) A.outputs Y Subtype.val_injective E a
  have ht := DimensionIso.top (A.padded mult) A.outputs Y E a.val
  rw [he, ht]

theorem same (hs : A.Supported) (hm : A.h ≤ mult) (Y : Tests A) :
    (if matchesItem A Y (dest A k o) then perTest r v A Y else 0) =
      ∑ t ∈ triples r v (dest A k o), if belongs A (dest A k o) t Y then
        autWeight A * correction (dest A k o) t else 0 := by
  by_cases hz : matchesItem A Y (dest A k o)
  · rw [ite_eq_left hz, ← sum_filter, perTest]
    have hr := TestItem.residual A hs hm Y hz
    refine sum_bij (fun x _ => pack A k o Y x) ?_ ?_ ?_ (fun x _ => compare_term A k o Y hz x)
    · intro x hx
      obtain ⟨hb,hc⟩ := mem_choices.mp hx
      refine mem_filter.mpr ⟨(mem_triples r v).mpr ⟨hb,?_⟩,fun _ => rfl,hz.2⟩
      change (dest A k o).r.val + (∑ a, x.1 a) + (∑ a, x.2 a) +
        (∑ a, TestItem.rank A Y a) = budget r v
      omega
    · rintro ⟨b,u⟩ _ ⟨b',u'⟩ _ he
      exact congrArg (fun t : Triple (dest A k o) => (t.1,t.2.1)) he
    · rintro ⟨b,u,y⟩ ht
      obtain ⟨ht,hy⟩ := mem_filter.mp ht
      have he : TestItem.rank A Y = y := funext hy.1
      subst y
      obtain ⟨hb,hc⟩ := (mem_triples r v).mp ht
      refine ⟨(b,u),mem_choices.mpr ⟨hb,?_⟩,rfl⟩
      change (dest A k o).r.val + (∑ a : A.Out, b a) + (∑ a : A.Out, u a) +
        (∑ a, TestItem.rank A Y a) = budget r v at hc
      change A.residual + (∑ a : A.Out, b a) + (∑ a : A.Out, u a) = budget r v
      omega
  · rw [ite_eq_right hz]
    exact (sum_eq_zero fun t _ => ite_eq_right fun ht => hz ⟨rfl,ht.2⟩).symm

theorem assigned_eq (hs : A.Supported) (hm : A.h ≤ mult) (z : Item p) (hl : A.labels = z.labels) :
    assigned r v A z = ∑ t ∈ triples r v z, portion A z t := by
  rcases z with ⟨k,o,l⟩
  change A.labels = l at hl
  subst l
  unfold assigned
  simp only [portion, mul_sum, sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm (s := triples r v (dest A k o))]
  exact sum_congr rfl (fun Y _ => same r v A k o hs hm Y)

#print axioms assigned_eq
end Porc.FrameJoin
