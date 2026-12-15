import Porc.SimsPair
import Porc.SimsLayer

/-! Pass from sparse records to the comparison of one central output.
The quotient truncates all word coordinates after the selected letter. -/
set_option autoImplicit false
noncomputable section
namespace Porc.SimsLayer
open Reconstruct
open scoped commutatorElement

variable {p b s w n d : ℕ} [Fact p.Prime] {T : Type*} [Finite T]

private theorem projected_span {G : Type*} [Group G] [Finite G] (u : Fin w → G)
    (l : Fin w) [(tail u (l.val+1)).Normal] (x : Fin d → G) (f : Fin s → Fin d)
    (hG : IsPGroup p G) (hu : CentralCoordinates p (commutator G) u)
    (hspan : commutator G ≤ ⁅Subgroup.closure (x '' Set.range f),
      Subgroup.closure (x '' Set.range f)⁆ ⊔ relativeFrattini p (commutator G)) :
    tail (SimsTrunc.v u l) 0 ≤
      ⁅Subgroup.closure (Set.range fun k => SimsTrunc.q u l (x (f k))),
       Subgroup.closure (Set.range fun k => SimsTrunc.q u l (x (f k)))⁆ := by
  have he := congrArg (Subgroup.map (SimsTrunc.q u l)) (derived_eq_of_span hG _ hspan)
  rw [Subgroup.map_commutator,MonoidHom.map_closure,← Set.range_comp,← Set.range_comp] at he
  rw [← SimsTrunc.map_tail,hu.generate]
  exact he.ge

omit [Fact p.Prime] in
private theorem projected_cut {G : Type*} [Group G] (u : Fin w → G)
    (l : Fin w) [(tail u (l.val+1)).Normal]
    (hu : CentralCoordinates p (commutator G) u)
    (hb : tail u b = relativeFrattini p (commutator G)) :
    tail (SimsTrunc.v u l) b = relativeFrattini p (tail (SimsTrunc.v u l) 0) := by
  rw [← SimsTrunc.map_tail,← SimsTrunc.map_tail,hu.generate,hb,
    map_relativeFrattini _ (QuotientGroup.mk'_surjective _)]

omit [Fact p.Prime] in
private theorem powers {G : Type*} [Group G] {x : Fin d → G} {u : Fin w → G}
    {f : Fin s → Fin d} {t : SparseRecord p n d w w s b}
    (ht : SparseRealizes le_rfl f t x u) (i : Fin w) :
    u i ^ p = word (m := fun _ => p) u (t.2.1.1 i) ∧
      ∀ j, j ≤ i → (t.2.1.1 i j).val = 0 := by
  obtain ⟨r,hr,he⟩ := ht.inner
  rw [← he]
  exact ⟨hr.power i,r.power_support i⟩

set_option maxHeartbeats 800000 in
theorem card (A : T → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (u : ∀ i, Fin w → A i)
    (f : Fin s → Fin d) (t : T → SparseRecord p n d w w s b)
    (hn : ∀ i, Nat.card (A i) = p^n) (hw : ∀ i, Nat.card (commutator (A i)) = p^w)
    (hu : ∀ i, CentralCoordinates p (commutator (A i)) (u i))
    (hb : ∀ i, tail (u i) b = relativeFrattini p (commutator (A i)))
    (hspan : ∀ i, commutator (A i) ≤
      ⁅Subgroup.closure (x i '' Set.range f),Subgroup.closure (x i '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (ht : ∀ i, SparseRealizes le_rfl f (t i) (x i) (u i))
    (hpows : ∀ i j, (t i).2.1.1 = (t j).2.1.1)
    (hcomm : ∀ i j, (t i).2.2.1 = (t j).2.2.1)
    (l : Fin w) (hl : b ≤ l.val)
    (heq : ∀ i j k (z : ActionSlots w b), z.val.1 < l ∨ z.val.1 = l ∧ b ≤ z.val.2.val →
      (t i).2.2.2 k z = (t j).2.2.2 k z)
    (hinj : ∀ i j, (∀ k (z : ActionSlots w b), z.val.1 = l →
      (t i).2.2.2 k z = (t j).2.2.2 k z) → i = j)
    {h : ℕ} (hh : h ≤ b) :
    Nat.card T ≤ p^(s*(b-h) + CyclicRank.pZero h) := by
  classical
  let _ : ∀ i, (tail (u i) (l.val+1)).Normal := fun i => (hu i).tail_normal _
  let B := fun i => A i ⧸ tail (u i) (l.val+1)
  let _ : ∀ i, Group.IsNilpotent (B i) := fun i =>
    ((IsPGroup.of_card (hn i)).to_quotient (tail (u i) (l.val+1))).isNilpotent
  let X (i : T) (k : Fin s) := SimsTrunc.q (u i) l (x i (f k))
  let V (i : T) := SimsTrunc.v (u i) l
  let L := Fin.castLE l.isLt
  choose a ha hz hd using fun i k j => (ht i).action k j
  let a' := fun i k j r => a i k (L j) (L r)
  refine line B X V a' (fun i => SimsTrunc.coords _ _ (hu i))
    (fun i => SimsTrunc.card _ _ (hu i) (hw i))
    (fun i => projected_cut _ _ (hu i) (hb i)) hl
    (fun i => projected_span _ _ _ _ (IsPGroup.of_card (hn i)) (hu i) (hspan i))
    ?_ (fun i j k r => comm_pair (ht i) (ht j) (hcomm i j) l (f k) (f r)) ?_ ?_ ?_ ?_ hh
  · intro i i' j
    refine ⟨fun k => (t i).2.1.1 (L j) (L k),?_,?_,fun k hk =>
      (powers (ht i) (L j)).2 (L k) hk⟩
    · simpa only [map_pow,SimsTrunc.map_word] using!
        congrArg (SimsTrunc.q (u i) l) (powers (ht i) (L j)).1
    · rw [hpows i i']
      simpa only [map_pow,SimsTrunc.map_word] using!
        congrArg (SimsTrunc.q (u i') l) (powers (ht i') (L j)).1
  · intro i k j
    simpa only [map_commutatorElement,SimsTrunc.map_word] using!
      congrArg (SimsTrunc.q (u i) l) (ha i k (L j))
  · intro i k j r hr
    exact hz i k (L j) (L r) (lt_of_lt_of_le hr (max_le_max le_rfl (Nat.le_succ _)))
  · intro i i' k j r
    by_cases hr : r.val < max b (j.val+1)
    · exact Or.inl (Fin.ext ((hz i k (L j) (L r) hr).trans (hz i' k (L j) (L r) hr).symm))
    by_cases hj : j.val < b ∧ l.val ≤ r.val
    · exact Or.inr hj
    left
    have h₁ : L j < L r := by change j.val < r.val; omega
    have h₂ : ¬ (L r).val < b := by change ¬ r.val < b; omega
    unfold a'
    rw [hd i k _ _ h₁ h₂,hd i' k _ _ h₁ h₂]
    apply heq
    change L r < l ∨ L r = l ∧ b ≤ j.val
    simp only [L,Fin.lt_def,Fin.ext_iff,Fin.val_castLE]
    omega
  · intro i i' he
    apply hinj
    rintro k ⟨⟨r,j⟩,hr⟩ hr'
    change r = l at hr'
    subst r
    let z : Fin (l.val+1) := ⟨j.val,by omega⟩
    have he' := congrFun (congrFun (congrFun he k) z) (Fin.last l.val)
    have h₁ : L z < L (Fin.last l.val) := j.isLt
    have h₂ : ¬ (L (Fin.last l.val)).val < b := hr
    unfold a' at he'
    rw [hd i k _ _ h₁ h₂,hd i' k _ _ h₁ h₂] at he'
    exact he'

#print axioms card
end Porc.SimsLayer
