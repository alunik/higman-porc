import Porc.SmallComms
import Porc.SmallActions
import Porc.CentralPowers
import Porc.PivotSelection

/-! Joint action and commutator records after fixing the quotient action. -/
set_option autoImplicit false
noncomputable section
namespace Porc.SmallArrays
open Reconstruct CentralPowers PivotSelection
open scoped Classical

variable {p n d d₀ w u y : ℕ} [Fact p.Prime]
    {ι W : Type*} [Finite ι] [Group W] [Finite W]
    {G : ι → Type*} [∀ i, Group (G i)] {f : ∀ i, W →* G i}
    {x : ∀ i, Fin d → G i} {A : ι → Fin d → MulAut W} {c : ι → Fin d → Fin d → W}

/-- Hold each actual commutator array fixed while counting the lifts
of its conjugation actions from the common quotient. -/
theorem joint (C Y : Subgroup W) [Y.Normal]
    (hw : Nat.card W = p^w) (hc : C.index = p^u) (hy : Nat.card Y = p^y)
    (hYC : Y ≤ C) (ha : ∀ i, ActionData (f i) (x i) (A i) (c i))
    (hC : ∀ i, (Defect.centralDerived p (G i)).comap (f i) = C)
    (hspan : ∀ i, Subgroup.closure (Set.range (Function.uncurry (c i))) = ⊤)
    (hdiff : ∀ i j k z, (A i k z)⁻¹ * A j k z ∈ Y) :
    Nat.card (Set.range (fun i => (A i,c i))) ≤
      Nat.card (Set.range c) * p^(y*CyclicRank.pZero u) := by
  let R := Set.range (fun i => (A i,c i))
  let rep (z : R) : ι := z.property.choose
  have he (z : R) : (A (rep z),c (rep z)) = z.val := z.property.choose_spec
  let π (z : R) : Set.range c := ⟨z.val.2,rep z,congrArg Prod.snd (he z)⟩
  have hle : y ≤ w := by
    have h := Nat.card_le_card_of_injective Y.subtype Y.subtype_injective
    rw [hy,hw] at h
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h
  have hy' : Nat.card Y = p^(w-(w-y)) := by rwa [Nat.sub_sub_self hle]
  have hfiber (b : Set.range c) :
      Nat.card {z : R // π z = b} ≤ p^(y*CyclicRank.pZero u) := by
    let T := {z : R // π z = b}
    let j (t : T) := rep t.val
    have he' (t : T) : c (j t) = b.val :=
      (congrArg Prod.snd (he t.val)).trans (congrArg Subtype.val t.property)
    have hinj : Function.Injective (fun t : T => A (j t)) := by
      intro t t' htt
      apply Subtype.ext
      apply Subtype.ext
      rw [← he t.val,← he t'.val]
      exact Prod.ext htt ((he' t).trans (he' t').symm)
    have hdata (t : T) : ActionData (f (j t)) (x (j t)) (A (j t)) b.val :=
      (he' t) ▸ ha (j t)
    have hgen : Subgroup.closure (Set.range (Function.uncurry b.val)) = ⊤ := by
      obtain ⟨i,hi⟩ := b.property
      rw [← hi]
      exact hspan i
    obtain ⟨l,hl,_,hcount⟩ := SmallActions.ambient
      (G := fun t : T => G (j t)) (f := fun t => f (j t)) (x := fun t => x (j t))
      (a := fun t => A (j t)) C Y hw hc hy' hYC hdata (fun t => (hC (j t)).ge)
      (QuotientGroup.mk' Y) (QuotientGroup.ker_mk' Y)
      (fun t t' k z => QuotientGroup.eq.mpr (hdiff (j t) (j t') k z)) hgen hinj
    rw [Nat.sub_sub_self hle] at hcount
    apply hcount.trans
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    apply Nat.mul_le_mul_left
    rw [CyclicRank.pZero_eq,CyclicRank.pZero_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul hl (Nat.add_le_add_right hl _))
  let _ := Fintype.ofFinite (Set.range c)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv π).symm,Nat.card_sigma]
  refine (Finset.sum_le_sum (fun b _ => hfiber b)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ,smul_eq_mul, Nat.card_eq_fintype_card]

variable [Nonempty ι] [∀ i, Finite (G i)]

/-- The same quotient action and its index identity apply to every choice
of the short powers. Empty power fibers contribute no arrays. -/
theorem arrays (C Y : Subgroup W) [Y.Normal]
    (N : ∀ i, Subgroup (G i)) [∀ i, (N i).Normal]
    (hn : ∀ i, Nat.card (G i) = p^n) (hw : Nat.card W = p^w)
    (hc : C.index = p^u) (hy : Nat.card Y = p^y) (hYC : Y ≤ C) (hu : u ≤ w-y)
    (hQ : ∀ i, Nat.card (Defect.centralDerived p (G i ⧸ N i)) = p^(w-y-u))
    (hp : n ≤ p-1) (h₀ : d₀ ≤ d)
    (ha : ∀ i, ActionData (f i) (x i) (A i) (c i))
    (hf : ∀ i, (f i).range = commutator (G i))
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hN : ∀ i, Y.map (f i) = N i)
    (hC : ∀ i, (Defect.centralDerived p (G i)).comap (f i) = C)
    (hspan : ∀ i, Subgroup.closure (Set.range (Function.uncurry (c i))) = ⊤)
    (hdiff : ∀ i j k z, (A i k z)⁻¹ * A j k z ∈ Y) :
    ∃ A' : Fin d → MulAut (W ⧸ Y), xSize p (W ⧸ Y) + tSize p (W ⧸ Y) + kSize p A' = u ∧
      ∀ v : Fin d → W, Nat.card (Set.range
        (fun i : Short G f x p d₀ v => (A i.val,c i.val))) ≤
          p^(slots p d₀ A' + y*d.choose 2 + y*CyclicRank.pZero u) := by
  have hfix (i : ι) (k : Fin d) (z : W) (hz : z ∈ Y) : A i k z = z := by
    have hz' : f i z ∈ Defect.centralDerived p (G i) :=
      (show z ∈ (Defect.centralDerived p (G i)).comap (f i) by rw [hC]; exact hYC hz)
    apply (ha i).inj
    rw [(ha i).act,Subgroup.mem_center_iff.mp (Defect.mem_centralDerived.mp hz').2.1,
      mul_inv_cancel_right]
  obtain ⟨A',hA'⟩ := SmallComms.quotientActions Y hfix hdiff
  let i := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨A', SmallComms.index Y (N i) hw hy hu (hQ i) (ha i) (hf i) (hx i) (hN i) A' (hA' i), ?_⟩
  intro v
  let T := Short G f x p d₀ v
  let j (t : T) := t.val
  apply (joint (G := fun t : T => G (j t)) (f := fun t => f (j t))
    (x := fun t => x (j t)) (A := fun t => A (j t)) (c := fun t => c (j t))
    C Y hw hc hy hYC (fun t => ha (j t)) (fun t => hC (j t))
    (fun t => hspan (j t)) (fun t t' => hdiff (j t) (j t'))).trans
  rw [pow_add _ (slots p d₀ A' + _)]
  apply Nat.mul_le_mul_right
  exact SmallComms.bound_range_fixed (G := fun t : T => G (j t))
    (f := fun t => f (j t)) (x := fun t => x (j t))
    (a := fun t => A (j t)) (c := fun t => c (j t)) Y (fun t => N (j t))
    (fun t => hn (j t)) hw hy hp h₀ (fun t => ha (j t)) (fun t => hN (j t))
    A' (fun t => hA' (j t)) (fun k hk => ⟨v k, fun t => t.property k hk⟩)

#print axioms joint
#print axioms arrays
end Porc.SmallArrays
