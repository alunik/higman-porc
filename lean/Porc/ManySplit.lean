import Porc.CoreFormula

/-! Existence of a reduced labelled base for the several-weight decomposition. -/

set_option autoImplicit false
noncomputable section

namespace Porc.CoreFormula
open Finset Endpoint GroupHistogram SplitWeight
open scoped Classical

variable {κ : Type} [Fintype κ] {p k B : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [Finite G]

omit [Fintype κ] [Finite G] in
private theorem residual_core {g : MulAut G} {s : Finset (ZMod p)ˣ}
    (R : Top.CentralSplit p g s) (A : Base κ p B) (e : MarkedIso R.coreAut A.g) :
    A.residual = Nat.log p (Nat.card (Top.D p g)) := by
  have h : (Top.D p R.coreAut).map R.core.subtype = Top.D p g := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (R.core_D_iff y).mp hy
    · intro hx
      let y : R.core := ⟨x, R.D_le_core hx⟩
      exact ⟨y, (R.core_D_iff y).mpr hx, rfl⟩
  change Nat.log p (Nat.card (Top.D p A.g)) = _
  rw [← Top.map_D p (f := e.val.toMonoidHom) e.val.surjective e.property,
    Subgroup.card_map_of_injective e.val.injective, ← h,
    Subgroup.card_map_of_injective R.core.subtype_injective]

omit [Finite G] in
private theorem reduced_base {g : MulAut G} (A : Base κ p B)
    (R : Top.CentralSplit p g (univ.image A.labels)) (e : MarkedIso R.coreAut A.g)
    (hout : ∀ a ∉ Set.range A.labels, shifted p A.g a = 0) : A.reduced := by
  change ∀ a, Top.Z p A.g a ≤ Top.D p A.g
  intro a x hx
  apply (Top.mem_D p A.g).mpr
  intro b
  by_cases hab : a = b
  · subst b
    by_cases ha : a ∈ Set.range A.labels
    · have ha' : a ∈ univ.image A.labels := by simpa using ha
      rw [← Top.map_Z_equiv p a e.val e.property] at hx
      rw [← Top.map_K p a (f := e.val.toMonoidHom) e.val.surjective e.property]
      exact Subgroup.map_mono (R.core_reduced a ha') hx
    · have hz : Top.e p A.g a = 0 := Nat.eq_zero_of_add_eq_zero_right (hout _ ha)
      have ht : Top.K p A.g a = ⊤ := by
        apply Subgroup.index_eq_one.mp
        rw [Subgroup.index_eq_card, Top.card_quotient_K, hz, pow_zero]
      rw [ht]
      exact Subgroup.mem_top _
  · exact Top.Z_le_K_of_ne hab hx

private theorem base_data {g : MulAut G} (A : Base κ p B) (m : κ → ℕ)
    (hl : Ordered.Matches m (shifted p g) A.labels) (hu : A.labels A.unit = 1)
    (R : Top.CentralSplit p g (univ.image A.labels)) (e : MarkedIso R.coreAut A.g) :
    A.Supported ∧ A.h ≤ m ∧ Nonempty (MarkedIso (A.padded m) g) := by
  let t := fun i => Top.e p R.summandAut (A.labels i)
  let u := action (Cocycle.blockWeights A.labels t)
  let id : MarkedIso u u := ⟨MulEquiv.refl _,fun _ => rfl⟩
  let v : MarkedIso (product A.g A.labels t) g :=
    (prodIso e.symm id).trans (splitIso R hl.1 (by intro a; simp))
  have he := shifted_of_equiv p (product A.g A.labels t) g v.val v.property
  have hout (a : (ZMod p)ˣ) (ha : a ∉ Set.range A.labels) : shifted p A.g a = 0 := by
    have h := (he a).trans (hl.2.2 a ha)
    rw [shifted, product, DirectProduct.e_prod, action, DirectProduct.e_block_other _ _ _ ha,
      add_zero] at h
    exact h
  have ht (i : κ) : A.h i + t i = m i := by
    have h := (he (A.labels i)).trans (hl.2.1 i)
    rw [shifted, product, DirectProduct.e_prod, action, DirectProduct.e_block _ hl.1] at h
    change shifted p A.g (A.labels i) + t i = m i
    rw [shifted, add_right_comm]
    exact h
  have had : A.added m = t := by
    funext i
    rw [Base.added, Pi.sub_apply, ← ht, Nat.add_sub_cancel_left]
  refine ⟨⟨hl.1,hu,hout,reduced_base A R e hout⟩, fun i => ?_, ?_⟩
  · exact (Nat.le_add_right (A.h i) (t i)).trans (ht i).le
  · rw [Base.padded, had]
    exact ⟨v⟩

/-- The size restriction is imposed only on the actual core of the splitting. -/
theorem exists_base (g : MulAut G) (l : κ → (ZMod p)ˣ) (m : κ → ℕ)
    (hg : Nat.card G = p^k) (hl : Ordered.Matches m (shifted p g) l)
    (R : Top.CentralSplit p g (univ.image l)) (hB : Nat.card R.core ≤ p^B) :
    ∃ A : Base κ p B, A.Supported ∧ A.labels = l ∧ A.h ≤ m ∧
      Nonempty (MarkedIso (A.padded m) g) ∧ A.residual = Nat.log p (Nat.card (Top.D p g)) := by
  have h1 : 1 ∈ Set.range l := by
    by_contra h
    have hz := hl.2.2 1 h
    simp [shifted] at hz
  obtain ⟨i,hi⟩ := h1
  have hd := R.core.card_subgroup_dvd_card
  rw [hg] at hd
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have hdB : d ≤ B := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    (hd.symm.le.trans hB)
  obtain ⟨b,⟨e⟩⟩ := exists_label R.coreAut hd
  let A : Base κ p B := ⟨Fact.out,⟨d,Nat.lt_succ_of_le hdB⟩,b,l,i⟩
  have v : MarkedIso R.coreAut A.g := e
  obtain ⟨hs,hm,hv⟩ := base_data A m hl hi R v
  exact ⟨A,hs,rfl,hm,hv,residual_core R A v⟩

theorem exists_base_of_le (g : MulAut G) (l : κ → (ZMod p)ˣ) (m : κ → ℕ)
    (hg : Nat.card G = p^k) (hl : Ordered.Matches m (shifted p g) l) (hk : k ≤ B) :
    ∃ A : Base κ p B, A.Supported ∧ A.labels = l ∧ A.h ≤ m ∧
      Nonempty (MarkedIso (A.padded m) g) ∧ A.residual = Nat.log p (Nat.card (Top.D p g)) := by
  obtain ⟨R⟩ := Top.CentralSplit.exists_split p g (univ.image l)
  apply exists_base g l m hg hl R
  exact (Nat.card_le_card_of_injective R.core.subtype R.core.subtype_injective).trans
    (hg.le.trans ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mpr hk))

#print axioms exists_base
#print axioms exists_base_of_le
end Porc.CoreFormula
