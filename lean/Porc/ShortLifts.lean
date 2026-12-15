import Porc.Defect

/-!
Short generator lifts for the balanced range of DirectTail §4.

The p-th power map to the abelianization takes values in the image
of the Frattini subgroup. Its kernel therefore projects onto a large
subspace of the Frattini quotient. We construct a basis in that quotient
one letter at a time, starting in the projected kernel.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.ShortLifts

variable {p n d w : ℕ} [Fact p.Prime] {G : Type*} [Group G]

omit [Fact p.Prime] in
theorem perturb_pow {x : G} (hx : x^p ∈ commutator G) (v : commutator G) :
    (v.val * x)^p ∈ commutator G := by
  let q := QuotientGroup.mk' (commutator G)
  have hv : q v.val = 1 := (QuotientGroup.eq_one_iff _).mpr v.property
  have hh : q (x^p) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  apply (QuotientGroup.eq_one_iff _).mp
  change q ((v.val * x)^p) = 1
  rw [map_pow,map_mul,hv,one_mul,← map_pow,hh]

variable [Finite G]

theorem perturb (hG : IsPGroup p G) {x : Fin d → G}
    (hx : Subgroup.closure (Set.range x) = ⊤) (v : Fin d → commutator G) :
    Subgroup.closure (Set.range (fun i => (v i).val * x i)) = ⊤ := by
  have he : QuotientGroup.mk' (frattini G) ∘ (fun i => (v i).val * x i) =
      QuotientGroup.mk' (frattini G) ∘ x := by
    funext i
    have hv : QuotientGroup.mk' (frattini G) (v i).val = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Defect.derived_le_frattini hG (v i).property)
    simp only [Function.comp_apply,map_mul,hv,one_mul]
  rw [Denominator.generators_iff,he]
  exact (Denominator.generators_iff _).mp hx

/-- The short lifts are the kernel of a homomorphism to G/G'. -/
def abPower (p : ℕ) (G : Type*) [Group G] : G →* G ⧸ commutator G := by
  let _ : IsMulCommutative (G ⧸ commutator G) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  let q := QuotientGroup.mk' (commutator G)
  exact MonoidHom.mk' (fun x => q (x^p)) (fun x y => by
    rw [map_pow,map_mul,map_pow,map_pow]
    exact (show Commute (q x) (q y) from mul_comm' (q x) (q y)).mul_pow p)

omit [Fact p.Prime] [Finite G] in
theorem mem_ker {x : G} : x ∈ (abPower p G).ker ↔ x^p ∈ commutator G :=
  QuotientGroup.eq_one_iff _

private theorem range_le (hG : IsPGroup p G) :
    (abPower p G).range ≤ (frattini G).map (QuotientGroup.mk' (commutator G)) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨x^p,(Denominator.frattini_relations hG x x).1,rfl⟩

/-- The image of the power map uses at most δ elementary coordinates. -/
theorem range_bound (hn : Nat.card G = p^n) (hw : Nat.card (commutator G) = p^w)
    (hd : Nat.card (G ⧸ frattini G) = p^d) :
    Nat.card (abPower p G).range ≤ p^(n-d-w) := by
  let f := QuotientGroup.mk' (commutator G)
  have hG := IsPGroup.of_card hn
  have hle := Defect.derived_le_frattini hG
  have hr := Subgroup.relIndex_mul_card (commutator G) (frattini G)
  rw [inf_eq_left.mpr hle,hw] at hr
  have hmap : (commutator G).relIndex (frattini G) =
      Nat.card ((frattini G).map f) := by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  rw [hmap] at hr
  apply (Subgroup.card_le_of_le (range_le hG)).trans
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp
    ((hG.to_quotient (commutator G)).to_subgroup ((frattini G).map f))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G), hd, ← hr,hm,
    ← pow_add,← pow_add] at hn
  have he := Nat.pow_right_injective (Fact.out : p.Prime).one_lt hn
  exact (show Nat.card ((frattini G).map f) = p^(n-d-w) from
    hm.trans (congrArg (p ^ ·) (show m = n-d-w by omega))).le

theorem projected_card (hn : Nat.card G = p^n) (hw : Nat.card (commutator G) = p^w)
    (hd : Nat.card (G ⧸ frattini G) = p^d) :
    p^(d-(n-d-w)) ≤ Nat.card ((abPower p G).ker.map (QuotientGroup.mk' (frattini G))) := by
  let A := (abPower p G).ker.map (QuotientGroup.mk' (frattini G))
  have hG := IsPGroup.of_card hn
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp ((hG.to_quotient (frattini G)).to_subgroup A)
  have hle : (abPower p G).ker ≤ A.comap (QuotientGroup.mk' (frattini G)) :=
    fun x hx => ⟨x,hx,rfl⟩
  have hh := Nat.mul_le_mul (Subgroup.card_le_of_le hle) (range_bound hn hw hd)
  rw [Subgroup.card_ker_mul_card_range,Reconstruct.card_lift_subgroup,hk,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G), hd,
    mul_right_comm,← pow_add] at hh
  have hk' := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    (Nat.le_of_mul_le_mul_right hh (Nat.card_pos (α := frattini G)))
  change _ ≤ Nat.card A
  rw [hk]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

section Lift

variable {V : Type*} [Group V] [Finite V] {m s : ℕ}

omit [Finite G] in
/-- One step of choosing lifts. If the old images already generate a large
enough subgroup, append the identity. Otherwise a new projected letter
increases the order by at least a factor p. -/
private theorem extend (hV : IsPGroup p V) (q : G →* V) (K : Subgroup G)
    (x : Fin m → G) (hx : p^m ≤ Nat.card (Subgroup.closure (Set.range (q ∘ x))))
    (hK : p^(m+1) ≤ Nat.card (K.map q)) :
    ∃ z ∈ K, p^(m+1) ≤ Nat.card (Subgroup.closure
      (Set.range (q ∘ (Fin.snoc x z : Fin (m+1) → G)))) := by
  let A := Subgroup.closure (Set.range (q ∘ x))
  let B (z : G) := Subgroup.closure (Set.range (q ∘ (Fin.snoc x z : Fin (m+1) → G)))
  have hle (z : G) : A ≤ B z := by
    apply Subgroup.closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by simp only [Function.comp_apply,Fin.snoc_castSucc]⟩
  by_cases h : K.map q ≤ A
  · exact ⟨1,K.one_mem,hK.trans (Subgroup.card_le_of_le (h.trans (hle 1)))⟩
  obtain ⟨_,⟨z,hz,rfl⟩,ha⟩ := Set.not_subset.mp
    (show ¬ (K.map q : Set V) ⊆ A from h)
  have hb : q z ∈ B z := Subgroup.subset_closure (show q z ∈
      Set.range (q ∘ (Fin.snoc x z : Fin (m+1) → G)) from
    ⟨Fin.last m,by simp only [Function.comp_apply,Fin.snoc_last]⟩)
  have hlt : A < B z := lt_of_le_of_ne (hle z) (fun h' => ha (h' ▸ hb))
  have h₁ : p^m < Nat.card (B z) := hx.trans_lt (Subgroup.card_lt_of_lt hlt)
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp (hV.to_subgroup (B z))
  rw [hr] at h₁
  have hmr : m < r := Nat.lt_of_not_ge fun h' =>
    h₁.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h')
  exact ⟨z,hz,(Nat.pow_le_pow_right (Fact.out : p.Prime).pos hmr).trans_eq hr.symm⟩

omit [Finite G] in
/-- Select a generating tuple of length d for a quotient of order p^d.
The first s letters may be lifted within K whenever its image has order
at least p^s. -/
theorem ordered_lifts (hV : IsPGroup p V) (q : G →* V) (hq : Function.Surjective q)
    (hd : Nat.card V = p^d) (K : Subgroup G) (hK : p^s ≤ Nat.card (K.map q)) :
    ∃ x : Fin d → G, Subgroup.closure (Set.range (q ∘ x)) = ⊤ ∧
      ∀ i, i.val < s → x i ∈ K := by
  have hstep (m : ℕ) (hm : m ≤ d) :
      ∃ x : Fin m → G, p^m ≤ Nat.card (Subgroup.closure (Set.range (q ∘ x))) ∧
        ∀ i, i.val < s → x i ∈ K := by
    induction m with
    | zero =>
      refine ⟨Fin.elim0,?_,fun i => Fin.elim0 i⟩
      rw [pow_zero]
      exact Nat.card_pos
    | succ m ih =>
      obtain ⟨x,hx,hmem⟩ := ih (by omega)
      let H := if m < s then K else (⊤ : Subgroup G)
      have hh : p^(m+1) ≤ Nat.card (H.map q) := by
        unfold H
        split
        · exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : m+1 ≤ s)).trans hK
        · rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hq,Subgroup.card_top,hd]
          exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm
      obtain ⟨z,hz,hc⟩ := extend hV q H x hx hh
      refine ⟨Fin.snoc x z,hc,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        have hs : m < s := hi
        rw [Fin.snoc_last]
        simpa only [H,ite_eq_left hs] using hz
      · intro hj
        rw [Fin.snoc_castSucc]
        exact hmem j hj
  obtain ⟨x,hx,hs⟩ := hstep d le_rfl
  refine ⟨x,?_,hs⟩
  by_contra hh
  have ht := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hh)
  rw [Subgroup.card_top,hd] at ht
  exact ht.not_ge hx

end Lift

theorem exists_short (hn : Nat.card G = p^n) (hw : Nat.card (commutator G) = p^w)
    (hd : Nat.card (G ⧸ frattini G) = p^d) :
    ∃ x : Fin d → G, Subgroup.closure (Set.range x) = ⊤ ∧
      ∀ i : Fin d, i.val < d-(n-d-w) → (x i)^p ∈ commutator G := by
  have hG := IsPGroup.of_card hn
  obtain ⟨x,hx,hs⟩ := ordered_lifts (hG.to_quotient (frattini G)) (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _) hd (abPower p G).ker (projected_card hn hw hd)
  exact ⟨x,(Denominator.generators_iff x).mpr hx,fun i hi => mem_ker.mp (hs i hi)⟩

end Porc.ShortLifts
#print axioms Porc.ShortLifts.perturb
#print axioms Porc.ShortLifts.perturb_pow
#print axioms Porc.ShortLifts.projected_card
#print axioms Porc.ShortLifts.ordered_lifts
#print axioms Porc.ShortLifts.exists_short
