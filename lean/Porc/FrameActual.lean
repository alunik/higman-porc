import Porc.FrameBase

/-!
Actual marked p-groups give frames in the final counting step of DirectTail.
The Frattini coordinates and the common transversal are arbitrary, so the
same construction works on each isomorphism class of the named inner law.
-/
set_option autoImplicit false
noncomputable section

namespace Porc.FrameActual
open Defect Reconstruct Automorphism Multiplicative
open scoped commutatorElement

variable {p d c v : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {W : Type*} [Group W]

def quotientCoords (hG : IsPGroup p G) (hd : Nat.card (G ⧸ frattini G) = p^d) :
    G ⧸ frattini G ≃* Multiplicative (Vec p d) := by
  have h := quotientCoordinates hG
  rw [hd,Nat.log_pow (Fact.out : p.Prime).one_lt] at h
  exact h

def centralCoords (hc : Nat.card (centralDerived p G) = p^c) :
    Multiplicative (Vec p c) ≃* centralDerived p G := by
  have h := centralCoordinates p G
  rw [hc,Nat.log_pow (Fact.out : p.Prime).one_lt] at h
  exact h

private theorem generate_basis (b : Module.Basis (Fin d) (ZMod p) (Vec p d))
    (y : Fin d → Multiplicative (Vec p d)) (hy : ∀ i, (y i).toAdd = b i) :
    Subgroup.closure (Set.range y) = ⊤ := by
  let _ : Module (ZMod p) (Additive (Multiplicative (Vec p d))) :=
    inferInstanceAs (Module (ZMod p) (Vec p d))
  apply (Denominator.generators_span_iff p y).mpr
  change Submodule.span (ZMod p) (Set.range (fun i => (y i).toAdd)) = ⊤
  rw [show (fun i => (y i).toAdd) = ⇑b from funext hy]
  exact b.span_eq

private theorem lifts (q : G ⧸ frattini G ≃* Multiplicative (Vec p d))
    (b : Module.Basis (Fin d) (ZMod p) (Vec p d)) :
    ∃ x : Fin d → G, (∀ i, (projection q (x i)).toAdd = b i) ∧
      Subgroup.closure (Set.range x) = ⊤ ∧
      Function.Surjective (word (m := fun _ => p) (projection q ∘ x)) := by
  have hq : Function.Surjective (projection q) :=
    q.surjective.comp (QuotientGroup.mk'_surjective _)
  choose x hx using fun i => hq (ofAdd (b i))
  have he (i : Fin d) : (projection q (x i)).toAdd = b i := by rw [hx]; rfl
  have hg := generate_basis b (projection q ∘ x) he
  refine ⟨x,he,?_,?_⟩
  · apply frattini_nongenerating
    rw [← projection_ker q, ← Subgroup.comap_map_eq, MonoidHom.map_closure,
      ← Set.range_comp, hg, Subgroup.comap_top]
  · have ht : Triangular ⊥ (projection q ∘ x) (fun _ => p) := by
      have hc (a b : Multiplicative (Vec p d)) : ⁅a,b⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)
      refine ⟨fun _ => (Fact.out : p.Prime).pos, ?_, ?_, ?_⟩
      · intro i
        have hp (a : Multiplicative (Vec p d)) : a ^ p = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, toAdd_one]
        rw [hp]
        exact Subgroup.one_mem _
      · intro i u _
        rw [hc]
        exact Subgroup.one_mem _
      · intro i j _
        rw [hc]
        exact Subgroup.one_mem _
    exact ht.word_surjective hg

private def embed (e : W ≃* frattini G) : W →* G :=
  (frattini G).subtype.comp e.toMonoidHom

omit [Finite G] in
private theorem mem_embed (e : W ≃* frattini G) {x : G} (hx : x ∈ frattini G) :
    ∃ w, embed e w = x :=
  ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

omit [Finite G] in
private theorem words (e : W ≃* frattini G)
    (q : G ⧸ frattini G ≃* Multiplicative (Vec p d))
    (x : Fin d → G)
    (hs : Function.Surjective (word (m := fun _ => p) (projection q ∘ x))) (y : G) :
    ∃ (a : Digits (fun _ : Fin d => p)) (z : W), y = word x a * embed e z := by
  obtain ⟨a,ha⟩ := hs (projection q y)
  have hk : (word x a)⁻¹ * y ∈ frattini G := by
    rw [← projection_ker q,MonoidHom.mem_ker,map_mul,map_inv,map_word]
    change (word (projection q ∘ x) a)⁻¹ * projection q y = 1
    rw [ha, inv_mul_cancel]
  obtain ⟨z,hz⟩ := mem_embed e hk
  exact ⟨a,z,by rw [hz,mul_inv_cancel_left]⟩

private theorem actions (hG : IsPGroup p G) (e : W ≃* frattini G) (x : Fin d → G) :
    ∃ (a : Fin d → MulAut W) (k : Fin d → Fin d → W), ActionData (embed e) x a k := by
  let a (i : Fin d) := (e.trans (MulAut.conjNormal (H := frattini G) (x i))).trans e.symm
  have hc (i j : Fin d) : ⁅x i, x j⁆ ∈ frattini G := by
    simpa only [commutatorElement_def,mul_inv_rev,mul_assoc] using
      (Denominator.frattini_relations hG (x i) (x j)).2
  choose k hk using fun i j => mem_embed e (hc i j)
  refine ⟨a,k,Subtype.val_injective.comp e.injective,?_,hk⟩
  intro i w
  change (e (e.symm (MulAut.conjNormal (H := frattini G) (x i) (e w))) : G) =
    x i * (e w : G) * (x i)⁻¹
  rw [e.apply_symm_apply,MulAut.conjNormal_apply]

omit [Finite G] in
private theorem image_words (g : MulAut G) (e : W ≃* frattini G) (w : W) :
    ∃ z, g (embed e w) = embed e z := by
  have h : g (embed e w) ∈ frattini G :=
    Subgroup.characteristic_iff_map_le.mp frattini_characteristic g ⟨_,(e w).property,rfl⟩
  obtain ⟨z,hz⟩ := mem_embed e h
  exact ⟨z,hz.symm⟩

omit [Finite G] in
private theorem size (e : W ≃* frattini G)
    (q : G ⧸ frattini G ≃* Multiplicative (Vec p d)) :
    p ^ d * Nat.card W = Nat.card G := by
  have h : Nat.card (G ⧸ frattini G) = p ^ d := by
    rw [Nat.card_congr (q.toEquiv.trans Multiplicative.toAdd),Vec,Nat.card_fun,Nat.card_zmod,
      Nat.card_fin]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G),h,Nat.card_congr e.toEquiv]

/-- Choose arbitrary lifts of the standard basis of the Frattini quotient.
Their marked words and the subgroup records determine a frame. Only the
central differences between commutators and transversal elements remain. -/
theorem exists_frame (hG : IsPGroup p G) (g : MulAut G)
    (e : W ≃* frattini G)
    (q : G ⧸ frattini G ≃* Multiplicative (Vec p d))
    (i : Multiplicative (Vec p c) ≃* centralDerived p G)
    (incl : Multiplicative (Vec p c) →* W)
    (hincl : ∀ u, (e (incl u)).val = (i u).val)
    (T : Fin (p^v) → W) (ht : ∀ w, ∃ j u, w = T j * incl u) :
    ∃ F : Variation.Frame (ZMod p) (Vec p d) (Vec p c) W p d,
      FrameBase.Good incl T F ∧ F.P = inducedP (p := p) g q ∧ F.Q = inducedQ g i ∧
      ∃ entry, Nonempty (Variation.Realizes F g entry) := by
  let b := Pi.basisFun (ZMod p) (Fin d)
  obtain ⟨x,hx,hgen,hs⟩ := lifts q b
  obtain ⟨a,k,hdata⟩ := actions hG e x
  choose m u hu using fun j : Upper (Fin d) => ht (k j.val.1 j.val.2)
  choose pow hpow using fun j => mem_embed e (Denominator.frattini_relations hG (x j) (x j)).1
  choose mark off hmark using fun j => words e q x hs (g (x j))
  choose onW honW using image_words g e
  have hi : Function.Injective incl := by
    intro r s hrs
    apply i.injective
    apply Subtype.ext
    rw [← hincl, ← hincl, hrs]
  let F : Variation.Frame (ZMod p) (Vec p d) (Vec p c) W p d :=
    { basis := b
      P := inducedP (p := p) g q
      Q := inducedQ g i
      incl := incl
      inj := hi
      action := a
      residue := fun j => T (m j)
      power := pow
      mark := mark
      offset := off
      onW := onW }
  let entry : Upper (Fin d) → Vec p c := fun j => (u j).toAdd
  have hr : Nonempty (Variation.Realizes F g entry) := by
    refine ⟨⟨x,embed e,projection q,k,hdata,?_,?_,?_,hx,fun j => (hpow j).symm,
      hmark,honW,?_,?_,hgen,size e q⟩⟩
    · intro r s hrs
      exact hu ⟨(r,s),hrs⟩
    · intro t
      change (e (incl t)).val ∈ Subgroup.center G
      rw [hincl]
      exact (mem_centralDerived.mp (i t).property).2.1
    · intro w
      apply MonoidHom.mem_ker.mp
      rw [projection_ker]
      exact (e w).property
    · intro j
      exact (projection_P (p := p) g q (x j)).trans (congrArg (inducedP (p := p) g q) (hx j))
    · intro t
      change g (e (incl (ofAdd t))).val = (e (incl (ofAdd (inducedQ g i t)))).val
      rw [hincl,hincl]
      exact inclusion_Q g i (ofAdd t)
  exact ⟨F,⟨rfl,rfl,fun j => ⟨m j,rfl⟩,G,inferInstance,g,entry,hr⟩,rfl,rfl,entry,hr⟩

end Porc.FrameActual
#print axioms Porc.FrameActual.quotientCoords
#print axioms Porc.FrameActual.centralCoords
#print axioms Porc.FrameActual.exists_frame
