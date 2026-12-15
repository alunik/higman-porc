import Porc.OneFiber
import Porc.Inflation

/-! Transport of the scalar lifting tests and of the one-output mass. -/
set_option autoImplicit false
noncomputable section
namespace Porc.OneFiber
open Module Finset GroupHistogram ExactMass Endpoint Cocycle
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G L : Type} [Group G] [Group L]
  {g : MulAut G} {h : MulAut L}

private def centralMap (e : MarkedIso g h) (b : (ZMod p)ˣ) :
    Central p g b →ₗ[ZMod p] Central p h b :=
  (AddMonoidHom.mk' (fun y : Central p g b =>
    (Additive.ofMul (⟨e.val (elt y), by
      rw [← Top.map_C_equiv (g := g) (g' := h) b e.val e.property]
      exact ⟨_,elt_mem y,rfl⟩⟩ : ↥(Top.C p h b)) : Central p h b))
    (fun x y => congrArg Additive.ofMul (Subtype.ext (map_mul e.val (elt x) (elt y))))).toZModLinearMap p

def centralEquiv (e : MarkedIso g h) (b : (ZMod p)ˣ) :
    Central p g b ≃ₗ[ZMod p] Central p h b where
  toLinearMap := centralMap e b
  invFun := centralMap e.symm b
  left_inv y := congrArg Additive.ofMul (Subtype.ext (e.val.symm_apply_apply (elt y)))
  right_inv y := congrArg Additive.ofMul (Subtype.ext (e.val.apply_symm_apply (elt y)))

private theorem pull_twice (e : MarkedIso g h) (b : (ZMod p)ˣ) (u : H g b) :
    inflateH e.val.toMonoidHom b e.property
      (inflateH e.symm.val.toMonoidHom b e.symm.property u) = u := by
  obtain ⟨v,rfl⟩ := (LinearMap.range (changes g b)).mkQ_surjective u
  apply congrArg (LinearMap.range (changes g b)).mkQ
    (show inflateMarked e.val.toMonoidHom b e.property
      (inflateMarked e.symm.val.toMonoidHom b e.symm.property v) = v from ?_)
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · funext x y
    change v.val.1.val (e.val.symm (e.val x)) (e.val.symm (e.val y)) = _
    rw [e.val.symm_apply_apply, e.val.symm_apply_apply]
  · funext x
    change v.val.2.val (e.val.symm (e.val x)) = _
    rw [e.val.symm_apply_apply]

def pullEquiv (e : MarkedIso g h) (b : (ZMod p)ˣ) : H h b ≃ₗ[ZMod p] H g b where
  toLinearMap := inflateH e.val.toMonoidHom b e.property
  invFun := inflateH e.symm.val.toMonoidHom b e.symm.property
  left_inv := pull_twice e.symm b
  right_inv := pull_twice e b

private theorem lift_criterion {b : (ZMod p)ˣ} (v : Marked g b) (y : Central p g b) :
    (LinearMap.range (changes g b)).mkQ v ∈ scalarTest g b y ↔
      (∀ z, v.val.1.val (elt y) z = v.val.1.val z (elt y)) ∧
      (markedEquiv g b v).powerTerm (elt y) p = 0 ∧
      (b = b → v.val.2.val (elt y) = (markedEquiv g b v).powerTerm (elt y) (b : ZMod p).val) := by
  let d := markedEquiv g b v
  have hm : classOf d = (LinearMap.range (changes g b)).mkQ v := by
    rw [classOf, show d = markedEquiv g b v by rfl, Equiv.symm_apply_apply]
  have he : elt y ∈ (Top.Z p d.lift b).map d.proj ↔
      ∃ u, (⟨elt y,u⟩ : d.Total) ∈ Top.Z p d.lift b := by
    constructor
    · rintro ⟨⟨z,u⟩,hz,hzu⟩
      change z = elt y at hzu
      exact ⟨u,hzu ▸ hz⟩
    · rintro ⟨u,hu⟩
      exact ⟨⟨elt y,u⟩,hu,rfl⟩
  rw [← hm, mem_scalarTest, ExactMass.mem_image, he, lifts_weight_iff p g b b d (elt y)
    (Top.C_le_Z p g b (elt_mem y))]
  rfl

theorem scalarTest_of_equiv (e : MarkedIso g h) (b : (ZMod p)ˣ)
    (u : H h b) (y : Central p g b) :
    pullEquiv e b u ∈ scalarTest g b y ↔ u ∈ scalarTest h b (centralEquiv e b y) := by
  obtain ⟨v,rfl⟩ := (LinearMap.range (changes h b)).mkQ_surjective u
  let w := inflateMarked e.val.toMonoidHom b e.property v
  have he (n : ℕ) : (markedEquiv g b w).powerTerm (elt y) n =
      (markedEquiv h b v).powerTerm (e.val (elt y)) n := by
    unfold Pair.powerTerm
    apply sum_congr rfl
    intro i _
    change v.val.1.val (e.val (elt y ^ i)) (e.val (elt y)) = _
    rw [map_pow]
    rfl
  change (LinearMap.range (changes g b)).mkQ w ∈ _ ↔ _
  rw [lift_criterion, lift_criterion, he, he]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hz z
    obtain ⟨x,rfl⟩ := e.val.surjective z
    exact hz x
  · intro hz x
    exact hz (e.val x)

def outputEquiv (e : MarkedIso g h) (a : (ZMod p)ˣ) : Output g a ≃ Output h a :=
  (Submodule.orderIsoMapComap (centralEquiv e (a^2))).toEquiv

theorem output_finrank (e : MarkedIso g h) (a : (ZMod p)ˣ) (Y : Output g a) :
    finrank (ZMod p) Y = finrank (ZMod p) (outputEquiv e a Y) :=
  ((centralEquiv e (a^2)).submoduleMap Y).finrank_eq

theorem height_of_equiv [Finite G] [Finite L] (e : MarkedIso g h)
    (a : (ZMod p)ˣ) (Y : Output g a) :
    height g a Y = height h a (outputEquiv e a Y) := by
  let U := simultaneous g (fun _ : Unit => a^2) (fun _ => Y) ()
  let V := simultaneous h (fun _ : Unit => a^2) (fun _ => outputEquiv e a Y) ()
  let E := pullEquiv e (a^2)
  have he (v : H h (a^2)) : E v ∈ U ↔ v ∈ V := by
    simp only [U,V,simultaneous,Submodule.mem_iInf]
    constructor
    · rintro hv i ⟨y,x,hx,rfl⟩
      exact (scalarTest_of_equiv e (a^2) v x).mp (hv i ⟨x,hx⟩)
    · intro hv i x
      exact (scalarTest_of_equiv e (a^2) v x.val).mpr
        (hv i ⟨centralEquiv e (a^2) x.val, x.val, x.property, rfl⟩)
  have hm : V.map E.toLinearMap = U := by
    ext x
    obtain ⟨v,rfl⟩ := E.surjective x
    rw [he]
    constructor
    · rintro ⟨x,hx,heq⟩
      exact E.injective heq ▸ hx
    · exact fun hv => ⟨v,hv,rfl⟩
  exact (E.ofSubmodules V U hm).finrank_eq.symm

theorem rowsum_of_equiv [Finite G] [Finite L] (e : MarkedIso g h)
    (a : (ZMod p)ˣ) (js : List ℕ) (c : ℕ) :
    rowsum g a js c = rowsum h a js c := by
  have hs : shifted p g = shifted p h := funext (shifted_of_equiv p g h e.val e.property)
  have ht : Top.e p g (a^2) = Top.e p h (a^2) := Nat.add_right_cancel
    (show Top.e p g (a^2) + (if a^2 = 1 then 1 else 0) =
      Top.e p h (a^2) + (if a^2 = 1 then 1 else 0) from congrFun hs (a^2))
  have ha : Nat.card (QuotientAut g) = Nat.card (QuotientAut h) :=
    Nat.card_congr ((autEquivMarkedIso g).trans (e.conj.trans (autEquivMarkedIso h).symm))
  unfold rowsum marks
  apply Fintype.sum_equiv (outputEquiv e a)
  intro Y
  rw [hs, ht, ha, output_finrank e a Y, height_of_equiv e a Y]

#print axioms height_of_equiv
#print axioms rowsum_of_equiv
end Porc.OneFiber
