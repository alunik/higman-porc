import Porc.FreeFrame
import Porc.LiftCriterion

/-! Identification of occupied placement fibers with marked quotients.
The marked kernel is the selected subspace family, which can be strictly
smaller than the full intrinsic central subgroup. -/

set_option autoImplicit false
noncomputable section
namespace Porc.FreeFrame
open Cocycle ExactMass Endpoint LiftCriterion Multiplicative

variable {p : ℕ} [Fact p.Prime] {G L : Type*} [Group G] [Group L]
  {ι : Type*} [Fintype ι] {g : MulAut G} {w : ι → (ZMod p)ˣ}
  {y : ι → ℕ} {h : MulAut L}
  (Y : ∀ i, Submodule (ZMod p) (Central p h (w i)))

private theorem assemble_action (u : ∀ i, Multiplicative (Y i)) :
    h (assemble h w Y u) = assemble h w Y (fun i => u i ^ (w i : ZMod p).val) := by
  classical
  let a : (∀ i, Multiplicative (Y i)) →* (∀ i, Multiplicative (Y i)) := {
    toFun v i := v i ^ (w i : ZMod p).val
    map_one' := funext fun i => one_pow _
    map_mul' v t := funext fun i => mul_pow (v i) (t i) _ }
  have he : h.toMonoidHom.comp (assemble h w Y) = (assemble h w Y).comp a := by
    apply MonoidHom.pi_ext
    intro i v
    have ha : a (Pi.mulSingle i v) = Pi.mulSingle i (v ^ (w i : ZMod p).val) := by
      funext j
      change (Pi.mulSingle i v : ∀ k, Multiplicative (Y k)) j ^ (w j : ZMod p).val = _
      by_cases hj : j = i
      · subst j
        rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hj,Pi.mulSingle_eq_of_ne hj,one_pow]
    change h (assemble h w Y (Pi.mulSingle i v)) = assemble h w Y (a (Pi.mulSingle i v))
    rw [ha]
    unfold assemble
    rw [MonoidHom.noncommPiCoprod_mulSingle,MonoidHom.noncommPiCoprod_mulSingle,
      single_action,map_pow]
  exact DFunLike.congr_fun he u

variable [Finite L]

private def slices (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i) (i : ι) :
    (Fin (y i) → ZMod p) ≃ₗ[ZMod p] Y i :=
  (Module.finBasisOfFinrankEq (ZMod p) (Y i) (hy i)).equivFun.symm

private def splitBlocks (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i) :
    Multiplicative ((Σ i, Fin (y i)) → ZMod p) ≃* (∀ i, Multiplicative (Y i)) where
  toFun u i := ofAdd (slices Y hy i fun j => u.toAdd ⟨i,j⟩)
  invFun v := ofAdd (fun a => (slices Y hy a.1).symm (v a.1).toAdd a.2)
  left_inv u := by
    apply toAdd.injective
    funext a
    obtain ⟨i,j⟩ := a
    exact congrFun ((slices Y hy i).symm_apply_apply (fun k => u.toAdd ⟨i,k⟩)) j
  right_inv v := by
    funext i
    apply toAdd.injective
    exact (slices Y hy i).apply_symm_apply (v i).toAdd
  map_mul' u v := by
    funext i
    apply toAdd.injective
    exact map_add (slices Y hy i) (fun j => u.toAdd ⟨i,j⟩) (fun j => v.toAdd ⟨i,j⟩)

private theorem split_action (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i)
    (u : (Σ i, Fin (y i)) → ZMod p) :
    h (assemble h w Y (splitBlocks Y hy (ofAdd u))) =
      assemble h w Y (splitBlocks Y hy (ofAdd (diagonal (blockWeights w y) u))) := by
  rw [assemble_action]
  apply congrArg
  funext i
  have he : (fun j => diagonal (blockWeights w y) u ⟨i,j⟩) =
      (w i : ZMod p).val • (fun j => u ⟨i,j⟩) := by
    funext j
    simp [nsmul_eq_mul,blockWeights]
  change ofAdd (slices Y hy i (fun j => u ⟨i,j⟩)) ^ (w i : ZMod p).val =
    ofAdd (slices Y hy i (fun j => diagonal (blockWeights w y) u ⟨i,j⟩))
  rw [he,map_nsmul,ofAdd_nsmul]

variable [hw : Fact (Function.Injective w)]

private def selectedSeq (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i)
    (e : MarkedIso g (quotientAction h w Y)) :
    GroupExtension (Multiplicative ((Σ i, Fin (y i)) → ZMod p)) L G where
  inl := (assemble h w Y).comp (splitBlocks Y hy).toMonoidHom
  rightHom := e.val.symm.toMonoidHom.comp (QuotientGroup.mk' (joint h w Y))
  inl_injective := (assemble_injective h w Y hw.out).comp (splitBlocks Y hy).injective
  rightHom_surjective := e.val.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  range_inl_eq_ker_rightHom := by
    ext z
    rw [MonoidHom.mem_range,MonoidHom.mem_ker]
    change (∃ u, assemble h w Y (splitBlocks Y hy u) = z) ↔
      e.val.symm (QuotientGroup.mk' (joint h w Y) z) = 1
    rw [map_eq_one_iff _ e.val.symm.injective,← MonoidHom.mem_ker,
      QuotientGroup.ker_mk',← assemble_range]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(splitBlocks Y hy).symm u, by rw [MulEquiv.apply_symm_apply]⟩

private theorem quotient_of_place (u : Place g w y h (joint h w Y)) :
    Nonempty (MarkedIso g (quotientAction h w Y)) := by
  obtain ⟨x,e,he⟩ := u
  let S := transportSeq (model x) e.val
  have hk : S.rightHom.ker = joint h w Y := by
    rw [← he]
    ext z
    rw [Subgroup.mem_map_equiv]
    rfl
  let E := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective)
  suffices a : ∀ z, E (quotientAction h w Y z) = g (E z) from
    ⟨MarkedIso.symm (g := quotientAction h w Y) (b := g) ⟨E,a⟩⟩
  intro z
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (joint h w Y) z
  change S.rightHom (h t) = g (S.rightHom t)
  exact congrArg (model x).proj (e.symm.property t)

private theorem place_of_quotient (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i)
    (e : MarkedIso g (quotientAction h w Y)) : Nonempty (Place g w y h (joint h w Y)) := by
  let S := selectedSeq Y hy e
  have hk : S.rightHom.ker = joint h w Y := by
    ext t
    change e.val.symm (QuotientGroup.mk' (joint h w Y) t) = 1 ↔ _
    rw [map_eq_one_iff _ e.val.symm.injective,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  have hc : S.inl.range ≤ Subgroup.center L := by
    rw [S.range_inl_eq_ker_rightHom,hk]
    exact joint_le_center h w Y
  obtain ⟨c,u,hu,_,ha⟩ := Cocycle.exists_pair S g (diagonal (blockWeights w y)) h
    (fun t v => (Subgroup.mem_center_iff.mp (hc ⟨t,rfl⟩) v).symm)
    (split_action Y hy) (fun v => e.symm.property (QuotientGroup.mk' (joint h w Y) v))
  let U : MarkedIso c.lift h := ⟨u,ha⟩
  have hd : c.proj.ker ≤ Top.D p c.lift := by
    intro t ht
    have hu' : u t ∈ joint h w Y := by
      rw [← hk,MonoidHom.mem_ker,hu]
      exact ht
    exact Top.map_D_le p (f := u.symm.toMonoidHom) (g := h) (g' := c.lift)
      U.symm.property ⟨u t,joint_le_D h w Y hu',u.symm_apply_apply t⟩
  let x := blockData hw.out c hd
  obtain ⟨a⟩ := (blockData_eq_iff_iso hw.out (model x) c (model_ker_le_D x) hd).mp
    (model_class x).symm
  let A : MarkedIso (model x).lift c.lift := ⟨a.val,a.property.2.2⟩
  let E := A.trans U
  refine ⟨x,E,?_⟩
  ext z
  obtain ⟨t,rfl⟩ := E.val.surjective z
  rw [Subgroup.mem_map_equiv,E.val.symm_apply_apply,← hk,MonoidHom.mem_ker]
  change t.base = 1 ↔ S.rightHom (u (a.val t)) = 1
  rw [hu,a.property.1]

/-- The placement fiber for the chosen family is occupied exactly when
its marked quotient is isomorphic to the specified base. -/
theorem place_iff (hy : ∀ i, Module.finrank (ZMod p) (Y i) = y i) :
    Nonempty (Place g w y h (joint h w Y)) ↔ Nonempty (MarkedIso g (quotientAction h w Y)) :=
  ⟨fun ⟨u⟩ => quotient_of_place Y u,fun ⟨e⟩ => place_of_quotient Y hy e⟩

#print axioms place_iff
end Porc.FreeFrame
