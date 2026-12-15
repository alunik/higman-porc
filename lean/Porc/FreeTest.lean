import Porc.FreeFrame
import Porc.LiftCriterion

/-! Recovering the kernel weight subspaces of a transported extension. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FreeFrame
open ExactMass Cocycle Endpoint LiftCriterion Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G L ι : Type*} [Group G] [Group L]
  {g : MulAut G} {h : MulAut L} {w : ι → (ZMod p)ˣ} {y : ι → ℕ}

/-- The part of the chosen central weight carried by a subgroup. -/
def slice (h : MulAut L) (S : Subgroup L) (b : (ZMod p)ˣ) :
    Submodule (ZMod p) (Central p h b) :=
  AddSubgroup.toZModSubmodule p ({
    carrier := {u | elt u ∈ S}
    zero_mem' := S.one_mem
    add_mem' := fun hx hy => S.mul_mem hx hy
    neg_mem' := fun hx => S.inv_mem hx
  } : AddSubgroup (Central p h b))

theorem joint_le_iff (Y : ∀ i, Submodule (ZMod p) (Central p h (w i))) (S : Subgroup L) :
    joint h w Y ≤ S ↔ ∀ i, Y i ≤ slice h S (w i) := by
  rw [joint, iSup_le_iff]
  constructor
  · intro ht i z hz
    exact ht i (show elt z ∈ (single (Y i)).range from ⟨.ofAdd ⟨z,hz⟩,rfl⟩)
  · rintro ht i _ ⟨z,rfl⟩
    exact ht i z.toAdd.property

private def extend (i : ι) (u : Fin (y i) → ZMod p) :
    (Σ j, Fin (y j)) → ZMod p := fun t =>
  Pi.single (M := fun j => Fin (y j) → ZMod p) i u t.1 t.2

private theorem extend_inj (i : ι) :
    Function.Injective (extend (p := p) (y := y) i) := by
  intro u v he
  funext k
  simpa [extend] using congrFun he ⟨i,k⟩

private theorem extend_weight (c : BlockPair g w y) (i : ι) (u : Fin (y i) → ZMod p) :
    c.incl (.ofAdd (extend (y := y) i u)) ∈ Top.Z p c.lift (w i) := by
  let v := extend (y := y) i u
  rw [Top.mem_Z]
  refine ⟨Subgroup.mem_center_iff.mpr (fun z => (c.central _ z).symm), ?_, ?_⟩
  · have hv : p • v = 0 := by funext t; simp [nsmul_eq_mul]
    rw [← map_pow, ← ofAdd_nsmul, hv, ofAdd_zero, map_one]
  · have hv : diagonal (blockWeights w y) v = (w i : ZMod p).val • v := by
      funext ⟨j,k⟩
      by_cases hj : j = i
      · subst j
        simp [blockWeights,nsmul_eq_mul]
      · simp [blockWeights,v,extend,Pi.single_eq_of_ne hj]
    rw [c.lift_incl, ← map_pow, ← ofAdd_nsmul, hv]

private theorem slice_lower [Finite L] (c : BlockPair g w y)
    (hk : c.proj.ker ≤ Top.D p c.lift) (e : MarkedIso c.lift h) (i : ι) :
    y i ≤ finrank (ZMod p) (slice h (c.proj.ker.map e.val.toMonoidHom) (w i)) := by
  let S := c.proj.ker.map e.val.toMonoidHom
  let t (u : Fin (y i) → ZMod p) := c.incl (.ofAdd (extend (y := y) i u))
  have hc (u) : e.val (t u) ∈ Top.C p h (w i) := by
    rw [← Top.map_C_equiv (g := c.lift) (g' := h) (w i) e.val e.property]
    exact ⟨t u, ⟨extend_weight c i u,hk rfl⟩,rfl⟩
  let f (u : Fin (y i) → ZMod p) : slice h S (w i) :=
    ⟨.ofMul ⟨e.val (t u),hc u⟩, show e.val (t u) ∈ S from ⟨t u,rfl,rfl⟩⟩
  have hf : Function.Injective f := by
    intro u v huv
    have he : e.val (t u) = e.val (t v) :=
      congrArg (fun z : slice h S (w i) => elt z.val) huv
    exact extend_inj i (congrArg (fun z : c.Total => z.fiber) (e.val.injective he))
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := ↥(slice h S (w i))), Nat.card_zmod] at hb
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hb

variable [Finite L] [Fintype ι] [hw : Fact (Function.Injective w)]

theorem unique_test_block (c : BlockPair g w y) (hk : c.proj.ker ≤ Top.D p c.lift)
    (e : MarkedIso c.lift h) :
    ∃! Y : ∀ i, Submodule (ZMod p) (Central p h (w i)),
      (∀ i, finrank (ZMod p) (Y i) = y i) ∧
        c.proj.ker.map e.val.toMonoidHom = joint h w Y := by
  let S := c.proj.ker.map e.val.toMonoidHom
  let Y := fun i => slice h S (w i)
  have hS : Nat.card S = p ^ (∑ i, y i) := by
    have he : Multiplicative ((Σ i, Fin (y i)) → ZMod p) ≃ c.proj.ker :=
      (Equiv.ofInjective c.incl c.seq.inl_injective).trans
        (MulEquiv.subgroupCongr c.seq.range_inl_eq_ker_rightHom).toEquiv
    unfold S
    rw [Subgroup.card_map_of_injective e.val.injective,
      ← Nat.card_congr he, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_zmod, Nat.card_sigma]
    simp
  have hle : joint h w Y ≤ S := (joint_le_iff Y S).mpr (fun _ => le_rfl)
  have hlow (i) : y i ≤ finrank (ZMod p) (Y i) := slice_lower c hk e i
  have heq : (∑ i, y i) = ∑ i, finrank (ZMod p) (Y i) := by
    refine le_antisymm (Finset.sum_le_sum fun i _ => hlow i) ?_
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← card_joint h w Y hw.out, ← hS]
    exact Subgroup.card_le_of_le hle
  have hr (i) : finrank (ZMod p) (Y i) = y i :=
    ((Finset.sum_eq_sum_iff_of_le (fun j _ => hlow j)).mp heq i (Finset.mem_univ i)).symm
  refine ⟨Y, ⟨hr,?_⟩,?_⟩
  · exact (Subgroup.eq_of_le_of_card_ge hle (by rw [card_joint h w Y hw.out,hS,heq])).symm
  · rintro W ⟨hW,hj⟩
    funext i
    exact Submodule.eq_of_le_of_finrank_eq ((joint_le_iff W S).mp hj.ge i)
      ((hW i).trans (hr i).symm)

theorem unique_test (x : Data g w y) (e : MarkedIso (model x).lift h) :
    ∃! Y : ∀ i, Submodule (ZMod p) (Central p h (w i)),
      (∀ i, finrank (ZMod p) (Y i) = y i) ∧
        (model x).proj.ker.map e.val.toMonoidHom = joint h w Y :=
  unique_test_block (model x) (model_ker_le_D x) e

#print axioms unique_test
end Porc.FreeFrame
