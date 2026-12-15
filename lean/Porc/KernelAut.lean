import Porc.Kernel

/-!
The centralizer of the action on a diagonal kernel is the product of
the general linear groups on the distinct weight blocks.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Endpoint

open Cocycle
open scoped Classical

/-- The kernel endpoint may change by any additive automorphism commuting
with its prescribed action. -/
abbrev KernelAut {A : Type*} [AddCommGroup A] (a : AddAut A) :=
  ↥(Subgroup.centralizer ({Multiplicative.ofAdd a} : Set (Multiplicative (AddAut A))))

variable {Ω : Type*} {p : ℕ} [Fact p.Prime] {w : Ω → (ZMod p)ˣ} {m : Ω → ℕ}

private abbrev V (p : ℕ) (m : Ω → ℕ) := (Σ j, Fin (m j)) → ZMod p
private abbrev Block (p : ℕ) (m : Ω → ℕ) (i : Ω) := Fin (m i) → ZMod p

private def part (i : Ω) (v : V p m) : Block p m i := fun t => v ⟨i,t⟩

private def put (i : Ω) (x : Block p m i) : V p m :=
  fun z => Pi.single (M := Block p m) i x z.1 z.2

private theorem part_put (i : Ω) (x : Block p m i) : part i (put i x) = x := by
  funext t
  simp only [part, put, Pi.single_eq_same]

private theorem part_add (i : Ω) (u v : V p m) :
    part i (u + v) = part i u + part i v := rfl

private theorem part_smul (i : Ω) (r : ZMod p) (v : V p m) :
    part i (r • v) = r • part i v := rfl

private def assemble (w : Ω → (ZMod p)ˣ)
    (f : ∀ i, Block p m i ≃ₗ[ZMod p] Block p m i) :
    KernelAut (diagonal (blockWeights w m)) := by
  let e : AddAut (V p m) := {
    toFun := fun v z => f z.1 (part z.1 v) z.2
    invFun := fun v z => (f z.1).symm (part z.1 v) z.2
    left_inv := fun v => funext fun z =>
      congrFun ((f z.1).symm_apply_apply (part z.1 v)) z.2
    right_inv := fun v => funext fun z =>
      congrFun ((f z.1).apply_symm_apply (part z.1 v)) z.2
    map_add' := fun u v => funext fun z =>
      congrFun (map_add (f z.1) (part z.1 u) (part z.1 v)) z.2
  }
  refine ⟨.ofAdd e, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro v
  funext z
  exact congrFun (map_smul (f z.1) (w z.1 : ZMod p) (part z.1 v)) z.2

variable [Fintype Ω]

/-- Every output coordinate is an equivariant functional. Its support is
in the input block of the same weight. -/
private theorem part_congr (hw : Function.Injective w)
    (e : KernelAut (diagonal (blockWeights w m))) (i : Ω) (u v : V p m)
    (h : part i u = part i v) : part i (e.val.toAdd u) = part i (e.val.toAdd v) := by
  funext t
  let l : V p m →+ ZMod p := {
    toFun x := e.val.toAdd x ⟨i,t⟩
    map_zero' := congrFun (map_zero e.val.toAdd) ⟨i,t⟩
    map_add' x y := congrFun (map_add e.val.toAdd x y) ⟨i,t⟩ }
  have hl (x : V p m) : l (diagonal (blockWeights w m) x) = scalar (w i) (l x) :=
    congrFun (DFunLike.congr_fun (congrArg Multiplicative.toAdd
      (Subgroup.mem_centralizer_singleton_iff.mp e.property)) x) ⟨i,t⟩
  obtain ⟨r,hr⟩ := exists_weightFunctional (w i) l hl
  change l u = l v
  rw [← hr]
  change ∑ j, r j * u j.val = ∑ j, r j * v j.val
  apply Finset.sum_congr rfl
  rintro ⟨⟨j,s⟩,hj⟩ _
  obtain rfl : j = i := hw hj
  exact congrArg (r _ * ·) (congrFun h s)

private def cut (e : KernelAut (diagonal (blockWeights w m))) (i : Ω)
    (x : Block p m i) : Block p m i := part i (e.val.toAdd (put i x))

private theorem cut_apply (hw : Function.Injective w)
    (e : KernelAut (diagonal (blockWeights w m))) (i : Ω) (v : V p m) :
    cut e i (part i v) = part i (e.val.toAdd v) :=
  part_congr hw e i _ _ (part_put i _)

private def cutEquiv (hw : Function.Injective w)
    (e : KernelAut (diagonal (blockWeights w m))) (i : Ω) :
    Block p m i ≃ₗ[ZMod p] Block p m i where
  toFun := cut e i
  invFun := cut e⁻¹ i
  left_inv x := by
    change cut e⁻¹ i (part i (e.val.toAdd (put i x))) = x
    rw [cut_apply hw]
    change part i (e.val.toAdd.symm (e.val.toAdd (put i x))) = x
    rw [AddEquiv.symm_apply_apply, part_put]
  right_inv x := by
    change cut e i (part i (e.val.toAdd.symm (put i x))) = x
    rw [cut_apply hw, AddEquiv.apply_symm_apply, part_put]
  map_add' x y := by
    have h := cut_apply hw e i (put i x + put i y)
    rw [part_add, part_put, part_put, map_add, part_add] at h
    exact h
  map_smul' r x := by
    have h := cut_apply hw e i (r • put i x)
    rw [part_smul, part_put, ZMod.map_smul, part_smul] at h
    exact h

/-- Restriction to the distinct weight spaces is a group isomorphism. -/
def kernelAutBlocks (hw : Function.Injective w) (m : Ω → ℕ) :
    KernelAut (diagonal (blockWeights w m)) ≃*
      (∀ i, (Fin (m i) → ZMod p) ≃ₗ[ZMod p] (Fin (m i) → ZMod p)) where
  toFun := cutEquiv hw
  invFun := assemble w
  left_inv e := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro v
    funext z
    exact congrFun (cut_apply hw e z.1 v) z.2
  right_inv f := by
    funext i
    apply LinearEquiv.ext
    intro x
    change f i (part i (put i x)) = f i x
    rw [part_put]
  map_mul' e f := by
    funext i
    apply LinearEquiv.ext
    intro x
    exact (cut_apply hw e i (f.val.toAdd (put i x))).symm

/-- Matrix coordinates for the kernel endpoint changes. -/
def kernelAutEquiv (hw : Function.Injective w) (m : Ω → ℕ) :
    KernelAut (diagonal (blockWeights w m)) ≃*
      (∀ i, Matrix.GeneralLinearGroup (Fin (m i)) (ZMod p)) :=
  (kernelAutBlocks hw m).trans <| MulEquiv.piCongrRight fun i =>
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin (m i) → ZMod p))).symm

theorem card_kernelAut (hw : Function.Injective w) (m : Ω → ℕ) :
    Nat.card (KernelAut (diagonal (blockWeights w m))) =
      Nat.card (∀ i, Matrix.GeneralLinearGroup (Fin (m i)) (ZMod p)) :=
  Nat.card_congr (kernelAutEquiv hw m).toEquiv

#print axioms Porc.Endpoint.kernelAutEquiv
#print axioms Porc.Endpoint.card_kernelAut

end Porc.Endpoint
