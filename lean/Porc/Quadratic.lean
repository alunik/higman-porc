import Porc.Probe

/-!
# The quadratic eigenspaces of the incidence model

Restrict the commutator against the i-th middle generator to the kernel of
β i. Every linear form on this kernel is realized by a bilinear cocycle.
When the restriction vanishes, the lifted commutators descend along the
surjections β k and provide a section on all central coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Quadratic
open Cocycle Model Module Probe
open scoped commutatorElement

structure Separated {ι K : Type*} [Field K] (x : Kˣ) (y : ι → Kˣ) (γ : Kˣ) (i : ι) : Prop where
  noX : x ≠ γ
  noY : ∀ k, y k ≠ γ
  noXX : x * x ≠ γ
  noYY : ∀ k l, y k * y l ≠ γ
  noZX : ∀ k, x * y k * x ≠ γ
  noZY : ∀ k l, x * y k * y l ≠ γ
  noZZ : ∀ k l, x * y k * (x * y l) ≠ γ
  onlyXY : ∀ k, x * y k = γ → k = i

section Weights
open Porc.Weights
variable {ι K : Type*} [Field K] {A : Slot (Option ι) → Kˣ}

theorem separated_of_table (h : ExactTable A) (h1 : A base = 1) (i : ι) :
    Separated (A (letter none)) (fun k => A (letter (some k)))
      (A (letter none) * A (letter (some i))) i := by
  have hz (k : ι) : A (Kind.z k).slot = A (letter none) * A (letter (some k)) :=
    h.central_label h1 k
  rw [← hz]
  constructor
  · intro e
    cases h.kind_injective (a₁ := .x) (a₂ := .z i) e
  · intro k e
    cases h.kind_injective (a₁ := .y k) (a₂ := .z i) e
  · intro e
    cases (h.bracket_iff h1 .x .x (.z i)).mp e
  · intro k l e
    cases (h.bracket_iff h1 (.y k) (.y l) (.z i)).mp e
  · intro k e
    rw [← hz k] at e
    cases (h.bracket_iff h1 (.z k) .x (.z i)).mp e
  · intro k l e
    rw [← hz k] at e
    cases (h.bracket_iff h1 (.z k) (.y l) (.z i)).mp e
  · intro k l e
    rw [← hz k, ← hz l] at e
    cases (h.bracket_iff h1 (.z k) (.z l) (.z i)).mp e
  · intro k e
    cases (h.bracket_iff h1 .x (.y k) (.z i)).mp e
    rfl

end Weights

section Construction
variable {ι K X : Type*} {D : ι → Type*} [Field K] [AddCommGroup X] [Module K X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    (β : ∀ i, X →ₗ[K] D i) (i : ι)

abbrev Rel := LinearMap.ker (β i)

/-- Extend functionals from the relations by a fixed projection. -/
def retr : X →ₗ[K] Rel β i :=
  ((Rel β i).subtype.exists_leftInverse_of_injective (Rel β i).ker_subtype).choose

theorem retr_eq (r : Rel β i) : retr β i r.val = r :=
  LinearMap.ext_iff.mp
    ((Rel β i).subtype.exists_leftInverse_of_injective (Rel β i).ker_subtype).choose_spec r

def formula (f : Dual K (Rel β i)) (a b : Model β) : K :=
  f (retr β i a.r) * b.y i

theorem formula_cocycle (f : Dual K (Rel β i)) (a b c : Model β) :
    formula β i f a b + formula β i f (a*b) c =
      formula β i f b c + formula β i f a (b*c) := by
  simp only [formula, mul_r, mul_y, map_add]
  ring

variable (x : Kˣ) (y : ι → Kˣ)

theorem formula_weight (f : Dual K (Rel β i)) (a b : Model β) :
    formula β i f (diag β x y a) (diag β x y b) =
      ((x * y i : Kˣ) : K) * formula β i f a b := by
  simp only [formula, diag_r, diag_y, map_smul, smul_eq_mul, Units.val_mul]
  ring

def ordinaryMap : Dual K (Rel β i) →ₗ[K] Z K (Model β) where
  toFun f := ⟨formula β i f, by
    refine ⟨fun a => ?_, fun a => ?_, formula_cocycle β i f⟩ <;> simp [formula]⟩
  map_add' f g := by
    apply Subtype.ext
    funext a b
    change formula β i (f+g) a b = formula β i f a b + formula β i g a b
    simp [formula, add_mul]
  map_smul' c f := by
    apply Subtype.ext
    funext a b
    change formula β i (c • f) a b = c * formula β i f a b
    simp [formula, mul_assoc]

def encode : Dual K (Rel β i) →ₗ[K]
    LinearMap.ker (induced (diag β x y) (x * y i)) :=
  ((LinearMap.range (boundary K (Model β))).mkQ.comp (ordinaryMap β i)).codRestrict _ <| by
    intro f
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk
      (diffTwo (diag β x y) (x * y i) (ordinaryMap β i f)) = (0 : E K (Model β))
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    rw [map_zero]
    apply Subtype.ext
    funext a b
    exact (sub_eq_zero.mpr (formula_weight β i x y f a b)).symm

variable [DecidableEq ι]

theorem commute_rel (r : Rel β i) : Commute (Xelem β r.val) (Yelem β i) := by
  rw [← commutatorElement_eq_one_iff_commute, commutator_XY, LinearMap.mem_ker.mp r.property]
  simp [Zelem, show (⟨0,0,0⟩ : Model β) = 1 from rfl]

theorem eval_rel (f : Dual K (Rel β i)) (r : Rel β i) :
    formula β i f (Xelem β r.val) (Yelem β i) -
      formula β i f (Yelem β i) (Xelem β r.val) = f r := by
  simp [formula, Xelem, Yelem, retr_eq]

theorem encode_injective : Function.Injective (encode β i x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hf' : Submodule.Quotient.mk (ordinaryMap β i f) = (0 : E K (Model β)) :=
    congrArg Subtype.val hf
  rw [Submodule.Quotient.mk_eq_zero] at hf'
  obtain ⟨t,ht⟩ := hf'
  have he (a b : Model β) :
      t.val (a*b) - t.val a - t.val b = formula β i f a b :=
    congrFun (congrFun (congrArg Subtype.val ht) a) b
  ext r
  change f r = 0
  rw [← eval_rel β i f r, ← he, ← he, (commute_rel β i r).eq]
  abel

end Construction

section Descent

variable {G V W : Type*} [Group G] [AddCommGroup V] [AddCommGroup W]

/-- A function with the additive multiplication rule that kills the kernel
descends along a surjective additive map. -/
theorem descend (d : V →+ W) (hd : Function.Surjective d) (F : V → G)
    (ha : ∀ r s, F (r+s) = F r * F s) (hk : ∀ r, d r = 0 → F r = 1) :
    ∃ L : W → G, (∀ u v, L (u+v) = L u * L v) ∧ ∀ r, L (d r) = F r := by
  have hds := hd
  choose s hs using hds
  have h (r : V) : F (s (d r)) = F r := by
    have H := ha (s (d r) - r) r
    rw [sub_add_cancel, hk (s (d r) - r) (by rw [map_sub, hs, sub_self]), one_mul] at H
    exact H
  refine ⟨fun w => F (s w), ?_, h⟩
  intro u v
  obtain ⟨r,rfl⟩ := hd u
  obtain ⟨t,rfl⟩ := hd v
  change F (s (d r + d t)) = F (s (d r)) * F (s (d t))
  rw [← map_add, h, h, h, ha]

theorem comm_add (R : V → G) (B : G) (ha : ∀ r s, R (r+s) = R r * R s)
    (hc : ∀ r s, Commute ⁅R r, B⁆ (R s)) (r s : V) :
    ⁅R (r+s), B⁆ = ⁅R r, B⁆ * ⁅R s, B⁆ := by
  rw [add_comm r s, ha, commutatorElement_mul_left_eq_conj_mul,
    ← (hc r s).eq, mul_inv_cancel_right]

theorem lift_smul {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (L : V → G) (ha : ∀ u v, L (u+v) = L u * L v) (t : ZMod p) (u : V) :
    L (t • u) = L u ^ t.val := by
  have hp (n : ℕ) : L ((n : ZMod p) • u) = L u ^ n := by
    induction n with
    | zero => simp [lift_zero ha]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ha, ih, pow_succ]
  simpa only [ZMod.natCast_zmod_val] using hp t.val

end Descent

section Measurement

variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i) (i : ι)
    (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)
    {γ : (ZMod p)ˣ} (c : ScalarPair (diag β x y) γ)

def measure : Dual (ZMod p) (Rel β i) where
  toFun r := skew c (Xelem β r.val) (Yelem β i)
  map_add' r s := by
    rw [Submodule.coe_add, Xelem_add, skew_mul c _ _ _ (commute_rel β i r) (commute_rel β i s)]
  map_smul' t r := by
    have h := skew_pow c (Xelem β r.val) (Yelem β i) (commute_rel β i r) t.val
    rw [← lift_smul (Xelem β) (Xelem_add β), ZMod.natCast_zmod_val] at h
    exact h

theorem trivial_relations (h : Separated x y γ i) (h0 : ∀ r, measure β i x y c r = 0)
    (k : ι) (r : X) (hr : β k r = 0) :
    skew c (Xelem β r) (Yelem β k) = 0 := by
  by_cases he : x * y k = γ
  · obtain rfl := h.onlyXY k he
    exact h0 ⟨r,hr⟩
  · exact skew_zero c (eigenX β x y r) (eigenY β x y k 1)
      (commute_rel β k ⟨r,hr⟩) he

end Measurement

section Splitting

variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι] [Fintype ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i)
    (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)
    {γ : (ZMod p)ˣ} (c : ScalarPair (diag β x y) γ)
    {i : ι}

theorem splitting (h : Separated x y γ i) (hsurj : ∀ k, Function.Surjective (β k))
    (h0 : ∀ r, measure β i x y c r = 0) :
    ∃ σ : Model β → c.Total, (∀ a, (σ a).base = a) ∧ (∀ a b, σ (a*b) = σ a * σ b) := by
  let R := fun r => chosen c x (Xelem β r)
  have hR : ∀ r s, R (r+s) = R r * R s := by
    intro r s
    unfold R
    rw [Xelem_add]
    exact chosen_mul c (eigenX β x y r) (eigenX β x y s)
      (by rw [Commute, SemiconjBy, ← Xelem_add, ← Xelem_add, add_comm]) h.noX h.noXX
  obtain ⟨B,hB,hBp⟩ := combine (U := fun _ : ι => ZMod p)
    (fun k t => chosen c (y k) (middle β (Pi.single k t)))
    (by
      intro k a b
      rw [Pi.single_add, middle_add]
      exact chosen_mul c (eigenY β x y k a) (eigenY β x y k b) (middle_comm β _ _)
        (h.noY k) (h.noYY k k))
    (fun k l a b => chosen_comm c (eigenY β x y k a) (eigenY β x y l b)
      (middle_comm β _ _) (h.noYY k l))

  have hBm : ∀ b, (B b).base = middle β b := by
    exact same_lift (F := fun b => (B b).base) (F' := middle β)
      (fun a b => by rw [hB, Cocycle.Pair.base_mul]) (middle_add β)
      (fun k t => by rw [hBp]; rfl)
  let C := fun (k : ι) (r : X) => ⁅R r, B (Pi.single k 1)⁆
  have hC (k r) : (C k r).base = Zelem β k (β k r) := by
    unfold C
    rw [commutator_base, hBm]
    exact commutator_XY β r k
  have hZX (k) (z : D k) (A : c.Total) (ha : A.base = Zelem β k z) (r : X) :
      Commute A (R r) := by
    apply commute_lifts c
    · rw [ha]
      exact Zcomm β _ _ _
    · rw [ha]
      exact skew_zero c (eigenZ β x y k z) (eigenX β x y r) (Zcomm β _ _ _) (h.noZX k)
  have hdesc (k : ι) : ∃ F : D k → c.Total,
      (∀ u v, F (u+v) = F u * F v) ∧ ∀ r, F (β k r) = C k r := by
    refine descend (β k).toAddMonoidHom (hsurj k) (C k) ?_ ?_
    · exact comm_add R (B (Pi.single k 1)) hR
        (fun r s => hZX k (β k r) (C k r) (hC k r) s)
    · intro r hr
      apply Commute.commutator_eq
      apply commute_lifts c
      · rw [hBm]
        exact commute_rel β k ⟨r,hr⟩
      · rw [hBm]
        exact trivial_relations β i x y c h h0 k r hr
  choose F hF hFC using hdesc
  have hFp (k z) : (F k z).base = Zelem β k z := by
    obtain ⟨r,rfl⟩ := hsurj k z
    rw [hFC,hC]
  obtain ⟨L,hL,hLp⟩ := combine (U := D) F hF <| by
    intro k l a b
    apply commute_lifts c
    · rw [hFp, hFp]
      exact Zcomm β _ _ _
    · rw [hFp, hFp]
      exact skew_zero c (eigenZ β x y k a) (eigenZ β x y l b) (Zcomm β _ _ _) (h.noZZ k l)
  have hLR (z r) : Commute (L z) (R r) := by
    refine commute_lift hL ?_ z
    intro k a
    rw [hLp]
    exact hZX k a (F k a) (hFp k a) r
  have hLB (z b) : Commute (L z) (B b) := by
    refine commute_lift hL ?_ z
    intro k a
    rw [hLp]
    apply Commute.symm
    refine commute_lift hB ?_ b
    intro l t
    apply Commute.symm
    apply commute_lifts c
    · rw [hFp,hBm]
      exact Zcomm β _ _ _
    · rw [hFp,hBm]
      exact skew_zero c (eigenZ β x y k a) (eigenY β x y l t) (Zcomm β _ _ _) (h.noZY k l)
  have hRB : ∀ r b, ⁅R r, B b⁆ = L (fun k => b k • β k r) := by
    apply join_comm β R B L hB hL hLB
    intro r k t
    have hc : Commute (B (Pi.single k 1)) ⁅R r, B (Pi.single k 1)⁆ := by
      change Commute _ (C k r)
      rw [← hFC, ← hLp]
      exact (hLB _ _).symm
    have ht : B (Pi.single k t) = B (Pi.single k 1) ^ t.val := by
      have he := lift_smul (fun a => B (Pi.single k a))
        (fun a b => by rw [Pi.single_add, hB]) t 1
      rwa [smul_eq_mul, mul_one] at he
    rw [ht, ← hc.commutatorElement_pow_right, hLp, lift_smul (F k) (hF k), hFC]
  refine ⟨fun a => B a.y * R a.r * L a.z, ?_, join_mul β R B L hR hB hL hLR hLB hRB⟩
  have hLm : ∀ z, (L z).base = Model.central β z := by
    exact same_lift (F := fun z => (L z).base) (F' := Model.central β)
      (fun a b => by rw [hL, Cocycle.Pair.base_mul]) (central_add β)
      (fun k z => by rw [hLp]; exact hFp k z)
  intro a
  rw [Cocycle.Pair.base_mul, Cocycle.Pair.base_mul, hBm, hLm]
  exact (Model.decompose β a).symm

end Splitting

section Final

variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι] [Fintype ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i)
    (i : ι) (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)

def residual (c : ScalarPair (diag β x y) (x*y i)) (f : Dual (ZMod p) (Rel β i)) :
    ScalarPair (diag β x y) (x*y i) where
  z a b := c.z a b - formula β i f a b
  t := c.t
  z_one_left a := by simp [formula]
  z_one_right a := by simp [formula]
  t_one := c.t_one
  cocycle a b d := by
    linear_combination c.cocycle a b d - formula_cocycle β i f a b d
  lift_eq a b := by
    have he := c.lift_eq a b
    simp only [scalar_apply, formula_weight, mul_sub] at he ⊢
    linear_combination he

theorem encode_surjective (h : Separated x y (x*y i) i)
    (hsurj : ∀ k, Function.Surjective (β k)) : Function.Surjective (encode β i x y) := by
  intro u
  obtain ⟨c,hc⟩ := representative u
  let f := measure β i x y c
  let d := residual β i x y c f
  have hi (r) : measure β i x y d r = 0 := by
    change skew d (Xelem β r.val) (Yelem β i) = 0
    have hl : formula β i f (Xelem β r.val) (Yelem β i) -
        formula β i f (Yelem β i) (Xelem β r.val) =
        skew c (Xelem β r.val) (Yelem β i) := eval_rel β i f r
    simp only [skew, d, residual] at hl ⊢
    linear_combination -hl
  obtain ⟨σ,hp,hm⟩ := splitting β x y d h hsurj hi
  obtain ⟨r,hr⟩ := boundary_of_section d σ hp hm
  refine ⟨f, ?_⟩
  apply Subtype.ext
  symm
  rw [hc]
  change _ = (Submodule.Quotient.mk (ordinaryMap β i f) : E (ZMod p) (Model β))
  rw [Submodule.Quotient.eq]
  exact ⟨r, Subtype.ext hr⟩

variable [FiniteDimensional (ZMod p) X]

theorem dimension (h : Separated x y (x*y i) i)
    (hsurj : ∀ k, Function.Surjective (β k)) :
    finrank (ZMod p) (LinearMap.ker (induced (diag β x y) (x*y i))) =
      finrank (ZMod p) X - finrank (ZMod p) (D i) := by
  let e := LinearEquiv.ofBijective (encode β i x y)
    ⟨encode_injective β i x y, encode_surjective β i x y h hsurj⟩
  have hr := (β i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hsurj i), finrank_top] at hr
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, ← hr, Nat.add_sub_cancel_left]

open Porc.Weights

/-- Exact dimension at the product of the distinguished letter and a vertex. -/
theorem dimension_of_table (A : Slot (Option ι) → (ZMod p)ˣ)
    (h : ExactTable A) (h1 : A base = 1)
    (hsurj : ∀ k, Function.Surjective (β k)) :
    finrank (ZMod p) (LinearMap.ker
      (pull (ZMod p) (diag β (A (letter none)) (fun k => A (letter (some k)))) -
        ((A (letter none) * A (letter (some i)) : (ZMod p)ˣ) : ZMod p) • LinearMap.id)) =
      finrank (ZMod p) X - finrank (ZMod p) (D i) := by
  rw [← induced_eq]
  exact dimension β i _ _ (separated_of_table h h1 i) hsurj

theorem corrected [Finite X] [∀ k, Finite (D k)]
    (h : Separated x y (x*y i) i) (hsurj : ∀ k, Function.Surjective (β k)) :
    finrank (ZMod p) (H (diag β x y) (x*y i)) - Top.e p (diag β x y) (x*y i) =
      finrank (ZMod p) X - finrank (ZMod p) (D i) := by
  rw [corrected_eq, ← induced_eq]
  exact dimension β i x y h hsurj

end Final

#print axioms encode_injective
#print axioms encode_surjective
#print axioms dimension
#print axioms dimension_of_table
#print axioms corrected


end Porc.Quadratic
