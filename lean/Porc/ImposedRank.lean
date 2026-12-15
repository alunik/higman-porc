import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
Section 2.1 of DirectTail, equation (2).

The index type labels a basis of the generator space. An alternating array
takes values in E. Its known coefficients are maps from E to the output
space Y. This treats several simultaneous rows without choosing a basis in Y.

Select a pivot x and record the x-row of the unknown array. In the kernel
of this recording map, the equations through x say precisely that the
remaining entries belong to the kernel of the coefficient at x. This gives
a dimension recursion. For scalar output the row can be chosen freely, by
an explicit extension formula.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.ImposedRank
open Module LinearMap

universe u v
variable {K : Type*} [Field K] {ι : Type u}
  {E : Type v} [AddCommGroup E] [Module K E]
  {Y : Type*} [AddCommGroup Y] [Module K Y]

/-- Coordinate arrays for alternating E-valued forms. The diagonal
condition is included explicitly so the statement covers characteristic two. -/
def alt (K ι E : Type*) [Field K] [AddCommGroup E] [Module K E] :
    Submodule K (ι → ι → E) where
  carrier := {θ | (∀ i, θ i i = 0) ∧ ∀ i j, θ j i = -θ i j}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun i => by simp [ha, hb], fun i j => by
      simp only [Pi.add_apply, ha' i j, hb' i j, neg_add]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun i => by simp [ha], fun i j => by
      simp only [Pi.smul_apply, ha' i j, smul_neg]⟩

theorem mem_alt {θ : ι → ι → E} :
    θ ∈ alt K ι E ↔ (∀ i, θ i i = 0) ∧ ∀ i j, θ j i = -θ i j := Iff.rfl

/-- The cyclic equations with coefficients fixed. -/
def cyclic (η : ι → E →ₗ[K] Y) : (ι → ι → E) →ₗ[K] (ι → ι → ι → Y) where
  toFun θ i j k := η i (θ j k) + η j (θ k i) + η k (θ i j)
  map_add' θ ψ := by
    funext i j k
    simp only [Pi.add_apply, map_add]
    ac_rfl
  map_smul' c θ := by
    funext i j k
    simp [smul_add]

theorem cyclic_apply (η : ι → E →ₗ[K] Y) (θ : ι → ι → E) (i j k : ι) :
    cyclic η θ i j k = η i (θ j k) + η j (θ k i) + η k (θ i j) := rfl

/-- Homogeneous solutions. -/
def solutions (η : ι → E →ₗ[K] Y) :=
  alt K ι E ⊓ LinearMap.ker (cyclic η)

theorem mem_solutions {η : ι → E →ₗ[K] Y} {θ : ι → ι → E} :
    θ ∈ solutions η ↔ ((∀ i, θ i i = 0) ∧ ∀ i j, θ j i = -θ i j) ∧
      ∀ i j k, η i (θ j k) + η j (θ k i) + η k (θ i j) = 0 := by
  rw [solutions, Submodule.mem_inf, LinearMap.mem_ker]
  exact and_congr_right fun _ =>
    ⟨fun h i j k => congrFun (congrFun (congrFun h i) j) k,
     fun h => funext fun i => funext fun j => funext fun k => h i j k⟩

/-- The common kernel of all coefficient directions. -/
def common (η : ι → E →ₗ[K] Y) : Submodule K E := ⨅ i, ker (η i)

theorem mem_common {η : ι → E →ₗ[K] Y} {v : E} :
    v ∈ common η ↔ ∀ i, η i v = 0 := by
  simp only [common, Submodule.mem_iInf, mem_ker]

/-- Codimension of the common kernel. -/
def directions (η : ι → E →ₗ[K] Y) : ℕ := finrank K E - finrank K (common η)

/-- The rank imposed by a scalar row with a-dimensional coefficient span. -/
def F (d a : ℕ) : ℕ := d.choose 3 - (d - a).choose 3

private abbrev Away (x : ι) := {i : ι // i ≠ x}

private def rest (η : ι → E →ₗ[K] Y) (x : ι) :
    Away x → ker (η x) →ₗ[K] Y := fun i => (η i).domRestrict _

private theorem common_rest (η : ι → E →ₗ[K] Y) (x : ι) :
    (common (rest η x)).map (ker (η x)).subtype = common η := by
  ext v
  rw [Submodule.mem_map, mem_common]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    by_cases hi : i = x
    · subst i
      exact w.property
    · exact mem_common.mp hw ⟨i, hi⟩
  · intro h
    exact ⟨⟨v, h x⟩, mem_common.mpr fun i => h i, rfl⟩

private def row (η : ι → E →ₗ[K] Y) (x : ι) :
    solutions η →ₗ[K] (Away x → E) where
  toFun θ i := θ.val x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
private def inflate (η : ι → E →ₗ[K] Y) (x : ι) :
    solutions (rest η x) →ₗ[K] solutions η where
  toFun θ := by
    let a (i j : ι) : E :=
      if hi : i = x then 0 else
        if hj : j = x then 0 else (θ.val ⟨i, hi⟩ ⟨j, hj⟩).val
    obtain ⟨⟨hd, hs⟩, ht⟩ := mem_solutions.mp θ.property
    refine ⟨a, mem_solutions.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i
      by_cases hi : i = x <;> simp [a, hi, hd]
    · intro i j
      by_cases hi : i = x
      · simp [a, hi]
      by_cases hj : j = x
      · simp [a, hj, hi]
      simp only [a, dite_eq_right hi, dite_eq_right hj, hs ⟨i, hi⟩ ⟨j, hj⟩, Submodule.coe_neg]
    · intro i j k
      have h (u v : ι) : η x (a u v) = 0 := by
        by_cases hu : u = x
        · simp [a, hu]
        by_cases hv : v = x
        · simp [a, hv, hu]
        simp only [a, dite_eq_right hu, dite_eq_right hv]
        exact (θ.val ⟨u, hu⟩ ⟨v, hv⟩).property
      by_cases hi : i = x
      · subst i
        rw [h]
        simp [a]
      by_cases hj : j = x
      · subst j
        rw [h]
        simp [a, hi]
      by_cases hk : k = x
      · subst k
        rw [h]
        simp [a, hj]
      simp only [a, dite_eq_right hi, dite_eq_right hj, dite_eq_right hk]
      exact ht ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  map_add' θ ψ := by
    apply Subtype.ext
    funext i j
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]
  map_smul' c θ := by
    apply Subtype.ext
    funext i j
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]

private theorem inflate_apply (η : ι → E →ₗ[K] Y) (x : ι)
    (θ : solutions (rest η x)) (i j : Away x) :
    (inflate η x θ).val i j = (θ.val i j).val := by
  simp [inflate, i.property, j.property]

private theorem inflate_injective (η : ι → E →ₗ[K] Y) (x : ι) :
    Function.Injective (inflate η x) := by
  intro θ ψ h
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  rw [← inflate_apply, ← inflate_apply, h]

private theorem range_inflate (η : ι → E →ₗ[K] Y) (x : ι) :
    LinearMap.range (inflate η x) = ker (row η x) := by
  ext θ
  rw [mem_range, mem_ker]
  constructor
  · rintro ⟨ψ, rfl⟩
    funext i
    simp [row, inflate]
  · intro h
    obtain ⟨⟨hd, hs⟩, ht⟩ := mem_solutions.mp θ.property
    have hx (i : ι) : θ.val x i = 0 := by
      by_cases hi : i = x
      · exact hi.symm ▸ hd x
      · exact congrFun h ⟨i, hi⟩
    have hx' (i : ι) : θ.val i x = 0 := by rw [hs x i, hx, neg_zero]
    have hker (i j : ι) : θ.val i j ∈ ker (η x) := by
      simpa only [mem_ker, hx, hx', map_zero, add_zero] using ht x i j
    let a (i j : Away x) : ker (η x) := ⟨θ.val i j, hker i j⟩
    have ha : a ∈ solutions (rest η x) :=
      mem_solutions.mpr ⟨⟨fun i => Subtype.ext (hd i),
        fun i j => Subtype.ext (hs i j)⟩, fun i j k => ht i j k⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    funext i j
    by_cases hi : i = x
    · simp [inflate, hi, hx]
    by_cases hj : j = x
    · simp [inflate, hi, hj, hx']
    exact inflate_apply η x ⟨a, ha⟩ ⟨i, hi⟩ ⟨j, hj⟩

/-- The x-row is free in the scalar case whenever x is a nonzero pivot
or all coefficients are zero. -/
private theorem row_surj (η : ι → E →ₗ[K] K) (x : ι)
    (hx : η = 0 ∨ η x ≠ 0) : Function.Surjective (row η x) := by
  classical
  obtain ⟨s, v, hs, hv⟩ : ∃ (s : ι → K) (v : E), s x = 1 ∧
      (η = 0 ∨ ∀ i, η i v = s i) := by
    rcases hx with h | h
    · exact ⟨fun _ => 1, 0, rfl, Or.inl h⟩
    · obtain ⟨w, hw⟩ : ∃ w, η x w ≠ 0 := by
        by_contra! hw
        exact h (LinearMap.ext hw)
      let v := (η x w)⁻¹ • w
      exact ⟨fun i => η i v, v, by simp [v, hw], Or.inr (fun _ => rfl)⟩
  intro t
  let u (i : ι) : E := if hi : i = x then 0 else t ⟨i, hi⟩
  let c (i j : ι) : K := η i (u j) - η j (u i) - s i * η x (u j) + s j * η x (u i)
  let a (i j : ι) : E := s i • u j - s j • u i + c i j • v
  have ha : a ∈ solutions η := by
    refine mem_solutions.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      simp [a, c]
    · intro i j
      have h : c j i = - c i j := by unfold c; ring
      simp only [a, h, neg_smul, neg_add, neg_sub]
    · intro i j k
      rcases hv with h | h
      · simp [h]
      · simp only [a, map_add, map_sub, map_smul, smul_eq_mul, h, c]
        ring
  refine ⟨⟨a, ha⟩, ?_⟩
  funext i
  change a x i = t i
  simp [a, c, hs, u, i.property]

private theorem F_succ (d k : ℕ) : F (d + 1) (k + 1) = d.choose 2 + F d k := by
  unfold F
  rw [Nat.choose_succ_succ d 2, Nat.succ_sub_succ]
  exact Nat.add_sub_assoc (Nat.choose_le_choose 3 (Nat.sub_le d k)) _

private theorem F_increment (d k : ℕ) : F d (k + 1) ≤ d.choose 2 + F d k := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => simp [F]
    | succ d =>
      rw [F_succ]
      have h := Nat.choose_le_choose 2 (Nat.le_succ d)
      simpa [F] using h
  | succ k ih =>
    cases d with
    | zero => simp [F]
    | succ d =>
      rw [F_succ, F_succ]
      have := ih d
      have hm : d.choose 2 ≤ (d + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ d)
      omega

private theorem F_increments (d k r : ℕ) :
    F d (k + r) ≤ r * d.choose 2 + F d k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, Nat.succ_mul]
    refine le_trans (F_increment d (k + r)) ?_
    omega

variable [FiniteDimensional K E]

private theorem directions_rest (η : ι → E →ₗ[K] Y) (x : ι) :
    directions η = directions (rest η x) + finrank K (LinearMap.range (η x)) := by
  have h := (η x).finrank_range_add_finrank_ker
  have hc := (common (rest η x)).finrank_le
  unfold directions
  rw [← common_rest η x, Submodule.finrank_map_subtype_eq]
  omega

omit [FiniteDimensional K E] in
@[simp] theorem directions_zero :
    directions (0 : ι → E →ₗ[K] Y) = 0 := by
  have h : common (0 : ι → E →ₗ[K] Y) = ⊤ := by ext v; simp [mem_common]
  rw [directions, h, finrank_top, Nat.sub_self]

private theorem F_step (η : ι → E →ₗ[K] Y) (x : ι) (hx : η = 0 ∨ η x ≠ 0)
    (d : ℕ) :
    F (d + 1) (directions η) ≤
      finrank K (LinearMap.range (η x)) * d.choose 2 + F d (directions (rest η x)) ∧
    (finrank K (LinearMap.range (η x)) ≤ 1 →
      F (d + 1) (directions η) =
        finrank K (LinearMap.range (η x)) * d.choose 2 + F d (directions (rest η x))) := by
  have h := directions_rest η x
  rcases hx with hη | hη
  · rw [hη, directions_zero] at h ⊢
    have h₁ : directions (rest (0 : ι → E →ₗ[K] Y) x) = 0 := by omega
    simp [h₁, F]
  · have hr : finrank K (LinearMap.range (η x)) ≠ 0 := by
      intro hzero
      exact hη (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzero))
    obtain ⟨r, hdim⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [h, hdim, show directions (rest η x) + r.succ = directions (rest η x) + r + 1 from rfl,
      F_succ, Nat.succ_mul]
    constructor
    · have := F_increments d (directions (rest η x)) r
      omega
    · intro hsmall
      have hr' : r = 0 := by omega
      simp [hr']

variable [Fintype ι]

private theorem row_formula (η : ι → E →ₗ[K] Y) (x : ι) :
    finrank K (LinearMap.range (row η x)) + finrank K (solutions (rest η x)) =
      finrank K (solutions η) := by
  have h := (row η x).finrank_range_add_finrank_ker
  rw [← range_inflate, LinearMap.finrank_range_of_inj (inflate_injective η x)] at h
  exact h

private theorem card_away (x : ι) [DecidableEq ι] :
    Fintype.card (Away x) = Fintype.card ι - 1 := by
  change Fintype.card {i : ι // ¬i = x} = _
  rw [Fintype.card_subtype_compl (· = x), Fintype.card_subtype_eq]

private theorem row_dim (x : ι) [DecidableEq ι] :
    finrank K (Away x → E) = finrank K E * (Fintype.card ι - 1) := by
  rw [finrank_pi_fintype]
  simp [Nat.mul_comm]

omit [FiniteDimensional K E] in
private theorem pivot (η : ι → E →ₗ[K] Y) (h : 0 < Fintype.card ι) :
    ∃ x : ι, η = 0 ∨ η x ≠ 0 := by
  by_cases hz : η = 0
  · exact ⟨(Fintype.card_pos_iff.mp h).some, Or.inl hz⟩
  · by_contra! hn
    exact hz (funext fun i => (hn i).2)

omit [FiniteDimensional K E] in
private theorem dim_empty (η : ι → E →ₗ[K] Y) (h : Fintype.card ι = 0) :
    finrank K (solutions η) + F (Fintype.card ι) (directions η) =
      finrank K E * (Fintype.card ι).choose 2 := by
  let : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
  simp [F, finrank_eq_zero_of_subsingleton]

/-- The multi-row rank estimate. There is no need to assume that the
number of independent directions is bounded by the number of generators. -/
theorem finrank_solutions_le {ι : Type u} [Fintype ι] {E : Type v}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] (η : ι → E →ₗ[K] Y) :
    finrank K (solutions η) + F (Fintype.card ι) (directions η) ≤
      finrank K E * (Fintype.card ι).choose 2 := by
  classical
  cases hc : Fintype.card ι with
  | zero =>
    rw [← hc]
    exact (dim_empty η hc).le
  | succ d =>
    obtain ⟨x, hx⟩ := pivot η (by omega)
    have ih := finrank_solutions_le (rest η x)
    rw [card_away, hc, Nat.succ_sub_one] at ih
    have hrow := (LinearMap.range (row η x)).finrank_le
    rw [row_dim, hc, Nat.succ_sub_one] at hrow
    have hF := (F_step η x hx d).1
    rw [← row_formula η x, Nat.choose_succ_succ d 1, Nat.choose_one_right,
      Nat.mul_add, ← (η x).finrank_range_add_finrank_ker, Nat.add_mul _ _ (d.choose 2),
      (η x).finrank_range_add_finrank_ker]
    omega
termination_by Fintype.card ι
decreasing_by
  classical
  rw [card_away x]
  omega

/-- Equality for one scalar row. -/
theorem finrank_solutions_eq {ι : Type u} [Fintype ι] {E : Type v}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] (η : ι → E →ₗ[K] K) :
    finrank K (solutions η) + F (Fintype.card ι) (directions η) =
      finrank K E * (Fintype.card ι).choose 2 := by
  classical
  cases hc : Fintype.card ι with
  | zero =>
    rw [← hc]
    exact dim_empty η hc
  | succ d =>
    obtain ⟨x, hx⟩ := pivot η (by omega)
    have ih := finrank_solutions_eq (rest η x)
    rw [card_away, hc, Nat.succ_sub_one] at ih
    have hrow := row_formula η x
    rw [LinearMap.range_eq_top.mpr (row_surj η x hx), finrank_top, row_dim, hc,
      Nat.succ_sub_one] at hrow
    have hr : finrank K (LinearMap.range (η x)) ≤ 1 := by
      simpa using (LinearMap.range (η x)).finrank_le
    have hF := (F_step η x hx d).2 hr
    rw [← hrow, Nat.choose_succ_succ d 1, Nat.choose_one_right, Nat.mul_add,
      ← (η x).finrank_range_add_finrank_ker, Nat.add_mul _ _ (d.choose 2),
      (η x).finrank_range_add_finrank_ker]
    omega
termination_by Fintype.card ι
decreasing_by
  classical
  rw [card_away x]
  omega

/-- The dimension of all alternating forms in the same coordinates. -/
theorem finrank_alt :
    finrank K (alt K ι E) = finrank K E * (Fintype.card ι).choose 2 := by
  have h := finrank_solutions_eq (0 : ι → E →ₗ[K] K)
  have h0 : solutions (0 : ι → E →ₗ[K] K) = alt K ι E := by
    ext θ
    rw [mem_solutions]
    simp [alt]
  rw [h0, directions_zero] at h
  simpa [F] using h

/-- The actual map on the alternating form space. -/
def imposed (η : ι → E →ₗ[K] Y) :
    alt K ι E →ₗ[K] (ι → ι → ι → Y) := (cyclic η).domRestrict _

private theorem imposed_dim (η : ι → E →ₗ[K] Y) :
    finrank K (LinearMap.range (imposed η)) + finrank K (solutions η) =
      finrank K E * (Fintype.card ι).choose 2 := by
  have h : (ker (imposed η)).map (alt K ι E).subtype = solutions η := by
    ext θ
    rw [Submodule.mem_map, solutions, Submodule.mem_inf]
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact ⟨b.property, hb⟩,
      fun h => ⟨⟨θ, h.1⟩, h.2, rfl⟩⟩
  rw [← h, Submodule.finrank_map_subtype_eq, finrank_range_add_finrank_ker, finrank_alt]

/-- Simultaneous equations impose at least F independent conditions. -/
theorem imposed_rank_ge (η : ι → E →ₗ[K] Y) :
    F (Fintype.card ι) (directions η) ≤ finrank K (LinearMap.range (imposed η)) := by
  have h := imposed_dim η
  have := finrank_solutions_le η
  omega

omit [Fintype ι] in
/-- In the scalar case the codimension is the dimension of the
subspace spanned by the coefficient vectors in the dual space. -/
theorem directions_eq_finrank_span (η : ι → E →ₗ[K] K) :
    directions η = finrank K (Submodule.span K (Set.range η)) := by
  let W : Submodule K (Module.Dual K E) := Submodule.span K (Set.range η)
  have he : W.dualCoannihilator = common η := by
    apply SetLike.coe_injective
    rw [show W = Submodule.span K (Set.range η) from rfl, Submodule.coe_dualCoannihilator_span]
    ext v
    simp [mem_common]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [he] at h
  change finrank K E - finrank K (common η) = finrank K W
  omega

/-- Equation (2), in terms of the dimension of the coefficient span. -/
theorem imposed_rank_eq (η : ι → E →ₗ[K] K) :
    finrank K (LinearMap.range (imposed η)) =
      F (Fintype.card ι) (finrank K (Submodule.span K (Set.range η))) := by
  rw [← directions_eq_finrank_span]
  have h := imposed_dim η
  have := finrank_solutions_eq η
  omega

/-- The homogeneous bound as a finite cardinal inequality. -/
theorem card_solutions_le [Finite K] (η : ι → E →ₗ[K] Y) :
    Nat.card (solutions η) ≤ Nat.card K ^ (finrank K E * (Fintype.card ι).choose 2 -
        F (Fintype.card ι) (directions η)) := by
  rw [Module.natCard_eq_pow_finrank (K := K)]
  apply Nat.pow_le_pow_right Nat.card_pos
  have := finrank_solutions_le η
  omega

/-- A choice of one solution identifies the whole fiber with the
homogeneous solution space. -/
theorem card_fiber (η : ι → E →ₗ[K] Y) (rhs : ι → ι → ι → Y)
    (θ₀ : ι → ι → E) (halt : θ₀ ∈ alt K ι E) (h₀ : cyclic η θ₀ = rhs) :
    Nat.card {θ : ι → ι → E // θ ∈ alt K ι E ∧ cyclic η θ = rhs} =
      Nat.card K ^ finrank K (solutions η) := by
  let e : {θ : ι → ι → E // θ ∈ alt K ι E ∧ cyclic η θ = rhs} ≃ solutions η := {
    toFun θ := ⟨θ.val - θ₀, (alt K ι E).sub_mem θ.property.1 halt, mem_ker.mpr (by
      rw [map_sub, θ.property.2, h₀, sub_self])⟩
    invFun θ := ⟨θ.val + θ₀, (alt K ι E).add_mem θ.property.1 halt, by
      have h : cyclic η θ.val = 0 := θ.property.2
      rw [map_add, h, zero_add, h₀]⟩
    left_inv θ := Subtype.ext (sub_add_cancel _ _)
    right_inv θ := Subtype.ext (add_sub_cancel_right _ _) }
  exact (Nat.card_congr e).trans Module.natCard_eq_pow_finrank

/-- The number of alternating arrays with a prescribed right hand side
for any simultaneous system of cyclic equations. -/
theorem card_fiber_le [Finite K] (η : ι → E →ₗ[K] Y) (rhs : ι → ι → ι → Y) :
    Nat.card {θ : ι → ι → E // θ ∈ alt K ι E ∧ cyclic η θ = rhs} ≤
      Nat.card K ^ (finrank K E * (Fintype.card ι).choose 2 -
        F (Fintype.card ι) (directions η)) := by
  cases isEmpty_or_nonempty {θ : ι → ι → E // θ ∈ alt K ι E ∧ cyclic η θ = rhs} with
  | inl h => simp
  | inr h =>
    obtain ⟨θ, halt, h₀⟩ := h
    rw [card_fiber η rhs θ halt h₀, ← Module.natCard_eq_pow_finrank]
    exact card_solutions_le η

/-- In the scalar case every nonempty fiber achieves the upper bound. -/
theorem card_fiber_eq (η : ι → E →ₗ[K] K) (rhs : ι → ι → ι → K)
    (θ₀ : ι → ι → E) (halt : θ₀ ∈ alt K ι E) (h₀ : cyclic η θ₀ = rhs) :
    Nat.card {θ : ι → ι → E // θ ∈ alt K ι E ∧ cyclic η θ = rhs} =
      Nat.card K ^ (finrank K E * (Fintype.card ι).choose 2 -
        F (Fintype.card ι) (directions η)) := by
  rw [card_fiber η rhs θ₀ halt h₀, ← finrank_solutions_eq η, Nat.add_sub_cancel]

#print axioms finrank_solutions_le
#print axioms finrank_solutions_eq
#print axioms finrank_alt
#print axioms imposed_rank_ge
#print axioms imposed_rank_eq
#print axioms card_solutions_le
#print axioms card_fiber_le
#print axioms card_fiber_eq

end Porc.ImposedRank
