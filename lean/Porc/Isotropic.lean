import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Tuple incidence for §3.2 of the direct tail estimate. The fixed-subset estimate
works for arbitrary bilinear forms. We specify a subset of positions whose
contractions either have full requested rank or span all the contractions
in the tuple. This gives a single cover indexed by subsets of fixed size.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Isotropic

open Module Finset

private theorem count_cover {X I : Type*} [Finite X] [Finite I]
    (P : X → Prop) (Q : I → X → Prop) (M N : ℕ)
    (hc : ∀ x, P x → ∃ i, Q i x)
    (hb : ∀ i, Nat.card {x // Q i x} * M ≤ N) :
    Nat.card {x // P x} * M ≤ Nat.card I * N := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  choose f hf using fun x : {x // P x} => hc x x.property
  let g (x : {x // P x}) : Σ i, {x // Q i x} := ⟨f x, x.val, hf x⟩
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ i, {x // Q i x} => z.2.val) h)
  refine (Nat.mul_le_mul_right M (Nat.card_le_card_of_injective g hg)).trans ?_
  rw [Nat.card_sigma, sum_mul, Nat.card_eq_fintype_card (α := I)]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => hb i))

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  {a k n : ℕ}

/-- A subtuple of length a either spans all the values, or spans an
a-dimensional space. No distinctness of the values is required. -/
theorem select (v : Fin k → W) (ha : a ≤ k) :
    ∃ s : Finset (Fin k), s.card = a ∧
      (a ≤ finrank K (Submodule.span K (v '' (s : Set (Fin k)))) ∨
        ∀ i, v i ∈ Submodule.span K (v '' (s : Set (Fin k)))) := by
  classical
  induction a with
  | zero => exact ⟨∅, rfl, .inl (Nat.zero_le _)⟩
  | succ a ih =>
    obtain ⟨s,hs,h⟩ := ih (by omega)
    by_cases hall : ∀ i, v i ∈ Submodule.span K (v '' (s : Set (Fin k)))
    · obtain ⟨t,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ s)
        (show s.card ≤ a+1 by omega) (by simpa)
      refine ⟨t,ht,.inr (fun i => ?_)⟩
      exact Submodule.span_mono (Set.image_mono hst) (hall i)
    obtain ⟨i,hi⟩ := not_forall.mp hall
    have his : i ∉ s :=
      fun hmem => hi (Submodule.subset_span ⟨i,hmem,rfl⟩)
    have hlt : Submodule.span K (v '' (s : Set (Fin k))) <
        Submodule.span K (v '' (↑(insert i s) : Set (Fin k))) := by
      refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (subset_insert i s))) ?_
      intro hle
      exact hi (hle (Submodule.subset_span ⟨i,mem_insert_self _ _,rfl⟩))
    exact ⟨insert i s,by rw [card_insert_of_notMem his, hs],
      .inl (Nat.succ_le_of_lt ((h.resolve_right hall).trans_lt
        (Submodule.finrank_lt_finrank_of_lt hlt)))⟩

/-- The codimension of an inverse image is at least the rank of the map
minus the dimension of the target subspace. -/
theorem finrank_comap (f : V →ₗ[K] W) (U : Submodule K W) :
    finrank K (U.comap f) + finrank K (LinearMap.range f) ≤
      finrank K V + finrank K U := by
  have h₁ : LinearMap.ker f ≤ U.comap f := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  have h₂ := (f.domRestrict (U.comap f)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe h₁).finrank_eq] at h₂
  have h₃ : LinearMap.range (f.domRestrict (U.comap f)) ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have h₄ := Submodule.finrank_mono h₃
  have h₅ := f.finrank_range_add_finrank_ker
  omega

/-- A tuple on which all ordered pair evaluations vanish. -/
def Vanishes (B : V →ₗ[K] Dual K V) (x : Fin k → V) : Prop :=
  ∀ i j, B (x i) (x j) = 0

open Classical in
private def allowed (B : V →ₗ[K] Dual K V) (a : ℕ) (s : Finset (Fin k)) (u : s → V) :
    Submodule K V :=
  let U := Submodule.span K (Set.range (fun i => B (u i)))
  if a ≤ finrank K U then U.dualCoannihilator else U.comap B

private theorem allowed_dim (B : V →ₗ[K] Dual K V)
    (hr : 2*a ≤ finrank K (LinearMap.range B) + 1)
    (s : Finset (Fin k)) (u : s → V) :
    finrank K (allowed B a s u) + a ≤ finrank K V := by
  unfold allowed
  let U := Submodule.span K (Set.range (fun i => B (u i)))
  change finrank K (if a ≤ finrank K U then U.dualCoannihilator else U.comap B :
    Submodule K V) + a ≤ _
  by_cases h : a ≤ finrank K U
  · rw [ite_eq_left h]
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq U
    omega
  · rw [ite_eq_right h]
    have := finrank_comap B U
    omega

private theorem covered (B : V →ₗ[K] Dual K V) (x : Fin k → V)
    (hx : Vanishes B x) (ha : a ≤ k) :
    ∃ s : Finset (Fin k), s.card = a ∧ ∀ j, j ∉ s →
      x j ∈ allowed B a s (fun i => x i.val) := by
  obtain ⟨s,hs,h⟩ := select (K := K) (fun i => B (x i)) ha
  refine ⟨s,hs,?_⟩
  intro j _
  have he : Set.range (fun i : s => B (x i.val)) =
      (fun i => B (x i)) '' (s : Set (Fin k)) := by
    ext t
    simp
  unfold allowed
  dsimp only
  rw [he]
  split
  · rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hh : Submodule.span K ((fun i => B (x i)) '' (s : Set (Fin k))) ≤
        LinearMap.ker (Dual.eval K V (x j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,_,rfl⟩
      exact hx i j
    exact hh hφ
  · rename_i hn
    exact (h.resolve_left hn) j

variable [Finite K]

private theorem count_allowed (B : V →ₗ[K] Dual K V)
    (hr : 2*a ≤ finrank K (LinearMap.range B) + 1)
    (s : Finset (Fin k)) (hs : s.card = a) :
    Nat.card {x : Fin k → V // ∀ j, j ∉ s → x j ∈ allowed B a s (fun i => x i.val)} *
      Nat.card K ^ (a*(k-a)) ≤ Nat.card (Fin k → V) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite V
  let P (x : Fin k → V) := ∀ j, j ∉ s → x j ∈ allowed B a s (fun i => x i.val)
  let E := Σ u : s → V, ↥(sᶜ) → ↥(allowed B a s u)
  let g (x : Subtype P) : E :=
    ⟨fun i => x.val i.val, fun j => ⟨x.val j.val, x.property _ (mem_compl.mp j.property)⟩⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrArg (fun e : E => e.1 ⟨i,hi⟩) h
    · exact congrArg (fun e : E => (e.2 ⟨i,mem_compl.mpr hi⟩).val) h
  have hx := Nat.card_le_card_of_injective g hg
  refine (Nat.mul_le_mul_right _ hx).trans ?_
  dsimp only [E]
  rw [Nat.card_sigma, sum_mul]
  have ht : ∀ u : s → V,
      Nat.card (↥(sᶜ) → ↥(allowed B a s u)) * Nat.card K ^ (a*(k-a)) ≤
        Nat.card V ^ (k-a) := by
    intro u
    have hd := allowed_dim B hr s u
    have hc : Nat.card ↥(sᶜ) = k-a := by
      simp [Nat.card_eq_fintype_card,hs]
    rw [Nat.card_fun, hc, Module.natCard_eq_pow_finrank (K := K),
      Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_mul, ← pow_add,
      ← Nat.add_mul, ← pow_mul]
    exact Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_right _ hd)
  refine (sum_le_sum (s := univ) (fun u _ => ht u)).trans ?_
  have ha : a ≤ k := by simpa [hs] using card_le_univ s
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_fun, Nat.card_fun, ← pow_add]
  simp [Nat.card_eq_fintype_card,hs, Nat.add_sub_of_le ha]

/-- Counting ordered tuples with repetitions. The bound uses one binomial
factor instead of two separate unions for the two rank cases. -/
theorem tuple_bound (B : V →ₗ[K] Dual K V) (ha : a ≤ k)
    (hr : 2*a ≤ finrank K (LinearMap.range B) + 1) :
    Nat.card {x : Fin k → V // Vanishes B x} * Nat.card K ^ (a*(k-a)) ≤
      k.choose a * Nat.card (Fin k → V) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let I := (univ : Finset (Fin k)).powersetCard a
  have hI : Nat.card ↥I = k.choose a := by
    simp [I,Nat.card_eq_fintype_card]
  rw [← hI]
  refine count_cover _ (fun (s : I) (x : Fin k → V) =>
    ∀ j, j ∉ s.val → x j ∈ allowed B a s.val (fun i => x i.val)) _ _ ?_ ?_
  · intro x hx
    obtain ⟨s,hs,hs'⟩ := covered B x hx ha
    exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩⟩,hs'⟩
  · intro s
    exact count_allowed B hr s.val (mem_powersetCard.mp s.property).2

private theorem count_or {X : Type*} [Finite X] (P Q R : X → Prop)
    (h : ∀ x, P x → Q x ∨ R x) :
    Nat.card (Subtype P) ≤ Nat.card (Subtype Q) + Nat.card (Subtype R) := by
  classical
  let f (x : Subtype P) : Subtype Q ⊕ Subtype R :=
    if hx : Q x.val then .inl ⟨x.val,hx⟩ else .inr ⟨x.val,(h _ x.property).resolve_left hx⟩
  have hf : Function.Injective f := by
    let g := Sum.elim (@Subtype.val X Q) (@Subtype.val X R)
    have hgf (x : Subtype P) : g (f x) = x.val := by
      dsimp only [f]
      split <;> rfl
    intro x y e
    exact Subtype.ext ((hgf x).symm.trans ((congrArg g e).trans (hgf y)))
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective f hf

omit [Finite K] in
/-- Every nonzero alternating form has rank at least two, including in
characteristic two. -/
theorem rank_two (B : V →ₗ[K] Dual K V) (hB : B ≠ 0) (halt : ∀ x, B x x = 0) :
    2 ≤ finrank K (LinearMap.range B) := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, B x y ≠ 0 := by
    by_contra! h
    exact hB (by ext x y; exact h x y)
  have hx : B x ≠ 0 := by
    intro h
    exact hxy (by rw [h]; rfl)
  have hyx : B y x ≠ 0 := by
    intro e
    have h := halt (x+y)
    simp only [map_add, LinearMap.add_apply, halt, e, add_zero, zero_add] at h
    exact hxy h
  have hlt : Submodule.span K {B x} < LinearMap.range B := by
    refine lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩) ?_
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (he (show B y ∈ LinearMap.range B from ⟨y,rfl⟩))
    exact hyx (by rw [← hc, LinearMap.smul_apply, halt, smul_zero])
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hx] at this
  exact this

/-- Separate the first draw in the radical from a first draw imposing
a hyperplane condition on every remaining vector. -/
private theorem one_step (B : V →ₗ[K] Dual K V) (k : ℕ) :
    Nat.card {x : Fin (k+1) → V // Vanishes B x} * Nat.card K ^ k ≤
      Nat.card (LinearMap.ker B) * (Nat.card {x : Fin k → V // Vanishes B x} *
        Nat.card K ^ k) + Nat.card V * Nat.card (Fin k → V) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let P (x : Fin (k+1) → V) := Vanishes B x
  let Q (x : Fin (k+1) → V) := P x ∧ B (x 0) = 0
  let R (x : Fin (k+1) → V) := P x ∧ B (x 0) ≠ 0
  have h : ∀ x, P x → Q x ∨ R x := by
    intro x hx
    exact (eq_or_ne (B (x 0)) 0).imp (fun e => ⟨hx,e⟩) (fun e => ⟨hx,e⟩)
  refine (Nat.mul_le_mul_right _ (count_or P Q R h)).trans ?_
  rw [add_mul]
  apply Nat.add_le_add
  · refine count_cover Q (fun (v : LinearMap.ker B) x => P x ∧ x 0 = v.val) _ _ ?_ ?_
    · exact fun x hx => ⟨⟨x 0,hx.2⟩,hx.1,rfl⟩
    intro v
    let g (x : {x : Fin (k+1) → V // P x ∧ x 0 = v.val}) :
        {x : Fin k → V // Vanishes B x} :=
      ⟨fun i => x.val i.succ,fun i j => x.property.1 i.succ j.succ⟩
    apply Nat.mul_le_mul_right
    apply Nat.card_le_card_of_injective g
    intro x y e
    apply Subtype.ext
    funext i
    refine Fin.cases (x.property.2.trans y.property.2.symm) ?_ i
    exact fun j => congrFun (congrArg Subtype.val e) j
  · refine count_cover R (fun (v : V) x => R x ∧ x 0 = v) _ _ ?_ ?_
    · exact fun x hx => ⟨x 0,hx,rfl⟩
    intro v
    by_cases hv : B v = 0
    · have he : IsEmpty {x : Fin (k+1) → V // R x ∧ x 0 = v} :=
        ⟨fun x => x.property.1.2 (by rw [x.property.2,hv])⟩
      simp
    let g (x : {x : Fin (k+1) → V // R x ∧ x 0 = v}) :
        Fin k → ↥(LinearMap.ker (B v)) :=
      fun i => ⟨x.val i.succ,by
        have e := x.property.1.1 0 i.succ
        rw [x.property.2] at e
        exact e⟩
    have hg : Function.Injective g := by
      intro x y e
      apply Subtype.ext
      funext i
      refine Fin.cases (x.property.2.trans y.property.2.symm) ?_ i
      exact fun j => congrArg Subtype.val (congrFun e j)
    refine (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective g hg)).trans ?_
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← mul_pow,
      Module.natCard_eq_pow_finrank (K := K), Module.natCard_eq_pow_finrank (K := K) (V := V),
      ← pow_succ, Dual.finrank_ker_add_one_of_ne_zero hv]

/-- The nonzero-form bound with constant two (the draft uses three). -/
theorem nonzero_bound (B : V →ₗ[K] Dual K V) (hB : B ≠ 0) (halt : ∀ x, B x x = 0)
    (k : ℕ) :
    Nat.card {x : Fin k → V // Vanishes B x} * Nat.card K ^ k ≤
      2 * Nat.card K * Nat.card (Fin k → V) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hk : Nat.card (LinearMap.ker B) * Nat.card K ^ 2 ≤ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := K),
      Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_add]
    apply Nat.pow_le_pow_right Nat.card_pos
    have := rank_two B hB halt
    have := B.finrank_range_add_finrank_ker
    omega
  induction k with
  | zero =>
    have : Finite V := Module.finite_of_finite K
    rw [pow_zero,mul_one]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ (one_step B k)).trans ?_
    have h : Nat.card (Fin (k+1) → V) = Nat.card V * Nat.card (Fin k → V) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin,Nat.card_fin,pow_succ']
    rw [h,add_mul]
    let N := Nat.card (Fin k → V)
    calc
      _ ≤ Nat.card (LinearMap.ker B) * (2 * Nat.card K * N) * Nat.card K +
          Nat.card V * N * Nat.card K := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)) _
      _ = Nat.card (LinearMap.ker B) * Nat.card K ^ 2 * (2 * N) +
          Nat.card V * N * Nat.card K := by ring
      _ ≤ Nat.card V * (2 * N) + Nat.card V * N * Nat.card K :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
      _ ≤ Nat.card V * (Nat.card K * N) + Nat.card V * N * Nat.card K :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)) _
      _ = _ := by unfold N; ring

/-- The exponent paid by one high-rank form. Taking d = 3 n gives
the estimate used for the high-rank union. -/
theorem high_bound (B : V →ₗ[K] Dual K V) (hr : 2*a ≤ finrank K (LinearMap.range B))
    (ha : a ≤ k) {d : ℕ} (hd : k+d ≤ a*(k-a)) :
    Nat.card {x : Fin k → V // Vanishes B x} * Nat.card K ^ d ≤ Nat.card (Fin k → V) := by
  let N := Nat.card {x : Fin k → V // Vanishes B x}
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  apply Nat.le_of_mul_le_mul_left _ (pow_pos Nat.card_pos k : 0 < Nat.card K ^ k)
  calc
    _ = N * Nat.card K ^ (k+d) := by rw [pow_add]; unfold N; ring
    _ ≤ N * Nat.card K ^ (a*(k-a)) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right Nat.card_pos hd)
    _ ≤ k.choose a * Nat.card (Fin k → V) := tuple_bound B ha (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_left hq _))

/-- The finite, integral form of the numerical size condition. -/
theorem high_exponent (hkn : k ≤ n) (ha : 2*a ≤ k) (hn : 12*n ≤ a*k) :
    k+3*n ≤ a*(k-a) := by
  have h := Nat.mul_le_mul_left a ha
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith only [hkn,hn,h]

/-- Nonzero low-rank forms, indexed by the parameter space. -/
def Low (Φ : W → V →ₗ[K] Dual K V) (a : ℕ) (w : W) : Prop :=
  Φ w ≠ 0 ∧ finrank K (LinearMap.range (Φ w)) < 2*a

def lowSpan (Φ : W → V →ₗ[K] Dual K V) (a : ℕ) : Submodule K W :=
  Submodule.span K {w | Low Φ a w}

private def HitLow (Φ : W → V →ₗ[K] Dual K V) (a : ℕ) (x : Fin k → V) : Prop :=
  ∃ w, Low Φ a w ∧ Vanishes (Φ w) x

private def HitHigh (Φ : W → V →ₗ[K] Dual K V) (a : ℕ) (x : Fin k → V) : Prop :=
  ∃ w, 2*a ≤ finrank K (LinearMap.range (Φ w)) ∧ Vanishes (Φ w) x

private theorem hit_low (Φ : W → V →ₗ[K] Dual K V) (halt : ∀ w x, Φ w x x = 0)
    (a k : ℕ) :
    Nat.card {x : Fin k → V // HitLow Φ a x} * Nat.card K ^ k ≤
      Nat.card (Subtype (Low Φ a)) * (2 * Nat.card K * Nat.card (Fin k → V)) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite W := Module.finite_of_finite K
  refine count_cover _ (fun (w : Subtype (Low Φ a)) x => Vanishes (Φ w.val) x) _ _ ?_ ?_
  · rintro x ⟨w,hw,hx⟩
    exact ⟨⟨w,hw⟩,hx⟩
  · intro w
    exact nonzero_bound _ w.property.1 (halt w.val) k

private theorem hit_high (Φ : W → V →ₗ[K] Dual K V) (ha : a ≤ k)
    (hd : k+(finrank K W+1) ≤ a*(k-a)) :
    Nat.card {x : Fin k → V // HitHigh Φ a x} * Nat.card K ≤ Nat.card (Fin k → V) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite W := Module.finite_of_finite K
  let Q (w : W) (x : Fin k → V) :=
    2*a ≤ finrank K (LinearMap.range (Φ w)) ∧ Vanishes (Φ w) x
  have h : ∀ w, Nat.card {x // Q w x} * Nat.card K ^ (finrank K W+1) ≤
      Nat.card (Fin k → V) := by
    intro w
    by_cases hw : 2*a ≤ finrank K (LinearMap.range (Φ w))
    · exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
        (fun x : {x // Q w x} => (⟨x.val,x.property.2⟩ :
          {x : Fin k → V // Vanishes (Φ w) x})) (fun _ _ e =>
            Subtype.ext (congrArg (fun y : {x : Fin k → V // Vanishes (Φ w) x} => y.val) e)))).trans
        (high_bound _ hw ha hd)
    · have : IsEmpty {x // Q w x} := ⟨fun x => hw x.property.1⟩
      simp
  have hb := count_cover (fun x : Fin k → V => HitHigh Φ a x) Q _ _ (fun x hx => hx) h
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W), pow_succ, mul_left_comm] at hb
  exact Nat.le_of_mul_le_mul_left hb (pow_pos Nat.card_pos _)

/-- If the tuple incidences cover the entire space, there are many
nonzero low-rank forms. Here the constant four improves on six. -/
theorem many_low (Φ : W → V →ₗ[K] Dual K V) (halt : ∀ w x, Φ w x x = 0)
    (hcov : ∀ x : Fin k → V, ∃ w, Φ w ≠ 0 ∧ Vanishes (Φ w) x)
    (ha : a ≤ k) (hd : k+(finrank K W+1) ≤ a*(k-a)) :
    Nat.card K ^ k ≤ Nat.card (Subtype (Low Φ a)) * (4 * Nat.card K) := by
  have : Finite V := Module.finite_of_finite K
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have h := count_or (fun _ : Fin k → V => True) (HitLow Φ a) (HitHigh Φ a) (by
    intro x _
    obtain ⟨w,hw,hx⟩ := hcov x
    rcases lt_or_ge (finrank K (LinearMap.range (Φ w))) (2*a) with hl|hh
    · exact Or.inl ⟨w,⟨hw,hl⟩,hx⟩
    · exact Or.inr ⟨w,hh,hx⟩)
  rw [Nat.card_subtype_true] at h
  change Nat.card (Fin k → V) ≤ Nat.card {x : Fin k → V // HitLow Φ a x} +
    Nat.card {x : Fin k → V // HitHigh Φ a x} at h
  have h₂ := (Nat.mul_le_mul_left _ hq).trans (hit_high Φ ha hd)
  have h₃ : Nat.card (Fin k → V) ≤ 2 * Nat.card {x : Fin k → V // HitLow Φ a x} := by
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos : 0 < Nat.card (Fin k → V))
  calc
    _ ≤ (2 * Nat.card {x : Fin k → V // HitLow Φ a x}) * Nat.card K ^ k :=
      Nat.mul_le_mul_right _ h₃
    _ = 2 * (Nat.card {x : Fin k → V // HitLow Φ a x} * Nat.card K ^ k) := mul_assoc _ _ _
    _ ≤ 2 * (Nat.card (Subtype (Low Φ a)) * (2 * Nat.card K * Nat.card (Fin k → V))) :=
      Nat.mul_le_mul_left _ (hit_low Φ halt a k)
    _ = _ := by ring

/-- The span has dimension at least k-3 over any finite field. -/
theorem lowSpan_dim (Φ : W → V →ₗ[K] Dual K V) (halt : ∀ w x, Φ w x x = 0)
    (hcov : ∀ x : Fin k → V, ∃ w, Φ w ≠ 0 ∧ Vanishes (Φ w) x)
    (ha : a ≤ k) (hd : k+(finrank K W+1) ≤ a*(k-a)) :
    k-3 ≤ finrank K (lowSpan Φ a) := by
  have : Finite W := Module.finite_of_finite K
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  let i : Subtype (Low Φ a) → lowSpan Φ a :=
    fun w => ⟨w.val,Submodule.subset_span w.property⟩
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (congrArg (fun y : lowSpan Φ a => y.val) e)
  have hc := Nat.card_le_card_of_injective i hi
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥(lowSpan Φ a))] at hc
  have h₄ : 4 * Nat.card K ≤ Nat.card K ^ 3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
  have h := (many_low Φ halt hcov ha hd).trans (Nat.mul_le_mul hc h₄)
  rw [← pow_add, Nat.pow_le_pow_iff_right (show 1 < Nat.card K from hq)] at h
  omega

omit [FiniteDimensional K V] in
/-- Select independent parameters among the low-rank forms themselves. -/
theorem independent_of_dim (Φ : W → V →ₗ[K] Dual K V) {h : ℕ}
    (hd : h ≤ finrank K (lowSpan Φ a)) :
    ∃ f : Fin h → W, LinearIndependent K f ∧ ∀ i, Low Φ a (f i) := by
  classical
  have : Finite W := Module.finite_of_finite K
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K {w | Low Φ a w}
  let := Fintype.ofFinite s
  have hc : Fintype.card (Fin h) ≤ Fintype.card s := by
    rw [Fintype.card_fin, ← finrank_span_eq_card hi,
      show Set.range ((↑) : s → W) = s by ext; simp, he]
    exact hd
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun i => (ι i).val,hi.comp ι ι.injective,fun i => hs (ι i).property⟩

omit [Finite K] [FiniteDimensional K W] [FiniteDimensional K V] in
/-- A nonzero functional witnessing the failure of a k-tuple to generate
all bracket values. -/
theorem witness (β : V →ₗ[K] V →ₗ[K] W) (hfull : Submodule.map₂ β ⊤ ⊤ = ⊤)
    (hmin : ∀ U : Submodule K V, finrank K U ≤ k → Submodule.map₂ β U U ≠ ⊤)
    (x : Fin k → V) :
    ∃ L : Dual K W, β.compr₂ L ≠ 0 ∧ Vanishes (β.compr₂ L) x := by
  let U := Submodule.span K (Set.range x)
  have hU : finrank K U ≤ k := by simpa [Set.finrank,U] using finrank_range_le_card (R := K) x
  have he : (Submodule.map₂ β U U).dualAnnihilator ≠ ⊥ :=
    mt Submodule.dualAnnihilator_eq_bot_iff.mp (hmin U hU)
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  rw [Submodule.mem_dualAnnihilator] at hL
  refine ⟨L,?_,?_⟩
  · intro e
    have hl : Submodule.map₂ β ⊤ ⊤ ≤ LinearMap.ker L := by
      apply Submodule.map₂_le.mpr
      intro v _ w _
      exact LinearMap.congr_fun (LinearMap.congr_fun e v) w
    rw [hfull, top_le_iff, LinearMap.ker_eq_top] at hl
    exact hne hl
  · intro i j
    exact hL _ (Submodule.apply_mem_map₂ β (Submodule.subset_span ⟨i,rfl⟩)
      (Submodule.subset_span ⟨j,rfl⟩))

/-- For the generating dimension s = k+1, choose the first s-4
coordinates on the commutator quotient to be low-rank forms. -/
theorem independent (β : V →ₗ[K] V →ₗ[K] W) (halt : ∀ x, β x x = 0)
    (hfull : Submodule.map₂ β ⊤ ⊤ = ⊤)
    (hmin : ∀ U : Submodule K V, finrank K U ≤ k → Submodule.map₂ β U U ≠ ⊤)
    (ha : a ≤ k) (hd : k+(finrank K W+1) ≤ a*(k-a)) :
    ∃ L : Fin (k-3) → Dual K W, LinearIndependent K L ∧
      ∀ i, finrank K (LinearMap.range (β.compr₂ (L i))) < 2*a := by
  let Φ : Dual K W → V →ₗ[K] Dual K V := fun L => β.compr₂ L
  have halt' : ∀ L x, Φ L x x = 0 := by
    intro L x
    change L (β x x) = 0
    rw [halt, map_zero]
  have hd' : k+(finrank K (Dual K W)+1) ≤ a*(k-a) := by
    rwa [Subspace.dual_finrank_eq]
  have hs := lowSpan_dim Φ halt' (witness β hfull hmin) ha hd'
  obtain ⟨L,hL,hB⟩ := independent_of_dim Φ hs
  exact ⟨L,hL,fun i => (hB i).2⟩

omit [Finite K] in
/-- Extend an ordered basis without changing the order of its vectors. -/
theorem extend_basis (U : Submodule K V) {d h : ℕ} (hd : finrank K V = d)
    (hs : h ≤ d) (u : Basis (Fin h) K U) :
    ∃ b : Basis (Fin d) K V, ∀ i : Fin h, b (i.castLE hs) = (u i : V) := by
  obtain ⟨T,hT⟩ := U.exists_isCompl
  have he : h + finrank K T = d := by
    have eq := (Submodule.finrank_add_eq_of_isCompl hT).trans hd
    rwa [finrank_eq_card_basis u,Fintype.card_fin] at eq
  let e : Fin h ⊕ Fin (finrank K T) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr he)
  let b := (((u.prod (finBasis K T)).map (U.prodEquivOfIsCompl T hT)).reindex e)
  refine ⟨b,?_⟩
  have he' : ∀ i : Fin h, e.symm (i.castLE hs) = Sum.inl i := by
    intro i
    exact e.symm_apply_eq.mpr (by apply Fin.ext; rfl)
  intro i
  simp [b,he',Submodule.coe_prodEquivOfIsCompl']

omit [Finite K] in
/-- A basis indexed by Fin with an initial segment spanning any prescribed
subspace. -/
theorem prefix_basis (U : Submodule K V) {d : ℕ} (hd : finrank K V = d)
    (hs : finrank K U ≤ d) :
    ∃ b : Basis (Fin d) K V,
      Submodule.span K (Set.range fun i : Fin (finrank K U) => b (i.castLE hs)) = U := by
  obtain ⟨b,hb⟩ := extend_basis U hd hs (finBasis K U)
  refine ⟨b,?_⟩
  have he : (fun i : Fin (finrank K U) => b (i.castLE hs)) =
      Subtype.val ∘ (finBasis K U) := funext hb
  rw [he, Set.range_comp]
  exact (Submodule.span_val_image_eq_iff U _).mpr (finBasis K U).span_eq

omit [Finite K] in
/-- Realize the prescribed independent functionals as the first coordinates
of a basis of the original space. -/
theorem initial_coords {b h : ℕ} (L : Fin h → Dual K W)
    (hi : LinearIndependent K L) (hb : finrank K W = b) (hs : h ≤ b) :
    ∃ w : Basis (Fin b) K W, ∀ i : Fin h, w.coord (i.castLE hs) = L i := by
  have hd := (Subspace.dual_finrank_eq (K := K) (V := W)).trans hb
  obtain ⟨l,hl⟩ := extend_basis _ hd hs (Basis.span hi)
  let w := l.dualBasis.map (Module.evalEquiv K W).symm
  refine ⟨w,?_⟩
  intro i
  have e : w.coord (i.castLE hs) = l (i.castLE hs) := by
    apply LinearMap.ext
    intro x
    change l.dualBasis.repr ((Module.evalEquiv K W) x) (i.castLE hs) = _
    rw [Basis.dualBasis_repr]
    rfl
  rw [e,hl,Basis.coe_span_apply]

/-- Output coordinates suitable for recording the low-rank matrices. -/
theorem adapted_coordinates (β : V →ₗ[K] V →ₗ[K] W) (halt : ∀ x, β x x = 0)
    (hfull : Submodule.map₂ β ⊤ ⊤ = ⊤)
    (hmin : ∀ U : Submodule K V, finrank K U ≤ k → Submodule.map₂ β U U ≠ ⊤)
    {b : ℕ} (hb : finrank K W = b)
    (ha : a ≤ k) (hd : k+(b+1) ≤ a*(k-a)) :
    ∃ (hs : k-3 ≤ b) (w : Basis (Fin b) K W), ∀ i : Fin (k-3),
      finrank K (LinearMap.range (β.compr₂ (w.coord (i.castLE hs)))) < 2*a := by
  obtain ⟨L,hi,hL⟩ := independent β halt hfull hmin ha (by rwa [hb])
  have hs : k-3 ≤ b := by
    simpa only [Fintype.card_fin, Subspace.dual_finrank_eq,hb] using hi.fintype_card_le_finrank
  obtain ⟨w,hw⟩ := initial_coords L hi hb hs
  refine ⟨hs,w,fun i => ?_⟩
  rw [hw]
  exact hL i

omit [Finite K] [FiniteDimensional K W] in
/-- Realize the least generating dimension by an initial segment of the
ordered basis. This also includes the zero commutator quotient. -/
theorem minimal_basis (β : V →ₗ[K] V →ₗ[K] W) (hfull : Submodule.map₂ β ⊤ ⊤ = ⊤)
    {d : ℕ} (hd : finrank K V = d) :
    ∃ (s : ℕ) (hs : s ≤ d) (b : Basis (Fin d) K V),
      Submodule.span K (Set.range fun ij : Fin s × Fin s =>
        β (b (ij.1.castLE hs)) (b (ij.2.castLE hs))) = ⊤ ∧
      ∀ U : Submodule K V, finrank K U < s → Submodule.map₂ β U U ≠ ⊤ := by
  classical
  have h : ∃ t : ℕ, ∃ U : Submodule K V, finrank K U = t ∧ Submodule.map₂ β U U = ⊤ :=
    ⟨_,⊤,rfl,hfull⟩
  obtain ⟨U,hU,hβ⟩ := Nat.find_spec h
  have hs : finrank K U ≤ d := U.finrank_le.trans_eq hd
  obtain ⟨b,hb⟩ := prefix_basis U hd hs
  refine ⟨_,hs,b,?_,?_⟩
  · rw [← hb, Submodule.map₂_span_span] at hβ
    rw [← hβ]
    congr 1
    ext w
    simp only [Set.mem_range, Set.mem_image2, Prod.exists]
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  · intro T hT he
    exact (Nat.find_min h (hT.trans_eq hU)) ⟨T,rfl,he⟩

omit [Finite K] [FiniteDimensional K W] [FiniteDimensional K V] in
/-- Only the strictly upper triangular entries are needed. The index type
agrees with the ordered commutator slots. -/
theorem upper_triangle (β : V →ₗ[K] V →ₗ[K] W) (halt : ∀ x, β x x = 0)
    {s : ℕ} (v : Fin s → V) :
    Submodule.span K (Set.range fun t : Σ j : Fin s, Fin j.val =>
      β (v ⟨t.2.val,lt_trans t.2.isLt t.1.isLt⟩) (v t.1)) =
    Submodule.span K (Set.range fun t : Fin s × Fin s => β (v t.1) (v t.2)) := by
  let U := Submodule.span K (Set.range fun t : Σ j : Fin s, Fin j.val =>
      β (v ⟨t.2.val,lt_trans t.2.isLt t.1.isLt⟩) (v t.1))
  have h : ∀ i j : Fin s, i < j → β (v i) (v j) ∈ U :=
    fun i j hij => Submodule.subset_span ⟨⟨j,⟨i.val,hij⟩⟩,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Submodule.subset_span ⟨(⟨t.2.val,lt_trans t.2.isLt t.1.isLt⟩,t.1),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change β (v i) (v j) ∈ U
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact h i j hij
    · rw [halt]
      exact U.zero_mem
    · have he := halt (v j + v i)
      simp only [map_add,LinearMap.add_apply,halt,zero_add,add_zero] at he
      rw [eq_neg_of_add_eq_zero_left he]
      exact U.neg_mem (h j i hji)

/-- Choose input and output bases simultaneously for the large-s case.
The hypothesis on k = s-1 has the form supplied by Tail.sample_size.
In the small case only the generating basis is needed. -/
theorem sims_bases (β : V →ₗ[K] V →ₗ[K] W) (halt : ∀ x, β x x = 0)
    (hfull : Submodule.map₂ β ⊤ ⊤ = ⊤)
    {b d : ℕ} (hd : finrank K V = d) (hb : finrank K W = b) (hbn : b ≤ n) (ha : 2 ≤ a)
    (hsample : ∀ k : ℕ, n ≤ 100000000000000000*k →
      2*a ≤ k ∧ k+1+3*n ≤ a*(k-a)) :
    ∃ (s : ℕ) (hs : s ≤ d) (v : Basis (Fin d) K V),
      Submodule.span K (Set.range fun t : Σ j : Fin s, Fin j.val =>
        β (v ⟨t.2.val,lt_of_lt_of_le (lt_trans t.2.isLt t.1.isLt) hs⟩)
          (v (t.1.castLE hs))) = ⊤ ∧
      (∀ U : Submodule K V, finrank K U < s → Submodule.map₂ β U U ≠ ⊤) ∧
      (100000000000000000*(s-1) < n ∨
        (4 ≤ s ∧ ∃ (h : s-4 ≤ b) (w : Basis (Fin b) K W), ∀ i : Fin (s-4),
          finrank K (LinearMap.range (β.compr₂ (w.coord (i.castLE h)))) < 2*a)) := by
  obtain ⟨s,hs,v,hv,hmin⟩ := minimal_basis β hfull hd
  refine ⟨s,hs,v,?_,hmin,?_⟩
  · exact (upper_triangle β halt (fun i : Fin s => v (i.castLE hs))).trans hv
  · by_cases h : n ≤ 100000000000000000*(s-1)
    · obtain ⟨ha',hc⟩ := hsample _ h
      refine Or.inr ⟨by omega,?_⟩
      rw [show s-4 = s-1-3 by omega]
      exact adapted_coordinates (k := s-1) β halt hfull
        (fun U hu => hmin U (by omega)) hb (by omega) (by omega)
    · exact Or.inl (lt_of_not_ge h)

#print axioms tuple_bound
#print axioms nonzero_bound
#print axioms high_bound
#print axioms many_low
#print axioms lowSpan_dim
#print axioms independent_of_dim
#print axioms witness
#print axioms independent
#print axioms initial_coords
#print axioms adapted_coordinates
#print axioms prefix_basis
#print axioms minimal_basis
#print axioms upper_triangle
#print axioms sims_bases

end Porc.Isotropic
