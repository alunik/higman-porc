import Porc.Isotropic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Commutator records in DirectTail §3.2. The independent low-rank
functionals are allowed to vary with the record. Charging for these
functionals directly avoids having to choose adapted group generators.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.Compression
open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  {r d h b w a s n : ℕ}

/-- A rank at most r bilinear form costs two rectangular matrices. -/
abbrev Factors (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r : ℕ) :=
  (V →ₗ[K] (Fin r → K)) × ((Fin r → K) →ₗ[K] Dual K V)

omit [FiniteDimensional K W] in
theorem factorMap (B : V →ₗ[K] W) (hr : finrank K (LinearMap.range B) ≤ r) :
    ∃ c : (V →ₗ[K] (Fin r → K)) × ((Fin r → K) →ₗ[K] W), c.2.comp c.1 = B := by
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank K (LinearMap.range B) ≤ finrank K (Fin r → K) by simpa using hr)
  obtain ⟨j,hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨⟨i.comp B.rangeRestrict, (LinearMap.range B).subtype.comp j⟩, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg (LinearMap.range B).subtype (LinearMap.congr_fun hj (B.rangeRestrict x))

theorem factor (B : V →ₗ[K] Dual K V) (hr : finrank K (LinearMap.range B) ≤ r) :
    ∃ c : Factors K V r, c.2.comp c.1 = B :=
  factorMap B hr

theorem card_factors [Finite K] (hd : finrank K V = d) :
    Nat.card (Factors K V r) = Nat.card K ^ (2*r*d) := by
  rw [Factors, Nat.card_prod, Module.natCard_eq_pow_finrank (K := K),
    Module.natCard_eq_pow_finrank (K := K) (V := (Fin r → K) →ₗ[K] Dual K V), ← pow_add]
  simp only [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self, hd]
  congr 1
  ring

/-- Project onto the common kernel, in coordinates. Together with the
given functionals this distinguishes all vectors of W. -/
theorem residual (L : Fin h → Dual K W) (hi : LinearIndependent K L)
    (hb : finrank K W = b) :
    ∃ R : W →ₗ[K] (Fin (b-h) → K), ∀ x y : W,
      (∀ i, L i x = L i y) → R x = R y → x = y := by
  let U := Submodule.span K (Set.range L)
  let D := U.dualCoannihilator
  have hu : finrank K U = h := by simpa [U] using finrank_span_eq_card hi
  have he : finrank K D = b-h := by
    have ht := Subspace.finrank_add_finrank_dualCoannihilator_eq U
    dsimp only [D]
    omega
  obtain ⟨i,hinj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank K D ≤ finrank K (Fin (b-h) → K) by simp [he])
  obtain ⟨j,hj⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  refine ⟨i.comp j, fun x y hl hr => ?_⟩
  have hx : x-y ∈ D := by
    rw [show D = U.dualCoannihilator from rfl, Submodule.mem_dualCoannihilator]
    have hk : U ≤ LinearMap.ker (Dual.eval K W (x-y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      change L t (x-y) = 0
      rw [map_sub, hl, sub_self]
    exact fun _ hf => hk hf
  have hz : j (x-y) = 0 := by rw [map_sub, hinj hr, sub_self]
  have ht : j (x-y) = (⟨x-y,hx⟩ : D) := LinearMap.congr_fun hj ⟨x-y,hx⟩
  exact sub_eq_zero.mp (congrArg D.subtype (ht.symm.trans hz))

/-- Ordered commutator slots, with smaller index first. -/
abbrev Slots (d : ℕ) := Σ j : Fin d, Fin j.val

theorem card_slots (d : ℕ) : Nat.card (Slots d) = d.choose 2 := by
  rw [Slots, Nat.card_sigma]
  simp only [Nat.card_fin]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ]
    simpa only [Fin.val_castSucc, Fin.val_last, Nat.choose_one_right, add_comm] using
      congrArg (fun n => n + d) ih

def first (t : Slots d) : Fin d := ⟨t.2.val, lt_trans t.2.isLt t.1.isLt⟩


/-- The values in the quotient W, tested against h independent functionals.
Only the upper triangle of the forms needs to agree. -/
def Low (v : Fin d → V) (c : Slots d → W) (h r : ℕ) : Prop :=
  ∃ L : Fin h → Dual K W, LinearIndependent K L ∧
    ∀ i, ∃ B : V →ₗ[K] Dual K V, finrank K (LinearMap.range B) ≤ r ∧
      ∀ t, L i (c t) = B (v (first t)) (v t.1)

variable {T X : Type*} [Finite T] [Finite K]

/-- A family of records, with the part below the elementary abelian
quotient stored separately in T. No independence between slots is assumed. -/
theorem count (v : Fin d → V) (c : X → Slots d → W) (tail : X → Slots d → T)
    (hd : finrank K V = d) (hb : finrank K W = b) (hbw : b ≤ w)
    (ht : Nat.card T ≤ Nat.card K ^ (w-b))
    (hrec : ∀ x y, c x = c y → tail x = tail y → x = y)
    (hlow : ∀ x, Low (K := K) v (c x) h r) :
    Nat.card X ≤ Nat.card K ^ ((w-h)*d.choose 2 + b*h + 2*r*d*h) := by
  classical
  by_cases hx : Nonempty X
  case neg =>
    have : IsEmpty X := not_nonempty_iff.mp hx
    simp
  unfold Low at hlow
  choose L hi hL using hlow
  choose B hr hB using hL
  choose F hF using fun x i => factor (B x i) (hr x i)
  have hhb : h ≤ b := by
    have hh := (hi hx.some).fintype_card_le_finrank
    simpa only [Fintype.card_fin, Subspace.dual_finrank_eq, hb] using hh
  let I := {l : Fin h → Dual K W // LinearIndependent K l}
  choose R hR using fun l : I => residual l.val l.property hb
  let A (x : X) : I := ⟨L x, hi x⟩
  let Z (x : X) (t : Slots d) := R (A x) (c x t)
  let D := (Fin h → Dual K W) × (Fin h → Factors K V r) ×
    (Slots d → Fin (b-h) → K) × (Slots d → T)
  have : Finite (Dual K W) := Module.finite_of_finite K
  have : Finite (V →ₗ[K] (Fin r → K)) := Module.finite_of_finite K
  have : Finite ((Fin r → K) →ₗ[K] Dual K V) := Module.finite_of_finite K
  let code (x : X) : D := (L x, F x, Z x, tail x)
  have hc : Function.Injective code := by
    intro x y e
    obtain ⟨eL,eF,eZ,et⟩ := (show L x = L y ∧ F x = F y ∧ Z x = Z y ∧
      tail x = tail y by simpa only [code, D, Prod.mk.injEq] using e)
    refine hrec x y ?_ et
    funext t
    apply hR (A x)
    · intro i
      change L x i (c x t) = L x i (c y t)
      rw [hB, eL, hB, ← hF x i, ← hF y i, eF]
    · have ea : A x = A y := Subtype.ext eL
      have ez := congrFun eZ t
      unfold Z at ez
      rw [← ea] at ez
      exact ez
  refine (Nat.card_le_card_of_injective code hc).trans ?_
  dsimp only [D]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fun, Nat.card_fun (α := Slots d) (β := T), Nat.card_fun, card_slots,
    Nat.card_fin, Nat.card_fin, card_factors hd,
    Module.natCard_eq_pow_finrank (K := K) (V := Dual K W), Subspace.dual_finrank_eq, hb]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ht (d.choose 2))))).trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  rw [← Nat.add_mul, show b-h+(w-b) = w-h by omega]
  exact le_of_eq (by ring)

/-- Exponent comparison for the large-s case. Keeping the term sN_d on
the left avoids truncated subtraction even when s exceeds w. -/
theorem exponent (hd : d ≤ n) (hb : b ≤ n) (hh : h ≤ b) (hw : b ≤ w)
    (hs : s ≤ h + 4) :
    ((w-h)*d.choose 2 + b*h + 2*(2*a)*d*h) + s*d.choose 2 ≤
      w*d.choose 2 + (4*a+5)*n^2 := by
  have hn := hh.trans hb
  have hc := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd 2)
  have h1 : (w-h+s)*d.choose 2 ≤ (w+4)*d.choose 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : b*h ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul hb hn
  have h3 : d*h ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul hd hn
  calc
    _ = (w-h+s)*d.choose 2 + b*h + 4*a*(d*h) := by ring
    _ ≤ (w+4)*d.choose 2 + n^2 + 4*a*n^2 :=
      Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.mul_le_mul_left _ h3)
    _ = w*d.choose 2 + 4*d.choose 2 + n^2 + 4*a*n^2 := by ring
    _ ≤ w*d.choose 2 + 4*n^2 + n^2 + 4*a*n^2 := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 hc) _) _) _
    _ = _ := by ring

/-- Large-s commutator cost with h = s - 4 and rank cap 2a. -/
theorem count_large (v : Fin d → V) (c : X → Slots d → W) (tail : X → Slots d → T)
    (hd : finrank K V = d) (hb : finrank K W = b) (hbw : b ≤ w)
    (ht : Nat.card T ≤ Nat.card K ^ (w-b))
    (hrec : ∀ x y, c x = c y → tail x = tail y → x = y)
    (hlow : ∀ x, Low (K := K) v (c x) (s-4) (2*a))
    (hdn : d ≤ n) (hbn : b ≤ n) :
    Nat.card X * Nat.card K ^ (s*d.choose 2) ≤
      Nat.card K ^ (w*d.choose 2 + (4*a+5)*n^2) := by
  by_cases hx : Nonempty X
  case neg =>
    have : IsEmpty X := not_nonempty_iff.mp hx
    simp
  obtain ⟨L,hi,_⟩ := hlow hx.some
  have hh : s-4 ≤ b := by
    simpa only [Fintype.card_fin, Subspace.dual_finrank_eq, hb] using hi.fintype_card_le_finrank
  refine (Nat.mul_le_mul_right _ (count v c tail hd hb hbw ht hrec hlow)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (exponent hdn hbn hh hbw (by omega))

variable {G : Type*}

/-- The simpler cost with no rank saving. -/
theorem count_unrestricted (c : X → Slots d → G) (hc : Function.Injective c)
    (hw : Nat.card G = Nat.card K ^ w) :
    Nat.card X ≤ Nat.card K ^ (w*d.choose 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hw ▸ pow_ne_zero _ Nat.card_pos.ne')
  refine (Nat.card_le_card_of_injective c hc).trans ?_
  rw [Nat.card_fun, card_slots, hw, pow_mul]

/-- Full commutator words in a group G of order q^w, projected to the
elementary abelian quotient W. Factoring out the quotient costs w-b
digits per slot even if G itself is nonabelian. -/
theorem count_quotient [Group G] (v : Fin d → V) (c : X → Slots d → G) (hc : Function.Injective c)
    (π : G →* Multiplicative W) (hπ : Function.Surjective π)
    (hd : finrank K V = d) (hb : finrank K W = b) (hw : Nat.card G = Nat.card K ^ w)
    (hlow : ∀ x, Low (K := K) v (fun t => (π (c x t)).toAdd) (s-4) (2*a))
    (hdn : d ≤ n) (hwn : w ≤ n) :
    Nat.card X * Nat.card K ^ (s*d.choose 2) ≤
      Nat.card K ^ (w*d.choose 2 + (4*a+5)*n^2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hw ▸ pow_ne_zero _ Nat.card_pos.ne')
  have he := Subgroup.card_ker_mul_card_of_surjective hπ
  change Nat.card π.ker * Nat.card W = Nat.card G at he
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W), hb, hw] at he
  have hbw : b ≤ w := by
    apply (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := K))).mp
    exact (Nat.le_mul_of_pos_left _ (Nat.card_pos : 0 < Nat.card π.ker)).trans_eq he
  have ht : Nat.card π.ker ≤ Nat.card K ^ (w-b) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos Nat.card_pos b : 0 < Nat.card K ^ b)
    rw [he, ← pow_add, Nat.sub_add_cancel hbw]
  choose f hf using hπ
  let tail (x : X) (t : Slots d) : π.ker :=
    ⟨c x t / f (π (c x t)), by rw [MonoidHom.mem_ker, map_div, hf, div_self']⟩
  refine count_large v _ tail hd hb hbw ht ?_ hlow hdn (hbw.trans hwn)
  intro x y eq eq'
  apply hc
  funext t
  have et : π (c x t) = π (c y t) := congrFun eq t
  have ez : c x t / f (π (c x t)) = c y t / f (π (c y t)) :=
    congrArg Subtype.val (congrFun eq' t)
  rw [et] at ez
  exact div_left_inj.mp ez

/-- An adapted record already has h low-rank output coordinates. The
exponent here matches the matrix and commutator terms of Tail.Rejected.of_sims
for r = 2*sampleRank and h = s-4. -/
theorem count_adapted (v : Fin d → V) (c : X → Fin h → Slots d → K)
    (tail : X → Slots d → T) (hd : finrank K V = d)
    (ht : Nat.card T ≤ Nat.card K ^ (w-h))
    (hrec : ∀ x y, c x = c y → tail x = tail y → x = y)
    (hlow : ∀ x i, ∃ B : V →ₗ[K] Dual K V, finrank K (LinearMap.range B) ≤ r ∧
      ∀ t, c x i t = B (v (first t)) (v t.1)) :
    Nat.card X ≤ Nat.card K ^ (2*r*d*h + (w-h)*d.choose 2) := by
  choose B hr hB using hlow
  choose F hF using fun x i => factor (B x i) (hr x i)
  have : Finite (V →ₗ[K] (Fin r → K)) := Module.finite_of_finite K
  have : Finite ((Fin r → K) →ₗ[K] Dual K V) := Module.finite_of_finite K
  let code (x : X) := (F x,tail x)
  have hc : Function.Injective code := by
    intro x y e
    obtain ⟨eF,et⟩ := Prod.mk.inj e
    refine hrec x y ?_ et
    funext i t
    rw [hB, hB, ← hF x i, ← hF y i, eF]
  refine (Nat.card_le_card_of_injective code hc).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, card_slots, Nat.card_fin,
    card_factors hd, pow_add, pow_mul _ _ h, pow_mul _ _ (d.choose 2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

/-- Combine tuple incidence with the full word count. The map β may vary
with the commutator record. The integer k is one less than the minimal
generating dimension. -/
theorem count_minimal [Group G] {k : ℕ}
    (v : Fin d → V) (c : X → Slots d → G) (hc : Function.Injective c)
    (π : G →* Multiplicative W) (hπ : Function.Surjective π)
    (hd : finrank K V = d) (hb : finrank K W = b) (hw : Nat.card G = Nat.card K ^ w)
    (β : X → V →ₗ[K] V →ₗ[K] W)
    (hβ : ∀ x t, (π (c x t)).toAdd = β x (v (first t)) (v t.1))
    (halt : ∀ x u, β x u u = 0)
    (hfull : ∀ x, Submodule.map₂ (β x) ⊤ ⊤ = ⊤)
    (hmin : ∀ x (U : Submodule K V), finrank K U ≤ k → Submodule.map₂ (β x) U U ≠ ⊤)
    (ha : a ≤ k) (hsize : k+(b+1) ≤ a*(k-a)) (hdn : d ≤ n) (hwn : w ≤ n) :
    Nat.card X * Nat.card K ^ ((k+1)*d.choose 2) ≤
      Nat.card K ^ (w*d.choose 2 + (4*a+5)*n^2) := by
  refine count_quotient v c hc π hπ hd hb hw ?_ hdn hwn
  intro x
  obtain ⟨L,hL,hR⟩ := Isotropic.independent (β x) (halt x) (hfull x) (hmin x) ha
    (by rwa [hb])
  rw [show k+1-4 = k-3 by omega]
  refine ⟨L,hL,fun i => ⟨(β x).compr₂ (L i), (hR i).le, fun t => ?_⟩⟩
  exact congrArg (L i) (hβ x t)

#print axioms factor
#print axioms count
#print axioms count_large
#print axioms count_quotient
#print axioms count_adapted
#print axioms count_minimal
end Porc.Compression
