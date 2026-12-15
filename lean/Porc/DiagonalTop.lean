import Porc.TopBound
import Mathlib.LinearAlgebra.StdBasis
import Porc.Elementary
import Porc.ModelTests

/-!
Diagonal coordinates on the split top with an arbitrary prescribed list of weights.
When the lower bounds on the multiplicities exhaust the order of a group,
the same coordinates describe the group itself.
-/

set_option autoImplicit false

noncomputable section

namespace Porc.Top

variable {G ι : Type*} [Group G] (p : ℕ) [Fact p.Prime] (g : MulAut G)

private def vectorCoordinates {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (I : Type*) [Finite I] (h : Nat.card V = p ^ Nat.card I) :
    V ≃+ (I → ZMod p) := by
  let _ := Fintype.ofFinite I
  exact (LinearEquiv.ofFinrankEq V (I → ZMod p) (R := ZMod p) (by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card]
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [Nat.card_zmod, h] at hc
    exact hc.symm)).toAddEquiv

private def blockCoordinates [Finite G] (b : (ZMod p)ˣ) (I : Type*) [Finite I]
    (h : Nat.card I = e p g b) :
    G ⧸ K p g b ≃* Multiplicative (I → ZMod p) := by
  letI := quotientCommGroup p g b
  letI : Module (ZMod p) (Additive (G ⧸ K p g b)) :=
    AddCommGroup.zmodModule fun v => quotient_pow p g b v.toMul
  have hc : Nat.card (Additive (G ⧸ K p g b)) = p ^ Nat.card I := by
    rw [h]
    exact card_quotient_K p g b
  let f := vectorCoordinates p I hc
  exact {
    toFun x := Multiplicative.ofAdd (f (Additive.ofMul x))
    invFun y := (f.symm y.toAdd).toMul
    left_inv x := congrArg Additive.toMul (f.symm_apply_apply (Additive.ofMul x))
    right_inv y := congrArg Multiplicative.ofAdd (f.apply_symm_apply y.toAdd)
    map_mul' x y := congrArg Multiplicative.ofAdd (map_add f (Additive.ofMul x) (Additive.ofMul y)) }

variable (a : ι → (ZMod p)ˣ)

private def assemble [Finite G] [Fintype ι]
    (he : ∀ b, Nat.card {i // a i = b} = e p g b) :
    ((b : (ZMod p)ˣ) → G ⧸ K p g b) ≃* Multiplicative (ι → ZMod p) := by
  let f := fun b => blockCoordinates p g b {i // a i = b} (he b)
  exact {
    toFun x := Multiplicative.ofAdd (fun i => (f (a i) (x (a i))).toAdd ⟨i,rfl⟩)
    invFun y b := (f b).symm (Multiplicative.ofAdd (fun i => y.toAdd i.val))
    left_inv x := by
      funext b
      apply (f b).injective
      rw [MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      funext i
      obtain ⟨i, rfl⟩ := i
      rfl
    right_inv y := by
      apply Multiplicative.toAdd.injective
      funext i
      simp
    map_mul' x y := by
      apply Multiplicative.toAdd.injective
      funext i
      simp }

variable [Fintype ι]

/-- The split top with one field coordinate for each occurrence of each weight. -/
def topCoordinates [Finite G] (he : ∀ b, Nat.card {i // a i = b} = e p g b) :
    G ⧸ D p g ≃* Multiplicative (ι → ZMod p) :=
  (splitEquiv p g).trans (assemble p g a he)

theorem topCoordinates_apply [Finite G] (he : ∀ b, Nat.card {i // a i = b} = e p g b)
    (x : G ⧸ D p g) (i : ι) :
    (topCoordinates p g a he (QuotientGroup.congr _ _ g (stable_D p g) x)).toAdd i =
      (a i : ZMod p) * (topCoordinates p g a he x).toAdd i := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (D p g) x
  let f := blockCoordinates p g (a i) {j // a j = a i} (he (a i))
  let q := QuotientGroup.mk' (K p g (a i))
  change (f (q (g z))).toAdd ⟨i,rfl⟩ = (a i : ZMod p) * (f (q z)).toAdd ⟨i,rfl⟩
  have hq : q (g z) = q z ^ (a i : ZMod p).val := quotient_scalar p g _ z
  rw [hq, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem fiber_card_sum : ∑ b, Nat.card {i // a i = b} = Fintype.card ι := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv a), Nat.card_eq_fintype_card]

theorem weights_exact (hc : Nat.card G = p ^ Fintype.card ι)
    (he : ∀ b, Nat.card {i // a i = b} ≤ e p g b) :
    ∀ b, Nat.card {i // a i = b} = e p g b := by
  have eq : ∑ b, Nat.card {i // a i = b} = ∑ b, e p g b :=
    le_antisymm (Finset.sum_le_sum (fun b _ => he b))
      (by rw [fiber_card_sum]; exact sum_e_le p g hc)
  exact fun b => (Finset.sum_eq_sum_iff_of_le (fun c _ => he c)).mp eq b (Finset.mem_univ b)

private theorem full_top_bijective (hc : Nat.card G = p ^ Fintype.card ι)
    (he : ∀ b, Nat.card {i // a i = b} ≤ e p g b) :
    Function.Bijective (QuotientGroup.mk' (D p g)) := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (hc ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨QuotientGroup.mk'_surjective _, ?_⟩
  rw [card_quotient_D, hc]
  simp_rw [← weights_exact p g a hc he]
  rw [fiber_card_sum]

/-- If the prescribed lower bounds exhaust the order of G, there is no
residual kernel left. These coordinates include all elements of G. -/
def weightCoordinates (hc : Nat.card G = p ^ Fintype.card ι)
    (he : ∀ b, Nat.card {i // a i = b} ≤ e p g b) :
    G ≃* Multiplicative (ι → ZMod p) := by
  letI : Finite G := Nat.finite_of_card_ne_zero
    (hc ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (MulEquiv.ofBijective _ (full_top_bijective p g a hc he)).trans
    (topCoordinates p g a (weights_exact p g a hc he))

theorem weightCoordinates_apply (hc : Nat.card G = p ^ Fintype.card ι)
    (he : ∀ b, Nat.card {i // a i = b} ≤ e p g b) (x : G) (i : ι) :
    (weightCoordinates p g a hc he (g x)).toAdd i =
      (a i : ZMod p) * (weightCoordinates p g a hc he x).toAdd i := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (hc ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact topCoordinates_apply p g a (weights_exact p g a hc he) (QuotientGroup.mk' (D p g) x) i


theorem generators_of_coordinates (F : G ≃* Multiplicative (ι → ZMod p))
    (hf : ∀ x i, (F (g x)).toAdd i = (a i : ZMod p) * (F x).toAdd i) :
    ∃ v : ι → G, Subgroup.closure (Set.range v) = ⊤ ∧
      ∀ i, g (v i) = v i ^ (a i : ZMod p).val := by
  classical
  let v := fun i : ι => F.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod p)))
  have coord (i j : ι) : (F (v i)).toAdd j = if j = i then 1 else 0 := by
    simp [v, Pi.single_apply]
  refine ⟨v, ?_, ?_⟩
  · let H := Subgroup.closure (Set.range v)
    apply (Subgroup.eq_top_iff' H).mpr
    intro x
    have hx : F x = ∏ i, F (v i) ^ ((F x).toAdd i).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, coord,
          ite_eq_left rfl, mul_one]
      · intro i _ hij
        rw [toAdd_pow, Pi.smul_apply, coord, ite_eq_right hij.symm, smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hm : F x ∈ H.map F.toMonoidHom := by
      rw [hx]
      exact Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _
        (show F (v i) ∈ H.map F.toMonoidHom from
          ⟨v i, Subgroup.subset_closure (Set.mem_range_self i), rfl⟩) _
    exact (Subgroup.mem_map_iff_mem (f := F.toMonoidHom) F.injective).mp hm
  · intro i
    apply F.injective
    apply Multiplicative.toAdd.injective
    funext j
    rw [hf, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, coord]
    by_cases hj : j = i
    · subst j
      rfl
    · rw [ite_eq_right hj, mul_zero, mul_zero]

theorem exists_weight_generators (hc : Nat.card G = p ^ Fintype.card ι)
    (he : ∀ b, Nat.card {i // a i = b} ≤ e p g b) :
    ∃ v : ι → G, Subgroup.closure (Set.range v) = ⊤ ∧
      ∀ i, g (v i) = v i ^ (a i : ZMod p).val :=
  generators_of_coordinates p g a _ (weightCoordinates_apply p g a hc he)

theorem exists_top_generators [Finite G] (he : ∀ b, Nat.card {i // a i = b} = e p g b) :
    ∃ v : ι → G ⧸ D p g, Subgroup.closure (Set.range v) = ⊤ ∧
      ∀ i, QuotientGroup.congr _ _ g (stable_D p g) (v i) = v i ^ (a i : ZMod p).val :=
  generators_of_coordinates p _ a _ (topCoordinates_apply p g a he)

variable {p} {I : Type*}

theorem fiber_card_sigma (w : I → (ZMod p)ˣ) (hw : Function.Injective w)
    (c : I → ℕ) (i : I) :
    Nat.card {u : Σ j, Fin (c j) // w u.1 = w i} = c i := by
  let f : Fin (c i) → {u : Σ j, Fin (c j) // w u.1 = w i} :=
    fun k => ⟨⟨i,k⟩, rfl⟩
  have h : Function.Bijective f := by
    constructor
    · intro k l hkl
      have he : (⟨i,k⟩ : Σ j, Fin (c j)) = ⟨i,l⟩ := congrArg Subtype.val hkl
      exact eq_of_heq (Sigma.mk.inj he).2
    · rintro ⟨⟨j,k⟩,hj⟩
      have hji : j = i := hw hj
      subst j
      exact ⟨k,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h), Nat.card_fin]

theorem fiber_card_sigma_top (w : I → (ZMod p)ˣ) (hw : Function.Injective w)
    (hs : ∀ b, b ∉ Set.range w → e p g b = 0) (b : (ZMod p)ˣ) :
    Nat.card {u : Σ i, Fin (e p g (w i)) // w u.1 = b} = e p g b := by
  by_cases hb : b ∈ Set.range w
  · obtain ⟨i, rfl⟩ := hb
    exact fiber_card_sigma w hw (fun j => e p g (w j)) i
  · have : IsEmpty {u : Σ i, Fin (e p g (w i)) // w u.1 = b} :=
      ⟨fun u => hb ⟨u.val.1, u.property⟩⟩
    rw [Nat.card_of_isEmpty, hs b hb]

/-- The pullback eigenspaces of the split quotient have the shifted
dimensions determined by its characters. -/
theorem finrank_quotient [Finite G] [Fintype I] [LinearOrder I]
    (hp : 2 < p) (g : MulAut G) (w : I → (ZMod p)ˣ) (hw : Function.Injective w)
    (h1 : 1 ∈ Set.range w) (hs : ∀ b, b ∉ Set.range w → e p g b = 0) (a : (ZMod p)ˣ) :
    Module.finrank (ZMod p) (LinearMap.ker (Cocycle.pull (ZMod p)
      (QuotientGroup.congr _ _ g (stable_D p g)) - (a : ZMod p) • LinearMap.id)) =
      Elementary.M w a (fun i => e p g (w i) + if w i = 1 then 1 else 0) := by
  classical
  let J := Σ i, Fin (e p g (w i))
  let z := fun j : J => w j.1
  have hz : ∀ b, Nat.card {j // z j = b} = e p g b := fiber_card_sigma_top g w hw hs
  let v := QuotientGroup.congr _ _ g (stable_D p g)
  let f := topCoordinates p g z hz
  let h : MulAut (Multiplicative (J → ZMod p)) := (f.symm.trans v).trans f
  have he (x) : f (v x) = h (f x) := by simp [h]
  have hact (x) i : (h x).toAdd i = (z i : ZMod p) * x.toAdd i := by
    obtain ⟨x,rfl⟩ := f.surjective x
    rw [← he]
    exact topCoordinates_apply p g z hz x i
  let b := Pi.basisFun (ZMod p) J
  have hg : ∀ j, Elementary.linearOfMul p h.toMonoidHom (b j) = (w j.1 : ZMod p) • b j := by
    intro j
    funext k
    change (h (Multiplicative.ofAdd (b j))).toAdd k = (w j.1 : ZMod p) * b j k
    rw [hact]
    by_cases hkj : k = j
    · subst k
      rfl
    · simp [b, hkj]
  have het (i : I) : e p h (w i) = e p g (w i) :=
    (Elementary.e_diagonal b z h hg (w i)).trans (hz _)
  refine (Cocycle.kernelEquiv (ZMod p) v h f he (a : ZMod p)).finrank_eq.symm.trans ?_
  refine (Elementary.finrank_shifted hp b w hw h1 (fun j : J => j.1) h hg a).trans ?_
  simp_rw [het]

#print axioms exists_top_generators
#print axioms exists_weight_generators
#print axioms finrank_quotient
#print axioms topCoordinates_apply
#print axioms weightCoordinates_apply

end Porc.Top
