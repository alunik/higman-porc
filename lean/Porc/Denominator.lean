import Porc.Gaussian
import Porc.GroupCount
import Porc.RowExtraction
import Porc.Reconstruct

/-!
A uniform denominator for marked groups of bounded length.
The group of automorphisms acts freely on ordered generating tuples.
Counting the shortest such tuples via the Frattini quotient shows that
even the single order |GL_d(p)| clears all weights of length at most d.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Denominator

open Subgroup Module Finset

variable {p d s : ℕ} {G : Type*} [Group G]

/-- Ordered generating tuples, including the empty tuple for the trivial group. -/
abbrev Generators (G : Type*) [Group G] (s : ℕ) :=
  {v : Fin s → G // Subgroup.closure (Set.range v) = ⊤}

private abbrev autAction (G : Type*) [Group G] (s : ℕ) :
    MulAction (MulAut G) (Generators G s) where
  smul g v := ⟨g ∘ v.val, by
    change Subgroup.closure (Set.range (g.toMonoidHom ∘ v.val)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure g.toMonoidHom,
      v.property, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr g.surjective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Every orbit of generating tuples is a copy of the automorphism group. -/
theorem card_aut_dvd_generators (G : Type*) [Group G] [Finite G] (s : ℕ) :
    Nat.card (MulAut G) ∣ Nat.card (Generators G s) := by
  let _ := autAction G s
  let _ : Fintype (MulAction.orbitRel.Quotient (MulAut G) (Generators G s)) :=
    Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits (MulAut G) (Generators G s)),
    Nat.card_sigma]
  apply Finset.dvd_sum
  intro o _
  let v := o.out
  let f : MulAut G → MulAction.orbit (MulAut G) v :=
    fun g => ⟨g • v, g, rfl⟩
  suffices Function.Bijective f from (Nat.card_congr (Equiv.ofBijective f this)).dvd
  constructor
  · intro g h he
    have hh : g.toMonoidHom = h.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense v.property
      rintro _ ⟨i, rfl⟩
      exact congrFun (congrArg Subtype.val (congrArg Subtype.val he)) i
    exact MulEquiv.ext fun x => DFunLike.congr_fun hh x
  · rintro ⟨v', g, rfl⟩
    exact ⟨g, rfl⟩

section Frattini

variable [Finite G]

theorem generators_iff (v : Fin s → G) :
    Subgroup.closure (Set.range v) = ⊤ ↔
      Subgroup.closure (Set.range (QuotientGroup.mk' (frattini G) ∘ v)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure]
  constructor
  · intro h
    rw [h, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  · intro h
    apply frattini_nongenerating
    rw [← QuotientGroup.ker_mk' (frattini G), ← Subgroup.comap_map_eq, h, Subgroup.comap_top]

private def splitLeft {α β : Type*} (P : α → Prop) :
    {x : α × β // P x.1} ≃ {a : α // P a} × β where
  toFun x := (⟨x.val.1, x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A generating tuple on the Frattini quotient can be lifted arbitrarily. -/
def generatorsEquiv (G : Type*) [Group G] [Finite G] (s : ℕ) :
    Generators G s ≃ Generators (G ⧸ frattini G) s × (Fin s → frattini G) := by
  let e : (Fin s → G) ≃ (Fin s → G ⧸ frattini G) × (Fin s → frattini G) :=
    ((Equiv.refl (Fin s)).arrowCongr
      (Subgroup.groupEquivQuotientProdSubgroup (s := frattini G))).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
  refine (Equiv.subtypeEquiv e ?_).trans
    (splitLeft (fun v : Fin s → G ⧸ frattini G => Subgroup.closure (Set.range v) = ⊤))
  intro v
  exact generators_iff v

variable [Fact p.Prime]

/-- All maximal subgroups contain the powers and commutators. -/
theorem frattini_relations (hG : IsPGroup p G) (x y : G) :
    x ^ p ∈ frattini G ∧ x * y * (y * x)⁻¹ ∈ frattini G := by
  let _ := hG.isNilpotent
  have hall : ∀ H : Subgroup G, IsCoatom H → x ^ p ∈ H ∧ x * y * (y * x)⁻¹ ∈ H := by
    intro H hH
    let _ : H.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom H hH
    have h : Nat.card (G ⧸ H) = p :=
      H.index_eq_card.symm.trans (hG.isCoatom_iff_index_eq_prime.mp hH)
    let _ := isCyclic_of_prime_card h
    let _ := IsCyclic.commGroup (α := G ⧸ H)
    constructor
    · apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' H (x ^ p) = 1
      rw [map_pow, ← h]
      exact pow_card_eq_one'
    · apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' H (x * y * (y * x)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one]
      exact mul_comm _ _
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  exact ⟨fun H hH => (hall H hH).1, fun H hH => (hall H hH).2⟩

abbrev quotientCommGroup (hG : IsPGroup p G) : CommGroup (G ⧸ frattini G) :=
  { (inferInstance : Group (G ⧸ frattini G)) with
    mul_comm := by
      intro u v
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) u
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) v
      have h : QuotientGroup.mk' (frattini G) (x * y * (y * x)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (frattini_relations hG x y).2
      rwa [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at h }

theorem quotient_pow (hG : IsPGroup p G) (x : G ⧸ frattini G) : x ^ p = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (frattini_relations hG u u).1

end Frattini

section Elementary

variable {V : Type*} [CommGroup V] [Fact p.Prime] [Module (ZMod p) (Additive V)]

theorem generators_span_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive V)]
    (v : Fin s → V) :
    Subgroup.closure (Set.range v) = ⊤ ↔
      Submodule.span (ZMod p) (Set.range (Additive.ofMul ∘ v)) = ⊤ := by
  let e : Subgroup V ≃o Submodule (ZMod p) (Additive V) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)
  constructor
  · intro h
    let W := Submodule.span (ZMod p) (Set.range (Additive.ofMul ∘ v))
    have hW : Subgroup.closure (Set.range v) ≤ e.symm W := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      change Additive.ofMul (v i) ∈ W
      exact Submodule.subset_span (show (Additive.ofMul (v i)) ∈
        Set.range (Additive.ofMul ∘ v) from ⟨i,rfl⟩)
    apply eq_top_iff.mpr
    rw [← e.map_top, ← h]
    exact e.le_symm_apply.mp hW
  · intro h
    have hW : Submodule.span (ZMod p) (Set.range (Additive.ofMul ∘ v)) ≤
        e (Subgroup.closure (Set.range v)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change v i ∈ Subgroup.closure (Set.range v)
      exact Subgroup.subset_closure (show v i ∈ Set.range v from ⟨i,rfl⟩)
    rw [h] at hW
    apply e.injective
    rw [e.map_top]
    exact eq_top_iff.mpr hW

theorem card_generators_elementary [Finite V]
    (hs : s = finrank (ZMod p) (Additive V)) :
    (Nat.card (Generators V s) : ℚ) = Gaussian.G p s := by
  have he : Generators V s ≃
      {v : Fin s → Additive V // LinearIndependent (ZMod p) v} := by
    refine Equiv.subtypeEquiv ((Equiv.refl (Fin s)).arrowCongr Additive.ofMul) ?_
    intro v
    rw [generators_span_iff p]
    have heq : Fintype.card (Fin s) = finrank (ZMod p) (Additive V) :=
      (Fintype.card_fin s).trans hs
    constructor
    · intro h
      exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge heq
    · intro h
      exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card h).trans heq)
  rw [Nat.card_congr he, Gaussian.card_independent, ZMod.card, ← hs]
  rfl

end Elementary

/-- Natural number whose rational cast is the scalar Gaussian denominator. -/
def gl (p d : ℕ) : ℕ := ∏ i ∈ range d, (p^d - p^i)

theorem cast_gl (hp : 2 ≤ p) (d : ℕ) : (gl p d : ℚ) = Gaussian.G p d := by
  unfold gl Gaussian.G
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega : 0 < p) (mem_range.mp hi).le)]
  simp

theorem gl_succ (hp : 2 ≤ p) (d : ℕ) :
    gl p (d+1) = (p^(d+1) - 1) * p^d * gl p d := by
  apply Nat.cast_injective (R := ℚ)
  rw [cast_gl hp, Gaussian.G_succ, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < p)), Nat.cast_one,
    Nat.cast_pow, Nat.cast_pow, cast_gl hp]

theorem gl_dvd (hp : 2 ≤ p) (hs : s ≤ d) : gl p s ∣ gl p d := by
  induction d, hs using Nat.le_induction with
  | base => exact dvd_refl _
  | succ d _ ih => rw [gl_succ hp]; exact dvd_mul_of_dvd_right ih _

theorem lifted_dvd_gl (hp : 2 ≤ p) (s k : ℕ) : gl p s * (p^k)^s ∣ gl p (s+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, gl_succ hp, pow_succ p k, mul_pow, ← mul_assoc (gl p s)]
    rw [mul_comm _ (gl p (s+k))]
    exact Nat.mul_dvd_mul ih (dvd_mul_of_dvd_right (pow_dvd_pow p (Nat.le_add_right s k)) _)

theorem gl_le (p d : ℕ) : gl p d ≤ p^(d*d) := by
  calc
    _ ≤ ∏ _ ∈ range d, p^d := prod_le_prod (fun _ _ => Nat.sub_le _ _)
    _ = _ := by rw [prod_const, card_range, pow_mul]

theorem gl_pos (hp : 2 ≤ p) (d : ℕ) : 0 < gl p d := by
  apply Nat.pos_of_ne_zero
  intro h
  exact Gaussian.G_ne_zero hp d ((cast_gl hp d).symm.trans (by rw [h, Nat.cast_zero]))

theorem card_GL (p d : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) = gl p d := by
  apply Nat.cast_injective (R := ℚ)
  rw [Gaussian.card_GL, ZMod.card, cast_gl (Fact.out : p.Prime).two_le]

variable [Finite G] [Fact p.Prime]

/-- Exact count of generating tuples as a power of p times a GL order. -/
theorem generators_formula (hG : Nat.card G = p^d) :
    ∃ s k : ℕ, d = s + k ∧ Nat.card (G ⧸ frattini G) = p^s ∧
      Nat.card (frattini G) = p^k ∧ Nat.card (Generators G s) = gl p s * (p^k)^s := by
  have hp := (Fact.out : p.Prime)
  have hpg := IsPGroup.of_card hG
  let _ := quotientCommGroup hpg
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) :=
    AddCommGroup.zmodModule (fun u => quotient_pow hpg u.toMul)
  let s := finrank (ZMod p) (Additive (G ⧸ frattini G))
  have hs : Nat.card (G ⧸ frattini G) = p^s := by
    let _ : Fintype (Additive (G ⧸ frattini G)) := Fintype.ofFinite _
    have hh := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive (G ⧸ frattini G))
    rw [ZMod.card] at hh
    exact (Nat.card_congr Additive.ofMul).trans (Nat.card_eq_fintype_card.trans hh)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hpg.to_subgroup (frattini G))
  refine ⟨s, k, ?_, hs, hk, ?_⟩
  · apply pow_right_injective₀ hp.pos hp.ne_one
    change p ^ d = p ^ (s+k)
    rw [← hG, Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G), hs, hk, pow_add]
  · rw [Nat.card_congr (generatorsEquiv G s), Nat.card_prod, Nat.card_fun, Nat.card_fin, hk]
    have h : Nat.card (Generators (G ⧸ frattini G) s) = gl p s := by
      apply Nat.cast_injective (R := ℚ)
      rw [cast_gl hp.two_le]
      exact card_generators_elementary rfl
    rw [h]

theorem card_aut_dvd_gl (hG : Nat.card G = p^d) : Nat.card (MulAut G) ∣ gl p d := by
  obtain ⟨s, k, rfl, _, _, ht⟩ := generators_formula hG
  have ha := card_aut_dvd_generators G s
  rw [ht] at ha
  exact ha.trans (lifted_dvd_gl (Fact.out : p.Prime).two_le s k)

theorem card_aut_le (hG : Nat.card G = p^d) : Nat.card (MulAut G) ≤ p ^ (d*d) :=
  (Nat.le_of_dvd (gl_pos (Fact.out : p.Prime).two_le d) (card_aut_dvd_gl hG)).trans (gl_le p d)

#print axioms card_aut_le

section Pair

open GroupCount

variable {X : Type*} [Finite X]

omit [Finite X] in
theorem card_pairAut_dvd_aut (z : FixedPairs X) :
    Nat.card (PairIso z z) ∣ Nat.card (Iso z.val.2 z.val.2) := by
  rw [Nat.card_congr (pairIsoEquiv z z), Nat.card_congr (autEquivStabilizer z.val.2)]
  change Nat.card (MulAction.stabilizer (Equiv.Perm X) z) ∣ _
  apply Subgroup.card_dvd_of_le
  intro g hg
  exact ((relabel_pair_iff g z z).mp hg).1

/-- One fixed denominator suffices even if the length varies up to d. -/
theorem card_pairAut_dvd_gl {n : ℕ} (hX : Nat.card X = p^n) (hn : n ≤ d)
    (z : FixedPairs X) : Nat.card (PairIso z z) ∣ gl p d := by
  let _ : Group X := z.val.2
  exact (card_pairAut_dvd_aut z).trans
    ((card_aut_dvd_gl hX).trans (gl_dvd (Fact.out : p.Prime).two_le hn))

/-- In precisely the form required by SingleMark.Row.integral_of_aut. -/
theorem pair_scalar_factor {n : ℕ} (hX : Nat.card X = p^n) (hn : n ≤ d)
    (z : FixedPairs X) :
    ∃ b : ℕ, Gaussian.G p d = (Nat.card (PairIso z z) : ℚ) * b := by
  obtain ⟨b,hb⟩ := card_pairAut_dvd_gl hX hn z
  exact ⟨b, by rw [← cast_gl (Fact.out : p.Prime).two_le, hb, Nat.cast_mul]⟩

theorem scalar_integral {n : ℕ} (hX : Nat.card X = p^n) (hn : n ≤ d)
    (z : FixedPairs X) (m : ℤ) :
    ∃ t : ℤ, (m : ℚ) / Nat.card (PairIso z z) = (t : ℚ) / Gaussian.G p d := by
  obtain ⟨k,hk⟩ := card_pairAut_dvd_gl hX hn z
  have h := (Fact.out : p.Prime).two_le
  have ha : (Nat.card (PairIso z z) : ℚ) ≠ 0 := by exact_mod_cast (pairAut_card_pos z).ne'
  refine ⟨m*k, (div_eq_div_iff ha (Gaussian.G_ne_zero h d)).mpr ?_⟩
  rw [← cast_gl h, hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

theorem mu_integral (p y : ℕ) : ∃ t : ℤ, Gaussian.mu p y = (t : ℚ) := by
  refine ⟨(-1 : ℤ)^y * (p : ℤ)^(y.choose 2), ?_⟩
  simp [Gaussian.mu]

theorem marked_scalar_integral {n : ℕ} (hX : Nat.card X = p^n) (hn : n ≤ d)
    (z : FixedPairs X) (y : ℕ) :
    ∃ t : ℤ, Gaussian.mu p y / Nat.card (PairIso z z) = (t : ℚ) / Gaussian.G p d := by
  obtain ⟨m,hm⟩ := mu_integral p y
  rw [hm]
  exact scalar_integral hX hn z m

end Pair

#print axioms generators_formula
#print axioms card_aut_dvd_gl
#print axioms card_pairAut_dvd_gl
#print axioms marked_scalar_integral

section Common

open GroupCount Filter RowExtraction Polynomial OMA.S_higman_porc_conjecture

/-- The single clearing polynomial for every length at most d. -/
def clearing (d : ℕ) : ℚ[X] := ∏ i ∈ range d, (X^d - X^i)

theorem eval_clearing (p d : ℕ) : (clearing d).eval (p : ℚ) = Gaussian.G p d := by
  simp [clearing, Gaussian.G, Polynomial.eval_prod]

theorem clearing_ne_zero (d : ℕ) : clearing d ≠ 0 := by
  intro h
  have h' := eval_clearing 2 d
  rw [h, eval_zero] at h'
  exact Gaussian.G_ne_zero le_rfl d h'.symm

/-- Arbitrary integer multiplicities on a collection of marked groups
of varying lengths bounded by d, with no restriction on its size. -/
theorem clears_sum {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (z : ∀ i, FixedPairs (Fin (p^(n i)))) (m : ι → ℤ)
    (hn : ∀ i ∈ s, n i ≤ d) :
    ∃ t : ℤ, (clearing d).eval (p : ℚ) *
      (∑ i ∈ s, (m i : ℚ) / Nat.card (PairIso (z i) (z i))) = (t : ℚ) := by
  have he : ∀ i ∈ s, ∃ t : ℤ,
      (m i : ℚ) / Nat.card (PairIso (z i) (z i)) = (t : ℚ) / Gaussian.G p d :=
    fun i hi => scalar_integral (Nat.card_fin _) (hn i hi) (z i) (m i)
  choose! t ht using he
  refine ⟨∑ i ∈ s, t i, ?_⟩
  rw [eval_clearing, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [ht i hi, mul_div_cancel₀ _ (Gaussian.G_ne_zero (Fact.out : p.Prime).two_le d)]

/-- A form adapted to varying sets of isomorphism classes and to the
one-prime filter used for row extraction. -/
theorem clears_pair_mass {n d : ℕ} (hn : n ≤ d)
    (s : ∀ p : ℕ, Finset (PairClasses (Fin (p^n))))
    (m : ∀ p : ℕ, PairClasses (Fin (p^n)) → ℤ) :
    Clears (clearing d) (fun p => ∑ o ∈ s p,
      (m p o : ℚ) / Nat.card (PairIso o.out o.out)) := by
  refine ⟨clearing_ne_zero d, 1, one_pos, 0, ?_⟩
  intro p _ hp _
  let _ : Fact p.Prime := ⟨hp⟩
  exact clears_sum (p := p) (s p) (fun _ => n) (fun o => o.out) (m p) (fun _ _ => hn)

/-- The price of marking an automorphism is at most the GL order. -/
theorem card_pairClasses_le {Y : Type*} [Finite Y] (hY : Nat.card Y = p^d) :
    Nat.card (PairClasses Y) ≤ groupCount (p^d) * gl p d := by
  let _ : Fintype (PairClasses Y) := Fintype.ofFinite _
  have h : (Nat.card (PairClasses Y) : ℚ) ≤ (groupCount (Nat.card Y) : ℚ) * (gl p d : ℚ) := by
    rw [groupCount_eq_pairMass Y, sum_mul, Nat.card_eq_fintype_card,
      ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    apply sum_le_sum
    intro o _
    have hdiv := card_pairAut_dvd_gl hY le_rfl o.out
    have ha : 0 < (Nat.card (PairIso o.out o.out) : ℚ) := by
      exact_mod_cast pairAut_card_pos o.out
    rw [one_div, le_inv_mul_iff₀ ha, mul_one]
    exact_mod_cast Nat.le_of_dvd (gl_pos (Fact.out : p.Prime).two_le d) hdiv
  rw [hY] at h
  exact_mod_cast h

end Common

#print axioms clears_pair_mass
#print axioms card_pairClasses_le

section Extension

open GroupCount OMA.S_higman_porc_conjecture
open scoped commutatorElement

/-- An extension obtained by adjoining one generator x. The parameters are
its conjugation action on the given base K and the value of its pth power. -/
structure Step (p : ℕ) (K G : Type*) [Group K] [Group G] (a : MulAut K) (z : K) where
  incl : K →* G
  x : G
  generates : Subgroup.closure (insert x (Set.range incl)) = ⊤
  power : incl z = x ^ p
  conj (k : K) : incl (a k) = x * incl k * x⁻¹

variable {K H : Type*} [Group K] [Group H] [Finite K] [Finite H]

/-- The given data determine the extension whenever it has the predicted
order. The diagonal subgroup in the product generates the graph of the
isomorphism on adjoining the pair of outside generators. -/
theorem Step.unique {a : MulAut K} {z : K} (u : Step p K G a z) (v : Step p K H a z)
    (hG : Nat.card G = p * Nat.card K) (hH : Nat.card H = p * Nat.card K) :
    Nonempty (G ≃* H) := by
  let f := u.incl.prod v.incl
  let x := (u.x, v.x)
  let S : Set (G × H) := f.range
  let P := Subgroup.closure (insert x S)
  have hS : Subgroup.closure S = f.range := Subgroup.closure_eq _
  have hx : x ^ p ∈ Subgroup.closure S := by
    rw [hS]
    exact ⟨z, Prod.ext u.power v.power⟩
  have hc : ∀ y ∈ S, ⁅x,y⁆ ∈ Subgroup.closure S := by
    rw [hS]
    rintro _ ⟨k, rfl⟩
    refine ⟨a k * k⁻¹, Prod.ext ?_ ?_⟩
    · change u.incl (a k * k⁻¹) = u.x * u.incl k * u.x⁻¹ * (u.incl k)⁻¹
      rw [map_mul, map_inv, u.conj]
    · change v.incl (a k * k⁻¹) = v.x * v.incl k * v.x⁻¹ * (v.incl k)⁻¹
      rw [map_mul, map_inv, v.conj]
  have hP : Nat.card P ≤ p * Nat.card K := by
    apply (Reconstruct.card_closure_insert_le (Fact.out : p.Prime).pos hx hc).trans
    rw [hS]
    exact Nat.mul_le_mul_left p (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective)
  have hxP : x ∈ P := Subgroup.subset_closure (Set.mem_insert x S)
  have hfP : ∀ k, f k ∈ P :=
    fun k => Subgroup.subset_closure (show f k ∈ insert x S from Or.inr ⟨k,rfl⟩)
  have h₁ : P.map (MonoidHom.fst G H) = ⊤ := by
    apply top_unique
    rw [← u.generates]
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl | ⟨k,rfl⟩)
    · exact ⟨x,hxP,rfl⟩
    · exact ⟨f k,hfP k,rfl⟩
  have h₂ : P.map (MonoidHom.snd G H) = ⊤ := by
    apply top_unique
    rw [← v.generates]
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl | ⟨k,rfl⟩)
    · exact ⟨x,hxP,rfl⟩
    · exact ⟨f k,hfP k,rfl⟩
  obtain ⟨e,_⟩ := Reconstruct.graph_of_card_le P h₁ h₂
    (hP.trans hG.ge) (hP.trans hH.ge)
  exact ⟨e⟩

omit [Finite K] [Finite G] [Fact p.Prime] in
theorem Step.exists_of_coatom (M : Subgroup G) [M.Normal] (hM : IsCoatom M)
    (hm : Nat.card (G ⧸ M) = p) (e : K ≃* M) :
    ∃ a : MulAut K, ∃ z : K, Nonempty (Step p K G a z) := by
  obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt hM.lt_top
  have hp : x ^ p ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' M (x ^ p) = 1
    rw [map_pow, ← hm]
    exact pow_card_eq_one'
  let f := M.subtype.comp e.toMonoidHom
  let a : MulAut K := (e.trans (MulAut.conjNormal (H := M) x)).trans e.symm
  let z := e.symm ⟨x ^ p, hp⟩
  refine ⟨a, z, ⟨⟨f, x, ?_, ?_, ?_⟩⟩⟩
  · apply hM.2
    have hle : M ≤ Subgroup.closure (insert x (Set.range f)) := by
      intro y hy
      apply Subgroup.subset_closure
      right
      obtain ⟨k,hk⟩ := e.surjective ⟨y,hy⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    exact lt_of_le_of_ne hle (fun he =>
      hx (he.symm ▸ Subgroup.subset_closure (Set.mem_insert x (Set.range f))))
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨x ^ p, hp⟩)
  · intro k
    change (e (e.symm (MulAut.conjNormal (H := M) x (e k))) : G) =
      x * (e k : G) * x⁻¹
    rw [e.apply_symm_apply, MulAut.conjNormal_apply]

end Extension

section Counting

open GroupCount OMA.S_higman_porc_conjecture

/-- One base-group representative and two pieces of extension data. -/
abbrev Code (p d : ℕ) :=
  Σ o : Classes (Fin (p^d)), Iso o.out o.out × Fin (p^d)

def Fits {X : Type*} (c : Code p d) (U : Group X) : Prop :=
  Nonempty (@Step p (Fin (p^d)) X c.1.out U c.2.1 c.2.2)

omit [Fact p.Prime] in
private theorem representative (K : Type*) [Group K] [Finite K] (hk : Nat.card K = p^d) :
    ∃ o : Classes (Fin (p^d)), Nonempty (Iso o.out (inferInstance : Group K)) := by
  let e := (Finite.equivFin K).trans (finCongr hk)
  let U := (inferInstance : Group K)
  let S := transport e U
  let o : Classes (Fin (p^d)) := Quotient.mk _ S
  have h : MulAction.orbitRel (Equiv.Perm (Fin (p^d))) (Group (Fin (p^d))) o.out S :=
    Quotient.exact (Quotient.out_eq o)
  obtain ⟨f⟩ := (orbitRel_iff_iso _ _).mp h
  exact ⟨o, ⟨composeIso o.out S U f (inverseIso U S (transportIso e U))⟩⟩

theorem exists_code (hG : Nat.card G = p^(d+1)) :
    ∃ c : Code p d, Fits c (inferInstance : Group G) := by
  have hp := (Fact.out : p.Prime)
  have hn : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h
    have he := congrArg (fun H : Subgroup G => Nat.card H) h
    rw [Subgroup.card_bot, Subgroup.card_top, hG] at he
    exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero d)).ne he
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left hn
  have hpg := IsPGroup.of_card hG
  let _ := hpg.isNilpotent
  let _ : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hm : Nat.card (G ⧸ M) = p :=
    M.index_eq_card.symm.trans (hpg.isCoatom_iff_index_eq_prime.mp hM)
  have hk : Nat.card M = p^d := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M, hm, pow_succ'] at hG
    exact Nat.mul_left_cancel hp.pos hG
  obtain ⟨o,⟨e⟩⟩ := representative M hk
  let _ := o.out
  obtain ⟨a,z,h⟩ := Step.exists_of_coatom M hM hm e
  exact ⟨⟨o,a,z⟩,h⟩

theorem code_unique {X : Type*} [Finite X] (hX : Nat.card X = p^(d+1))
    (c : Code p d) (U V : Group X) (hU : Fits c U) (hV : Fits c V) :
    Nonempty (Iso U V) := by
  have h : Nat.card X = p * Nat.card (Fin (p^d)) := by rw [hX,pow_succ',Nat.card_fin]
  obtain ⟨u⟩ := hU
  obtain ⟨v⟩ := hV
  exact @Step.unique p X U _ _ _ X c.1.out V _ _ _ _ u v h h



local instance finite_iso {X : Type*} [Finite X] (U : Group X) :
    Finite (Iso U U) :=
  Finite.of_equiv _ (autEquivStabilizer U).symm

theorem code_bound (p d : ℕ) [Fact p.Prime] :
    Nat.card (Code p d) ≤ groupCount (p^d) * p^(d*d+d) := by
  let _ : Fintype (Classes (Fin (p^d))) := Fintype.ofFinite _
  unfold Code
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Classes (Fin (p^d)), p^(d*d+d) := by
      apply Finset.sum_le_sum
      intro o _
      rw [Nat.card_prod, Nat.card_fin, pow_add]
      let _ := o.out
      exact Nat.mul_le_mul_right _ (card_aut_le (Nat.card_fin (p^d)))
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_classes, Nat.card_fin]

/-- Pass to a maximal subgroup of index p and record one automorphism
and one power. This bounds the number of isomorphism classes without
counting full tables of multiplication. -/
theorem groupCount_succ_le (p d : ℕ) [Fact p.Prime] :
    groupCount (p^(d+1)) ≤ groupCount (p^d) * p^(d*d+d) := by
  let X := Fin (p^(d+1))
  have hX : Nat.card X = p^(d+1) := Nat.card_fin _
  have h : ∀ o : Classes X, ∃ c : Code p d, Fits c o.out :=
    fun o => @exists_code p d X o.out _ _ hX
  choose f hf using h
  have hi : Function.Injective f := by
    intro o o' he
    have h' : Fits (f o) o'.out := he.symm ▸ hf o'
    have hor := (orbitRel_iff_iso o.out o'.out).mpr
      (code_unique hX (f o) o.out o'.out (hf o) h')
    exact (Quotient.out_eq o).symm.trans ((Quotient.sound hor).trans (Quotient.out_eq o'))
  have ht := (Nat.card_le_card_of_injective f hi).trans (code_bound p d)
  rwa [card_classes, hX] at ht

theorem groupCount_one : groupCount 1 = 1 := by
  let _ : Subsingleton (Group (Fin 1)) := ⟨fun U V => table_injective _ (Subsingleton.elim _ _)⟩
  let _ : Nonempty (Quotient (groupIso 1)) :=
    ⟨Quotient.mk _ (transport (Equiv.ofUnique PUnit.{1} (Fin 1)) (inferInstance : Group PUnit.{1}))⟩
  exact Nat.card_unique (α := Quotient (groupIso 1))

/-- An explicit polynomial bound suffices for every fixed input length. -/
theorem groupCount_le (p d : ℕ) [Fact p.Prime] : groupCount (p^d) ≤ p^(d^3) := by
  induction d with
  | zero => simp [groupCount_one]
  | succ d ih =>
    apply (groupCount_succ_le p d).trans
    apply (Nat.mul_le_mul_right _ ih).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    nlinarith [Nat.zero_le (d*d)]

theorem pairClasses_le {Y : Type*} [Finite Y] (hY : Nat.card Y = p^d) :
    Nat.card (PairClasses Y) ≤ p^(d^3 + d*d) := by
  rw [pow_add]
  exact (card_pairClasses_le hY).trans
    (Nat.mul_le_mul (groupCount_le p d) (gl_le p d))

end Counting

#print axioms Step.unique
#print axioms exists_code
#print axioms groupCount_succ_le
#print axioms groupCount_le
#print axioms pairClasses_le

/-- A group of length at most d has a generating d-tuple, padded with
identities if necessary. -/
theorem generators_of_length {n : ℕ} (hG : Nat.card G = p^n) (hn : n ≤ d) :
    Nonempty (Generators G d) := by
  obtain ⟨s,k,rfl,_,_,ht⟩ := generators_formula hG
  have hp := (Fact.out : p.Prime)
  have hs : 0 < Nat.card (Generators G s) := by
    rw [ht]
    exact Nat.mul_pos (gl_pos hp.two_le s) (pow_pos (pow_pos hp.pos _) _)
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp hs).1
  have hsd := (Nat.le_add_right s k).trans hn
  let w := Function.extend (Fin.castLE hsd) v.val (fun _ => (1 : G))
  refine ⟨⟨w, top_unique ?_⟩⟩
  rw [← v.property]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE hsd i, (Fin.castLE_injective hsd).extend_apply v.val _ i⟩

/-- A homomorphism is determined by its values on at most d generators. -/
theorem card_hom_le {H : Type*} [Group H] [Finite H] (hG : Nat.card G = p^d) :
    Nat.card (G →* H) ≤ (Nat.card H)^d := by
  obtain ⟨v⟩ := generators_of_length hG le_rfl
  let f : (G →* H) → Fin d → H := fun g => g ∘ v.val
  have hf : Function.Injective f := by
    intro g h he
    apply MonoidHom.eq_of_eqOn_dense v.property
    rintro _ ⟨i,rfl⟩
    exact congrFun he i
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- A bound for choices of subgroups, including marked central subgroups. -/
theorem card_subgroups_le (hG : Nat.card G = p^d) : Nat.card (Subgroup G) ≤ p^(d*d) := by
  let f : (Fin d → G) → Subgroup G := fun v => Subgroup.closure (Set.range v)
  have hf : Function.Surjective f := by
    intro H
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ((IsPGroup.of_card hG).to_subgroup H)
    have hc := H.card_le_card_group
    rw [hn, hG] at hc
    have hnd := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hc
    obtain ⟨v⟩ := generators_of_length hn hnd
    refine ⟨H.subtype ∘ v.val, ?_⟩
    unfold f
    rw [Set.range_comp, ← MonoidHom.map_closure, v.property,
      Subgroup.map_top, Subgroup.range_subtype]
  rw [pow_mul]
  simpa only [Nat.card_fun, Nat.card_fin, hG] using Nat.card_le_card_of_surjective f hf

#print axioms card_hom_le
#print axioms card_subgroups_le


end Porc.Denominator
