import Mathlib
import Porc.Tail
import Porc.Defect

/-!
Section 6 of the finite-group tail estimate.
We bound the dimension of the space of alternating bilinear maps B with
B(Px,Py) = Q(B(x,y)). We work over an arbitrary field and only assume
finiteness of the field for the cardinality statements.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Automorphism

open Module Submodule

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup C] [Module K C]

/-- The list consisting of v and its image under the automorphism. -/
def pairs {m : ℕ} (P : V ≃ₗ[K] V) (v : Fin m → V) : Fin m ⊕ Fin m → V :=
  Sum.elim v (P ∘ v)

section Dichotomy

variable {m : ℕ} (P : V ≃ₗ[K] V)

private theorem pairs_iff (v : Fin m → V) :
    LinearIndependent K (pairs P v) ↔
    ∀ a b : Fin m → K, (∑ i, a i • v i) + (∑ i, b i • P (v i)) = 0 →
      (∀ i, a i = 0) ∧ (∀ i, b i = 0) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have hz := h (Sum.elim a b) (by rw [Fintype.sum_sum_type]; exact hab)
    exact ⟨fun i => hz (.inl i), fun i => hz (.inr i)⟩
  · intro h a ha i
    rw [Fintype.sum_sum_type] at ha
    obtain ⟨hl,hr⟩ := h (a ∘ Sum.inl) (a ∘ Sum.inr) ha
    cases i with
    | inl i => exact hl i
    | inr i => exact hr i

def pairSpan (v : Fin m → V) := Submodule.span K (Set.range (pairs P v))

theorem pairSpan_rank {v : Fin m → V} (hv : LinearIndependent K (pairs P v)) :
    finrank K (pairSpan P v) = 2*m := by
  unfold pairSpan
  rw [finrank_span_eq_card hv, Fintype.card_sum, Fintype.card_fin, two_mul]

private theorem pairSpan_zero (v : Fin m → V) (i : Fin m) :
    (pairSpan P v).mkQ (v i) = 0 ∧ (pairSpan P v).mkQ (P (v i)) = 0 :=
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
    (show v i ∈ Set.range (pairs P v) from ⟨.inl i,rfl⟩)),
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
    (show P (v i) ∈ Set.range (pairs P v) from ⟨.inr i,rfl⟩))⟩

private theorem pairs_step {v : Fin m → V} (hv : LinearIndependent K (pairs P v))
    (x : V) (hx : LinearIndependent K ![(pairSpan P v).mkQ x, (pairSpan P v).mkQ (P x)]) :
    LinearIndependent K (pairs P (Fin.cons x v)) := by
  apply (pairs_iff P _).mpr
  intro a b hab
  simp only [Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ] at hab
  have hp := congrArg (pairSpan P v).mkQ hab
  simp only [map_zero, map_add, map_sum, map_smul, fun i => (pairSpan_zero P v i).1,
    fun i => (pairSpan_zero P v i).2, smul_zero, Finset.sum_const_zero, add_zero] at hp
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hx (a 0) (b 0) hp
  rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at hab
  obtain ⟨hl,hr⟩ := (pairs_iff P v).mp hv (fun i => a i.succ) (fun i => b i.succ) hab
  exact ⟨Fin.cases ha hl, Fin.cases hb hr⟩

/-- If q is a quotient of dimension at least two and q(x), t(x) are
dependent for every x, then t factors through q as a homothety. -/
theorem quotient_scalar {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (q t : V →ₗ[K] W) (hq : Function.Surjective q) (hd : 2 ≤ finrank K W)
    (h : ∀ x, ¬ LinearIndependent K ![q x, t x]) :
    ∃ a : K, ∀ x, t x = a • q x := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hs' (y : W) : q (s y) = y := LinearMap.congr_fun hs y
  have hcol : ∀ y, ¬ LinearIndependent K ![y, (t.comp s) y] := by
    intro y
    simpa only [hs', LinearMap.comp_apply] using h (s y)
  obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hcol
  have he (y : W) : t (s y) = a • y := LinearMap.congr_fun ha y
  have hker : ∀ u, q u = 0 → t u = 0 := by
    intro u hu
    by_contra htu
    have hn : (K ∙ t u) ≠ ⊤ := by
      intro hh
      have h1 := finrank_span_singleton (K := K) htu
      rw [hh, finrank_top] at h1
      omega
    obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
    have hy0 : y ≠ 0 := fun hz => hy (hz.symm ▸ (K ∙ t u).zero_mem)
    have hdep := h (s y + u)
    rw [map_add, hs', hu, add_zero, map_add, he, LinearIndependent.pair_iff' hy0] at hdep
    push Not at hdep
    obtain ⟨b,hb⟩ := hdep
    have hbu : (b - a) • y = t u := by rw [sub_smul, hb, add_sub_cancel_left]
    have hba : b - a ≠ 0 := fun hzero => htu (by rw [← hbu, hzero, zero_smul])
    exact hy (mem_span_singleton.mpr ⟨(b-a)⁻¹, by rw [← hbu, inv_smul_smul₀ hba]⟩)
  refine ⟨a, fun x => ?_⟩
  have hz := hker (x - s (q x)) (by rw [map_sub, hs', sub_self])
  rwa [map_sub, he, sub_eq_zero] at hz

/-- Either m independent pairs occur or the automorphism differs from
some nonzero scalar by a map of rank at most 2m. -/
theorem dichotomy [FiniteDimensional K V] (m : ℕ) (hd : 2*m ≤ finrank K V) :
    (∃ v : Fin m → V, LinearIndependent K (pairs P v)) ∨
      ∃ a : Kˣ, finrank K (LinearMap.range (P.toLinearMap - (a : K) • LinearMap.id)) ≤ 2*m := by
  induction m with
  | zero =>
    left
    exact ⟨0, linearIndependent_empty_type⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨v,hv⟩ | ⟨a,ha⟩
    · by_cases h : ∃ x, LinearIndependent K ![(pairSpan P v).mkQ x,
          (pairSpan P v).mkQ (P x)]
      · obtain ⟨x,hx⟩ := h
        exact Or.inl ⟨_,pairs_step P hv x hx⟩
      right
      let U := pairSpan P v
      have hU : finrank K U = 2*m := pairSpan_rank P hv
      have hq : 2 ≤ finrank K (V ⧸ U) := by
        have := U.finrank_quotient_add_finrank
        omega
      obtain ⟨a,ha⟩ := quotient_scalar U.mkQ (U.mkQ.comp P.toLinearMap)
        U.mkQ_surjective hq (not_exists.mp h)
      have ha' : a ≠ 0 := by
        let _ : Nontrivial (V ⧸ U) := Module.finrank_pos_iff.mp (by omega : 0 < finrank K (V ⧸ U))
        obtain ⟨w,hw⟩ := exists_ne (0 : V ⧸ U)
        obtain ⟨y,hy⟩ := U.mkQ_surjective w
        have hh : U.mkQ (P (P.symm y)) = a • U.mkQ (P.symm y) := ha (P.symm y)
        intro he
        rw [P.apply_symm_apply, hy, he, zero_smul] at hh
        exact hw hh
      refine ⟨Units.mk0 a ha', le_trans ?_ (show finrank K U ≤ 2*(m+1) by omega)⟩
      apply Submodule.finrank_mono
      rintro _ ⟨x,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero U).mp
      change U.mkQ (P x - a • x) = 0
      rw [map_sub, map_smul, sub_eq_zero]
      exact ha x
    · exact Or.inr ⟨a, ha.trans (by omega)⟩

end Dichotomy

#print axioms dichotomy

/-- Alternating bilinear maps with values in C. -/
def Alt (K V C : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup C] [Module K C] : Submodule K (V →ₗ[K] V →ₗ[K] C) where
  carrier := {B | ∀ x, B x x = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro B D hB hD x
    change B x x + D x x = 0
    rw [hB x, hD x, add_zero]
  smul_mem' := by
    intro a B hB x
    change a • B x x = 0
    rw [hB x, smul_zero]

instance instAltAddCommGroup : AddCommGroup (Alt K V C) :=
  Submodule.addCommGroup (R := K) (M := V →ₗ[K] V →ₗ[K] C) (Alt K V C)

theorem alt_self (B : Alt K V C) (x : V) : B.val x x = 0 := B.property x

theorem alt_swap (B : Alt K V C) (x y : V) : B.val y x = -B.val x y := by
  have h := alt_self B (x + y)
  simp only [map_add, LinearMap.add_apply, alt_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable (P : V ≃ₗ[K] V) (Q : C ≃ₗ[K] C)

/-- The homogeneous solution space in (11). -/
def solutions : Submodule K (Alt K V C) where
  carrier := {B | ∀ x y, B.val (P x) (P y) = Q (B.val x y)}
  zero_mem' _ _ := (map_zero Q).symm
  add_mem' := by
    intro B D hB hD x y
    change B.val (P x) (P y) + D.val (P x) (P y) = Q (B.val x y + D.val x y)
    rw [hB x y, hD x y, map_add]
  smul_mem' := by
    intro a B hB x y
    change a • B.val (P x) (P y) = Q (a • B.val x y)
    rw [hB x y, map_smul]

theorem mem_solutions (B : Alt K V C) :
    B ∈ solutions P Q ↔ ∀ x y, B.val (P x) (P y) = Q (B.val x y) :=
  Iff.rfl

section Dimension

variable {ι : Type*} [LinearOrder ι]

abbrev Upper (ι : Type*) [LinearOrder ι] := {z : ι × ι // z.1 < z.2}

private def readUpper (b : Basis ι K V) : (Alt K V C) →ₗ[K] (Upper ι → C) where
  toFun B z := B.val (b z.val.1) (b z.val.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every choice of upper triangular coordinates extends uniquely. -/
def upperEquiv (b : Basis ι K V) : (Alt K V C) ≃ₗ[K] (Upper ι → C) := by
  refine LinearEquiv.ofBijective (readUpper b) ⟨?_,?_⟩
  · intro B D h
    have ht (i j : ι) (hij : i < j) : B.val (b i) (b j) = D.val (b i) (b j) :=
      congrFun h ⟨(i,j),hij⟩
    apply Subtype.ext
    apply b.ext
    intro i
    apply b.ext
    intro j
    rcases lt_trichotomy i j with h'|rfl|h'
    · exact ht i j h'
    · rw [alt_self,alt_self]
    · rw [alt_swap B (b j) (b i), alt_swap D (b j) (b i), ht j i h']
  · intro t
    let m (i j : ι) : C := if h : i < j then t ⟨(i,j),h⟩ else 0
    let B := b.constr K (fun i => b.constr K (m i))
    have hB (i j : ι) : B (b i) (b j) = m i j := by simp [B]
    refine ⟨⟨B - B.flip, fun x => sub_self (B x x)⟩,?_⟩
    funext z
    obtain ⟨⟨i,j⟩,hij⟩ := z
    change B (b i) (b j) - B (b j) (b i) = t ⟨(i,j),hij⟩
    change i < j at hij
    rw [hB,hB]
    simp [m, hij, hij.not_gt]

end Dimension

variable [FiniteDimensional K V] [FiniteDimensional K C]

theorem finrank_alt (K V C : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup C] [Module K C] [FiniteDimensional K V] [FiniteDimensional K C] :
    finrank K (Alt K V C) = finrank K C * (finrank K V).choose 2 := by
  rw [(upperEquiv (C := C) (Module.finBasis K V)).finrank_eq, Module.finrank_pi_fintype]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold Upper
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin, mul_comm]

private theorem rank_loss {W : Type*} [AddCommGroup W] [Module K W]
    (f : Alt K V C →ₗ[K] W) (hf : Function.Surjective f) (hk : solutions P Q ≤ f.ker) :
    finrank K (solutions P Q) + finrank K W ≤ finrank K C * (finrank K V).choose 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := Alt K V C) f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_alt] at h
  rw [← h, add_comm]
  exact Nat.add_le_add_left (Submodule.finrank_mono hk) _

section Scalar

/-- Restrict the arguments to E and compose the values with q. -/
private def restrictOut {D : Type*} [AddCommGroup D] [Module K D]
    (E : Submodule K V) (q : C →ₗ[K] D) : Alt K V C →ₗ[K] Alt K E D where
  toFun B := ⟨((B.val.comp E.subtype).compl₂ E.subtype).compr₂ q, fun x => by
    change q (B.val x.val x.val) = 0
    rw [alt_self, map_zero]⟩
  map_add' B B' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact map_add q (B.val x.val y.val) (B'.val x.val y.val)
  map_smul' a B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact map_smul q a (B.val x.val y.val)

omit [FiniteDimensional K V] [FiniteDimensional K C] in
private theorem restrictOut_surj {D : Type*} [AddCommGroup D] [Module K D]
    (E : Submodule K V) (q : C →ₗ[K] D) (hq : LinearMap.range q = ⊤) :
    Function.Surjective (restrictOut E q) := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective hq
  obtain ⟨r,hr⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  have hr' (x : E) : r x.val = x := LinearMap.congr_fun hr x
  intro B
  let D' := ((B.val.comp r).compl₂ r).compr₂ s
  have hD : ∀ x, D' x x = 0 := by
    intro x
    change s (B.val (r x) (r x)) = 0
    rw [alt_self, map_zero]
  refine ⟨⟨D',hD⟩, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change q (s (B.val (r x.val) (r y.val))) = B.val x y
  rw [hr',hr']
  exact LinearMap.congr_fun hs _

/-- Rank of the difference between an operator and a scalar. -/
def defect (P : V ≃ₗ[K] V) (a : K) : ℕ :=
  finrank K (LinearMap.range (P.toLinearMap - a • LinearMap.id))

/-- The geometric multiplicity, without assuming diagonalizability. -/
def multiplicity (P : V ≃ₗ[K] V) (a : K) : ℕ :=
  finrank K (Module.End.eigenspace P.toLinearMap a)

theorem defect_add_multiplicity (a : K) :
    defect P a + multiplicity P a = finrank K V :=
  by
    unfold defect multiplicity
    rw [Module.End.eigenspace_def]
    exact LinearMap.finrank_range_add_finrank_ker (K := K) (V := V) (V₂ := V)
      (P.toLinearMap - a • LinearMap.id)

/-- Equation (11) on the a-eigenspace of P forces each value into the
a²-eigenspace of Q. Here the savings use the actual dimension of the
a-eigenspace of P. -/
theorem rank_scalar (a : K) :
    finrank K (solutions P Q) + defect Q (a^2) * (multiplicity P a).choose 2 ≤
      finrank K C * (finrank K V).choose 2 := by
  let E := Module.End.eigenspace P.toLinearMap a
  let q := Q.toLinearMap - (a^2) • LinearMap.id
  have hk : solutions P Q ≤ LinearMap.ker (restrictOut E q.rangeRestrict) := by
    intro B hB
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change Q (B.val x.val y.val) - (a^2) • B.val x.val y.val = 0
    have hx : P x.val = a • x.val := Module.End.mem_eigenspace_iff.mp x.property
    have hy : P y.val = a • y.val := Module.End.mem_eigenspace_iff.mp y.property
    rw [← (mem_solutions P Q B).mp hB x.val y.val, hx, hy, map_smul,
      map_smul, LinearMap.smul_apply, smul_smul, sq, sub_self]
  have h := rank_loss P Q _ (restrictOut_surj E q.rangeRestrict q.range_rangeRestrict) hk
  rw [finrank_alt] at h
  exact h

end Scalar

#print axioms rank_scalar

section ManyPairs

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module K W]

omit [FiniteDimensional K V] in
private theorem extend_list {ι : Type*} {v : ι → V} (hv : LinearIndependent K v)
    (t : ι → W) : ∃ f : V →ₗ[K] W, ∀ i, f (v i) = t i := by
  let g := (Finsupp.linearCombination K t).comp hv.repr
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨f, fun i => ?_⟩
  let x : Submodule.span K (Set.range v) := ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  have h : f (v i) = g x := LinearMap.congr_fun hf x
  rw [h, show g x = Finsupp.linearCombination K t (hv.repr x) from rfl,
    hv.repr_eq_single i x rfl, Finsupp.linearCombination_single, one_smul]

/-- The m rows in the missing rectangle of the alternating matrix. -/
private def pairTest (v : Fin m → V) (s : W →ₗ[K] V) :
    Alt K V C →ₗ[K] (Fin m → W →ₗ[K] C) where
  toFun B i := (B.val (P (v i))).comp s -
    Q.toLinearMap.comp ((B.val (v i)).comp (P.symm.toLinearMap.comp s))
  map_add' B D := by
    funext i
    apply LinearMap.ext
    intro w
    change B.val (P (v i)) (s w) + D.val (P (v i)) (s w) -
      Q (B.val (v i) (P.symm (s w)) + D.val (v i) (P.symm (s w))) =
      (B.val (P (v i)) (s w) - Q (B.val (v i) (P.symm (s w)))) +
      (D.val (P (v i)) (s w) - Q (D.val (v i) (P.symm (s w))))
    rw [map_add]
    abel
  map_smul' a B := by
    funext i
    apply LinearMap.ext
    intro w
    change a • B.val (P (v i)) (s w) - Q (a • B.val (v i) (P.symm (s w))) =
      a • (B.val (P (v i)) (s w) - Q (B.val (v i) (P.symm (s w))))
    rw [map_smul, smul_sub]

omit [FiniteDimensional K V] [FiniteDimensional K C] in
private theorem pairTest_kernel (v : Fin m → V) (s : W →ₗ[K] V) :
    solutions P Q ≤ LinearMap.ker (pairTest P Q v s) := by
  intro B hB
  rw [LinearMap.mem_ker]
  funext i
  apply LinearMap.ext
  intro w
  change B.val (P (v i)) (s w) - Q (B.val (v i) (P.symm (s w))) = 0
  rw [← (mem_solutions P Q B).mp hB, P.apply_symm_apply, sub_self]

omit [FiniteDimensional K V] [FiniteDimensional K C] in
private theorem pairTest_surj {v : Fin m → V} (hv : LinearIndependent K (pairs P v))
    (s : (V ⧸ pairSpan P v) →ₗ[K] V)
    (hs : (pairSpan P v).mkQ.comp s = LinearMap.id) :
    Function.Surjective (pairTest P Q v s) := by
  intro t
  let q := (pairSpan P v).mkQ
  have hs' (w : V ⧸ pairSpan P v) : q (s w) = w := LinearMap.congr_fun hs w
  obtain ⟨f,hf⟩ := extend_list hv (Sum.elim (fun _ => 0) t)
  have h₁ (i) : f (v i) = 0 := hf (.inl i)
  have h₂ (i) : f (P (v i)) = t i := hf (.inr i)
  let B := f.compl₂ q
  refine ⟨⟨B - B.flip, fun x => sub_self (B x x)⟩,?_⟩
  funext i
  apply LinearMap.ext
  intro w
  change (f (P (v i)) (q (s w)) - f (s w) (q (P (v i)))) -
      Q (f (v i) (q (P.symm (s w))) - f (P.symm (s w)) (q (v i))) = t i w
  rw [h₁, h₂, hs', (pairSpan_zero P v i).1, (pairSpan_zero P v i).2]
  simp

/-- If v₁,Pv₁,...,vₘ,Pvₘ are independent, the m by (d-2m) rectangle
of coordinates with values in C is determined by the remaining entries. -/
theorem rank_pairs {v : Fin m → V} (hv : LinearIndependent K (pairs P v)) :
    finrank K (solutions P Q) + finrank K C * m * (finrank K V - 2*m) ≤
      finrank K C * (finrank K V).choose 2 := by
  obtain ⟨s,hs⟩ := (pairSpan P v).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (pairSpan P v).mkQ_surjective)
  have h := rank_loss P Q _ (pairTest_surj P Q hv s hs) (pairTest_kernel P Q v s)
  have hq : finrank K (V ⧸ pairSpan P v) = finrank K V - 2*m := by
    have he := (pairSpan P v).finrank_quotient_add_finrank
    rw [pairSpan_rank P hv] at he
    omega
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_linearMap, hq] at h
  convert h using 2
  ring

end ManyPairs

#print axioms rank_pairs

omit [FiniteDimensional K V] in
theorem multiplicity_eq_kernel (a : K) :
    multiplicity P a = finrank K (LinearMap.ker (P.toLinearMap - a • LinearMap.id)) := by
  unfold multiplicity
  rw [Module.End.eigenspace_def]
  rfl

theorem rank_scalar_lower {m : ℕ} {a : K} (ha : defect P a ≤ 2*m) :
    finrank K (solutions P Q) + defect Q (a^2) * (finrank K V - 2*m).choose 2 ≤
      finrank K C * (finrank K V).choose 2 := by
  apply le_trans _ (rank_scalar P Q a)
  have hm := defect_add_multiplicity P a
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (by omega))) _

section Cardinalities

variable [Finite K]

omit [Finite K] in
theorem card_solutions :
    Nat.card (solutions P Q) = (Nat.card K) ^ finrank K (solutions P Q) :=
  Module.natCard_eq_pow_finrank (K := K) (V := solutions P Q)

private theorem card_rank_bound {loss : ℕ}
    (h : finrank K (solutions P Q) + loss ≤ finrank K C * (finrank K V).choose 2) :
    Nat.card (solutions P Q) ≤ (Nat.card K) ^ (finrank K C * (finrank K V).choose 2 - loss) := by
  rw [card_solutions]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

theorem card_pairs {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K (pairs P v)) :
    Nat.card (solutions P Q) ≤ (Nat.card K) ^
      (finrank K C * (finrank K V).choose 2 - finrank K C * m * (finrank K V - 2*m)) :=
  card_rank_bound P Q (rank_pairs P Q hv)

theorem card_scalar (a : K) :
    Nat.card (solutions P Q) ≤ (Nat.card K) ^
      (finrank K C * (finrank K V).choose 2 - defect Q (a^2) * (multiplicity P a).choose 2) :=
  card_rank_bound P Q (rank_scalar P Q a)

/-- Both savings in the form of upper bounds on the number of solutions. -/
theorem card_dichotomy (m : ℕ) (hd : 2*m ≤ finrank K V) :
    ((∃ v : Fin m → V, LinearIndependent K (pairs P v)) ∧
      Nat.card (solutions P Q) ≤ (Nat.card K) ^
        (finrank K C * (finrank K V).choose 2 - finrank K C * m * (finrank K V - 2*m))) ∨
    ∃ a : Kˣ, defect P a ≤ 2*m ∧ finrank K V - 2*m ≤ multiplicity P a ∧
      Nat.card (solutions P Q) ≤ (Nat.card K) ^
        (finrank K C * (finrank K V).choose 2 - defect Q ((a : K)^2) * (finrank K V - 2*m).choose 2) := by
  rcases dichotomy P m hd with ⟨v,hv⟩ | ⟨a,ha⟩
  · exact Or.inl ⟨⟨v,hv⟩,card_pairs P Q hv⟩
  · have he := defect_add_multiplicity P a
    have h : defect P a ≤ 2*m := ha
    exact Or.inr ⟨a,h,by omega,card_rank_bound P Q (rank_scalar_lower P Q h)⟩

/-- For a nonempty fiber one may take differences from an arbitrary
base point. Empty fibers satisfy the same upper bound. -/
theorem card_of_differences {T : Type*} (B : T → Alt K V C) (hi : Function.Injective B)
    (he : ∀ x y, B x - B y ∈ solutions P Q) :
    Nat.card T ≤ (Nat.card K) ^ finrank K (solutions P Q) := by
  rw [← card_solutions]
  cases isEmpty_or_nonempty T with
  | inl h => rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  | inr h =>
    obtain ⟨t⟩ := h
    let f : T → solutions P Q := fun x => ⟨B x - B t, he x t⟩
    have hfin : Finite (solutions P Q) := Nat.finite_of_card_ne_zero (by
      rw [card_solutions]
      exact pow_ne_zero _ Nat.card_pos.ne')
    apply Nat.card_le_card_of_injective f
    intro x y hxy
    have hxy' : B x - B t = B y - B t := congrArg Subtype.val hxy
    rw [sub_left_inj] at hxy'
    exact hi hxy'

end Cardinalities

#print axioms card_dichotomy
#print axioms card_of_differences

section Rejection

/-- Natural version of the pair cutoff in the numerical estimate. -/
def cutoff (A : ℕ) : ℕ :=
  20 * (A + 3*(14*(A + Tail.budget + 10)) + Tail.budget + 12)

theorem cutoff_cast (A : ℕ) :
    (cutoff A : ℚ) = Tail.pairCut A Tail.budget := by
  unfold cutoff Tail.pairCut Tail.margin Tail.radius
  push_cast
  rfl

private theorem cast_pairs (d : ℕ) :
    ((d.choose 2) : ℚ) = Tail.pairs d := Nat.cast_choose_two ℚ d

/-- Number of slots for the other data at the last stage of the tail argument. -/
def slots (n d c : ℕ) : ℕ :=
  let v := n-d-c
  (n-d)*v.choose 2 + (n-d)^2 + d*v*(n-d) + d*(n-d) + v*d.choose 2 + n^2

theorem slots_cast {n d c : ℕ} (h : d+c ≤ n) :
    (slots n d c : ℚ) = Tail.markSlots n d ((n : ℚ)-d-c) := by
  dsimp [slots, Tail.markSlots]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, cast_pairs,
    Nat.cast_sub (by omega : c ≤ n-d), Nat.cast_sub (by omega : d ≤ n)]

variable {A n E : ℕ} {w δ : ℚ}

/-- With the costs of the other slots bounded, either loss from (11)
gives a rejected stratum whenever no eligible scalar was retained. -/
theorem rejected (hn : Tail.minSize A ≤ n)
    (h : Tail.Size n (finrank K V) w δ) (hb : Tail.Balanced n (finrank K V) w δ)
    (hc : (n : ℚ) - finrank K V - Tail.radius A Tail.budget ≤ finrank K C)
    (hs : finrank K V + finrank K C ≤ n)
    (r : Kˣ → ℕ)
    (hr : ∀ a, r a ≤ n - finrank K V - finrank K C + defect P a + defect Q ((a : K)^2))
    (hbad : ∀ a : Kˣ, 2 * multiplicity P a ≤ n ∨ Tail.bound A < r a)
    (hcost : (E : ℚ) ≤ Tail.markSlots n (finrank K V) ((n : ℚ)-finrank K V-finrank K C)) :
    Tail.Rejected A Tail.budget n ((E + finrank K (solutions P Q) : ℕ) : ℚ) := by
  have hR := Tail.range_of_minSize hn
  have hc' : (finrank K C : ℚ) ≤ n - (finrank K V : ℚ) := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show finrank K C + finrank K V ≤ n by omega)
  have hd : 2 * cutoff A ≤ finrank K V := by
    obtain ⟨_,hd,hn'⟩ := hR.mark_sizes h hb hc
    rw [← cutoff_cast] at hd
    exact_mod_cast (show 2 * (cutoff A : ℚ) ≤ (finrank K V : ℚ) by linarith only [hd,hn'])
  rw [Nat.cast_add]
  rcases dichotomy P _ hd with ⟨v,hv⟩ | ⟨a,ha⟩
  · apply Tail.Rejected.of_manyPairs hR h hb hc hc'
    have hl := (Nat.cast_le (α := ℚ)).mpr (rank_pairs P Q hv)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_ofNat,
      cast_pairs, cutoff_cast] at hl
    linarith only [hcost,hl]
  · have ha' : defect P a ≤ 2 * cutoff A := ha
    have hpa : (defect P a : ℚ) ≤ 2 * Tail.pairCut A Tail.budget := by
      rw [← cutoff_cast]
      exact_mod_cast ha'
    have he : (finrank K V : ℚ) - 2 * Tail.pairCut A Tail.budget ≤ multiplicity P a := by
      have hm := congrArg (fun d : ℕ => (d : ℚ)) (defect_add_multiplicity P a)
      rw [Nat.cast_add] at hm
      linarith only [hpa,hm]
    have hl := (Nat.cast_le (α := ℚ)).mpr (rank_scalar P Q (a : K))
    simp only [Nat.cast_add, Nat.cast_mul, cast_pairs] at hl
    have hr' : (r a : ℚ) ≤ 2 * Tail.pairCut A Tail.budget + Tail.radius A Tail.budget +
        defect Q ((a : K)^2) := by
      have ht := (Nat.cast_le (α := ℚ)).mpr (hr a)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : finrank K C ≤ n - finrank K V),
        Nat.cast_sub (by omega : finrank K V ≤ n)] at ht
      linarith only [hc,hpa,ht]
    apply Tail.Rejected.of_scalar hR h hb hc hc' he (Nat.cast_nonneg _) hr'
    · rcases hbad a with he' | hr''
      · left
        have hm := (Nat.cast_le (α := ℚ)).mpr he'
        push_cast at hm
        linarith only [hm]
      · right
        rw [← Tail.bound_cast]
        exact_mod_cast hr''
    · linarith only [hcost,hl]

end Rejection

#print axioms rejected

section Missing

open GroupHistogram
variable {p n A L : ℕ} [Fact p.Prime] {w δ : ℚ}
variable {V₀ C₀ : Type*} [AddCommGroup V₀] [AddCommGroup C₀]
  [Module (ZMod p) V₀] [Module (ZMod p) C₀] [Finite V₀] [Finite C₀]

/-- The missing marked groups are rejected for the actual induced
operators on the Frattini quotient and the central elementary part
of the derived subgroup, in any linear coordinates. -/
theorem rejected_missing (hn : Tail.minSize A ≤ n) (hL : Tail.bound A ≤ L)
    (h : Tail.Size n (finrank (ZMod p) V₀) w δ)
    (hb : Tail.Balanced n (finrank (ZMod p) V₀) w δ)
    (hc : (n : ℚ) - finrank (ZMod p) V₀ - Tail.radius A Tail.budget ≤ finrank (ZMod p) C₀)
    (o : Object n p) (ho : o ∈ Excluded.missing n p L) :
    let _ : Group (Fin (p^n)) := o.out.val.2
    let g := automorphism o.out
    ∀ (q : Fin (p^n) ⧸ frattini (Fin (p^n)) ≃* Multiplicative V₀)
      (i : Multiplicative C₀ ≃* Defect.centralDerived p (Fin (p^n))),
      Tail.Rejected A Tail.budget n
        ((slots n (finrank (ZMod p) V₀) (finrank (ZMod p) C₀) + finrank (ZMod p)
          (solutions (Defect.inducedP (p := p) g q) (Defect.inducedQ g i)) : ℕ) : ℚ) := by
  intro _ g q i
  have hs := Defect.sizes (Nat.card_fin (p^n)) q i
  exact rejected (Defect.inducedP (p := p) g q) (Defect.inducedQ g i)
    hn h hb hc hs (Excluded.defect n p o) (fun a => Defect.coordinate_le o a q i)
    (fun a => Or.inr (lt_of_le_of_lt hL (Excluded.mem_missing_iff.mp ho a))) (slots_cast hs).le

end Missing

#print axioms rejected_missing

section Fibers

open GroupHistogram

/-- To get one exponent for a whole profile, take the largest realized
fiber of the data recorded before the alternating matrix. This allows
the two operators, and even the branch of the dichotomy, to vary. -/
theorem rejected_of_fibers {X Y : Type*} [Finite X] [Finite Y] {p A n b : ℕ}
    (f : X → Y) (hY : Nat.card Y ≤ p^b)
    (hf : ∀ x, ∃ e : ℕ, Tail.Rejected A Tail.budget n ((b+e : ℕ) : ℚ) ∧
      Nat.card {u // f u = f x} ≤ p^e) :
    ∃ E : ℕ, Tail.Rejected A Tail.budget n E ∧ Nonempty (X ↪ (Fin E → Fin p)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  let _ : Fintype Y := Fintype.ofFinite _
  rcases isEmpty_or_nonempty X with h | h
  · refine ⟨0,Tail.Rejected.abelian ?_,⟨⟨isEmptyElim,fun x => isEmptyElim x⟩⟩⟩
    simp only [Nat.cast_zero]
    positivity
  let N (y : Y) := Nat.card {x // f x = y}
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun x => N (f x))
    (Finset.univ_nonempty : (Finset.univ : Finset X).Nonempty)
  have hmax (y : Y) : N y ≤ N (f x) := by
    by_cases hy : ∃ u, f u = y
    · obtain ⟨u,rfl⟩ := hy
      exact hx u (Finset.mem_univ u)
    · have : IsEmpty {u // f u = y} := ⟨fun u => hy ⟨u.val,u.property⟩⟩
      rw [show N y = 0 from Nat.card_of_isEmpty]
      exact Nat.zero_le _
  obtain ⟨e,hr,he⟩ := hf x
  have ht : Nat.card X ≤ Nat.card (Fin (b+e) → Fin p) := by
    calc
      _ = ∑ y, N y := by
        rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
      _ ≤ ∑ _y : Y, p^e := Finset.sum_le_sum fun y _ => (hmax y).trans he
      _ = Nat.card Y * p^e := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ p^b * p^e := Nat.mul_le_mul_right _ hY
      _ = _ := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_add]
  refine ⟨b+e,hr,⟨?_⟩⟩
  exact (Finite.equivFin X).toEmbedding.trans ((Fin.castLEEmb ht).trans
    (Finite.equivFin (Fin (b+e) → Fin p)).symm.toEmbedding)

variable {p n A L : ℕ} [Fact p.Prime] {w δ : ℚ}
variable {V₀ C₀ : Type*} [AddCommGroup V₀] [AddCommGroup C₀]
  [Module (ZMod p) V₀] [Module (ZMod p) C₀] [Finite V₀] [Finite C₀]

/-- One profile in Excluded.EncodingInput. The data f select a frame,
whose remaining variation is bounded by the number of solutions of (11)
for the actual quotient and central operators at a base point. -/
theorem encode_missing {Y : Type*} [Finite Y] (hn : Tail.minSize A ≤ n) (hL : Tail.bound A ≤ L)
    (h : Tail.Size n (finrank (ZMod p) V₀) w δ)
    (hb : Tail.Balanced n (finrank (ZMod p) V₀) w δ)
    (hc : (n : ℚ) - finrank (ZMod p) V₀ - Tail.radius A Tail.budget ≤ finrank (ZMod p) C₀)
    (S : Finset (Object n p)) (hS : S ⊆ Excluded.missing n p L)
    (f : S → Y) (hY : Nat.card Y ≤ p ^ slots n (finrank (ZMod p) V₀) (finrank (ZMod p) C₀))
    (hf : ∀ x : S,
      let _ : Group (Fin (p^n)) := x.val.out.val.2
      let g := automorphism x.val.out
      ∃ (q : Fin (p^n) ⧸ frattini (Fin (p^n)) ≃* Multiplicative V₀)
        (i : Multiplicative C₀ ≃* Defect.centralDerived p (Fin (p^n))),
      Nat.card {u // f u = f x} ≤ Nat.card
        (solutions (Defect.inducedP (p := p) g q) (Defect.inducedQ g i))) :
    ∃ E : ℕ, Tail.Rejected A Tail.budget n E ∧ Nonempty (↥S ↪ (Fin E → Fin p)) := by
  apply rejected_of_fibers f hY
  intro x
  obtain ⟨q,i,hi⟩ := hf x
  have he := rejected_missing hn hL h hb hc x.val (hS x.property) q i
  rw [card_solutions, Nat.card_zmod] at hi
  exact ⟨_,he,hi⟩

end Fibers

#print axioms rejected_of_fibers
#print axioms encode_missing


end Porc.Automorphism
