import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
Cyclic constraints for varying central actions, DirectTail §§2.1, 2.3, 3.1, 5.2.

The array θ records the values of an alternating map in a basis of the
source. Spanning the target E is equivalent to independence of the scalar
coordinate forms. We work directly with vector-valued rows, so the result
counts simultaneous changes in all coordinates of a central subgroup Y.
-/

set_option autoImplicit false

namespace Porc.CyclicRank

noncomputable section

open Module

/-- The number b(b+3)/2 of parameters for one scalar output. -/
def pZero (b : ℕ) : ℕ := b + (b + 1).choose 2

theorem twice_pZero (b : ℕ) : 2 * pZero b = b * (b + 3) := by
  unfold pZero
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
    nlinarith

theorem pZero_eq (b : ℕ) : pZero b = b * (b + 3) / 2 := by
  rw [← twice_pZero]
  omega

theorem cast_pZero (b : ℕ) : (pZero b : ℚ) = (b : ℚ) * (b + 3) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast twice_pZero b

/-- Add the s(j-b) free entries from columns above b at this flag step.
This is the summand in the Sims cost used by the tail optimization. -/
theorem cast_line_cost {b j h : ℕ} (s : ℕ) (hb : b ≤ j) (hh : h ≤ b) :
    ((s * (j-b) + (s * (b-h) + pZero h) : ℕ) : ℚ) =
      s * (j : ℚ) - (s * (h : ℚ) - h * (h+3) / 2) := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hh, cast_pZero]
  ring

private theorem pZero_step (a c : ℕ) (ha : 0 < a) :
    (c + a) + ((a + 1).choose 2 + pZero c) ≤ pZero (c+a) := by
  have he := twice_pZero a
  unfold pZero at he
  nlinarith [twice_pZero c, twice_pZero (c+a), Nat.mul_le_mul_right c ha]

variable {ι : Type*} (K : Type*) [Field K]
  {E : Type*} [AddCommGroup E] [Module K E]
  (Y : Type*) [AddCommGroup Y] [Module K Y]

/-- The values θ i j span E. -/
def Spans (θ : ι → ι → E) : Prop :=
  Submodule.span K (Set.range (Function.uncurry θ)) = ⊤

/-- The cyclic equations with an output in Y. -/
def rows (θ : ι → ι → E) : Submodule K (ι → E →ₗ[K] Y) where
  carrier := {η | ∀ i j k, η i (θ j k) + η j (θ k i) + η k (θ i j) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i j k
    simp only [Pi.add_apply, LinearMap.add_apply]
    rw [add_add_add_comm (f i _) (g i _) (f j _) (g j _),
      add_add_add_comm _ _ (f k _) (g k _), hf i j k, hg i j k, zero_add]
  smul_mem' := by
    intro c f hf i j k
    simp only [Pi.smul_apply, LinearMap.smul_apply, ← smul_add, hf i j k, smul_zero]

variable {K Y} {θ : ι → ι → E}

theorem mem_rows (η : ι → E →ₗ[K] Y) :
    η ∈ rows K Y θ ↔ ∀ i j k, η i (θ j k) + η j (θ k i) + η k (θ i j) = 0 :=
  Iff.rfl

theorem Spans.quotient (h : Spans K θ) (U : Submodule K E) :
    Spans K (fun i j => U.mkQ (θ i j)) := by
  change Submodule.span K (Set.range (U.mkQ ∘ Function.uncurry θ)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, show Submodule.span K
      (Set.range (Function.uncurry θ)) = ⊤ from h, Submodule.map_top, U.range_mkQ]

/-- Inject a family whose rows all kill U into the cyclic system for E/U. -/
private theorem descend {S : Type*} [AddCommMonoid S] [Module K S]
    (U : Submodule K E) (f : S →ₗ[K] rows K Y θ) (hf : Function.Injective f)
    (hk : ∀ s i, U ≤ LinearMap.ker ((f s).val i))
    [Finite ι] [FiniteDimensional K E] [FiniteDimensional K Y] :
    finrank K S ≤ finrank K (rows K Y (fun i j => U.mkQ (θ i j))) := by
  let g : S →ₗ[K] rows K Y (fun i j => U.mkQ (θ i j)) :=
    { toFun := fun s => ⟨fun i => U.liftQ ((f s).val i) (hk s i),
        fun i j k => (f s).property i j k⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext i
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := U.mkQ_surjective x
        simp only [map_add]
        rfl
      map_smul' := by
        intro c s
        apply Subtype.ext
        funext i
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := U.mkQ_surjective x
        simp only [map_smul]
        rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro s t h
  apply hf
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro x
  exact congrArg (fun v : rows K Y (fun i j => U.mkQ (θ i j)) => v.val i (U.mkQ x)) h

/-- Once the row at x is zero, the contraction pairing is symmetric. -/
private theorem symmetry (hs : ∀ i j, θ i j = - θ j i)
    {η : rows K Y θ} {x : ι} (hx : η.val x = 0) (j k : ι) :
    η.val j (θ x k) = η.val k (θ x j) := by
  have h := η.property x j k
  rw [hx, LinearMap.zero_apply, zero_add, hs k x, map_neg] at h
  exact neg_add_eq_zero.mp h

private theorem dim_le {S T : Type*} [AddCommMonoid S] [Module K S]
    [AddCommMonoid T] [Module K T] [Module.Finite K S] [Module.Finite K T]
    (f : S →ₗ[K] T) :
    finrank K S ≤ finrank K T + finrank K (LinearMap.ker f) := by
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup T := Module.addCommMonoidToAddCommGroup K
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (LinearMap.range f).finrank_le _

variable [Finite ι] [FiniteDimensional K E] [FiniteDimensional K Y]

/-- One induction step. The first term specifies η x. The second specifies
a symmetric square matrix whose indices span the contraction at x. -/
private theorem contraction_bound (hs : ∀ i j, θ i j = - θ j i) (x : ι)
    (U : Submodule K E) (hU : U = Submodule.span K (Set.range (θ x))) :
    finrank K (rows K Y θ) ≤
      finrank K E * finrank K Y +
      ((finrank K U + 1).choose 2 * finrank K Y +
        finrank K (rows K Y (fun i j => U.mkQ (θ i j)))) := by
  classical
  obtain ⟨κ, a, ha, hsp, hi⟩ := exists_linearIndependent' K (θ x)
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hdim : finrank K U = Fintype.card κ := by
    rw [hU, ← hsp, finrank_span_eq_card hi]
  let e : rows K Y θ →ₗ[K] (E →ₗ[K] Y) :=
    { toFun := fun η => η.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let m : LinearMap.ker e →ₗ[K] (Sym2 κ → Y) :=
    { toFun := fun η => Sym2.lift
        ⟨fun j k => η.val.val (a j) (θ x (a k)),
         fun j k => symmetry hs (η := η.val) (x := x) η.property (a j) (a k)⟩
      map_add' := by
        intro f g
        funext s
        induction s using Sym2.ind with
        | _ j k => rfl
      map_smul' := by
        intro c f
        funext s
        induction s using Sym2.ind with
        | _ j k => rfl }
  have hkill (η : LinearMap.ker m) (i : ι) :
      U ≤ LinearMap.ker (η.val.val.val i) := by
    have hfirst (j : κ) : U ≤ LinearMap.ker (η.val.val.val (a j)) := by
      rw [hU, ← hsp]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact congrFun (show m η.val = 0 from η.property) s(j,k)
    rw [hU, ← hsp]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change η.val.val.val i (θ x (a j)) = 0
    rw [symmetry hs (η := η.val.val) (x := x) η.val.property]
    apply hfirst j
    rw [hU]
    exact Submodule.subset_span (Set.mem_range_self i)
  let f : LinearMap.ker m →ₗ[K] rows K Y θ :=
    (LinearMap.ker e).subtype.comp (LinearMap.ker m).subtype
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hdesc := descend (S := LinearMap.ker m) (Y := Y) (θ := θ) U f hf hkill
  have hd := dim_le e
  rw [Module.finrank_linearMap] at hd
  have hd' := dim_le m
  have hcard : finrank K (Sym2 κ → Y) = (finrank K U + 1).choose 2 * finrank K Y := by
    rw [Module.finrank_pi_fintype, hdim]
    simp [Sym2.card]
  rw [hcard] at hd'
  exact hd.trans (Nat.add_le_add_left (hd'.trans (Nat.add_le_add_left hdesc _)) _)

/-- The cyclic rank bound (1) for a spanning array of skew values.
The induction keeps the whole index set and projects E onto the quotient
by the image U of the contraction. -/
theorem finrank_rows (hs : ∀ i j, θ i j = - θ j i) (hθ : Spans K θ) :
    finrank K (rows K Y θ) ≤ pZero (finrank K E) * finrank K Y := by
  classical
  generalize hn : finrank K E = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hnz : n = 0
    · have hh := (rows K Y θ).finrank_le
      let : Fintype ι := Fintype.ofFinite ι
      rw [Module.finrank_pi_fintype] at hh
      simp only [Module.finrank_linearMap, hn, hnz, zero_mul, Finset.sum_const_zero] at hh
      exact hh.trans (Nat.zero_le _)
    obtain ⟨x, y, hxy⟩ : ∃ x y, θ x y ≠ 0 := by
      by_contra! he
      have hbot : Submodule.span K (Set.range (Function.uncurry θ)) = ⊥ := by
        apply bot_unique
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨x,y⟩, rfl⟩
        exact he x y
      rw [show Submodule.span K (Set.range (Function.uncurry θ)) = ⊤ from hθ] at hbot
      have hh : finrank K (⊤ : Submodule K E) = 0 := Submodule.finrank_eq_zero.mpr hbot
      rw [finrank_top, hn] at hh
      exact hnz hh
    let U := Submodule.span K (Set.range (θ x))
    have ha : 0 < finrank K U := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hmem : θ x y ∈ U := Submodule.subset_span (Set.mem_range_self y)
      rw [Submodule.finrank_eq_zero.mp hz] at hmem
      exact hxy hmem
    have hdim := U.finrank_quotient_add_finrank
    have hlt : finrank K (E ⧸ U) < n := by omega
    have hq := ih _ hlt (θ := fun i j => U.mkQ (θ i j))
      (fun i j => by rw [hs i j, map_neg]) (hθ.quotient U) rfl
    refine (contraction_bound (Y := Y) hs x U rfl).trans ?_
    apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left hq _) _)
    rw [← Nat.add_mul, ← Nat.add_mul, ← hn, ← hdim]
    exact Nat.mul_le_mul_right _ (pZero_step _ _ ha)

/-- The scalar version in the notation of (1). -/
theorem scalar_bound (hs : ∀ i j, θ i j = - θ j i) (hθ : Spans K θ) :
    finrank K (rows K K θ) ≤ finrank K E * (finrank K E + 3) / 2 := by
  simpa only [finrank_self, mul_one, pZero_eq] using finrank_rows (Y := K) hs hθ

/-- Keep just h independent scalar forms. Each omitted form costs at most
one free value for each combination of an input letter and an output. -/
theorem partial_bound (hs : ∀ i j, θ i j = - θ j i) (hθ : Spans K θ)
    {h : ℕ} (hh : h ≤ finrank K E) :
    finrank K (rows K Y θ) ≤
      (Nat.card ι * (finrank K E - h) + pZero h) * finrank K Y := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (Nat.sub_le (finrank K E) h)
  let U := Submodule.span K (Set.range v)
  have hdim : finrank K U = finrank K E - h := by
    rw [show U = Submodule.span K (Set.range v) from rfl, finrank_span_eq_card hv,
      Fintype.card_fin]
  have hquot : finrank K (E ⧸ U) = h := by
    have := U.finrank_quotient_add_finrank
    omega
  let e : rows K Y θ →ₗ[K] (ι → U →ₗ[K] Y) :=
    { toFun := fun η i => (η.val i).comp U.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk (η : LinearMap.ker e) (i : ι) : U ≤ LinearMap.ker (η.val.val i) := by
    intro x hx
    exact LinearMap.congr_fun (congrFun (show e η.val = 0 from η.property) i) ⟨x,hx⟩
  have hdesc := descend (S := LinearMap.ker e) (Y := Y) (θ := θ)
    U (LinearMap.ker e).subtype (LinearMap.ker e).injective_subtype hk
  have hq := finrank_rows (Y := Y) (θ := fun i j => U.mkQ (θ i j))
    (fun i j => by rw [hs i j, map_neg]) (hθ.quotient U)
  rw [hquot] at hq
  rw [Nat.add_mul, Nat.mul_assoc, Nat.card_eq_fintype_card]
  refine (dim_le e).trans (Nat.add_le_add ?_ (hdesc.trans hq))
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_linearMap, hdim]

/-- Finite-field count for the systems of §5.2. -/
theorem card_rows [Finite K] (hs : ∀ i j, θ i j = - θ j i) (hθ : Spans K θ) :
    Nat.card (rows K Y θ) ≤ Nat.card K ^ (pZero (finrank K E) * finrank K Y) := by
  rw [Module.natCard_eq_pow_finrank (K := K)]
  exact Nat.pow_le_pow_right Nat.card_pos (finrank_rows hs hθ)

end

section Group

variable {ι W G E Y : Type*} [Group W] [Group G] [AddCommGroup E] [AddCommGroup Y]
    {c : ι → ι → W} {A B : ι → W → W} {q : W → E} {e : Y → W}

/-- Collection identity (4), for all ordered triples of letters. -/
def Collects (A : ι → W → W) (c : ι → ι → W) : Prop :=
  ∀ i j k, c i j * A j (c i k) * c j k = A i (c j k) * c i k * A k (c i j)

/-- Every realization in a group satisfies the collection identity and
gives skew commutators and multiplicative conjugations. -/
theorem of_realization (x : ι → G) (w : W →* G) (hw : Function.Injective w)
    (hc : ∀ i j, w (c i j) = x i * x j * (x i)⁻¹ * (x j)⁻¹)
    (hA : ∀ i v, w (A i v) = x i * w v * (x i)⁻¹) :
    Collects A c ∧ (∀ i j, c i j = (c j i)⁻¹) ∧
      (∀ i v u, A i (v*u) = A i v * A i u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    apply hw
    simp only [map_mul, hA, hc]
    group
  · intro i j
    apply hw
    rw [map_inv, hc, hc]
    group
  · intro i v u
    apply hw
    rw [hA, map_mul, map_mul, hA, hA]
    group

/-- The quotient of W on which changes in the action are allowed. -/
structure QuotientMap (q : W → E) : Prop where
  onto : Function.Surjective q
  mul : ∀ v w, q (v * w) = q v + q w

/-- An additive subgroup in the center of W. -/
structure Central (e : Y → W) : Prop where
  inj : Function.Injective e
  add : ∀ y z, e (y + z) = e y * e z
  comm : ∀ y w, e y * w = w * e y

theorem QuotientMap.one (hq : QuotientMap q) : q 1 = 0 := by
  apply add_left_cancel (a := q 1)
  rw [← hq.mul, one_mul, add_zero]

theorem QuotientMap.inv (hq : QuotientMap q) (w : W) : q (w⁻¹) = - q w := by
  apply add_left_cancel (a := q w)
  rw [← hq.mul, mul_inv_cancel, hq.one, add_neg_cancel]

theorem QuotientMap.skew (hq : QuotientMap q) (hc : ∀ i j, c i j = (c j i)⁻¹) :
    ∀ i j, q (c i j) = - q (c j i) := fun i j => by rw [hc i j, hq.inv]

theorem Central.zero (he : Central e) : e 0 = 1 := by
  apply mul_left_cancel (a := e 0)
  rw [← he.add, zero_add, mul_one]

private theorem Central.prod (he : Central e) (x y : W) (a b : Y) :
    (x * e a) * (y * e b) = x * y * e (a+b) := by
  rw [he.add, ← mul_assoc, mul_assoc x (e a) y, he.comm a y]
  simp only [mul_assoc]

/-- Compare two realizations of (4) with the same c. No assumption of
commutativity of W is used to deduce the linear equations (5). -/
theorem cyclic_of_central_change {K : Type*} [Field K] [Module K E] [Module K Y]
    (he : Central e) (hA : Collects A c) (hB : Collects B c)
    {θ : ι → ι → E} (hs : ∀ i j, θ i j = - θ j i) {η : ι → E →ₗ[K] Y}
    (hd : ∀ i j k, B i (c j k) = A i (c j k) * e (η i (θ j k))) :
    η ∈ rows K Y θ := by
  intro i j k
  have h := hB i j k
  rw [hd, hd, hd, ← mul_assoc, mul_assoc (c i j * A j (c i k)), he.comm,
    ← mul_assoc, hA i j k, mul_assoc (A i (c j k)) (e _) (c i k), he.comm,
    ← mul_assoc (A i (c j k)), he.prod] at h
  have h' := he.inj (mul_left_cancel h)
  rw [hs k i, map_neg, add_right_comm, ← h', add_neg_cancel]

/-- Agreement modulo a specified central image is checked on generators. -/
theorem central_on_generators (he : Central e) {f g : W → W}
    (hf : ∀ v w, f (v*w) = f v * f w) (hg : ∀ v w, g (v*w) = g v * g w)
    {D : Set W} (hD : Subgroup.closure D = ⊤)
    (hd : ∀ v ∈ D, ∃ y, g v = f v * e y) :
    ∀ v, ∃ y, g v = f v * e y := by
  let F := MonoidHom.mk' f hf
  let G := MonoidHom.mk' g hg
  intro v
  have hv : v ∈ Subgroup.closure D := by rw [hD]; exact Subgroup.mem_top _
  induction hv using Subgroup.closure_induction with
  | mem v hv => exact hd v hv
  | one =>
    refine ⟨0, ?_⟩
    change G 1 = F 1 * e 0
    rw [map_one, map_one, he.zero, one_mul]
  | mul u v _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    exact ⟨x+y, by rw [hg, hf, hx, hy, he.prod]⟩
  | inv v _ hv =>
    obtain ⟨x, hx⟩ := hv
    have he' : e (-x) = (e x)⁻¹ := by
      apply mul_left_cancel (a := e x)
      rw [← he.add, add_neg_cancel, he.zero, mul_inv_cancel]
    refine ⟨-x, ?_⟩
    change G (v⁻¹) = F (v⁻¹) * e (-x)
    rw [map_inv, map_inv, show G v = F v * e x from hx, mul_inv_rev, ← he', he.comm]

/-- Multiplicative lifts differing by central factors determine an additive
homomorphism. This applies before passing to a quotient of W. -/
theorem central_hom (he : Central e) {f g : W → W}
    (hf : ∀ v w, f (v*w) = f v * f w) (hg : ∀ v w, g (v*w) = g v * g w)
    (hd : ∀ v, ∃ y, g v = f v * e y) :
    ∃ d : W → Y, (∀ v, g v = f v * e (d v)) ∧ (∀ v w, d (v*w) = d v + d w) := by
  choose d hd using hd
  refine ⟨d, hd, ?_⟩
  intro v w
  apply he.inj
  apply mul_left_cancel (a := f (v*w))
  rw [← hd, hf, hg, hd v, hd w, he.prod]

/-- Every additive map to an elementary abelian group kills the Frattini
subgroup. No structural description of the Frattini subgroup is needed. -/
theorem kill_frattini (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y]
    {d : W → Y} (hm : ∀ v w, d (v*w) = d v + d w) {v : W} (hv : v ∈ frattini W) :
    d v = 0 := by
  by_contra hz
  have hn : d v ∉ (⊥ : Submodule (ZMod p) Y) := hz
  obtain ⟨f, hne, _⟩ := Submodule.exists_le_ker_of_notMem hn
  let χ : W →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (f (d x)))
      (fun x y => congrArg Multiplicative.ofAdd ((congrArg f (hm x y)).trans (map_add f _ _)))
  have hprime : Fact (Nat.card (Multiplicative (ZMod p))).Prime := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    infer_instance
  have hχ : Function.Surjective χ := by
    apply MonoidHom.range_eq_top.mp
    apply χ.range.eq_bot_or_eq_top_of_prime_card.resolve_left
    intro hbot
    have hmem : χ v ∈ χ.range := ⟨v, rfl⟩
    rw [hbot] at hmem
    exact hne (congrArg Multiplicative.toAdd (show χ v = 1 from hmem))
  have hco : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod p))) :=
    ⟨bot_ne_top, fun H hH => H.eq_bot_or_eq_top_of_prime_card.resolve_left hH.ne'⟩
  have hχv : χ v = 1 := frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective hχ hco) hv
  exact hne (congrArg Multiplicative.toAdd hχv)

/-- To check agreement on the kernel of q, generators and the Frattini
subgroup suffice. This gives the kernel condition for W/(C Φ(W)). -/
theorem fixed_of_generators (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y]
    (he : Central e) {f g : W → W}
    (hf : ∀ v w, f (v*w) = f v * f w) (hg : ∀ v w, g (v*w) = g v * g w)
    (hd : ∀ v, ∃ y, g v = f v * e y) {S : Set W}
    (hS : ∀ v ∈ S, g v = f v) :
    ∀ v ∈ Subgroup.closure S ⊔ frattini W, g v = f v := by
  obtain ⟨d, hd, hm⟩ := central_hom he hf hg hd
  let χ : W →* Multiplicative Y := MonoidHom.mk' (fun x => Multiplicative.ofAdd (d x))
    (fun x y => congrArg Multiplicative.ofAdd (hm x y))
  have hker : Subgroup.closure S ⊔ frattini W ≤ χ.ker := by
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro v hv
      change d v = 0
      apply he.inj
      apply mul_left_cancel (a := f v)
      rw [← hd, hS v hv, he.zero, mul_one]
    · intro v hv
      exact kill_frattini p hm hv
  intro v hv
  rw [hd, show d v = 0 from hker hv, he.zero, mul_one]

/-- A central difference of multiplicative actions that vanishes on ker q
comes from a linear map on the elementary abelian quotient. -/
theorem linear_difference {p : ℕ} [Module (ZMod p) E] [Module (ZMod p) Y]
    (hq : QuotientMap q) (he : Central e) {f g : W → W}
    (hf : ∀ v w, f (v*w) = f v * f w) (hg : ∀ v w, g (v*w) = g v * g w)
    (hd : ∀ v, ∃ y, g v = f v * e y) (hk : ∀ v, q v = 0 → g v = f v) :
    ∃ η : E →ₗ[ZMod p] Y, ∀ v, g v = f v * e (η (q v)) := by
  obtain ⟨d, hd, hmul⟩ := central_hom he hf hg hd
  have hzero (v : W) (hv : q v = 0) : d v = 0 := by
    apply he.inj
    apply mul_left_cancel (a := f v)
    rw [← hd, hk v hv, he.zero, mul_one]
  have hconst (v w : W) (h : q v = q w) : d v = d w := by
    apply add_right_cancel (b := d w⁻¹)
    rw [← hmul, ← hmul]
    rw [hzero (v*w⁻¹) (by rw [hq.mul, hq.inv, h, add_neg_cancel]),
      hzero (w*w⁻¹) (by rw [mul_inv_cancel, hq.one])]
  choose r hr using hq.onto
  have hind (u v : E) : d (r (u+v)) = d (r u) + d (r v) := by
    rw [← hmul]
    apply hconst
    rw [hr, hq.mul, hr, hr]
  let D : E →+ Y := AddMonoidHom.mk' (fun u => d (r u)) hind
  refine ⟨D.toZModLinearMap p, fun v => ?_⟩
  change g v = f v * e (d (r (q v)))
  rw [hconst _ v (hr (q v)), hd]

end Group

section Counts

open Module

variable {ι W T E Y : Type*} [Group W] [AddCommGroup E] [AddCommGroup Y]
    {q : W → E} {e : Y → W} {c : ι → ι → W} {A : T → ι → W → W}

/-- A fiber of possible actions with the group law and commutators fixed.
The hypotheses describe equality on ker q and equality modulo the central
image of e, with no linearity assumed of the differences. -/
structure LiftFamily (q : W → E) (e : Y → W) (c : ι → ι → W)
    (A : T → ι → W → W) : Prop where
  quotient : QuotientMap q
  central : Central e
  inv : ∀ i j, c i j = (c j i)⁻¹
  inj : Function.Injective A
  mul : ∀ t i v w, A t i (v*w) = A t i v * A t i w
  collects : ∀ t, Collects (A t) c
  diff : ∀ t u i v, ∃ y, A u i v = A t i v * e y
  fixed : ∀ t u i v, q v = 0 → A u i v = A t i v

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) E] [Module (ZMod p) Y]

/-- A generator-level criterion for the two action counts. Take D to be
all the named letters of W and S to be those with fixed conjugation values. -/
theorem LiftFamily.of_generators (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y]
    (hq : QuotientMap q) (he : Central e) (hc : ∀ i j, c i j = (c j i)⁻¹)
    (hinj : Function.Injective A) (hm : ∀ t i v w, A t i (v*w) = A t i v * A t i w)
    (hcol : ∀ t, Collects (A t) c)
    {D S : Set W} (hD : Subgroup.closure D = ⊤)
    (hker : ∀ v, q v = 0 → v ∈ Subgroup.closure S ⊔ frattini W)
    (hd : ∀ t u i, ∀ v ∈ D, ∃ y, A u i v = A t i v * e y)
    (hfix : ∀ t u i, ∀ v ∈ S, A u i v = A t i v) :
    LiftFamily q e c A := by
  have hdiff t u i := central_on_generators he (hm t i) (hm u i) hD (hd t u i)
  refine ⟨hq, he, hc, hinj, hm, hcol, hdiff, ?_⟩
  intro t u i v hv
  exact fixed_of_generators p he (hm t i) (hm u i) (hdiff t u i)
    (hfix t u i) v (hker v hv)

/-- Fixing a reference action turns every lift in the fiber into a
solution of the cyclic equations. -/
theorem LiftFamily.difference (h : LiftFamily q e c A) (t u : T) :
    ∃ η : rows (ZMod p) Y (fun i j => q (c i j)),
      ∀ i v, A u i v = A t i v * e (η.val i (q v)) := by
  choose η hη using fun i => linear_difference (p := p) h.quotient h.central
    (h.mul t i) (h.mul u i) (h.diff t u i) (h.fixed t u i)
  exact ⟨⟨η, cyclic_of_central_change h.central (h.collects t) (h.collects u)
    (h.quotient.skew h.inv) (fun i j k => hη i (c j k))⟩, hη⟩

theorem LiftFamily.embedding (h : LiftFamily q e c A) :
    Nonempty (T ↪ rows (ZMod p) Y (fun i j => q (c i j))) := by
  classical
  cases isEmpty_or_nonempty T with
  | inl he =>
    exact ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩⟩
  | inr ht =>
    obtain ⟨t⟩ := ht
    choose η hη using h.difference (p := p) t
    refine ⟨⟨η, ?_⟩⟩
    intro u v huv
    apply h.inj
    funext i w
    rw [hη u i w, hη v i w, huv]

variable [Finite ι] [FiniteDimensional (ZMod p) E] [FiniteDimensional (ZMod p) Y]

theorem LiftFamily.card_le_rows (h : LiftFamily q e c A) :
    Nat.card T ≤ Nat.card (rows (ZMod p) Y (fun i j => q (c i j))) := by
  let : Finite (rows (ZMod p) Y (fun i j => q (c i j))) := Module.finite_of_finite (ZMod p)
  obtain ⟨f⟩ := h.embedding (p := p)
  exact Nat.card_le_card_of_injective f f.injective

/-- The §5.2 bound for all lifts, including an empty fiber. -/
theorem LiftFamily.card (h : LiftFamily q e c A) (hθ : Spans (ZMod p) (fun i j => q (c i j))) :
    Nat.card T ≤ p ^ (pZero (finrank (ZMod p) E) * finrank (ZMod p) Y) := by
  have hc := card_rows (Y := Y) (h.quotient.skew h.inv) hθ
  rw [Nat.card_zmod] at hc
  exact (h.card_le_rows (p := p)).trans hc

/-- The §3.1 bound using h independent coefficient directions. -/
theorem LiftFamily.card_partial (L : LiftFamily q e c A)
    (hθ : Spans (ZMod p) (fun i j => q (c i j))) {h : ℕ} (hh : h ≤ finrank (ZMod p) E) :
    Nat.card T ≤ p ^ ((Nat.card ι * (finrank (ZMod p) E - h) + pZero h) *
      finrank (ZMod p) Y) := by
  refine (L.card_le_rows (p := p)).trans ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (partial_bound (L.quotient.skew L.inv) hθ hh)

omit [FiniteDimensional (ZMod p) E] [FiniteDimensional (ZMod p) Y] in
/-- Convert the partial estimate from dimensions to orders. -/
theorem LiftFamily.card_orders [Finite E] [Finite Y] (L : LiftFamily q e c A)
    (hθ : Spans (ZMod p) (fun i j => q (c i j)))
    {b y h : ℕ} (hb : Nat.card E = p^b) (hy : Nat.card Y = p^y) (hh : h ≤ b) :
    Nat.card T ≤ p ^ ((Nat.card ι * (b - h) + pZero h) * y) := by
  let : FiniteDimensional (ZMod p) E := Module.Finite.of_finite
  let : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hb hy
  have hdim := Nat.pow_right_injective (Fact.out : p.Prime).one_lt hb
  have hdim' := Nat.pow_right_injective (Fact.out : p.Prime).one_lt hy
  have hh' : h ≤ finrank (ZMod p) E := hdim.symm ▸ hh
  simpa only [hdim, hdim'] using L.card_partial hθ hh'

end Counts

section GroupCounts

open Module

variable {ι W T E : Type*} [Group W] {c : ι → ι → W}

/-- If the commutator labels generate modulo a subgroup killed by q,
their projections span the linear quotient. -/
theorem QuotientMap.spans {K : Type*} [Field K] [AddCommGroup E] [Module K E]
    {q : W → E} (hq : QuotientMap q) {N : Subgroup W} (hN : ∀ v ∈ N, q v = 0)
    (hc : Subgroup.closure (Set.range (Function.uncurry c)) ⊔ N = ⊤) :
    Spans K (fun i j => q (c i j)) := by
  let V := Submodule.span K (Set.range (Function.uncurry fun i j => q (c i j)))
  let U : Subgroup W :=
    { carrier := {v | q v ∈ V}
      one_mem' := by change q 1 ∈ V; rw [hq.one]; exact V.zero_mem
      mul_mem' := by
        intro v w hv hw
        change q (v*w) ∈ V
        rw [hq.mul]
        exact V.add_mem hv hw
      inv_mem' := by
        intro v hv
        change q (v⁻¹) ∈ V
        rw [hq.inv]
        exact V.neg_mem hv }
  have htop : ⊤ ≤ U := by
    rw [← hc]
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i,j⟩, rfl⟩
      change q (c i j) ∈ V
      exact Submodule.subset_span ⟨(i,j), rfl⟩
    · intro v hv
      change q v ∈ V
      rw [hN _ hv]
      exact V.zero_mem
  unfold Spans
  apply top_unique
  intro x _
  obtain ⟨v, rfl⟩ := hq.onto x
  exact htop (Subgroup.mem_top v)

/-- Data fixed in a fiber of actual action arrays on W. The commutators
and the group law are fixed. The changes on D take values in Y, and
the action values on S are already recorded. -/
structure ActionFiber (N Y : Subgroup W) (c : ι → ι → W)
    (A : T → ι → MulAut W) (D S : Set W) : Prop where
  inj : Function.Injective A
  inv : ∀ i j, c i j = (c j i)⁻¹
  collects : ∀ t, Collects (fun i => A t i) c
  generate : Subgroup.closure D = ⊤
  kernel : N ≤ Subgroup.closure S ⊔ frattini W
  diff : ∀ t u i, ∀ v ∈ D, (A t i v)⁻¹ * A u i v ∈ Y
  fixed : ∀ t u i, ∀ v ∈ S, A u i v = A t i v
  span : Subgroup.closure (Set.range (Function.uncurry c)) ⊔ N = ⊤

variable {N Y : Subgroup W} {D S : Set W} {A : T → ι → MulAut W}

/-- A nonempty fiber may use different ambient groups for its realizations.
Only the abstract W and the recorded data have to be identified. -/
theorem ActionFiber.of_realizations [Nonempty T] {G : T → Type*} [∀ t, Group (G t)]
    (x : ∀ t, ι → G t) (w : ∀ t, W →* G t) (hw : ∀ t, Function.Injective (w t))
    (hc : ∀ t i j, w t (c i j) = x t i * x t j * (x t i)⁻¹ * (x t j)⁻¹)
    (ha : ∀ t i v, w t (A t i v) = x t i * w t v * (x t i)⁻¹)
    (hinj : Function.Injective A) (hD : Subgroup.closure D = ⊤)
    (hN : N ≤ Subgroup.closure S ⊔ frattini W)
    (hd : ∀ t u i, ∀ v ∈ D, (A t i v)⁻¹ * A u i v ∈ Y)
    (hfix : ∀ t u i, ∀ v ∈ S, A u i v = A t i v)
    (hsp : Subgroup.closure (Set.range (Function.uncurry c)) ⊔ N = ⊤) :
    ActionFiber N Y c A D S := by
  have aux (t : T) := of_realization (A := fun i v => A t i v)
    (x t) (w t) (hw t) (hc t) (ha t)
  obtain ⟨t⟩ := ‹Nonempty T›
  exact ⟨hinj, (aux t).2.1, fun u => (aux u).1, hD, hN, hd, hfix, hsp⟩

variable [N.Normal] [Finite ι] [Finite W] {p : ℕ} [Fact p.Prime]

/-- The direct group form of the action bound. Both (i) one output
coordinate at a central flag step and (ii) an entire central subgroup
can serve as the group Y. No coordinates on either group are supplied. -/
theorem ActionFiber.card (L : ActionFiber N Y c A D S)
    (hY : Y ≤ Subgroup.center W) (hYp : ∀ y : Y, y ^ p = 1)
    (hNc : ∀ u v : W ⧸ N, u*v = v*u) (hNp : ∀ v : W ⧸ N, v^p = 1)
    {b y h : ℕ} (hb : Nat.card (W ⧸ N) = p^b) (hy : Nat.card Y = p^y)
    (hh : h ≤ b) :
    Nat.card T ≤ p ^ ((Nat.card ι * (b - h) + pZero h) * y) := by
  let : CommGroup (W ⧸ N) :=
    { (inferInstance : Group (W ⧸ N)) with mul_comm := hNc }
  let : CommGroup Y :=
    { (inferInstance : Group Y) with
      mul_comm := fun u v => Subtype.ext (Subgroup.mem_center_iff.mp (hY v.property) u.val) }
  let : Module (ZMod p) (Additive (W ⧸ N)) :=
    AddCommGroup.zmodModule (fun v => hNp v.toMul)
  let : Module (ZMod p) (Additive Y) := AddCommGroup.zmodModule (fun v => hYp v.toMul)
  let q : W → Additive (W ⧸ N) := fun v => .ofMul (QuotientGroup.mk' N v)
  let e : Additive Y → W := fun v => v.toMul.val
  let a : T → ι → W → W := fun t i v => A t i v
  have hq : QuotientMap q := by
    refine ⟨?_, fun v w => congrArg Additive.ofMul (map_mul (QuotientGroup.mk' N) v w)⟩
    intro x
    obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective N x.toMul
    exact ⟨v, congrArg Additive.ofMul hv⟩
  have hqN (v : W) : q v = 0 ↔ v ∈ N := QuotientGroup.eq_one_iff v
  have he : Central e :=
    ⟨fun _ _ eq => Additive.toMul.injective (Subtype.ext eq), fun _ _ => rfl,
      fun v w => (Subgroup.mem_center_iff.mp (hY v.toMul.property) w).symm⟩
  have hA : LiftFamily q e c a := by
    refine LiftFamily.of_generators p hq he L.inv ?_ (fun t i => map_mul (A t i))
      L.collects L.generate (S := S) (fun v hv => L.kernel ((hqN v).mp hv)) ?_ L.fixed
    · intro t u htu
      apply L.inj
      funext i
      ext v
      exact congrFun (congrFun htu i) v
    · intro t u i v hv
      exact ⟨.ofMul ⟨_, L.diff t u i v hv⟩, (mul_inv_cancel_left _ _).symm⟩
  have hθ := hq.spans (K := ZMod p) (fun v hv => (hqN v).mpr hv) L.span
  exact hA.card_orders hθ hb hy hh

/-- A single central coordinate in the §3.1 comparison. The group
condition on N is exactly containment of the powers and commutators. -/
theorem ActionFiber.card_line (L : ActionFiber N Y c A D S)
    (hY : Y ≤ Subgroup.center W) (hy : Nat.card Y = p)
    (hN : ∀ v w : W, v^p ∈ N ∧ v*w*(w*v)⁻¹ ∈ N)
    {b h : ℕ} (hb : Nat.card (W ⧸ N) = p^b) (hh : h ≤ b) :
    Nat.card T ≤ p ^ (Nat.card ι * (b - h) + pZero h) := by
  have hYp : ∀ y : Y, y^p = 1 := by
    intro y
    rw [← hy]
    exact pow_card_eq_one'
  have hNc : ∀ u v : W ⧸ N, u*v = v*u := by
    intro u v
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N v
    have he : QuotientGroup.mk' N (u*v*(v*u)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hN u v).2
    rwa [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at he
  have hNp : ∀ v : W ⧸ N, v^p = 1 := by
    intro v
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N v
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hN v v).1
  simpa only [mul_one] using L.card hY hYp hNc hNp hb
    (show Nat.card Y = p^1 by rw [hy, pow_one]) hh

/-- The small-u case of §5.2. The coarse input bounds on the two orders
suffice when every independent form is used. -/
theorem ActionFiber.card_small (L : ActionFiber N Y c A D S)
    (hY : Y ≤ Subgroup.center W) (hYp : ∀ y : Y, y ^ p = 1)
    (hNc : ∀ u v : W ⧸ N, u*v = v*u) (hNp : ∀ v : W ⧸ N, v^p = 1)
    {b y u w : ℕ} (hb : Nat.card (W ⧸ N) = p^b) (hy : Nat.card Y = p^y)
    (hu : b ≤ u) (hw : y ≤ w) : Nat.card T ≤ p ^ (w * pZero u) := by
  have hh := L.card hY hYp hNc hNp hb hy (le_refl b)
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm (pZero b) y] at hh
  apply hh.trans
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  apply Nat.mul_le_mul hw
  rw [pZero_eq, pZero_eq]
  exact Nat.div_le_div_right (Nat.mul_le_mul hu (Nat.add_le_add_right hu 3))

end GroupCounts

section Forms

open Module

variable {K H ι β : Type*} [Field K] [AddCommGroup H] [Module K H] [Fintype β]
    {φ : β → H →ₗ[K] H →ₗ[K] K}

/-- The literal row system for a family of scalar bilinear forms. -/
def formRows (φ : β → H →ₗ[K] H →ₗ[K] K) : Submodule K (β → H →ₗ[K] K) where
  carrier := {η | ∀ x y z, (∑ i, η i x * φ i y z) + (∑ i, η i y * φ i z x) +
    (∑ i, η i z * φ i x y) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x y z
    simp only [Pi.add_apply, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
    convert congrArg₂ (· + ·) (hf x y z) (hg x y z) using 1
    · ac_rfl
    · exact (zero_add _).symm
  smul_mem' := by
    intro c f hf x y z
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_add, hf x y z, mul_zero]

private theorem spans_of_separation {E : Type*} [AddCommGroup E] [Module K E]
    (θ : ι → ι → E)
    (h : ∀ f : E →ₗ[K] K, (∀ i j, f (θ i j) = 0) → ∀ v, f v = 0) :
    Spans K θ := by
  unfold Spans
  apply top_unique
  intro x _
  by_contra hn
  obtain ⟨f, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hne
  apply h
  intro i j
  apply hker
  apply Submodule.subset_span
  exact ⟨(i,j), rfl⟩

private theorem functional_coordinates (f : (β → K) →ₗ[K] K) :
    ∃ w : β → K, ∀ y, f y = ∑ i, w i * y i := by
  classical
  let w (b : β) := f (Pi.single b 1)
  refine ⟨w, fun y => ?_⟩
  have hy : (∑ i, y i • (Pi.single i 1 : β → K)) = y := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    f y = f (∑ i, y i • (Pi.single i 1 : β → K)) := congrArg f hy.symm
    _ = ∑ i, w i * y i := by simp [w, map_sum, mul_comm]

private theorem vanishes_on_basis (B : Basis ι K H) (w : β → K)
    (h : ∀ i j, ∑ b, w b * φ b (B i) (B j) = 0) : ∑ b, w b • φ b = 0 := by
  apply B.ext
  intro i
  apply B.ext
  intro j
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    using h i j

private theorem independent_no_relation {M : Type*} [AddCommMonoid M] [Module K M]
    {ψ : β → M} (hi : LinearIndependent K ψ) (w : β → K)
    (hz : ∑ b, w b • ψ b = 0) : ∀ b, w b = 0 := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  exact Fintype.linearIndependent_iff.mp hi w hz

/-- Independence is detected already on pairs of basis vectors. -/
theorem spans_of_independent (B : Basis ι K H) (hi : LinearIndependent K φ) :
    Spans K (fun i j b => φ b (B i) (B j)) := by
  apply spans_of_separation
  intro f hker x
  obtain ⟨w, hw⟩ := functional_coordinates f
  have hzero : ∑ b, w b • φ b = 0 := by
    apply vanishes_on_basis B
    intro i j
    exact (hw (fun b => φ b (B i) (B j))).symm.trans (hker i j)
  have hz := independent_no_relation (ψ := φ) hi w hzero
  rw [hw]
  simp only [hz, zero_mul, Finset.sum_const_zero]

private noncomputable def coordinates (B : Basis ι K H) :
    formRows φ →ₗ[K] rows K K (fun i j b => φ b (B i) (B j)) where
  toFun η :=
    ⟨fun i => ∑ b, η.val b (B i) • (LinearMap.proj b : (β → K) →ₗ[K] K), by
      intro i j k
      simpa [LinearMap.sum_apply] using η.property (B i) (B j) (B k)⟩
  map_add' := by
    intro η ζ
    apply Subtype.ext
    funext i
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c η
    apply Subtype.ext
    funext i
    simp [Finset.smul_sum, mul_smul]

private theorem coordinates_injective (B : Basis ι K H) :
    Function.Injective (coordinates (φ := φ) B) := by
  classical
  intro η ζ h
  apply Subtype.ext
  funext b
  apply B.ext
  intro i
  have hh := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) i) (Pi.single b 1)
  simpa [coordinates, LinearMap.sum_apply, Pi.single_apply] using hh

/-- Equation (1) for independent alternating forms over any field. -/
theorem independent_forms_bound [FiniteDimensional K H]
    (ha : ∀ b x, φ b x x = 0) (hi : LinearIndependent K φ) :
    finrank K (formRows φ) ≤ Fintype.card β * (Fintype.card β + 3) / 2 := by
  let B := Module.finBasis K H
  have hs (i j) : (fun b => φ b (B i) (B j)) = - (fun b => φ b (B j) (B i)) := by
    funext b
    have hz := ha b (B i + B j)
    simp only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] at hz
    rw [add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz
  refine (LinearMap.finrank_le_finrank_of_injective
    (coordinates_injective (φ := φ) B)).trans ?_
  simpa using scalar_bound hs (spans_of_independent B hi)

end Forms

#print axioms Porc.CyclicRank.cast_line_cost
#print axioms Porc.CyclicRank.ActionFiber.of_realizations
#print axioms Porc.CyclicRank.ActionFiber.card
#print axioms Porc.CyclicRank.ActionFiber.card_line
#print axioms Porc.CyclicRank.ActionFiber.card_small
#print axioms Porc.CyclicRank.spans_of_independent
#print axioms Porc.CyclicRank.independent_forms_bound
#print axioms Porc.CyclicRank.finrank_rows
#print axioms Porc.CyclicRank.scalar_bound
#print axioms Porc.CyclicRank.partial_bound
#print axioms Porc.CyclicRank.card_rows
#print axioms Porc.CyclicRank.of_realization
#print axioms Porc.CyclicRank.cyclic_of_central_change
#print axioms Porc.CyclicRank.kill_frattini
#print axioms Porc.CyclicRank.fixed_of_generators
#print axioms Porc.CyclicRank.linear_difference
#print axioms Porc.CyclicRank.LiftFamily.of_generators
#print axioms Porc.CyclicRank.LiftFamily.embedding
#print axioms Porc.CyclicRank.LiftFamily.card
#print axioms Porc.CyclicRank.LiftFamily.card_partial

end Porc.CyclicRank
