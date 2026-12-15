import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Choose

/-!
# Reconstruction from power and commutator data

For two realizations, work in their direct product. Each new paired generator
has bounded relative order modulo the subgroup on the remaining letters. An
order bound and surjectivity of the projections then identify a graph.
This argument only compares realizations. It requires no assumption that
arbitrary records give consistent presentations.

The main counting result is `marked_group_bound`. Its proof constructs
central coordinates, encodes the abelian quotient with relative powers
and removes all inner commutator slots by `card_of_action_records`.
The latter inducts on the lower central series of the ambient product.
The version `marked_conditional_bound` permits separate restrictions on
the outer commutators and on the actions after the powers and commutators
are fixed. For output-by-output comparisons `omitted_output_comparison`
allows central discrepancies at a layer without any prior common law. The multiplicative cyclic
identities used in such comparisons appear in the Comparisons section.
-/

set_option autoImplicit false

namespace Porc.Reconstruct

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {d : ℕ}

section Collection

/-- The letters in a set suffice to check that conjugation sends its generated
subgroup into itself. -/
theorem conj_mem_closure {s : Set G} {x : G}
    (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ Subgroup.closure s) {z : G}
    (hz : z ∈ Subgroup.closure s) : x * z * x⁻¹ ∈ Subgroup.closure s := by
  have h : Subgroup.closure s ≤
      (Subgroup.closure s).comap (MulAut.conj x).toMonoidHom := by
    apply (Subgroup.closure_le _).2
    intro y hy
    change MulAut.conj x y ∈ Subgroup.closure s
    rw [conj_eq_commutatorElement_mul]
    exact (Subgroup.closure s).mul_mem (hc y hy) (Subgroup.subset_closure hy)
  exact h hz

variable [Finite G]

/-- One step in collection. The power need only be a multiple of the actual
relative order. Finiteness permits positive words in the induction. -/
theorem collect {s : Set G} {x : G} {m : ℕ} (hm : 0 < m)
    (hp : x ^ m ∈ Subgroup.closure s)
    (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ Subgroup.closure s)
    {z : G} (hz : z ∈ Subgroup.closure (insert x s)) :
    ∃ a ∈ Subgroup.closure s, ∃ i < m, a * x ^ i = z := by
  have hz' : z ∈ Submonoid.closure (insert x s) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hz
  clear hz
  induction hz' using Submonoid.closure_induction_left with
  | one => exact ⟨1, (Subgroup.closure s).one_mem, 0, hm, by simp⟩
  | mul_left g hg b _ ih =>
    obtain ⟨a, ha, i, hi, rfl⟩ := ih
    rcases hg with h | hg
    · subst g
      have hxa := conj_mem_closure hc ha
      have heq : x * (a * x ^ i) = (x * a * x⁻¹) * x ^ (i+1) := by
        rw [pow_succ']
        simp [mul_assoc]
      rw [heq]
      by_cases h : i+1 < m
      · exact ⟨_, hxa, i+1, h, rfl⟩
      · have h' : i+1 = m := by omega
        rw [h']
        exact ⟨_, (Subgroup.closure s).mul_mem hxa hp, 0, hm, by simp⟩
    · exact ⟨_, (Subgroup.closure s).mul_mem (Subgroup.subset_closure hg) ha,
        i, hi, mul_assoc ..⟩

theorem card_closure_insert_le {s : Set G} {x : G} {m : ℕ} (hm : 0 < m)
    (hp : x ^ m ∈ Subgroup.closure s) (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ Subgroup.closure s) :
    Nat.card (Subgroup.closure (insert x s)) ≤ m * Nat.card (Subgroup.closure s) := by
  let K := Subgroup.closure (insert x s)
  have hs : Subgroup.closure s ≤ K := Subgroup.closure_mono (Set.subset_insert x s)
  have hx : x ∈ K := Subgroup.subset_closure (Set.mem_insert x s)
  let f : Fin m × Subgroup.closure s → K := fun t =>
    ⟨t.2.val * x ^ t.1.val, K.mul_mem (hs t.2.property) (K.pow_mem hx _)⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨a, ha, i, hi, h⟩ := collect hm hp hc z.property
    exact ⟨(⟨i, hi⟩, ⟨a, ha⟩), Subtype.ext h⟩
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_surjective f hf

end Collection

/-- The subgroup on the letters strictly after position i, with a fixed base
subgroup. The base is useful for appending the generators of an abelian quotient. -/
def later (K : Subgroup G) (x : Fin d → G) (i : Fin d) : Subgroup G :=
  Subgroup.closure ((K : Set G) ∪ {z | ∃ j, i < j ∧ x j = z})

theorem le_later (K : Subgroup G) (x : Fin d → G) (i : Fin d) : K ≤ later K x i :=
  fun _ hz => Subgroup.subset_closure (Or.inl hz : _ ∈ (K : Set G) ∪ {z | ∃ j, i < j ∧ x j = z})

theorem mem_later (K : Subgroup G) (x : Fin d → G) {i j : Fin d} (h : i < j) :
    x j ∈ later K x i :=
  Subgroup.subset_closure (show x j ∈ (K : Set G) ∪ {z | ∃ j, i < j ∧ x j = z} from
    Or.inr ⟨j, h, rfl⟩)

theorem later_succ (K : Subgroup G) (x : Fin (d+1) → G) (i : Fin d) :
    later K x i.succ = later K (fun j => x j.succ) i := by
  unfold later
  congr 2
  ext z
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.succ, Nat.succ_lt_succ hj, rfl⟩

/-- Triangular inclusion conditions in an arbitrary group. -/
structure Triangular (K : Subgroup G) (x : Fin d → G) (m : Fin d → ℕ) : Prop where
  pos : ∀ i, 0 < m i
  power : ∀ i, x i ^ m i ∈ later K x i
  base : ∀ i, ∀ y ∈ K, ⁅x i, y⁆ ∈ later K x i
  comm : ∀ i j, i < j → ⁅x i, x j⁆ ∈ later K x i

/-- Every triangular sequence bounds the order of its generated extension.
In particular this may be applied in the product of two candidate groups. -/
theorem card_bound [Finite G] {K : Subgroup G} {x : Fin d → G} {m : Fin d → ℕ}
    (h : Triangular K x m) :
    Nat.card (Subgroup.closure ((K : Set G) ∪ Set.range x)) ≤
      (∏ i, m i) * Nat.card K := by
  induction d with
  | zero =>
    have he : Set.range x = ∅ := by
      ext z
      simp
    simp [he]
  | succ d ih =>
    let w : Fin d → G := fun j => x j.succ
    let a : Fin d → ℕ := fun j => m j.succ
    have hw : Triangular K w a := by
      constructor
      · exact fun i => h.pos i.succ
      · intro i
        simpa only [later_succ] using h.power i.succ
      · intro i z hz
        simpa only [later_succ] using h.base i.succ z hz
      · intro i j hij
        simpa only [later_succ] using h.comm i.succ j.succ (Nat.succ_lt_succ hij)
    let s := (K : Set G) ∪ Set.range w
    have hs : later K x 0 = Subgroup.closure s := by
      unfold later
      dsimp only [s]
      congr 2
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ hj)
        | succ j => exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.succ, Nat.succ_pos _, rfl⟩
    have hr : (K : Set G) ∪ Set.range x = insert (x 0) s := by
      ext z
      constructor
      · rintro (hz | ⟨j, rfl⟩)
        · exact Or.inr (Or.inl hz)
        cases j using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr (Or.inr ⟨j, rfl⟩)
      · rintro (rfl | hz | ⟨j, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl hz
        · exact Or.inr ⟨j.succ, rfl⟩
    have hp : x 0 ^ m 0 ∈ Subgroup.closure s := hs ▸ h.power 0
    have hc : ∀ y ∈ s, ⁅x 0, y⁆ ∈ Subgroup.closure s := by
      rw [← hs]
      rintro y (hy | ⟨j, rfl⟩)
      · exact h.base 0 y hy
      · exact h.comm 0 j.succ (Nat.succ_pos _)
    rw [hr, Fin.prod_univ_succ, mul_assoc]
    exact (card_closure_insert_le (h.pos 0) hp hc).trans (Nat.mul_le_mul_left _ (ih hw))

section Graph

variable [Finite G] [Finite H]

/-- A subdirect product of small enough order is the graph of an isomorphism. -/
theorem graph_of_card_le (P : Subgroup (G × H))
    (hf : P.map (MonoidHom.fst G H) = ⊤) (hg : P.map (MonoidHom.snd G H) = ⊤)
    (hG : Nat.card P ≤ Nat.card G) (hH : Nat.card P ≤ Nat.card H) :
    ∃ e : G ≃* H, ∀ z ∈ P, e z.1 = z.2 := by
  let f := (MonoidHom.fst G H).comp P.subtype
  let g := (MonoidHom.snd G H).comp P.subtype
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨z, hz, hx⟩ := show x ∈ P.map (MonoidHom.fst G H) by rw [hf]; trivial
    exact ⟨⟨z, hz⟩, hx⟩
  have sg : Function.Surjective g := by
    intro x
    obtain ⟨z, hz, hx⟩ := show x ∈ P.map (MonoidHom.snd G H) by rw [hg]; trivial
    exact ⟨⟨z, hz⟩, hx⟩
  let u := MulEquiv.ofBijective f (sf.bijective_of_nat_card_le hG)
  let v := MulEquiv.ofBijective g (sg.bijective_of_nat_card_le hH)
  refine ⟨u.symm.trans v, fun z hz => ?_⟩
  change v (u.symm (u ⟨z, hz⟩)) = v ⟨z, hz⟩
  rw [u.symm_apply_apply]

/-- The paired subgroup can contain a previously identified diagonal base K.
The outer letters alone generate each candidate, as for lifts from the
Frattini quotient. -/
theorem paired_reconstruction {K : Subgroup (G × H)}
    {x : Fin d → G} {y : Fin d → H} {m : Fin d → ℕ}
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (h : Triangular K (fun i => (x i, y i)) m)
    (hG : (∏ i, m i) * Nat.card K ≤ Nat.card G)
    (hH : (∏ i, m i) * Nat.card K ≤ Nat.card H) :
    ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ z ∈ K, e z.1 = z.2 := by
  let v : Fin d → G × H := fun i => (x i, y i)
  let P := Subgroup.closure ((K : Set (G × H)) ∪ Set.range v)
  have hv : ∀ i, v i ∈ P := fun i => Subgroup.subset_closure
    (show v i ∈ (K : Set (G × H)) ∪ Set.range v from Or.inr ⟨i, rfl⟩)
  have hf : P.map (MonoidHom.fst G H) = ⊤ := by
    apply top_unique
    rw [← hx]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hv i, rfl⟩
  have hg : P.map (MonoidHom.snd G H) = ⊤ := by
    apply top_unique
    rw [← hy]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hv i, rfl⟩
  have hP : Nat.card P ≤ (∏ i, m i) * Nat.card K := card_bound h
  obtain ⟨e, he⟩ := graph_of_card_le P hf hg (hP.trans hG) (hP.trans hH)
  refine ⟨e, fun i => he (v i) (hv i), fun z hz => he z ?_⟩
  exact Subgroup.subset_closure (show z ∈ (K : Set (G × H)) ∪ Set.range v from Or.inl hz)

end Graph

section Records

/-- Collected coordinates with the given relative orders. -/
abbrev Digits (m : Fin d → ℕ) := (i : Fin d) → Fin (m i)

variable {m : Fin d → ℕ}

/-- Evaluate a collected word in order, without commuting the letters. -/
def word (x : Fin d → G) (a : Digits m) : G :=
  ((List.finRange d).map (fun i => x i ^ (a i).val)).prod

theorem map_word (f : G →* H) (x : Fin d → G) (a : Digits m) :
    f (word x a) = word (fun i => f (x i)) a := by
  simp [word, map_list_prod, List.map_map, Function.comp_def]

theorem pair_word (x : Fin d → G) (y : Fin d → H) (a : Digits m) :
    word (fun i => (x i, y i)) a = (word x a, word y a) := by
  apply Prod.ext
  · exact map_word (MonoidHom.fst G H) _ _
  · exact map_word (MonoidHom.snd G H) _ _

theorem word_mem_later (K : Subgroup G) (x : Fin d → G) {i : Fin d} {a : Digits m}
    (ha : ∀ j, j ≤ i → (a j).val = 0) : word x a ∈ later K x i := by
  apply (later K x i).list_prod_mem
  intro z hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  by_cases h : i < j
  · exact (later K x i).pow_mem (mem_later K x h) _
  · rw [ha j (le_of_not_gt h), pow_zero]
    exact (later K x i).one_mem

/-- A power and commutator record consists entirely of finite arrays. Only
strictly upper triangular pairs are read in the commutator array. -/
structure Record (m : Fin d → ℕ) where
  power : Fin d → Digits m
  comm : Fin d → Fin d → Digits m
  pos : ∀ i, 0 < m i
  power_support : ∀ i j, j ≤ i → (power i j).val = 0
  comm_support : ∀ i j, i < j → ∀ t, t ≤ i → (comm i j t).val = 0

/-- The equations checked on a given tuple. No uniqueness or collection
property is included in this definition. -/
structure Realizes (r : Record m) (x : Fin d → G) : Prop where
  power : ∀ i, x i ^ m i = word x (r.power i)
  comm : ∀ i j, i < j → ⁅x i, x j⁆ = word x (r.comm i j)

theorem Realizes.paired {x : Fin d → G} {y : Fin d → H} {r : Record m}
    (u : Realizes r x) (v : Realizes r y) :
    Triangular ⊥ (fun i => (x i, y i)) m := by
  refine ⟨r.pos, ?_, ?_, ?_⟩
  · intro i
    have hp : (x i, y i) ^ m i = word (fun j => (x j, y j)) (r.power i) := by
      rw [pair_word, ← u.power, ← v.power]
      exact Prod.ext rfl rfl
    rw [hp]
    exact word_mem_later _ _ (r.power_support i)
  · intro i z hz
    rw [Subgroup.mem_bot] at hz
    rw [hz, commutatorElement_one_right]
    exact (later _ _ _).one_mem
  · intro i j hij
    have hc : ⁅(x i, y i), (x j, y j)⁆ =
        word (fun k => (x k, y k)) (r.comm i j) := by
      rw [pair_word, ← u.comm i j hij, ← v.comm i j hij]
      exact Prod.ext rfl rfl
    rw [hc]
    exact word_mem_later _ _ (r.comm_support i j hij)

/-- Matching power and commutator records determine an isomorphism carrying
each generator to the corresponding generator. -/
theorem reconstruct [Finite G] [Finite H]
    {x : Fin d → G} {y : Fin d → H} {r : Record m}
    (u : Realizes r x) (v : Realizes r y)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (hG : Nat.card G = ∏ i, m i) (hH : Nat.card H = ∏ i, m i) :
    ∃ e : G ≃* H, ∀ i, e (x i) = y i := by
  obtain ⟨e, he, _⟩ := paired_reconstruction hx hy (u.paired v)
    (by rw [Subgroup.card_bot, mul_one, hG]) (by rw [Subgroup.card_bot, mul_one, hH])
  exact ⟨e, he⟩

/-- To retain an automorphism, record the images by common word coordinates. -/
theorem respects_mark {x : Fin d → G} {y : Fin d → H} (e : G ≃* H)
    (he : ∀ i, e (x i) = y i) (hx : Subgroup.closure (Set.range x) = ⊤)
    {g : MulAut G} {h : MulAut H} {b : Fin d → Digits m}
    (hg : ∀ i, g (x i) = word x (b i)) (hh : ∀ i, h (y i) = word y (b i)) :
    ∀ z, e (g z) = h (e z) := by
  have hc : e.toMonoidHom.comp g.toMonoidHom = h.toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hx
    rintro _ ⟨i, rfl⟩
    change e (g (x i)) = h (e (x i))
    rw [hg i, he i, hh i]
    change e.toMonoidHom (word x (b i)) = _
    rw [map_word]
    simp only [MulEquiv.coe_toMonoidHom, he]
  exact fun z => DFunLike.congr_fun hc z

theorem reconstruct_marked [Finite G] [Finite H]
    {x : Fin d → G} {y : Fin d → H} {r : Record m}
    (u : Realizes r x) (v : Realizes r y)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (hG : Nat.card G = ∏ i, m i) (hH : Nat.card H = ∏ i, m i)
    {g : MulAut G} {h : MulAut H} {b : Fin d → Digits m}
    (hg : ∀ i, g (x i) = word x (b i)) (hh : ∀ i, h (y i) = word y (b i)) :
    ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ z, e (g z) = h (e z) := by
  obtain ⟨e, he⟩ := reconstruct u v hx hy hG hH
  exact ⟨e, he, respects_mark e he hx hg hh⟩

end Records

section SparseActions

variable [Finite G]

/-- A finite group permits induction on positive words in any generating set. -/
theorem positive_induction {s : Set G} {C : G → Prop} (h1 : C 1)
    (hm : ∀ x ∈ s, ∀ y, C y → C (x * y)) {z : G} (hz : z ∈ Subgroup.closure s) :
    C z := by
  have ht : z ∈ Submonoid.closure s := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hz
  clear hz
  induction ht using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ ih => exact hm x hx y ih

/-- If the given letters preserve D by conjugation then the subgroup they
generate does also. -/
theorem conj_of_generators {s : Set G} {D : Subgroup G}
    (ha : ∀ a ∈ s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    {a : G} (ha' : a ∈ Subgroup.closure s) : ∀ z ∈ D, a * z * a⁻¹ ∈ D := by
  apply positive_induction (C := fun b => ∀ z ∈ D, b * z * b⁻¹ ∈ D) _ _ ha'
  · intro z hz
    simpa using hz
  · intro x hx y ih z hz
    simpa only [mul_inv_rev, mul_assoc] using ha x hx _ (ih z hz)

theorem comm_left_of_generators {s : Set G} {D : Subgroup G} {b : G}
    (ha : ∀ a ∈ s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    (hc : ∀ a ∈ s, ⁅a, b⁆ ∈ D)
    {a : G} (ha' : a ∈ Subgroup.closure s) : ⁅a, b⁆ ∈ D := by
  refine positive_induction (C := fun u => ⁅u, b⁆ ∈ D) ?_ ?_ ha'
  · simp
  · intro x hx y ih
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact D.mul_mem (ha x hx _ ih) (hc _ hx)

/-- To bound the derived subgroup it suffices to record generator
commutators and conjugation on the target subgroup. -/
theorem derived_le_of_generators {s : Set G} {D : Subgroup G}
    (ha : ∀ a ∈ s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    (hc : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ ∈ D) :
    ⁅Subgroup.closure s, Subgroup.closure s⁆ ≤ D := by
  apply Subgroup.commutator_le.mpr
  intro a ha' b hb'
  refine comm_left_of_generators ha ?_ ha'
  intro x hx
  rw [← commutatorElement_inv, D.inv_mem_iff]
  exact comm_left_of_generators ha (fun y hy => hc y hy _ hx) hb'

omit [Finite G] in
theorem conj_derived_of_comm {s : Set G} {x : G}
    (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ Subgroup.closure s)
    {z : G} (hz : z ∈ ⁅Subgroup.closure s, Subgroup.closure s⁆) :
    x * z * x⁻¹ ∈ ⁅Subgroup.closure s, Subgroup.closure s⁆ := by
  let f := (MulAut.conj x).toMonoidHom
  have hle : (Subgroup.closure s).map f ≤ Subgroup.closure s := by
    rintro _ ⟨a, ha, rfl⟩
    exact conj_mem_closure hc ha
  have hm := Subgroup.mem_map_of_mem f hz
  rw [Subgroup.map_commutator] at hm
  exact Subgroup.commutator_mono hle hle hm

/-- If a projection of the derived subgroup has the size of D, no ambiguity
in the putative diagonal D remains. -/
theorem derived_eq_of_projection {s : Set G} {D : Subgroup G} (f : G →* H)
    (ha : ∀ a ∈ s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    (hc : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ ∈ D)
    (hp : Nat.card D ≤ Nat.card (⁅Subgroup.closure (f '' s), Subgroup.closure (f '' s)⁆ : Subgroup H)) :
    ⁅Subgroup.closure s, Subgroup.closure s⁆ = D := by
  refine Subgroup.eq_of_le_of_card_ge (derived_le_of_generators ha hc) ?_
  have h := Nat.card_le_card_of_surjective _
    (f.subgroupMap_surjective ⁅Subgroup.closure s, Subgroup.closure s⁆)
  rw [Subgroup.map_commutator, MonoidHom.map_closure] at h
  exact hp.trans h

omit [Finite G] in
/-- If a few generators already account for D by their derived subgroup,
all the other conjugations on D follow from just the cross commutators. -/
theorem conj_of_small_derived {s : Set G} {D : Subgroup G}
    (hD : ⁅Subgroup.closure s, Subgroup.closure s⁆ = D)
    {x : G} (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ D) {z : G} (hz : z ∈ D) :
    x * z * x⁻¹ ∈ D := by
  have hle : D ≤ Subgroup.closure s := hD ▸ Subgroup.commutator_le_of_le le_rfl le_rfl
  rw [← hD] at hz ⊢
  exact conj_derived_of_comm (fun y hy => hle (hc y hy)) hz

/-- Sparse action reconstruction, as in the last paragraph of Section 3.1.
D may be a paired group of inner letters. Conjugation on D only has to
be checked for the chosen subset of the outer generators. -/
theorem reconstruct_sparse [Finite H] {D : Subgroup (G × H)}
    {x : Fin d → G} {y : Fin d → H} {m : Fin d → ℕ} (s : Set (Fin d))
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (x i, y i) ^ m i ∈ later D (fun j => (x j, y j)) i)
    (hc : ∀ i j, i < j → ⁅(x i, y i), (x j, y j)⁆ ∈ D)
    (ha : ∀ i ∈ s, ∀ z ∈ D, (x i, y i) * z * (x i, y i)⁻¹ ∈ D)
    (hs : Nat.card D ≤ Nat.card (⁅Subgroup.closure (x '' s), Subgroup.closure (x '' s)⁆ : Subgroup G))
    (hG : (∏ i, m i) * Nat.card D ≤ Nat.card G)
    (hH : (∏ i, m i) * Nat.card D ≤ Nat.card H) :
    ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ z ∈ D, e z.1 = z.2 := by
  let v : Fin d → G × H := fun i => (x i, y i)
  have all_comm : ∀ i j, ⁅v i, v j⁆ ∈ D := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hc i j hij
    · simp
    · rw [← commutatorElement_inv]
      exact D.inv_mem (hc j i hji)
  have he : ⁅Subgroup.closure (v '' s), Subgroup.closure (v '' s)⁆ = D := by
    apply derived_eq_of_projection (MonoidHom.fst G H)
    · rintro _ ⟨i, hi, rfl⟩
      exact ha _ hi
    · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
      exact all_comm i j
    · rw [Set.image_image]
      exact hs
  refine paired_reconstruction hx hy ⟨hm, hp, ?_, ?_⟩ hG hH
  · intro i z hz
    apply le_later
    rw [commutatorElement_def]
    refine D.mul_mem (conj_of_small_derived he ?_ hz) (D.inv_mem hz)
    rintro _ ⟨j, _, rfl⟩
    exact all_comm i j
  · exact fun i j hij => le_later D v i (hc i j hij)

end SparseActions

section CentralError

/-- The last two central lines in the comparison can be independent. The
paired tail K need not be normal in the full direct product. -/
def CentralError (K : Subgroup G) (x : G) : Prop :=
  ∃ k ∈ K, ∃ z ∈ Subgroup.center G, x = k * z

theorem centralError_of_mem {K : Subgroup G} {x : G} (h : x ∈ K) : CentralError K x :=
  ⟨x, h, 1, (Subgroup.center G).one_mem, (mul_one x).symm⟩

private theorem comm_product_split {a b w k l z t : G}
    (ha : ⁅a, w⁆ = k * z) (hb : ⁅b, w⁆ = l * t) (ht : t ∈ Subgroup.center G) :
    ⁅a * b, w⁆ = (a * l * a⁻¹ * k) * (z * t) := by
  rw [commutatorElement_mul_left_eq_conj_mul, ha, hb]
  simp only [mul_assoc]
  rw [← Subgroup.mem_center_iff.mp ht (a⁻¹ * (k * z))]
  simp only [mul_assoc]

/-- The error of a product is in the paired tail times the product of
the two central errors. -/
theorem centralError_mul {K : Subgroup G} {a b w : G}
    (hn : ∀ u ∈ K, a * u * a⁻¹ ∈ K)
    (ha : CentralError K ⁅a, w⁆) (hb : CentralError K ⁅b, w⁆) :
    CentralError K ⁅a * b, w⁆ := by
  obtain ⟨k, hk, z, hz, h⟩ := ha
  obtain ⟨l, hl, t, ht, h'⟩ := hb
  exact ⟨_, K.mul_mem (hn _ hl) hk, _, (Subgroup.center G).mul_mem hz ht,
    comm_product_split h h' ht⟩

/-- If the errors on ab and ba have the same central factor then the
commutator acts without central error. -/
private theorem cancel_common {K : Subgroup G} {a b w k l z : G}
    (hn : ∀ u ∈ K, ⁅a, b⁆ * u * ⁅a, b⁆⁻¹ ∈ K)
    (hk : k ∈ K) (hl : l ∈ K) (hz : z ∈ Subgroup.center G)
    (hab : ⁅a * b, w⁆ = k * z) (hba : ⁅b * a, w⁆ = l * z) :
    ⁅⁅a, b⁆, w⁆ ∈ K := by
  let r := ⁅a, b⁆
  have hprod : r * (b * a) = a * b := by simp [r, commutatorElement_def, mul_assoc]
  have heq : k * z = (r * l * r⁻¹ * ⁅r, w⁆) * z := by
    calc
      k * z = ⁅r * (b * a), w⁆ := by rw [hprod, hab]
      _ = (r * l * r⁻¹ * ⁅r, w⁆) * z := by
        rw [commutatorElement_mul_left_eq_conj_mul, hba]
        simp only [mul_assoc]
        rw [← Subgroup.mem_center_iff.mp hz (r⁻¹ * ⁅r, w⁆)]
        simp only [mul_assoc]
  apply (K.mul_mem_cancel_left (hn _ hl)).mp
  exact (mul_right_cancel heq : k = r * l * r⁻¹ * ⁅r, w⁆) ▸ hk

variable [Finite G]

/-- A central error on actions of generators cancels on their derived
subgroup. The proof stays in the ambient group, avoiding iterated quotients. -/
theorem derived_kills_error {s : Set G} {K : Subgroup G} {w : G}
    (hn : ∀ a ∈ s, ∀ z ∈ K, a * z * a⁻¹ ∈ K)
    (he : ∀ a ∈ s, CentralError K ⁅a, w⁆)
    {v : G} (hv : v ∈ ⁅Subgroup.closure s, Subgroup.closure s⁆) :
    ⁅v, w⁆ ∈ K := by
  have hall : ∀ a ∈ Subgroup.closure s, CentralError K ⁅a, w⁆ := by
    intro a ha
    refine positive_induction (C := fun b => CentralError K ⁅b, w⁆) ?_ ?_ ha
    · exact centralError_of_mem (by simp)
    · exact fun b hb _ ih => centralError_mul (hn b hb) (he _ hb) ih
  rw [Subgroup.commutator_def] at hv
  refine comm_left_of_generators ?_ ?_ hv
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact conj_of_generators hn (Subgroup.commutator_le_of_le le_rfl le_rfl
      (Subgroup.commutator_mem_commutator ha hb))
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨k, hk, z, hz, h⟩ := hall _ ha
    obtain ⟨l, hl, t, ht, h'⟩ := hall _ hb
    have hc : ⁅a, b⁆ ∈ Subgroup.closure s :=
      Subgroup.commutator_le_of_le le_rfl le_rfl
        (Subgroup.commutator_mem_commutator ha hb)
    refine cancel_common (conj_of_generators hn hc)
      (K.mul_mem (conj_of_generators hn ha _ hl) hk)
      (K.mul_mem (conj_of_generators hn hb _ hk) hl)
      ((Subgroup.center G).mul_mem hz ht) (comm_product_split h h' ht) ?_
    rw [Subgroup.mem_center_iff.mp ht z]
    exact comm_product_split h' h hz

/-- A lift of a derived element modulo central factors gives the same exact
commutator inclusion. -/
theorem lift_kills_error {s : Set G} {K : Subgroup G} {w v : G}
    (hn : ∀ a ∈ s, ∀ z ∈ K, a * z * a⁻¹ ∈ K)
    (he : ∀ a ∈ s, CentralError K ⁅a, w⁆)
    (hv : CentralError ⁅Subgroup.closure s, Subgroup.closure s⁆ v) :
    ⁅v, w⁆ ∈ K := by
  obtain ⟨a, ha, z, hz, rfl⟩ := hv
  have heq : ⁅z, w⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz w).symm
  rw [commutatorElement_mul_left_eq_conj_mul, heq, mul_one, mul_inv_cancel, one_mul]
  exact derived_kills_error hn he ha

end CentralError

section Partial

variable {A B : Type*} [Group A] [Group B]

/-- A letter that is paired in the preceding quotient is a derived word
up to central factors in the current comparison. Here q forgets the two
last factors, D is the previous diagonal and f projects to one candidate. -/
theorem lift_from_previous [Finite A] {s : Set G} (q : G →* A) (f : A →* B)
    {D : Subgroup A} (hker : q.ker ≤ Subgroup.center G)
    (ha : ∀ a ∈ q '' s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    (hc : ∀ a ∈ q '' s, ∀ b ∈ q '' s, ⁅a, b⁆ ∈ D)
    (hp : Nat.card D ≤ Nat.card
      (⁅Subgroup.closure (f '' (q '' s)), Subgroup.closure (f '' (q '' s))⁆ : Subgroup B))
    {v : G} (hv : q v ∈ D) :
    CentralError ⁅Subgroup.closure s, Subgroup.closure s⁆ v := by
  have hmap : (⁅Subgroup.closure s, Subgroup.closure s⁆ : Subgroup G).map q = D := by
    rw [Subgroup.map_commutator, MonoidHom.map_closure]
    exact derived_eq_of_projection f ha hc hp
  rw [← hmap] at hv
  obtain ⟨a, ha', he⟩ := hv
  have hz : a⁻¹ * v ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  exact ⟨a, ha', _, hker hz, by simp⟩

/-- A paired tail on letters whose zero-based indices are at least b. -/
def tail (w : Fin d → G) (b : ℕ) : Subgroup G :=
  Subgroup.closure {z | ∃ i, b ≤ i.val ∧ w i = z}

theorem mem_tail {w : Fin d → G} {b : ℕ} {j : Fin d} (hj : b ≤ j.val) :
    w j ∈ tail w b :=
  Subgroup.subset_closure (show w j ∈ {z | ∃ i, b ≤ i.val ∧ w i = z} from ⟨j, hj, rfl⟩)

theorem tail_anti {w : Fin d → G} {b c : ℕ} (h : b ≤ c) : tail w c ≤ tail w b := by
  apply Subgroup.closure_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, h.trans hi, rfl⟩

theorem later_bot (w : Fin d → G) (i : Fin d) : later ⊥ w i = tail w (i.val+1) := by
  have heq : {z | ∃ j, i < j ∧ w j = z} = {z | ∃ j, i.val+1 ≤ j.val ∧ w j = z} := rfl
  rw [later, heq, Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq, tail]

/-- Below index b the paired conjugation remainders may
differ in the last two central factors. At and above b they agree in full.
The remainder is on the right of w j. This does not presume that the
law on the paired letters is already known. -/
def PartialActions (s : Set G) (w : Fin d → G) (b : ℕ) : Prop :=
  ∀ a ∈ s, ∀ j : Fin d, ∃ u ∈ tail w (max b j.val), ∃ z ∈ Subgroup.center G,
    (b ≤ j.val → z = 1) ∧ a * w j * a⁻¹ = w j * u * z

theorem PartialActions.preserves {s : Set G} {w : Fin d → G} {b c : ℕ}
    (h : PartialActions s w b) (hc : b ≤ c) (a : G) (ha : a ∈ s) :
    ∀ u ∈ tail w c, a * u * a⁻¹ ∈ tail w c := by
  intro u hu
  refine conj_mem_closure ?_ hu
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨v, hv, z, _, hz, he⟩ := h _ ha j
  have hm : w j ∈ tail w c := mem_tail hj
  have hn : v ∈ tail w c := tail_anti (le_max_of_le_right hj) hv
  rw [commutatorElement_def, he, hz (hc.trans hj), mul_one]
  exact (tail w c).mul_mem ((tail w c).mul_mem hm hn) ((tail w c).inv_mem hm)

variable [Finite G]

theorem conj_of_central_lift {s : Set G} {K : Subgroup G}
    (hn : ∀ a ∈ s, ∀ z ∈ K, a * z * a⁻¹ ∈ K) {v : G}
    (hv : CentralError ⁅Subgroup.closure s, Subgroup.closure s⁆ v)
    {t : G} (ht : t ∈ K) : v * t * v⁻¹ ∈ K := by
  obtain ⟨u, hu, z, hz, rfl⟩ := hv
  have hu' : u ∈ Subgroup.closure s := Subgroup.commutator_le_of_le le_rfl le_rfl hu
  rw [mul_inv_rev, mul_assoc u z t, ← Subgroup.mem_center_iff.mp hz t]
  simpa only [mul_assoc, mul_inv_cancel_left] using conj_of_generators hn hu' t ht

/-- The omitted entries cannot change the law on the derived letters.
For each pair, use the smaller of the two relevant tails under inclusion.
The recorded conjugations preserve that tail. -/
theorem triangular_of_partial {s : Set G} {w : Fin d → G} {b p : ℕ}
    (hp : 0 < p) (hw : ∀ i, w i ^ p ∈ tail w (i.val+1))
    (hl : ∀ i, CentralError ⁅Subgroup.closure s, Subgroup.closure s⁆ (w i))
    (ha : PartialActions s w b) : Triangular ⊥ w (fun _ => p) := by
  refine ⟨fun _ => hp, fun i => by rw [later_bot]; exact hw i, ?_, ?_⟩
  · intro i z hz
    rw [Subgroup.mem_bot] at hz
    rw [hz, commutatorElement_one_right]
    exact (later _ _ _).one_mem
  · intro i j hij
    let c := max b (i.val+1)
    have hn := ha.preserves (c := c) (le_max_left _ _)
    rw [later_bot]
    apply tail_anti (show i.val+1 ≤ c from le_max_right _ _)
    refine lift_kills_error hn ?_ (hl i)
    intro a ha'
    obtain ⟨u, hu, z, hz, _, he⟩ := ha _ ha' j
    have hu' : u ∈ tail w c := tail_anti (max_le_max le_rfl (show i.val+1 ≤ j.val from hij)) hu
    refine ⟨_, conj_of_central_lift hn (hl j) hu', z, hz, ?_⟩
    rw [commutatorElement_def, he, mul_assoc (w j * u),
      ← Subgroup.mem_center_iff.mp hz (w j)⁻¹, ← mul_assoc]

theorem card_partial {s : Set G} {w : Fin d → G} {b p : ℕ}
    (hp : 0 < p) (hw : ∀ i, w i ^ p ∈ tail w (i.val+1))
    (hl : ∀ i, CentralError ⁅Subgroup.closure s, Subgroup.closure s⁆ (w i))
    (ha : PartialActions s w b) :
    Nat.card (Subgroup.closure (Set.range w)) ≤ p ^ d := by
  have h := card_bound (triangular_of_partial hp hw hl ha)
  simpa only [Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq, Subgroup.card_bot,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end Partial

section InnerLetters

/-- A projection of a subgroup with a specified image and a matching
order bound canonically identifies the two groups. -/
theorem iso_of_image [Finite G] (f : G →* H) {P : Subgroup G} {A : Subgroup H}
    (hf : P.map f = A) (hc : Nat.card P ≤ Nat.card A) :
    ∃ e : P ≃* A, ∀ z : P, (e z : H) = f z := by
  let F : P →* A := (f.comp P.subtype).codRestrict A (fun z => by
    change f z.val ∈ A
    rw [← hf]
    exact Subgroup.mem_map_of_mem f z.property)
  have hs : Function.Surjective F := by
    intro z
    have h : z.val ∈ P.map f := hf.ge z.property
    obtain ⟨a, ha, he⟩ := h
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  exact ⟨MulEquiv.ofBijective F (hs.bijective_of_nat_card_le hc), fun _ => rfl⟩

/-- Identify two subgroups inside larger candidates without supposing that
the paired letters generate the whole ambient direct product. -/
theorem graph_on_subgroups [Finite G] [Finite H]
    {P : Subgroup (G × H)} {A : Subgroup G} {B : Subgroup H}
    (hf : P.map (MonoidHom.fst G H) = A)
    (hg : P.map (MonoidHom.snd G H) = B)
    (hG : Nat.card P ≤ Nat.card A) (hH : Nat.card P ≤ Nat.card B) :
    ∃ e : A ≃* B, ∀ a : A, ∀ b : B, (a.val, b.val) ∈ P → e a = b := by
  obtain ⟨u, hu⟩ := iso_of_image _ hf hG
  obtain ⟨v, hv⟩ := iso_of_image _ hg hH
  refine ⟨u.symm.trans v, fun a b hab => ?_⟩
  let z : P := ⟨(a.val, b.val), hab⟩
  have ha : u z = a := Subtype.ext (hu z)
  have hb : v z = b := Subtype.ext (hv z)
  change v (u.symm a) = b
  rw [← ha, u.symm_apply_apply, hb]

/-- The actual isomorphism at a partial comparison step. The old
diagonal D and the common earlier actions are the induction inputs.
Only one projection of D needs to detect its order. -/
theorem partial_reconstruction [Finite G] [Finite H] {A B : Type*}
    [Group A] [Group B] [Finite A] {u : Fin d → G} {v : Fin d → H}
    {U : Subgroup G} {V : Subgroup H} {s : Set (G × H)} {b p : ℕ}
    (q : (G × H) →* A) (f : A →* B)
    {D : Subgroup A} (hker : q.ker ≤ Subgroup.center (G × H))
    (hact : ∀ a ∈ q '' s, ∀ z ∈ D, a * z * a⁻¹ ∈ D)
    (hc : ∀ a ∈ q '' s, ∀ a' ∈ q '' s, ⁅a, a'⁆ ∈ D)
    (hprev : Nat.card D ≤ Nat.card
      (⁅Subgroup.closure (f '' (q '' s)), Subgroup.closure (f '' (q '' s))⁆ : Subgroup B))
    (hl : ∀ i, q (u i, v i) ∈ D)
    (hp : 0 < p)
    (hw : ∀ i, (u i, v i) ^ p ∈ tail (fun j => (u j, v j)) (i.val+1))
    (ha : PartialActions s (fun i => (u i, v i)) b)
    (hu : Subgroup.closure (Set.range u) = U) (hv : Subgroup.closure (Set.range v) = V)
    (hU : Nat.card U = p ^ d) (hV : Nat.card V = p ^ d) :
    ∃ e : U ≃* V, ∀ a : U, ∀ b' : V,
      (a.val, b'.val) ∈ Subgroup.closure (Set.range (fun i => (u i, v i))) → e a = b' := by
  let w : Fin d → G × H := fun i => (u i, v i)
  let P := Subgroup.closure (Set.range w)
  have ht : Nat.card P ≤ p ^ d :=
    card_partial hp hw (fun i => lift_from_previous q f hker hact hc hprev (hl i)) ha
  have hfst : P.map (MonoidHom.fst G H) = U := by
    rw [show P = Subgroup.closure (Set.range w) from rfl, MonoidHom.map_closure,
      ← Set.range_comp]
    exact hu
  have hsnd : P.map (MonoidHom.snd G H) = V := by
    rw [show P = Subgroup.closure (Set.range w) from rfl, MonoidHom.map_closure,
      ← Set.range_comp]
    exact hv
  exact graph_on_subgroups hfst hsnd (ht.trans_eq hU.symm) (ht.trans_eq hV.symm)

end InnerLetters

section Coordinates

variable {m : Fin d → ℕ}

theorem tail_zero (x : Fin d → G) :
    tail x 0 = Subgroup.closure (Set.range x) := by
  unfold tail
  simp only [Nat.zero_le, true_and]
  rfl

theorem tail_succ (x : Fin (d+1) → G) (b : ℕ) :
    tail x (b+1) = tail (fun i : Fin d => x i.succ) b := by
  unfold tail
  congr 1
  ext z
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hj)
    | succ j => exact ⟨j, Nat.le_of_succ_le_succ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.succ, Nat.succ_le_succ hj, rfl⟩

theorem tail_head (x : Fin (d+1) → G) :
    tail x 0 = Subgroup.closure (insert (x 0) (Set.range (fun i : Fin d => x i.succ))) := by
  rw [tail_zero]
  congr 1
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

theorem word_head {m : Fin (d+1) → ℕ} (x : Fin (d+1) → G) (a : Digits m) :
    word x a = x 0 ^ (a 0).val *
      word (m := fun i : Fin d => m i.succ) (fun i => x i.succ) (fun i => a i.succ) := by
  simp only [word, ← List.ofFn_eq_map, List.ofFn_succ, List.prod_cons]

theorem Triangular.rest {m : Fin (d+1) → ℕ} {x : Fin (d+1) → G}
    {K : Subgroup G} (h : Triangular K x m) :
    Triangular K (fun i : Fin d => x i.succ) (fun i => m i.succ) := by
  refine ⟨fun i => h.pos i.succ, ?_, ?_, ?_⟩
  · intro i
    simpa only [later_succ] using h.power i.succ
  · intro i z hz
    simpa only [later_succ] using h.base i.succ z hz
  · intro i j hij
    simpa only [later_succ] using h.comm i.succ j.succ (Nat.succ_lt_succ hij)

variable [Finite G]

/-- Rewrite the one-step normal form with the new letter on the left. -/
theorem collect_ordered {s : Set G} {x : G} {n : ℕ} (hn : 0 < n)
    (hp : x ^ n ∈ Subgroup.closure s)
    (hc : ∀ y ∈ s, ⁅x, y⁆ ∈ Subgroup.closure s)
    {z : G} (hz : z ∈ Subgroup.closure (insert x s)) :
    ∃ i < n, ∃ a ∈ Subgroup.closure s, x ^ i * a = z := by
  obtain ⟨a, ha, i, hi, rfl⟩ := collect hn hp hc hz
  have hnorm : ∀ b ∈ ({x} : Set G), ∀ u ∈ Subgroup.closure s,
      b * u * b⁻¹ ∈ Subgroup.closure s := by
    rintro _ (rfl : _ = x) u hu
    exact conj_mem_closure hc hu
  have hx : x ∈ Subgroup.closure ({x} : Set G) := Subgroup.subset_closure rfl
  have hx' := (Subgroup.closure ({x} : Set G)).inv_mem
    ((Subgroup.closure ({x} : Set G)).pow_mem hx i)
  refine ⟨i, hi, _, conj_of_generators hnorm hx' a ha, ?_⟩
  simp only [inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Every element in a tail has a collected word supported on that tail. -/
theorem Triangular.exists_word_tail {x : Fin d → G} (h : Triangular ⊥ x m)
    {z : G} {b : ℕ} (hz : z ∈ tail x b) :
    ∃ a : Digits m, word x a = z ∧ ∀ i : Fin d, i.val < b → (a i).val = 0 := by
  induction d generalizing z b with
  | zero =>
    have hbot : tail x b = ⊥ := by
      unfold tail
      have he : {z | ∃ i, b ≤ i.val ∧ x i = z} = ∅ := by ext; simp
      rw [he, Subgroup.closure_empty]
    rw [hbot, Subgroup.mem_bot] at hz
    exact ⟨fun i => Fin.elim0 i, by simp [word, hz], fun i => Fin.elim0 i⟩
  | succ d ih =>
    let w := fun i : Fin d => x i.succ
    cases b with
    | zero =>
      rw [tail_head] at hz
      have hs : later ⊥ x 0 = Subgroup.closure (Set.range w) := by
        rw [later_bot]
        change tail x (0+1) = _
        rw [tail_succ, tail_zero]
      have hp : x 0 ^ m 0 ∈ Subgroup.closure (Set.range w) := hs ▸ h.power 0
      have hc : ∀ y ∈ Set.range w, ⁅x 0, y⁆ ∈ Subgroup.closure (Set.range w) := by
        rw [← hs]
        rintro _ ⟨j, rfl⟩
        exact h.comm 0 j.succ (Nat.succ_pos _)
      obtain ⟨k, hk, a, ha, hka⟩ := collect_ordered (h.pos 0) hp hc hz
      rw [← tail_zero] at ha
      obtain ⟨v, hv, _⟩ := ih h.rest ha
      refine ⟨Fin.cons (α := fun i => Fin (m i)) ⟨k, hk⟩ v, ?_, fun i hi =>
        False.elim (Nat.not_lt_zero _ hi)⟩
      rw [word_head]
      simp only [Fin.cons_zero, Fin.cons_succ, hv]
      exact hka
    | succ b =>
      rw [tail_succ] at hz
      obtain ⟨v, hv, ht⟩ := ih h.rest hz
      refine ⟨Fin.cons (α := fun i => Fin (m i)) ⟨0, h.pos 0⟩ v, ?_, ?_⟩
      · rw [word_head]
        simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, one_mul, hv]
      · intro i hi
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          rw [Fin.cons_succ]
          exact ht j (Nat.lt_of_succ_lt_succ hi)

theorem Triangular.word_surjective {x : Fin d → G} (h : Triangular ⊥ x m)
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    Function.Surjective (word (m := m) x) := by
  intro z
  obtain ⟨a, ha, _⟩ := h.exists_word_tail (show z ∈ tail x 0 by rw [tail_zero, hx]; trivial)
  exact ⟨a, ha⟩

theorem Triangular.word_bijective {x : Fin d → G} (h : Triangular ⊥ x m)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hc : Nat.card G = ∏ i, m i) :
    Function.Bijective (word (m := m) x) := by
  apply (h.word_surjective hx).bijective_of_nat_card_le
  rw [hc, Digits, Nat.card_pi]
  simp only [Nat.card_fin, le_refl]

/-- Thus the finite records used for reconstruction actually exist for
triangular generating sequences. No multiplication table is recorded. -/
theorem Triangular.exists_record {x : Fin d → G} (h : Triangular ⊥ x m) :
    ∃ r : Record m, Realizes r x := by
  have hpow (i : Fin d) : ∃ a : Digits m, word x a = x i ^ m i ∧
      ∀ j : Fin d, j ≤ i → (a j).val = 0 := by
    have hi := h.power i
    rw [later_bot] at hi
    obtain ⟨a, ha, hs⟩ := h.exists_word_tail hi
    exact ⟨a, ha, fun _ hj => hs _ (Nat.lt_succ_of_le hj)⟩
  have hcomm (i j : Fin d) : ∃ a : Digits m, (i < j → word x a = ⁅x i, x j⁆) ∧
      ∀ t : Fin d, t ≤ i → (a t).val = 0 := by
    by_cases hij : i < j
    · have hi := h.comm i j hij
      rw [later_bot] at hi
      obtain ⟨a, ha, hs⟩ := h.exists_word_tail hi
      exact ⟨a, fun _ => ha, fun _ ht => hs _ (Nat.lt_succ_of_le ht)⟩
    · exact ⟨fun k => ⟨0, h.pos k⟩, fun h' => False.elim (hij h'), fun _ _ => rfl⟩
  choose a ha has using hpow
  choose c hc hcs using hcomm
  refine ⟨⟨a, c, h.pos, has, fun i j _ => hcs i j⟩, ?_⟩
  exact ⟨fun i => (ha i).symm, fun i j hij => (hc i j hij).symm⟩

end Coordinates

section Comparisons

variable {ι : Type*}

/-- The two collections of three letters, equation (4) of DirectTail. -/
theorem collect_three (x y z : G) :
    ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) * ⁅y, z⁆ =
      (x * ⁅y, z⁆ * x⁻¹) * ⁅x, z⁆ * (z * ⁅x, y⁆ * z⁻¹) := by
  simp [commutatorElement_def, mul_assoc]

/-- Realization of conjugation and commutator coordinates in an ambient
group. The embedding lets two ambient groups use the same abstract W. -/
structure ActionData (f : G →* H) (x : ι → H) (a : ι → MulAut G) (c : ι → ι → G) : Prop where
  inj : Function.Injective f
  act : ∀ i w, f (a i w) = x i * f w * (x i)⁻¹
  comm : ∀ i j, f (c i j) = ⁅x i, x j⁆

def Cyclic (a : ι → MulAut G) (c : ι → ι → G) : Prop :=
  ∀ i j k, c i j * a j (c i k) * c j k = a i (c j k) * c i k * a k (c i j)

variable {a b : ι → MulAut G} {c c' : ι → ι → G} {f : G →* H} {x : ι → H}

theorem ActionData.cyclic (h : ActionData f x a c) : Cyclic a c := by
  intro i j k
  apply h.inj
  simp only [map_mul, h.act, h.comm]
  exact collect_three _ _ _

theorem ActionData.intertwine (h : ActionData f x a c) (i j : ι) (z : G) :
    a i (a j z) * c i j = c i j * a j (a i z) := by
  apply h.inj
  simp [h.act, h.comm, commutatorElement_def, mul_assoc]

/-- Once the conjugation actions are fixed, differences between commutator
entries are central in the common group, without centrality in the ambient group. -/
theorem ActionData.central_difference {B : Type*} [Group B] {f' : G →* B} {y : ι → B}
    (h : ActionData f x a c) (h' : ActionData f' y a c') (i j : ι) :
    (c i j)⁻¹ * c' i j ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro u
  obtain ⟨v, rfl⟩ := (a j).surjective u
  obtain ⟨w, rfl⟩ := (a i).surjective v
  apply mul_left_cancel (a := c i j)
  rw [← mul_assoc (c i j), ← h.intertwine, mul_assoc (a i _), mul_inv_cancel_left,
    mul_assoc (c i j)⁻¹, mul_inv_cancel_left, h'.intertwine]

private theorem split_factors {x y z u v w : G} (hu : u ∈ Subgroup.center G)
    (hv : v ∈ Subgroup.center G) :
    x * u * (y * v) * (z * w) = x * y * z * (u * v * w) := by
  have h : x * u * (y * v) = x * y * (u * v) := by
    rw [mul_assoc x u, ← mul_assoc u y, ← Subgroup.mem_center_iff.mp hu y]
    simp only [mul_assoc]
  rw [h, mul_assoc (x*y) (u*v), ← mul_assoc (u*v) z,
    ← Subgroup.mem_center_iff.mp ((Subgroup.center G).mul_mem hu hv) z]
  simp only [mul_assoc]

private theorem map_central (a : MulAut G) {z : G} (hz : z ∈ Subgroup.center G) :
    a z ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨y, rfl⟩ := a.surjective x
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]

/-- Equation (6), still expressed multiplicatively. No initial set of
commutator coordinates is assumed to be bilinear. -/
theorem Cyclic.comm_difference {z : ι → ι → G} (h : Cyclic a c) (h' : Cyclic a c')
    (hc : ∀ i j, c' i j = c i j * z i j)
    (hz : ∀ i j, z i j ∈ Subgroup.center G) (i j k : ι) :
    z i j * a j (z i k) * z j k = a i (z j k) * z i k * a k (z i j) := by
  have he := h' i j k
  simp only [hc, map_mul] at he
  rw [split_factors (hz i j) (map_central (a j) (hz i k)),
    split_factors (map_central (a i) (hz j k)) (hz i k), h i j k] at he
  exact mul_left_cancel he

/-- A pointwise difference between actions is a homomorphism whenever
the difference has central values. -/
def actionDiff (u v : MulAut G) (hc : ∀ z, (u z)⁻¹ * v z ∈ Subgroup.center G) :
    G →* G where
  toFun z := (u z)⁻¹ * v z
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (u x)⁻¹,
      ← mul_assoc (u y)⁻¹, Subgroup.mem_center_iff.mp (hc x)]
    simp only [mul_assoc]

theorem central_difference_on_generators [Finite G] {u v : MulAut G} {s : Set G}
    (hs : Subgroup.closure s = ⊤) (hc : ∀ x ∈ s, (u x)⁻¹ * v x ∈ Subgroup.center G) :
    ∀ z, (u z)⁻¹ * v z ∈ Subgroup.center G := by
  intro z
  have hz : z ∈ Subgroup.closure s := by rw [hs]; trivial
  refine positive_induction (C := fun x => (u x)⁻¹ * v x ∈ Subgroup.center G) ?_ ?_ hz
  · simp
  · intro x hx y ih
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (u x)⁻¹,
      ← mul_assoc (u y)⁻¹, Subgroup.mem_center_iff.mp (hc x hx), mul_assoc]
    exact (Subgroup.center G).mul_mem (hc x hx) ih

/-- Equation (5), in multiplicative form in the common central subgroup. -/
theorem Cyclic.action_difference (h : Cyclic a c) (h' : Cyclic b c)
    (hc : ∀ i z, (a i z)⁻¹ * b i z ∈ Subgroup.center G) (i j k : ι) :
    actionDiff (a j) (b j) (hc j) (c i k) =
      actionDiff (a i) (b i) (hc i) (c j k) * actionDiff (a k) (b k) (hc k) (c i j) := by
  let t := fun i => actionDiff (a i) (b i) (hc i)
  have he : ∀ i z, b i z = a i z * t i z := fun i z => (mul_inv_cancel_left _ _).symm
  have hL : c i j * b j (c i k) * c j k =
      c i j * a j (c i k) * c j k * t j (c i k) := by
    simpa only [mul_one, one_mul, ← he] using
      (split_factors (x := c i j) (y := a j (c i k)) (z := c j k)
        (w := 1) (Subgroup.center G).one_mem
        (show t j (c i k) ∈ Subgroup.center G from hc _ _))
  have hR : b i (c j k) * c i k * b k (c i j) =
      a i (c j k) * c i k * a k (c i j) * (t i (c j k) * t k (c i j)) := by
    simpa only [mul_one, one_mul, ← he] using
      (split_factors (x := a i (c j k)) (y := c i k) (z := a k (c i j)) (w := t k (c i j))
        (show t i (c j k) ∈ Subgroup.center G from hc _ _) (Subgroup.center G).one_mem)
  have hh := h' i j k
  rw [hL, hR, h i j k] at hh
  exact mul_left_cancel hh

/-- The difference homomorphisms factor through the input quotient and
take values in the output subgroup. The hypotheses about values need only
be checked on a generating set. -/
theorem Cyclic.action_quotient [Finite G] {s : Set G} {Y N : Subgroup G} [N.Normal]
    (h : Cyclic a c) (h' : Cyclic b c)
    (hs : Subgroup.closure s = ⊤) (hY : Y ≤ Subgroup.center G)
    (hdelta : ∀ i, ∀ x ∈ s, (a i x)⁻¹ * b i x ∈ Y)
    (hN : ∀ i, ∀ x ∈ N, b i x = a i x) :
    ∃ η : ι → ((G ⧸ N) →* Y),
      (∀ i z, b i z = a i z * (η i (QuotientGroup.mk' N z) : G)) ∧
      ∀ i j k, η j (QuotientGroup.mk' N (c i k)) =
        η i (QuotientGroup.mk' N (c j k)) * η k (QuotientGroup.mk' N (c i j)) := by
  have hc : ∀ i z, (a i z)⁻¹ * b i z ∈ Subgroup.center G :=
    fun i => central_difference_on_generators hs (fun z hz => hY (hdelta i z hz))
  let t := fun i => actionDiff (a i) (b i) (hc i)
  have ht : ∀ i z, t i z ∈ Y := by
    intro i z
    have hle : Subgroup.closure s ≤ Y.comap (t i) :=
      (Subgroup.closure_le _).2 (fun x hx => hdelta i x hx)
    exact hle (show z ∈ Subgroup.closure s by rw [hs]; trivial)
  let u := fun i => (t i).codRestrict Y (ht i)
  have hu : ∀ i, N ≤ (u i).ker := by
    intro i z hz
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change (a i z)⁻¹ * b i z = (1 : G)
    rw [hN i z hz, inv_mul_cancel]
  refine ⟨fun i => QuotientGroup.lift N (u i) (hu i), ?_, ?_⟩
  · intro i z
    exact (mul_inv_cancel_left (a i z) (b i z)).symm
  · intro i j k
    apply Subtype.ext
    exact h.action_difference h' hc i j k

theorem ActionData.comm_equations {B : Type*} [Group B] {f' : G →* B} {y : ι → B}
    (h : ActionData f x a c) (h' : ActionData f' y a c') :
    ∃ z : ι → ι → G, (∀ i j, c' i j = c i j * z i j) ∧
      (∀ i j, z i j ∈ Subgroup.center G) ∧ Cyclic a z := by
  let z := fun i j => (c i j)⁻¹ * c' i j
  have hz : ∀ i j, c' i j = c i j * z i j := fun i j => (mul_inv_cancel_left _ _).symm
  exact ⟨z, hz, h.central_difference h', h.cyclic.comm_difference h'.cyclic hz
    (h.central_difference h')⟩

end Comparisons

section SmallDerived

variable {p : ℕ}

/-- The subgroup generated by the ambient commutators with W and pth powers
in W. In the application W is the derived subgroup. -/
def relativeFrattini (p : ℕ) (W : Subgroup G) : Subgroup G :=
  ⁅(⊤ : Subgroup G), W⁆ ⊔ Subgroup.closure ((fun x : G => x ^ p) '' (W : Set G))

theorem map_relativeFrattini (W : Subgroup G) {f : G →* H} (hf : Function.Surjective f) :
    (relativeFrattini p W).map f = relativeFrattini p (W.map f) := by
  rw [relativeFrattini, relativeFrattini, Subgroup.map_sup, Subgroup.map_commutator,
    Subgroup.map_top, MonoidHom.range_eq_top.mpr hf, MonoidHom.map_closure]
  change _ ⊔ Subgroup.closure _ = _ ⊔ Subgroup.closure ((fun y : H => y ^ p) '' (f '' (W : Set G)))
  simp only [Set.image_image, map_pow]

/-- Adjoining a central factor leaves the derived subgroup unchanged. -/
theorem derived_join_central (K : Subgroup G) {N : Subgroup G}
    (hN : N ≤ Subgroup.center G) : ⁅K ⊔ N, K ⊔ N⁆ = ⁅K, K⁆ := by
  let _ := Subgroup.normal_of_le_center hN
  refine le_antisymm (Subgroup.commutator_le.mpr ?_)
    (Subgroup.commutator_mono le_sup_left le_sup_left)
  intro x hx y hy
  obtain ⟨u, hu, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨v, hv, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
  have h1 : ⁅z, v*t⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
    ((Subgroup.mem_center_iff.mp (hN hz) _).symm)
  have h2 : ⁅u, t⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
    (Subgroup.mem_center_iff.mp (hN ht) _)
  rw [commutatorElement_mul_left_eq_conj_mul, h1, mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj, h2, mul_one, mul_inv_cancel_right]
  exact Subgroup.commutator_mem_commutator hu hv

/-- If all commutators already lie in the small derived subgroup times a
central exponent-p factor, the missing relative Frattini subgroup is small. -/
theorem relativeFrattini_le_derived (K : Subgroup G) {N : Subgroup G}
    (hN : N ≤ Subgroup.center G) (hpN : ∀ x ∈ N, x ^ p = 1)
    (hW : commutator G ≤ ⁅K, K⁆ ⊔ N) :
    relativeFrattini p (commutator G) ≤ ⁅K, K⁆ := by
  let _ := Subgroup.normal_of_le_center hN
  have normal : ∀ x : G, ∀ z ∈ ⁅K, K⁆, x * z * x⁻¹ ∈ ⁅K, K⁆ := by
    intro x z hz
    let f := (MulAut.conj x).toMonoidHom
    have hle : K.map f ≤ K ⊔ N := by
      rintro _ ⟨a, ha, rfl⟩
      have he : ⁅x, a⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hc : ⁅x, a⁆ ∈ K ⊔ N := sup_le_sup_right (Subgroup.commutator_le_self K) N (hW he)
      have hm := (K ⊔ N).mul_mem hc (show a ∈ K ⊔ N from (show K ≤ K ⊔ N from le_sup_left) ha)
      change x * a * x⁻¹ ∈ K ⊔ N
      simpa only [commutatorElement_def, inv_mul_cancel_right] using hm
    have hm := Subgroup.mem_map_of_mem f hz
    rw [Subgroup.map_commutator] at hm
    have he := Subgroup.commutator_mono hle hle hm
    rw [derived_join_central K hN] at he
    exact he
  refine sup_le (Subgroup.commutator_le.mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · intro x _ w hw
    obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hW hw)
    have h : ⁅x, z⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hN hz) _)
    rw [commutatorElement_mul_right_eq_mul_conj, h, mul_one, mul_inv_cancel_right,
      commutatorElement_def]
    exact (⁅K, K⁆ : Subgroup G).mul_mem (normal x v hv) ((⁅K, K⁆ : Subgroup G).inv_mem hv)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hW hw)
    have hc : Commute v z := Subgroup.mem_center_iff.mp (hN hz) v
    change (v * z) ^ p ∈ ⁅K, K⁆
    rw [hc.mul_pow, hpN _ hz, mul_one]
    exact (⁅K, K⁆ : Subgroup G).pow_mem hv _

/-- A central step of order p inside any prescribed nontrivial normal subgroup.
The generator is included for use in the ordered commutator coordinates. -/
theorem central_step [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    {W : Subgroup G} [W.Normal] (hW : W ≠ ⊥) :
    ∃ z ∈ W, z ∈ Subgroup.center G ∧ orderOf z = p := by
  let _ := hG.isNilpotent
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hW
  have hdvd : p ∣ Nat.card (W ⊓ Subgroup.center G : Subgroup G) :=
    (hG.to_subgroup _).card_eq_or_dvd.resolve_left (mt (Subgroup.eq_bot_iff_card _).mpr hne)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  exact ⟨z.val, z.property.1, z.property.2, (Subgroup.orderOf_coe z).trans hz⟩

/-- The small-subgroup criterion in Section 3.1. A subgroup whose
commutators span the relative Frattini quotient of the derived subgroup
already has the entire derived subgroup. -/
theorem derived_eq_of_span [Finite G] [hp : Fact p.Prime]
    (hG : IsPGroup p G) (K : Subgroup G)
    (hspan : commutator G ≤ ⁅K, K⁆ ⊔ relativeFrattini p (commutator G)) :
    ⁅K, K⁆ = commutator G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    refine le_antisymm (Subgroup.commutator_mono le_top le_top) ?_
    by_cases ht : commutator G = ⊥
    · rw [ht]
      exact bot_le
    obtain ⟨z, _, hz, hpz⟩ := central_step hG ht
    let N := Subgroup.zpowers z
    have hN : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz
    let _ := Subgroup.normal_of_le_center hN
    have hcard : Nat.card N = p := (Nat.card_zpowers z).trans hpz
    let q := QuotientGroup.mk' N
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
    have hs := Subgroup.map_mono (f := q) hspan
    rw [Subgroup.map_sup, Subgroup.map_commutator, map_relativeFrattini _ hq,
      map_commutator_of_surjective hq] at hs
    have hlt : Nat.card (G ⧸ N) < n := by
      rw [← hn, N.card_eq_card_quotient_mul_card_subgroup, hcard]
      exact lt_mul_right Nat.card_pos hp.out.one_lt
    have hsmall : ⁅K.map q, K.map q⁆ = commutator (G ⧸ N) :=
      ih _ hlt (hG.to_quotient N) (K.map q) hs rfl
    have hW : commutator G ≤ ⁅K, K⁆ ⊔ N := by
      rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, ← Subgroup.map_le_iff_le_comap,
        Subgroup.map_commutator, map_commutator_of_surjective hq, hsmall]
    have hpow : ∀ x ∈ N, x ^ p = 1 := by
      intro x hx
      have ht : (⟨x, hx⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
      rw [hcard] at ht
      exact congrArg Subtype.val ht
    exact hspan.trans (sup_le le_rfl (relativeFrattini_le_derived K hN hpow hW))

end SmallDerived

section CentralCoordinates

variable {p r : ℕ} {K W : Subgroup G} {x : Fin d → G}

/-- Counting an inverse image under the quotient map. -/
theorem card_lift_subgroup [Finite G] (K : Subgroup G) [K.Normal]
    (A : Subgroup (G ⧸ K)) :
    Nat.card (A.comap (QuotientGroup.mk' K)) = Nat.card A * Nat.card K := by
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (A.comap (QuotientGroup.mk' K)).index_ne_zero_of_finite)
  rw [Subgroup.index_mul_card, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K),
    ← mul_assoc, A.index_mul_card, ← K.card_eq_card_quotient_mul_card_subgroup]

/-- Enlarge a prescribed lower term by one central factor of order p, staying
inside a prescribed upper term. Both terms are normal in the ambient group. -/
theorem relative_step [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    [K.Normal] [W.Normal] (hlt : K < W) :
    ∃ z ∈ W, z ^ p ∈ K ∧ (∀ g : G, ⁅g, z⁆ ∈ K) ∧
      (K ⊔ Subgroup.zpowers z).Normal ∧
      Nat.card (K ⊔ Subgroup.zpowers z : Subgroup G) = p * Nat.card K := by
  let q := QuotientGroup.mk' K
  have hn : W.map q ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hlt.not_ge
  obtain ⟨_, ⟨z, hz, rfl⟩, hc, hp⟩ := central_step (hG.to_quotient K) hn
  have hq : K ⊔ Subgroup.zpowers z = (Subgroup.zpowers (q z)).comap q := by
    rw [← MonoidHom.map_zpowers, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  refine ⟨z, hz, ?_, ?_, ?_, ?_⟩
  · rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_pow]
    exact hp ▸ pow_orderOf_eq_one (q z)
  · intro g
    rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hc (q g)
  · rw [hq]
    let _ := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hc)
    infer_instance
  · rw [hq, card_lift_subgroup, Nat.card_zpowers, hp]

/-- Ordered lifts of a central series in the ambient group, with W as
the full subgroup generated by the letters. -/
structure CentralCoordinates (p : ℕ) (W : Subgroup G) (x : Fin d → G) : Prop where
  generate : tail x 0 = W
  power : ∀ i, x i ^ p ∈ tail x (i.val + 1)
  action : ∀ i, ∀ g : G, ⁅g, x i⁆ ∈ tail x (i.val + 1)

theorem CentralCoordinates.triangular (h : CentralCoordinates p W x) (hp : 0 < p) :
    Triangular ⊥ x (fun _ => p) := by
  refine ⟨fun _ => hp, ?_, ?_, ?_⟩
  · intro i
    rw [later_bot]
    exact h.power i
  · intro i y hy
    rw [Subgroup.mem_bot] at hy
    simp [hy]
  · intro i j hij
    rw [later_bot]
    exact tail_anti (Nat.succ_le_succ (le_of_lt hij)) (h.action j (x i))

theorem CentralCoordinates.prepend (h : CentralCoordinates p K x)
    {z : G} (hz : z ^ p ∈ K) (hc : ∀ g : G, ⁅g, z⁆ ∈ K) :
    CentralCoordinates p (K ⊔ Subgroup.zpowers z) (Fin.cons (α := fun _ => G) z x) := by
  constructor
  · rw [tail_head]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
      ← tail_zero, h.generate, sup_comm]
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, Fin.val_zero, tail_succ, Fin.cons_succ, h.generate] using hz
    | succ i => simpa only [Fin.cons_succ, Fin.val_succ, tail_succ] using h.power i
  · intro i g
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, Fin.val_zero, tail_succ, Fin.cons_succ, h.generate] using hc g
    | succ i => simpa only [Fin.cons_succ, Fin.val_succ, tail_succ] using h.action i g

/-- Extend any given coordinates to a larger normal subgroup. The original
letters' entire tail filtration is preserved, so this can be iterated along
any prescribed chain of normal subgroups. -/
theorem CentralCoordinates.extend [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G)
    [K.Normal] [W.Normal] (h : CentralCoordinates p K x) (hle : K ≤ W)
    (hcard : Nat.card W = p ^ r * Nat.card K) :
    ∃ y : Fin (d + r) → G, CentralCoordinates p W y ∧
      ∀ b, tail y (b + r) = tail x b := by
  induction r generalizing d K with
  | zero =>
    have he : K = W := Subgroup.eq_of_le_of_card_ge hle (by simpa using hcard.le)
    exact ⟨x, he ▸ h, fun _ => rfl⟩
  | succ r ih =>
    have hlt : K < W := lt_of_le_of_ne hle (by
      intro he
      have hh : Nat.card K < Nat.card W := by
        rw [hcard, mul_comm]
        exact lt_mul_right Nat.card_pos (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _))
      exact hh.ne (congrArg Nat.card (congrArg (fun U : Subgroup G => ↥U) he)))
    obtain ⟨z, hz, hzpow, hzcomm, hN, hNc⟩ := relative_step hG hlt
    have hNW : K ⊔ Subgroup.zpowers z ≤ W := sup_le hle (Subgroup.zpowers_le.mpr hz)
    have hcard' : Nat.card W = p ^ r * Nat.card (K ⊔ Subgroup.zpowers z : Subgroup G) := by
      rw [hNc, hcard, pow_succ, mul_assoc]
    obtain ⟨y, hy, htail⟩ := ih (h.prepend hzpow hzcomm) hNW hcard'
    rw [show d + (r+1) = d+1+r by omega]
    refine ⟨y, hy, fun b => ?_⟩
    rw [show b + (r+1) = b+1+r by omega, htail, tail_succ]
    simp only [Fin.cons_succ]

theorem exists_central_coordinates [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    [W.Normal] (hcard : Nat.card W = p ^ d) :
    ∃ x : Fin d → G, CentralCoordinates p W x := by
  let v : Fin 0 → G := Fin.elim0
  have h : CentralCoordinates p ⊥ v := by
    refine ⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [tail_zero]
    have hr : Set.range v = ∅ := by ext; simp
    rw [hr, Subgroup.closure_empty]
  have ht : Nat.card W = p ^ d * Nat.card (⊥ : Subgroup G) := by
    rw [hcard, Subgroup.card_bot, mul_one]
  have he := h.extend hG bot_le ht
  have he' : ∃ y : Fin (0+d) → G, CentralCoordinates p W y := by
    obtain ⟨y, hy, _⟩ := he
    exact ⟨y, hy⟩
  rw [Nat.zero_add] at he'
  exact he'

/-- Every remaining tail is normal in the entire ambient group. -/
theorem CentralCoordinates.tail_normal (h : CentralCoordinates p W x) (b : ℕ) :
    (tail x b).Normal := by
  constructor
  intro z hz g
  refine conj_mem_closure ?_ hz
  rintro _ ⟨i, hi, rfl⟩
  exact tail_anti (hi.trans (Nat.le_succ _)) (h.action i g)

/-- The successive factors of the actual tail filtration are central. -/
theorem CentralCoordinates.tail_central [Finite G] (h : CentralCoordinates p W x) (b : ℕ) :
    ⁅(⊤ : Subgroup G), tail x b⁆ ≤ tail x (b+1) := by
  apply Subgroup.commutator_le.mpr
  intro g _ z hz
  rw [← commutatorElement_inv, Subgroup.inv_mem_iff]
  refine comm_left_of_generators ?_ ?_ hz
  · intro a _ v hv
    exact (h.tail_normal _).conj_mem v hv a
  · rintro _ ⟨i, hi, rfl⟩
    rw [← commutatorElement_inv, Subgroup.inv_mem_iff]
    exact tail_anti (Nat.succ_le_succ hi) (h.action i g)

theorem Triangular.tail_card [Finite G] (h : Triangular ⊥ x (fun _ => p))
    (hc : Nat.card (tail x 0) = p ^ d) (b : ℕ) : Nat.card (tail x b) = p ^ (d - b) := by
  induction d generalizing b with
  | zero =>
    have hr : {z | ∃ i, b ≤ i.val ∧ x i = z} = ∅ := by ext; simp
    rw [tail, hr, Subgroup.closure_empty, Subgroup.card_bot, Nat.zero_sub, pow_zero]
  | succ d ih =>
    cases b with
    | zero => exact hc
    | succ b =>
      let v : Fin d → G := fun i => x i.succ
      have hpow : x 0 ^ p ∈ Subgroup.closure (Set.range v) := by
        have he := h.power 0
        rw [later_bot, Fin.val_zero, tail_succ, tail_zero] at he
        exact he
      have hcomm : ∀ y ∈ Set.range v, ⁅x 0, y⁆ ∈ Subgroup.closure (Set.range v) := by
        rintro _ ⟨j, rfl⟩
        have he := h.comm 0 j.succ (Nat.succ_pos _)
        rw [later_bot, Fin.val_zero, tail_succ, tail_zero] at he
        exact he
      have hge := card_closure_insert_le (h.pos 0) hpow hcomm
      rw [tail_head, pow_succ'] at hc
      have he : Nat.card (tail v 0) = p ^ d := by
        rw [tail_zero]
        refine le_antisymm ?_ (Nat.le_of_mul_le_mul_left (hc.ge.trans hge) (h.pos 0))
        have hl := card_bound h.rest
        simpa only [Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq, Subgroup.card_bot,
          mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hl
      rw [tail_succ, Nat.succ_sub_succ_eq_sub]
      exact ih h.rest he b

theorem CentralCoordinates.tail_card [Finite G] (h : CentralCoordinates p W x)
    (hp : 0 < p) (hc : Nat.card W = p ^ d) (b : ℕ) : Nat.card (tail x b) = p ^ (d - b) :=
  (h.triangular hp).tail_card (by rw [h.generate, hc]) b

/-- The bijection with normal words also holds for proper subgroups W,
with all products evaluated directly in G. -/
theorem CentralCoordinates.word_equiv [Finite G] (h : CentralCoordinates p W x)
    (hp : 0 < p) (hc : Nat.card W = p ^ d) :
    ∃ e : Digits (fun _ : Fin d => p) ≃ W, ∀ a, (e a : G) = word x a := by
  have hx : ∀ i, x i ∈ W := fun i => h.generate ▸ mem_tail (Nat.zero_le i.val)
  let f : Digits (fun _ : Fin d => p) → W := fun a => ⟨word x a, by
    apply W.list_prod_mem
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact W.pow_mem (hx i) _⟩
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a, ha, _⟩ := (h.triangular hp).exists_word_tail
      (show z.val ∈ tail x 0 by rw [h.generate]; exact z.property)
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨Equiv.ofBijective f (hs.bijective_of_nat_card_le ?_), fun _ => rfl⟩
  rw [Digits, Nat.card_pi, hc]
  simp

end CentralCoordinates

section InnerLaws

variable {r p : ℕ}

/-- Strictly upper triangular positions among r letters. -/
abbrev PairSlots (r : ℕ) := Σ j : Fin r, Fin j.val

theorem card_pairSlots (r : ℕ) : Nat.card (PairSlots r) = r.choose 2 := by
  rw [PairSlots, Nat.card_sigma]
  simp only [Nat.card_fin]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ]
    simpa only [Fin.val_castSucc, Fin.val_last, Nat.choose_one_right, add_comm] using
      congrArg (fun n => n + r) ih

/-- The data required for the multiplication table when the last d-r
coordinates are central. -/
abbrev InnerCode (p d r : ℕ) :=
  (Fin d → Fin d → Fin p) × (PairSlots r → Fin d → Fin p)

theorem card_innerCode (p d r : ℕ) :
    Nat.card (InnerCode p d r) = p ^ (d*d + d * r.choose 2) := by
  simp only [InnerCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, card_pairSlots,
    pow_add, pow_mul]

def Record.compress (u : Record (fun _ : Fin d => p)) (hr : r ≤ d) : InnerCode p d r :=
  (u.power, fun ij => u.comm
    ⟨ij.2.val, lt_of_lt_of_le (lt_trans ij.2.isLt ij.1.isLt) hr⟩
    ⟨ij.1.val, lt_of_lt_of_le ij.1.isLt hr⟩)

/-- A shared compressed record already gives all needed paired relations. -/
theorem Realizes.paired_compressed {x : Fin d → G} {y : Fin d → H}
    {u v : Record (fun _ : Fin d => p)} {hr : r ≤ d}
    (hx : Realizes u x) (hy : Realizes v y)
    (hc : u.compress hr = v.compress hr)
    (hxz : ∀ i j, i < j → r ≤ j.val → ⁅x i, x j⁆ = 1)
    (hyz : ∀ i j, i < j → r ≤ j.val → ⁅y i, y j⁆ = 1) :
    Triangular ⊥ (fun i => (x i, y i)) (fun _ => p) := by
  refine ⟨u.pos, ?_, ?_, ?_⟩
  · intro i
    have he : u.power i = v.power i := congrFun (congrArg Prod.fst hc) i
    have hp : (x i, y i) ^ p = word (fun k => (x k, y k)) (u.power i) := by
      rw [pair_word, ← hx.power, he, ← hy.power]
      exact Prod.ext rfl rfl
    rw [hp]
    exact word_mem_later _ _ (u.power_support i)
  · intro i z hz
    rw [Subgroup.mem_bot] at hz
    simp [hz]
  · intro i j hij
    by_cases hj : j.val < r
    · have he : u.comm i j = v.comm i j :=
        congrFun (congrArg Prod.snd hc) ⟨⟨j.val, hj⟩, ⟨i.val, hij⟩⟩
      have hm : ⁅(x i, y i), (x j, y j)⁆ = word (fun k => (x k, y k)) (u.comm i j) := by
        rw [pair_word, ← hx.comm i j hij, he, ← hy.comm i j hij]
        exact Prod.ext rfl rfl
      rw [hm]
      exact word_mem_later _ _ (u.comm_support i j hij)
    · have hm : ⁅(x i, y i), (x j, y j)⁆ = 1 :=
        Prod.ext (hxz i j hij (le_of_not_gt hj)) (hyz i j hij (le_of_not_gt hj))
      rw [hm]
      exact (later _ _ _).one_mem

/-- Transport any product relation between words to the second candidate
via injectivity of the first projection. -/
theorem Triangular.transfer_product [Finite G] [Finite H]
    {x : Fin d → G} {y : Fin d → H} {m : Fin d → ℕ}
    (h : Triangular ⊥ (fun i => (x i, y i)) m)
    (hc : Nat.card (tail x 0) = ∏ i, m i) {a b c : Digits m}
    (he : word x c = word x a * word x b) : word y c = word y a * word y b := by
  let z := fun i => (x i, y i)
  let P := Subgroup.closure (Set.range z)
  let f := MonoidHom.fst G H
  have hf : P.map f = tail x 0 := by
    rw [show P = Subgroup.closure (Set.range z) from rfl, MonoidHom.map_closure,
      ← Set.range_comp, tail_zero]
    rfl
  have hp : Nat.card P ≤ Nat.card (tail x 0) := by
    rw [hc]
    simpa only [Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq, Subgroup.card_bot,
      mul_one] using card_bound h
  obtain ⟨e, hproj⟩ := iso_of_image f hf hp
  let t : Digits m → P := fun u => ⟨word z u, by
    apply P.list_prod_mem
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact P.pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _⟩
  have ht : t c = t a * t b := by
    apply e.injective
    apply Subtype.ext
    rw [hproj, hproj]
    change (word z c).1 = (word z a * word z b).1
    simp only [z, pair_word, Prod.fst_mul, he]
  have he' : (word z c).2 = (word z a * word z b).2 :=
    congrArg (fun u : P => u.val.2) ht
  simpa only [z, pair_word, Prod.snd_mul] using he'

abbrev InnerLaw (p d : ℕ) :=
  (Fin d → Fin p) → (Fin d → Fin p) → (Fin d → Fin p)

/-- Exact counting bound (3). In any family of actual coordinate systems
on subgroups of order p^d, with a central tail of length d-r, there are at
most p^(d² + d * choose(r,2)) distinct multiplication tables. -/
theorem inner_laws_bound {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (W : ∀ i, Subgroup (A i)) (x : ∀ i, Fin d → A i) (M : ι → InnerLaw p d)
    (hr : r ≤ d) (hp : 0 < p)
    (hs : ∀ i, CentralCoordinates p (W i) (x i)) (hc : ∀ i, Nat.card (W i) = p ^ d)
    (hz : ∀ i j k, j < k → r ≤ k.val → ⁅x i j, x i k⁆ = 1)
    (hM : ∀ i a b, word (m := fun _ => p) (x i) (M i a b) =
      word (m := fun _ => p) (x i) a * word (m := fun _ => p) (x i) b) :
    Nat.card (Set.range M) ≤ p ^ (d*d + d * r.choose 2) := by
  choose u hu using fun i => ((hs i).triangular hp).exists_record
  have sep : ∀ i j, (u i).compress hr = (u j).compress hr → M i = M j := by
    intro i j he
    have h := (hu i).paired_compressed (hu j) he (hz i) (hz j)
    have hcard : Nat.card (tail (x i) 0) = ∏ _ : Fin d, p := by
      rw [(hs i).generate, hc i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨e, heq⟩ := (hs j).word_equiv hp (hc j)
    funext a b
    apply e.injective
    apply Subtype.ext
    rw [heq, heq, hM j]
    exact h.transfer_product hcard (hM i a b)
  choose t ht using fun z : Set.range M => z.property
  let code := fun z : Set.range M => (u (t z)).compress hr
  rw [← card_innerCode]
  apply Nat.card_le_card_of_injective code
  intro z z' hzz
  exact Subtype.ext ((ht z).symm.trans ((sep _ _ hzz).trans (ht z')))

end InnerLaws

section OuterPowers

variable {p n w : ℕ} {a : Fin d → ℕ}

/-- For any ordered tuple in a finite abelian p-group, the list of
relative orders over later letters gives triangular coordinates with the
right total length. This does not require an invariant-factor basis. -/
theorem relative_exponents [Finite G] [IsMulCommutative G] [hp : Fact p.Prime]
    (hG : IsPGroup p G) (x : Fin d → G) :
    ∃ a : Fin d → ℕ, Triangular ⊥ x (fun i => p ^ a i) ∧
      Nat.card (tail x 0) = p ^ (∑ i, a i) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
    rw [tail_zero, show Set.range x = ∅ by ext; simp, Subgroup.closure_empty,
      Subgroup.card_bot]
    simp
  | succ d ih =>
    let v := fun i : Fin d => x i.succ
    let K := tail v 0
    let q := QuotientGroup.mk' K
    obtain ⟨m, hm⟩ := (hG.to_quotient K).exists_orderOf_eq_pow (q (x 0))
    obtain ⟨b, hb, hcard⟩ := ih v
    refine ⟨Fin.cons (α := fun _ => ℕ) m b, ⟨fun _ => pow_pos hp.out.pos _, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, later_bot, Fin.val_zero, tail_succ]
        change x 0 ^ (p ^ m) ∈ K
        rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_pow, ← hm]
        exact pow_orderOf_eq_one _
      | succ i =>
        rw [Fin.cons_succ, later_succ]
        exact hb.power i
    · intro i z hz
      rw [Subgroup.mem_bot] at hz
      simp [hz]
    · intro i j _
      have h : ⁅x i, x j⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [commutator_eq_bot, Subgroup.mem_bot] at h
      rw [h]
      exact (later _ _ _).one_mem
    · have he : tail x 0 = (Subgroup.zpowers (q (x 0))).comap q := by
        rw [← MonoidHom.map_zpowers, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          tail_head, ← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
        exact congrArg (fun U => Subgroup.zpowers (x 0) ⊔ U) (tail_zero v).symm
      rw [he, card_lift_subgroup, Nat.card_zpowers, hm, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, pow_add, K, hcard]

/-- Once the relative orders are fixed, store a quotient word and an
inner error word for each generator power. -/
abbrev OuterCode (p w : ℕ) (a : Fin d → ℕ) :=
  (Fin d → Digits (fun i => p ^ a i)) × (Fin d → Fin w → Fin p)

theorem card_outerCode (p w : ℕ) (a : Fin d → ℕ) :
    Nat.card (OuterCode p w a) = p ^ (((∑ i, a i) + w) * d) := by
  have h : Nat.card (Digits (fun i => p ^ a i)) = p ^ (∑ i, a i) := by
    rw [Digits, Nat.card_pi]
    simp only [Nat.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [OuterCode, Nat.card_prod, Nat.card_fun, h]
  simp only [Nat.card_fin, Nat.card_fun, pow_mul, pow_add, mul_pow]

abbrev Lengths (n d w : ℕ) :=
  {v : Fin d → Fin (n+1) // (∑ i, (v i).val) + w = n}

abbrev OuterRecords (p n d w : ℕ) :=
  Σ v : Lengths n d w, OuterCode p w (fun i => (v.val i).val)

theorem card_outerRecords_le (p n d w : ℕ) :
    Nat.card (OuterRecords p n d w) ≤ (n+1)^d * p^(n*d) := by
  classical
  have hle : Nat.card (Lengths n d w) ≤ (n+1)^d := by
    simpa only [Nat.card_fun, Nat.card_fin] using
      Nat.card_le_card_of_injective (fun v : Lengths n d w => v.val) Subtype.val_injective
  rw [OuterRecords, Nat.card_sigma]
  calc
    _ = ∑ _ : Lengths n d w, p^(n*d) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [card_outerCode, v.property]
    _ = Nat.card (Lengths n d w) * p^(n*d) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hle

structure OuterRealizes (c : OuterCode p w a) (x : Fin d → G) (u : Fin w → G) : Prop where
  support : ∀ i j, j ≤ i → (c.1 i j).val = 0
  power : ∀ i, x i ^ (p ^ a i) =
    word x (c.1 i) * word (m := fun _ => p) u (c.2 i)

/-- The recorded outer powers lift to the paired product over any subgroup
containing the paired inner letters. -/
theorem OuterRealizes.paired {x : Fin d → G} {u : Fin w → G} {y : Fin d → H} {v : Fin w → H}
    {c : OuterCode p w a} (h : OuterRealizes c x u) (h' : OuterRealizes c y v)
    {D : Subgroup (G × H)} (hD : ∀ j, (u j, v j) ∈ D) (i : Fin d) :
    (x i, y i) ^ (p ^ a i) ∈ later D (fun j => (x j, y j)) i := by
  have hz : word (m := fun _ => p) (fun j => (u j, v j)) (c.2 i) ∈ D := by
    apply D.list_prod_mem
    intro z hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact D.pow_mem (hD j) _
  have hm : (x i, y i) ^ (p ^ a i) =
      word (fun j => (x j, y j)) (c.1 i) *
        word (m := fun _ => p) (fun j => (u j, v j)) (c.2 i) := by
    rw [pair_word, pair_word]
    exact Prod.ext (h.power i) (h'.power i)
  rw [hm]
  exact (later _ _ _).mul_mem (word_mem_later _ _ (h.support i)) (le_later _ _ _ hz)

/-- Build the outer records for arbitrary ordered lifts. W may be any
normal subgroup containing the derived subgroup. -/
theorem exists_outer_record [Finite G] [hp : Fact p.Prime]
    (hG : IsPGroup p G) (hn : Nat.card G = p ^ n)
    {W : Subgroup G} [W.Normal] (hW : commutator G ≤ W) (hw : Nat.card W = p ^ w)
    {x : Fin d → G} (hx : Subgroup.closure (Set.range x) = ⊤)
    {u : Fin w → G} (hu : CentralCoordinates p W u) :
    ∃ t : OuterRecords p n d w, OuterRealizes t.2 x u := by
  let q := QuotientGroup.mk' W
  let y := q ∘ x
  let _ : IsMulCommutative (G ⧸ W) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hW
  obtain ⟨b, hb, hcard⟩ := relative_exponents (hG.to_quotient W) y
  have hsum : (∑ i, b i) + w = n := by
    apply Nat.pow_right_injective hp.out.two_le
    have hy : tail y 0 = ⊤ := by
      rw [tail_zero, show y = q ∘ x from rfl, Set.range_comp, ← MonoidHom.map_closure,
        hx, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective W)
    rw [hy, Subgroup.card_top] at hcard
    change p ^ ((∑ i, b i) + w) = p ^ n
    rw [pow_add, ← hcard, ← hw, ← W.card_eq_card_quotient_mul_card_subgroup, hn]
  let v : Lengths n d w := ⟨fun i => ⟨b i, by
    have hh : b i ≤ ∑ j, b j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩, hsum⟩
  obtain ⟨e, he⟩ := hu.word_equiv hp.out.pos hw
  have hrec (i : Fin d) : ∃ a : Digits (fun j => p ^ b j), ∃ z : Fin w → Fin p,
      (∀ j, j ≤ i → (a j).val = 0) ∧
      x i ^ (p ^ b i) = word x a * word (m := fun _ => p) u z := by
    have hi := hb.power i
    rw [later_bot] at hi
    obtain ⟨a, ha, has⟩ := hb.exists_word_tail hi
    have hz : (word x a)⁻¹ * x i ^ (p ^ b i) ∈ W := by
      rw [← QuotientGroup.ker_mk' W, MonoidHom.mem_ker, map_mul, map_inv, map_word, map_pow]
      change (word y a)⁻¹ * y i ^ (p ^ b i) = 1
      rw [ha, inv_mul_cancel]
    obtain ⟨z, hez⟩ := e.surjective ⟨_, hz⟩
    refine ⟨a, z, fun j hj => has j (Nat.lt_succ_of_le hj), ?_⟩
    rw [← he, hez]
    exact (mul_inv_cancel_left _ _).symm
  choose t z ht heq using hrec
  exact ⟨⟨v, (t, z)⟩, ht, heq⟩

end OuterPowers

section SparseRecords

variable {p n w r s b : ℕ}

/-- An action slot (j,k) is above the diagonal and its output letter k
lies at or beyond the prescribed cut b. -/
abbrev ActionSlots (w b : ℕ) := {t : PairSlots w // ¬ t.1.val < b}

theorem card_actionSlots (hb : b ≤ w) :
    Nat.card (ActionSlots w b) = w.choose 2 - b.choose 2 := by
  let e : PairSlots b ≃ {t : PairSlots w // t.1.val < b} :=
    { toFun := fun t => ⟨⟨⟨t.1.val, lt_of_lt_of_le t.1.isLt hb⟩, t.2⟩, t.1.isLt⟩
      invFun := fun t => ⟨⟨t.val.1.val, t.property⟩, t.val.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_pairSlots, ← card_pairSlots, Nat.card_congr e,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun t : PairSlots w => t.1.val < b)

/-- Record both sets of powers, the inner law, all outer commutators,
and the action on inner letters of just the s chosen outer letters. -/
abbrev SparseRecord (p n d w r s b : ℕ) :=
  OuterRecords p n d w × InnerCode p w r ×
    (PairSlots d → Fin w → Fin p) × (Fin s → ActionSlots w b → Fin p)

theorem card_sparseRecord_le (p n d w r s b : ℕ) (hb : b ≤ w) :
    Nat.card (SparseRecord p n d w r s b) ≤ (n+1)^d *
      p ^ (n*d + (w*w + w*r.choose 2) + w*d.choose 2 + (w.choose 2 - b.choose 2)*s) := by
  have hc : Nat.card (PairSlots d → Fin w → Fin p) = p^(w*d.choose 2) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, card_pairSlots, pow_mul]
  have ha : Nat.card (Fin s → ActionSlots w b → Fin p) = p^((w.choose 2 - b.choose 2)*s) := by
    simp only [Nat.card_fun, Nat.card_fin, card_actionSlots hb, pow_mul]
  rw [SparseRecord, Nat.card_prod, Nat.card_prod, card_innerCode, Nat.card_prod, hc, ha]
  refine (Nat.mul_le_mul_right _ (card_outerRecords_le p n d w)).trans_eq ?_
  simp only [pow_add, mul_assoc]

/-- All tests are equations on the input letters, plus the central-tail
condition. Inner records only need to agree in their compressed slots. -/
structure SparseRealizes (hr : r ≤ w) (f : Fin s → Fin d)
    (t : SparseRecord p n d w r s b) (x : Fin d → G) (u : Fin w → G) : Prop where
  outer : OuterRealizes t.1.2 x u
  inner : ∃ v : Record (fun _ : Fin w => p), Realizes v u ∧ v.compress hr = t.2.1
  central : ∀ i j, i < j → r ≤ j.val → ⁅u i, u j⁆ = 1
  comm : ∀ i j (hij : i < j), ⁅x i, x j⁆ =
    word (m := fun _ => p) u (t.2.2.1 ⟨j, ⟨i.val, hij⟩⟩)
  action : ∀ i j, ∃ a : Fin w → Fin p, ⁅x (f i), u j⁆ = word (m := fun _ => p) u a ∧
    (∀ k : Fin w, k.val < max b (j.val + 1) → (a k).val = 0) ∧
    ∀ k : Fin w, ∀ hj : j < k, ∀ hk : ¬ k.val < b,
      a k = t.2.2.2 i ⟨⟨k, ⟨j.val, hj⟩⟩, hk⟩

theorem exists_sparse_record [Finite G] [hp : Fact p.Prime]
    (hG : IsPGroup p G) (hn : Nat.card G = p ^ n) (hw : Nat.card (commutator G) = p ^ w)
    {x : Fin d → G} (hx : Subgroup.closure (Set.range x) = ⊤)
    {u : Fin w → G} (hu : CentralCoordinates p (commutator G) u)
    (hr : r ≤ w) (f : Fin s → Fin d)
    (hz : ∀ i j, i < j → r ≤ j.val → ⁅u i, u j⁆ = 1)
    (hb : ∀ i j, ⁅x (f i), u j⁆ ∈ tail u b) :
    ∃ t : SparseRecord p n d w r s b, SparseRealizes hr f t x u := by
  obtain ⟨a, ha⟩ := exists_outer_record hG hn le_rfl hw hx hu
  obtain ⟨v, hv⟩ := (hu.triangular hp.out.pos).exists_record
  obtain ⟨e, he⟩ := hu.word_equiv hp.out.pos hw
  have hcomm (y z : G) : ∃ b : Fin w → Fin p, ⁅y, z⁆ = word (m := fun _ => p) u b := by
    have hm : ⁅y, z⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    obtain ⟨b, hb⟩ := e.surjective ⟨_, hm⟩
    exact ⟨b, by rw [← he, hb]⟩
  choose c hc using hcomm
  let F : PairSlots d → Fin w → Fin p :=
    fun ij => c (x ⟨ij.2.val, lt_trans ij.2.isLt ij.1.isLt⟩) (x ij.1)
  have hact (i : Fin s) (j : Fin w) : ⁅x (f i), u j⁆ ∈ tail u (max b (j.val + 1)) := by
    rcases le_total b (j.val + 1) with h | h
    · rw [max_eq_right h]
      exact hu.action _ _
    · rw [max_eq_left h]
      exact hb i j
  choose A hA hAs using fun i j => (hu.triangular hp.out.pos).exists_word_tail (hact i j)
  let B : Fin s → ActionSlots w b → Fin p :=
    fun i t => A i ⟨t.val.2.val, lt_trans t.val.2.isLt t.val.1.isLt⟩ t.val.1
  refine ⟨(a, v.compress hr, F, B), ha, ⟨v, hv, rfl⟩, hz, fun i j _ => hc (x i) (x j), ?_⟩
  exact fun i j => ⟨A i j, (hA i j).symm, hAs i j, fun _ _ _ => rfl⟩

/-- Sufficient group data for the last paired reconstruction. The first
candidate only needs spanning modulo its relative Frattini subgroup. -/
theorem reconstruct_from_sparse_record [Finite G] [Finite H] [hp : Fact p.Prime]
    {x : Fin d → G} {y : Fin d → H} {u : Fin w → G} {v : Fin w → H}
    {hr : r ≤ w} {f : Fin s → Fin d} {t : SparseRecord p n d w r s b}
    (hG : IsPGroup p G) (hn : Nat.card G = p ^ n) (hn' : Nat.card H = p ^ n)
    (hw : Nat.card (commutator G) = p ^ w)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (hspan : commutator G ≤
      ⁅Subgroup.closure (x '' Set.range f), Subgroup.closure (x '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator G))
    (h : SparseRealizes hr f t x u) (h' : SparseRealizes hr f t y v) :
    ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ j, e (u j) = v j := by
  let z := fun i => (u i, v i)
  let D := Subgroup.closure (Set.range z)
  have hz : ∀ i, z i ∈ D := fun i => Subgroup.subset_closure (Set.mem_range_self i)
  have hD : Nat.card D ≤ p ^ w := by
    obtain ⟨c, hc, he⟩ := h.inner
    obtain ⟨c', hc', he'⟩ := h'.inner
    have hs := hc.paired_compressed hc' (he.trans he'.symm) h.central h'.central
    simpa only [Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq, Subgroup.card_bot,
      mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using card_bound hs
  have hpair (a : Fin w → Fin p) : (word (m := fun _ => p) u a,
      word (m := fun _ => p) v a) ∈ D := by
    rw [← pair_word]
    apply D.list_prod_mem
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact D.pow_mem (hz i) _
  let m := fun i => p ^ (t.1.1.val i).val
  have htotal : (∏ i, m i) * Nat.card D ≤ p ^ n := by
    refine (Nat.mul_le_mul_left _ hD).trans_eq ?_
    dsimp only [m]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, t.1.1.property]
  have hsmall := derived_eq_of_span hG _ hspan
  have he : ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ g ∈ D, e g.1 = g.2 := by
    refine reconstruct_sparse (m := m) (Set.range f) hx hy (fun _ => pow_pos hp.out.pos _)
      (h.outer.paired h'.outer hz) ?_ ?_ ?_ (htotal.trans_eq hn.symm) (htotal.trans_eq hn'.symm)
    · intro i j hij
      change (⁅x i, x j⁆, ⁅y i, y j⁆) ∈ D
      rw [h.comm i j hij, h'.comm i j hij]
      exact hpair _
    · rintro _ ⟨i, rfl⟩ g hg
      refine conj_mem_closure ?_ hg
      rintro _ ⟨j, rfl⟩
      change (⁅x (f i), u j⁆, ⁅y (f i), v j⁆) ∈ D
      obtain ⟨a, ha, ha0, ha'⟩ := h.action i j
      obtain ⟨a', hb, hb0, hb'⟩ := h'.action i j
      have he : a = a' := by
        funext k
        by_cases hk : k.val < max b (j.val + 1)
        · exact Fin.ext ((ha0 k hk).trans (hb0 k hk).symm)
        · have hl := le_of_not_gt hk
          have hj : j < k := (le_max_right _ _).trans hl
          have hn := not_lt.mpr ((le_max_left _ _).trans hl)
          exact (ha' k hj hn).trans (hb' k hj hn).symm
      rw [ha, hb, he]
      exact hpair _
    · rw [hsmall, hw]
      exact hD
  obtain ⟨e, hex, hez⟩ := he
  exact ⟨e, hex, fun i => hez (z i) (hz i)⟩

end SparseRecords

section MarkedCounts

variable {ι C : Type*} {p n w r s b : ℕ}

/-- A common record matching the generating letters suffices to count
marked isomorphism types. The automorphism of a representative group is
determined by its d generator images. -/
theorem marked_count_of_codes [Finite ι] [Finite C]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (g : ∀ i, MulAut (A i)) (code : ι → C)
    (hn : ∀ i, Nat.card (A i) = p ^ n)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hsame : ∀ i j, code i = code j →
      ∃ e : A i ≃* A j, ∀ k, e (x i k) = x j k)
    (hsep : ∀ i j, (∃ e : A i ≃* A j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ Nat.card C * p ^ (n*d) := by
  classical
  let _ := Fintype.ofFinite C
  have hfib (c : C) : Nat.card {i // code i = c} ≤ p ^ (n*d) := by
    cases isEmpty_or_nonempty {i // code i = c} with
    | inl h =>
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    | inr h =>
      obtain ⟨a⟩ := h
      let I := {i // code i = c}
      choose e he using fun i : I => hsame i.val a.val (i.property.trans a.property.symm)
      let tag := fun i : I => fun k => e i (g i.val (x i.val k))
      have ht : Function.Injective tag := by
        intro i j hij
        let u := (e i).trans (e j).symm
        have hu (k : Fin d) : u (x i.val k) = x j.val k := by
          change (e j).symm (e i (x i.val k)) = _
          rw [he i, ← he j, MulEquiv.symm_apply_apply]
        apply Subtype.ext
        apply hsep
        refine ⟨u, ?_⟩
        have hcomm : u.toMonoidHom.comp (g i.val).toMonoidHom =
            (g j.val).toMonoidHom.comp u.toMonoidHom := by
          apply MonoidHom.eq_of_eqOn_dense (hx _)
          rintro _ ⟨k, rfl⟩
          change u (g i.val (x i.val k)) = g j.val (u (x i.val k))
          rw [hu]
          change (e j).symm (tag i k) = _
          rw [hij]
          exact (e j).symm_apply_apply _
        exact fun z => DFunLike.congr_fun hcomm z
      refine (Nat.card_le_card_of_injective tag ht).trans_eq ?_
      rw [Nat.card_fun, hn a.val, Nat.card_fin, pow_mul]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv code).symm, Nat.card_sigma]
  refine (Finset.sum_le_sum (fun c _ => hfib c)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- A direct, finite count for a family of pairwise inequivalent marked
p-groups. The chosen outer letters span the derived group modulo its
relative Frattini subgroup. The action slots omit the first b outputs,
and the commutator slots omit the central tail beginning at r. -/
theorem marked_sparse_bound [Finite ι] [Fact p.Prime]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (u : ∀ i, Fin w → A i) (g : ∀ i, MulAut (A i))
    (f : Fin s → Fin d) (hr : r ≤ w) (hb : b ≤ w)
    (hn : ∀ i, Nat.card (A i) = p ^ n)
    (hw : ∀ i, Nat.card (commutator (A i)) = p ^ w)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hu : ∀ i, CentralCoordinates p (commutator (A i)) (u i))
    (hz : ∀ i j k, j < k → r ≤ k.val → ⁅u i j, u i k⁆ = 1)
    (ha : ∀ i j k, ⁅x i (f j), u i k⁆ ∈ tail (u i) b)
    (hspan : ∀ i, commutator (A i) ≤
      ⁅Subgroup.closure (x i '' Set.range f), Subgroup.closure (x i '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (hsep : ∀ i j, (∃ e : A i ≃* A j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ (n+1)^d *
      p ^ (n*d + (w*w + w*r.choose 2) + w*d.choose 2 + (w.choose 2 - b.choose 2)*s + n*d) := by
  choose code hcode using fun i => exists_sparse_record (IsPGroup.of_card (hn i))
    (hn i) (hw i) (hx i) (hu i) hr f (hz i) (ha i)
  have hs : ∀ i j, code i = code j →
      ∃ e : A i ≃* A j, ∀ k, e (x i k) = x j k := by
    intro i j hij
    have hj := hcode j
    rw [← hij] at hj
    obtain ⟨e, he, _⟩ := reconstruct_from_sparse_record (IsPGroup.of_card (hn i)) (hn i)
      (hn j) (hw i) (hx i) (hx j) (hspan i) (hcode i) hj
    exact ⟨e, he⟩
  refine (marked_count_of_codes A x g code hn hx hs hsep).trans ?_
  refine (Nat.mul_le_mul_right _ (card_sparseRecord_le p n d w r s b hb)).trans_eq ?_
  rw [mul_assoc, ← pow_add]

end MarkedCounts

section KernelDescent

/-- Omitted action entries may differ by a central element killed by the
first projection. This happens when the paired word uses the exact first
coordinates at the missing slots. Errors are allowed only at inputs before b.
The remainder in this form is on the left, as in the stored commutator array. -/
def PartialCommutators (f : G →* H) (s : Set G) (w : Fin d → G) (b : ℕ) : Prop :=
  ∀ a ∈ s, ∀ i : Fin d, ∃ v ∈ tail w (max b i.val), ∃ z ∈ Subgroup.center G ⊓ f.ker,
    (b ≤ i.val → z = 1) ∧ ⁅a, w i⁆ = v * z

/-- A direct proof of the omitted-output comparison. No previously
identified diagonal is required. Write K for the first projection kernel
in the paired inner subgroup D. If K lies in the i-th lower central term,
the paired letters satisfy triangular relations modulo the intersection
of K with the next term. Counting forces K into that next term. -/
theorem card_of_partial_commutators [Finite G] [Group.IsNilpotent G]
    (f : G →* H) {w : Fin d → G} {s : Set G} {p b : ℕ} (hp : 0 < p)
    (hw : ∀ i, w i ^ p ∈ tail w (i.val+1))
    (ha : PartialCommutators f s w b)
    (hc : ∀ a ∈ s, ∀ b' ∈ s, ⁅a, b'⁆ ∈ tail w 0)
    (hproj : (tail w 0).map f ≤ (⁅Subgroup.closure s, Subgroup.closure s⁆ : Subgroup G).map f)
    (hcard : Nat.card ((tail w 0).map f) = p ^ d) :
    Nat.card (tail w 0) = p ^ d := by
  let D := tail w 0
  let K := f.ker ⊓ D
  let Z := Subgroup.center G ⊓ f.ker
  let γ := (⊤ : Subgroup G).lowerCentralSeries
  have hwi : ∀ i, w i ∈ D := fun i => mem_tail (Nat.zero_le _)
  have hn : ∀ c : ℕ, b ≤ c → ∀ a ∈ s, ∀ z ∈ tail w c, a * z * a⁻¹ ∈ tail w c := by
    intro c hbc a hsa z hz
    refine conj_mem_closure ?_ hz
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨u, hu, z, _, hz, he⟩ := ha a hsa i
    rw [he, hz (hbc.trans hi), mul_one]
    exact tail_anti (le_max_of_le_right hi) hu
  have hder : ⁅Subgroup.closure s, Subgroup.closure s⁆ ≤ D ⊔ Z := by
    refine derived_le_of_generators ?_ (fun a ha' v hv =>
      (show D ≤ D ⊔ Z from le_sup_left) (hc a ha' v hv))
    intro a hsa
    have hle : D ⊔ Z ≤ (D ⊔ Z).comap (MulAut.conj a).toMonoidHom := by
      refine sup_le ?_ ?_
      · change tail w 0 ≤ (D ⊔ Z).comap (MulAut.conj a).toMonoidHom
        rw [tail_zero]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        change a * w i * a⁻¹ ∈ D ⊔ Z
        obtain ⟨u, hu, z, hz, _, he⟩ := ha a hsa i
        rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul, he]
        have hD : D ≤ D ⊔ Z := le_sup_left
        exact (D ⊔ Z).mul_mem (Subgroup.mul_mem_sup
          (show u ∈ D from tail_anti (Nat.zero_le _) hu) (show z ∈ Z from hz)) (hD (hwi i))
      · intro z hz
        change a * z * a⁻¹ ∈ D ⊔ Z
        rw [Subgroup.mem_center_iff.mp hz.1 a, mul_inv_cancel_right]
        exact (show Z ≤ D ⊔ Z from le_sup_right) hz
    exact fun _ hz => hle hz
  have hkill : ∀ v ∈ ⁅Subgroup.closure s, Subgroup.closure s⁆,
      ∀ k : Fin d, ⁅v, w k⁆ ∈ tail w k.val := by
    intro v hv k
    refine tail_anti (le_max_right b k.val)
      (derived_kills_error (hn _ (le_max_left _ _)) ?_ hv)
    intro a hsa
    obtain ⟨u, hu, z, hz, _, he⟩ := ha a hsa k
    exact ⟨u, hu, z, hz.1, he⟩
  have hsize : p ^ d * Nat.card K = Nat.card D := by
    rw [← hcard, ← Subgroup.relIndex_ker]
    exact Subgroup.relIndex_mul_card _ _
  have hnormal : ∀ x ∈ D, ∀ z ∈ K, x * z * x⁻¹ ∈ K := by
    intro x hx z hz
    exact ⟨(inferInstance : f.ker.Normal).conj_mem z hz.1 x,
      D.mul_mem (D.mul_mem hx hz.2) (D.inv_mem hx)⟩
  have hdesc (i : ℕ) : K ≤ γ i := by
    induction i with
    | zero => exact le_top
    | succ i ih =>
      let L := K ⊓ γ (i+1)
      have hL : L ≤ D := le_trans inf_le_left inf_le_right
      have hconj : ∀ x ∈ D, ∀ z ∈ L, x * z * x⁻¹ ∈ L := by
        intro x hx z hz
        exact ⟨hnormal x hx z hz.1, (inferInstance : (γ (i+1)).Normal).conj_mem z hz.2 x⟩
      have htail (j : Fin d) : tail w (j.val+1) ≤ later L w j := by
        rw [← later_bot]
        exact Subgroup.closure_mono (Set.union_subset_union (show (↑(⊥ : Subgroup G) : Set G) ⊆ L
          from (show (⊥ : Subgroup G) ≤ L from bot_le)) (Set.Subset.refl _))
      have htri : Triangular L w (fun _ => p) := by
        refine ⟨fun _ => hp, fun j => htail j (hw j), ?_, ?_⟩
        · intro j z hz
          apply le_later
          rw [commutatorElement_def]
          exact L.mul_mem (hconj _ (hwi j) z hz) (L.inv_mem hz)
        · intro j k hjk
          obtain ⟨a, ha', haf⟩ := hproj (Subgroup.mem_map_of_mem f (hwi j))
          obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hder ha')
          have he : f v = f (w j) := by
            simpa only [map_mul, MonoidHom.mem_ker.mp hz.2, mul_one] using haf
          let y := v⁻¹ * w j
          have hy : y ∈ K := by
            refine ⟨?_, D.mul_mem (D.inv_mem hv) (hwi j)⟩
            change y ∈ f.ker
            rw [MonoidHom.mem_ker, show y = v⁻¹ * w j from rfl,
              map_mul, map_inv, he, inv_mul_cancel]
          have hcomm : ⁅y, w k⁆ ∈ L := by
            refine ⟨?_, Subgroup.commutator_mem_commutator (ih hy) (Subgroup.mem_top _)⟩
            rw [← commutatorElement_inv, commutatorElement_def]
            exact K.inv_mem (K.mul_mem (hnormal _ (hwi k) _ hy) (K.inv_mem hy))
          have hvk := hkill _ ha' k
          have hzk : ⁅z, w k⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp hz.1 _).symm
          rw [commutatorElement_mul_left_eq_conj_mul, hzk, mul_one, mul_inv_cancel, one_mul] at hvk
          have hsplit : w j = v * y := (mul_inv_cancel_left _ _).symm
          rw [hsplit, commutatorElement_mul_left_eq_conj_mul]
          exact (later _ _ _).mul_mem (le_later _ _ _ (hconj _ hv _ hcomm))
            (htail j (tail_anti (show j.val + 1 ≤ k.val from hjk) hvk))
      have hbound : Nat.card D ≤ p ^ d * Nat.card L := by
        have h := card_bound htri
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← tail_zero, sup_eq_right.mpr hL,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have he : L = K := Subgroup.eq_of_le_of_card_ge inf_le_left
        (Nat.le_of_mul_le_mul_left (hsize.le.trans hbound) (pow_pos hp _))
      exact he.ge.trans inf_le_right
  have hb := hdesc (Group.nilpotencyClass G)
  rw [show γ (Group.nilpotencyClass G) = ⊥ from Subgroup.lowerCentralSeries_nilpotencyClass,
    le_bot_iff] at hb
  rw [hb, Subgroup.card_bot, mul_one] at hsize
  exact hsize.symm

/-- Full action records determine the law on the inner letters without any
inner commutator entries. Suppose the first projection of their subgroup D
is also covered by the derived group of the specified outer letters. Write
K for its projection kernel. If K lies in the i-th lower central term, the
paired letters satisfy triangular relations modulo the intersection of K
with the next term. The order bound forces K into that next term. -/
theorem card_of_action_records [Finite G] [Group.IsNilpotent G]
    (f : G →* H) {w : Fin d → G} {s : Set G} {p : ℕ} (hp : 0 < p)
    (hw : ∀ i, w i ^ p ∈ tail w (i.val+1))
    (ha : ∀ a ∈ s, ∀ i, ⁅a, w i⁆ ∈ tail w i.val)
    (hc : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ ∈ tail w 0)
    (hproj : (tail w 0).map f ≤ (⁅Subgroup.closure s, Subgroup.closure s⁆ : Subgroup G).map f)
    (hcard : Nat.card ((tail w 0).map f) = p ^ d) :
    Nat.card (tail w 0) = p ^ d := by
  refine card_of_partial_commutators f (b := 0) hp hw ?_ hc hproj hcard
  intro a hsa i
  rw [Nat.zero_max]
  exact ⟨_, ha a hsa i, 1, (Subgroup.center G ⊓ f.ker).one_mem, fun _ => rfl, (mul_one _).symm⟩

end KernelDescent

section ActionRecords

variable {p n w s b : ℕ}

/-- There is no entry for an inner commutator in this record. -/
abbrev ActionRecord (p n d w s b : ℕ) :=
  OuterRecords p n d w × (Fin w → Fin w → Fin p) ×
    (PairSlots d → Fin w → Fin p) × (Fin s → ActionSlots w b → Fin p)

def forgetInner {r : ℕ} (t : SparseRecord p n d w r s b) : ActionRecord p n d w s b :=
  (t.1, t.2.1.1, t.2.2)

theorem card_actionRecord_le (p n d w s b : ℕ) (hb : b ≤ w) :
    Nat.card (ActionRecord p n d w s b) ≤ (n+1)^d *
      p ^ (n*d + w*w + w*d.choose 2 + (w.choose 2 - b.choose 2)*s) := by
  have hc : Nat.card (PairSlots d → Fin w → Fin p) = p^(w*d.choose 2) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, card_pairSlots, pow_mul]
  have ha : Nat.card (Fin s → ActionSlots w b → Fin p) = p^((w.choose 2 - b.choose 2)*s) := by
    simp only [Nat.card_fun, Nat.card_fin, card_actionSlots hb, pow_mul]
  have hw : Nat.card (Fin w → Fin w → Fin p) = p^(w*w) := by
    simp only [Nat.card_fun, Nat.card_fin, pow_mul]
  rw [ActionRecord, Nat.card_prod, Nat.card_prod, hw, Nat.card_prod, hc, ha]
  refine (Nat.mul_le_mul_right _ (card_outerRecords_le p n d w)).trans_eq ?_
  simp only [pow_add, mul_assoc]

/-- The full reconstruction over the abelian quotient with the inner law
omitted. Only powers, outer commutators, and the selected actions remain. -/
theorem reconstruct_from_action_record [Finite G] [Finite H] [hp : Fact p.Prime]
    {x : Fin d → G} {y : Fin d → H} {u : Fin w → G} {v : Fin w → H}
    {f : Fin s → Fin d} {t t' : SparseRecord p n d w w s b}
    (hn : Nat.card G = p ^ n) (hn' : Nat.card H = p ^ n)
    (hw : Nat.card (commutator G) = p ^ w)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (hu : CentralCoordinates p (commutator G) u)
    (hspan : commutator G ≤
      ⁅Subgroup.closure (x '' Set.range f), Subgroup.closure (x '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator G))
    (h : SparseRealizes le_rfl f t x u) (h' : SparseRealizes le_rfl f t' y v)
    (he : forgetInner t = forgetInner t') :
    ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ j, e (u j) = v j := by
  let _ := (IsPGroup.of_card hn).isNilpotent
  let _ := (IsPGroup.of_card hn').isNilpotent
  have hout : t.1 = t'.1 := congrArg (fun c : ActionRecord p n d w s b => c.1) he
  have hin : t.2.1.1 = t'.2.1.1 := congrArg (fun c => c.2.1) he
  have hc : t.2.2.1 = t'.2.2.1 := congrArg (fun c => c.2.2.1) he
  have ha : t.2.2.2 = t'.2.2.2 := congrArg (fun c => c.2.2.2) he
  let z := fun i => (u i, v i)
  let X := fun i => (x i, y i)
  let D := tail z 0
  have hz : ∀ i, z i ∈ D := fun _ => mem_tail (Nat.zero_le _)
  have hzpow : ∀ i, z i ^ p ∈ tail z (i.val+1) := by
    obtain ⟨c, hcr, hec⟩ := h.inner
    obtain ⟨c', hcr', hec'⟩ := h'.inner
    have he' : c.power = c'.power := by
      rw [← hec, ← hec'] at hin
      exact hin
    intro i
    have hm : z i ^ p = word z (c.power i) := by
      change (u i, v i) ^ p = word (fun k => (u k, v k)) (c.power i)
      rw [pair_word, ← hcr.power, he', ← hcr'.power]
      exact Prod.ext rfl rfl
    rw [hm, ← later_bot]
    exact word_mem_later _ _ (c.power_support i)
  have hcX : ∀ i j, i < j → ⁅X i, X j⁆ ∈ D := by
    intro i j hij
    change (⁅x i, x j⁆, ⁅y i, y j⁆) ∈ D
    rw [h.comm _ _ hij, h'.comm _ _ hij, hc, ← pair_word]
    apply D.list_prod_mem
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact D.pow_mem (hz k) _
  have haX : ∀ a ∈ X '' Set.range f, ∀ j, ⁅a, z j⁆ ∈ tail z j.val := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ j
    change (⁅x (f i), u j⁆, ⁅y (f i), v j⁆) ∈ tail z j.val
    obtain ⟨a, h1, h10, h1'⟩ := h.action i j
    obtain ⟨a', h2, h20, h2'⟩ := h'.action i j
    have heq : a = a' := by
      funext k
      by_cases hk : k.val < max b (j.val + 1)
      · exact Fin.ext ((h10 k hk).trans (h20 k hk).symm)
      · have hl := le_of_not_gt hk
        have hj : j < k := (le_max_right _ _).trans hl
        have hn := not_lt.mpr ((le_max_left _ _).trans hl)
        rw [h1' k hj hn, h2' k hj hn, ha]
    rw [h1, h2, ← heq, ← pair_word]
    apply tail_anti (Nat.le_succ j.val)
    rw [← later_bot]
    exact word_mem_later _ _ (fun k hk => h10 k
      ((Nat.lt_succ_of_le hk).trans_le (le_max_right _ _)))
  have hsmall := derived_eq_of_span (IsPGroup.of_card hn) _ hspan
  have hfst : (tail z 0).map (MonoidHom.fst G H) = commutator G := by
    rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp]
    exact (tail_zero u).symm.trans hu.generate
  have hD : Nat.card D = p ^ w := by
    refine card_of_action_records (MonoidHom.fst G H) hp.out.pos hzpow haX ?_ ?_ ?_
    · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hcX i j hij
      · simp
      · rw [← commutatorElement_inv]
        exact D.inv_mem (hcX j i hji)
    · rw [hfst, Subgroup.map_commutator, MonoidHom.map_closure, Set.image_image]
      exact hsmall.ge
    · rw [hfst, hw]
  let m := fun i => p ^ (t.1.1.val i).val
  have htotal : (∏ i, m i) * Nat.card D = p ^ n := by
    dsimp only [m]
    rw [hD, Finset.prod_pow_eq_pow_sum, ← pow_add, t.1.1.property]
  have houter := h'.outer
  rw [← hout] at houter
  have he' : ∃ e : G ≃* H, (∀ i, e (x i) = y i) ∧ ∀ g ∈ D, e g.1 = g.2 := by
    refine reconstruct_sparse (m := m) (Set.range f) hx hy (fun _ => pow_pos hp.out.pos _)
      (h.outer.paired houter hz) hcX ?_ ?_ (htotal.trans hn.symm).le (htotal.trans hn'.symm).le
    · intro i hi g hg
      rw [show D = Subgroup.closure (Set.range z) from tail_zero z] at hg ⊢
      refine conj_mem_closure ?_ hg
      rintro _ ⟨j, rfl⟩
      rw [← tail_zero]
      exact tail_anti (Nat.zero_le _) (haX _ ⟨i, hi, rfl⟩ j)
    · rw [hD, hsmall, hw]
  obtain ⟨e, hex, hez⟩ := he'
  exact ⟨e, hex, fun i => hez (z i) (hz i)⟩

/-- The marked-group count omitting all inner commutator data, prior
to exploiting linear restrictions on the outer commutator and action
arrays. -/
theorem marked_action_bound {ι : Type*} [Finite ι] [Fact p.Prime]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (u : ∀ i, Fin w → A i) (g : ∀ i, MulAut (A i))
    (f : Fin s → Fin d) (hb : b ≤ w)
    (hn : ∀ i, Nat.card (A i) = p ^ n)
    (hw : ∀ i, Nat.card (commutator (A i)) = p ^ w)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hu : ∀ i, CentralCoordinates p (commutator (A i)) (u i))
    (ha : ∀ i j k, ⁅x i (f j), u i k⁆ ∈ tail (u i) b)
    (hspan : ∀ i, commutator (A i) ≤
      ⁅Subgroup.closure (x i '' Set.range f), Subgroup.closure (x i '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (hsep : ∀ i j, (∃ e : A i ≃* A j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ (n+1)^d *
      p ^ (n*d + w*w + w*d.choose 2 + (w.choose 2 - b.choose 2)*s + n*d) := by
  choose t ht using fun i => exists_sparse_record (IsPGroup.of_card (hn i)) (hn i) (hw i)
    (hx i) (hu i) le_rfl f (fun _ k _ h => False.elim ((not_le.mpr k.isLt) h)) (ha i)
  have hs : ∀ i j, forgetInner (t i) = forgetInner (t j) →
      ∃ e : A i ≃* A j, ∀ k, e (x i k) = x j k := by
    intro i j hij
    obtain ⟨e, he, _⟩ := reconstruct_from_action_record (hn i) (hn j) (hw i) (hx i)
      (hx j) (hu i) (hspan i) (ht i) (ht j) hij
    exact ⟨e, he⟩
  refine (marked_count_of_codes A x g (fun i => forgetInner (t i)) hn hx hs hsep).trans ?_
  refine (Nat.mul_le_mul_right _ (card_actionRecord_le p n d w s b hb)).trans_eq ?_
  rw [mul_assoc, ← pow_add]

end ActionRecords

section RelativeCoordinates

variable {p b w n s : ℕ} {W : Subgroup G}

theorem relativeFrattini_le (p : ℕ) (W : Subgroup G) [W.Normal] :
    relativeFrattini p W ≤ W := by
  refine sup_le (Subgroup.commutator_le_right _ _) ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact W.pow_mem hz _

theorem relativeFrattini_normal (p : ℕ) (W : Subgroup G) [W.Normal] :
    (relativeFrattini p W).Normal := by
  constructor
  intro z hz g
  let f := (MulAut.conj g).toMonoidHom
  have hf : Function.Surjective f := (MulAut.conj g).surjective
  have hm : W.map f = W := Subgroup.Normal.map_conj_eq W g
  have he := Subgroup.mem_map_of_mem f hz
  rw [map_relativeFrattini _ hf, hm] at he
  exact he

theorem coordinates_at_cut [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    {B : Subgroup G} [B.Normal] [W.Normal] (hBW : B ≤ W) (hb : b ≤ w)
    (hW : Nat.card W = p ^ w) (hB : Nat.card B = p ^ (w-b)) :
    ∃ x : Fin w → G, CentralCoordinates p W x ∧ tail x b = B := by
  obtain ⟨v, hv⟩ := exists_central_coordinates hG hB
  have h : Nat.card W = p ^ b * Nat.card B := by
    rw [hW, hB, ← pow_add, Nat.add_sub_of_le hb]
  have ht : ∃ x : Fin (w-b+b) → G, CentralCoordinates p W x ∧ tail x b = B := by
    obtain ⟨x, hx, ht⟩ := hv.extend hG hBW h
    refine ⟨x, hx, ?_⟩
    simpa only [Nat.zero_add, hv.generate] using ht 0
  rw [Nat.sub_add_cancel hb] at ht
  exact ht

theorem coordinates_relativeFrattini [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    [W.Normal] (hb : b ≤ w) (hW : Nat.card W = p ^ w)
    (hB : Nat.card (relativeFrattini p W) = p ^ (w-b)) :
    ∃ x : Fin w → G, CentralCoordinates p W x ∧ tail x b = relativeFrattini p W ∧
      ∀ g : G, ∀ k, ⁅g, x k⁆ ∈ tail x b := by
  let _ := relativeFrattini_normal p W
  obtain ⟨x, hx, ht⟩ := coordinates_at_cut hG (relativeFrattini_le p W) hb hW hB
  refine ⟨x, hx, ht, fun g k => ?_⟩
  have hk : x k ∈ W := hx.generate ▸ mem_tail (Nat.zero_le k.val)
  rw [ht]
  exact (show ⁅(⊤ : Subgroup G), W⁆ ≤ relativeFrattini p W from le_sup_left)
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hk)

/-- A coordinate-free hypothesis on the relative Frattini quotient suffices
for the preliminary marked-group bound. Only the existence of ordered
generators with the chosen spanning property has to be supplied. -/
theorem marked_group_bound {ι : Type*} [Finite ι] [Fact p.Prime]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (g : ∀ i, MulAut (A i)) (f : Fin s → Fin d) (hb : b ≤ w)
    (hn : ∀ i, Nat.card (A i) = p ^ n) (hw : ∀ i, Nat.card (commutator (A i)) = p ^ w)
    (hB : ∀ i, Nat.card (relativeFrattini p (commutator (A i))) = p ^ (w-b))
    (hgen : ∀ i, ∃ x : Fin d → A i, Subgroup.closure (Set.range x) = ⊤ ∧
      commutator (A i) ≤ ⁅Subgroup.closure (x '' Set.range f), Subgroup.closure (x '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (hsep : ∀ i j, (∃ e : A i ≃* A j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ (n+1)^d *
      p ^ (n*d + w*w + w*d.choose 2 + (w.choose 2 - b.choose 2)*s + n*d) := by
  choose x hx hxs using hgen
  choose u hu _ ha using fun i =>
    coordinates_relativeFrattini (IsPGroup.of_card (hn i)) hb (hw i) (hB i)
  exact marked_action_bound A x u g f hb hn hw hx hu
    (fun i j k => ha i (x i (f j)) k) hxs hsep

end RelativeCoordinates

section ConditionalCounts

variable {p n w b s : ℕ}

/-- Conditional counting interface for Section 3.2. After bounding the set
of outer commutator arrays by C, bound the set of actions for fixed powers
and fixed outer commutators by B. Only actual records in these sets are
used. The powers, relative lengths and marking are charged explicitly. -/
theorem marked_conditional_bound {ι : Type*} [Finite ι] [Fact p.Prime]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (x : ∀ i, Fin d → A i) (u : ∀ i, Fin w → A i) (g : ∀ i, MulAut (A i))
    (f : Fin s → Fin d) (t : ι → SparseRecord p n d w w s b)
    (hn : ∀ i, Nat.card (A i) = p ^ n) (hw : ∀ i, Nat.card (commutator (A i)) = p ^ w)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hu : ∀ i, CentralCoordinates p (commutator (A i)) (u i))
    (hspan : ∀ i, commutator (A i) ≤
      ⁅Subgroup.closure (x i '' Set.range f), Subgroup.closure (x i '' Set.range f)⁆ ⊔
        relativeFrattini p (commutator (A i)))
    (ht : ∀ i, SparseRealizes le_rfl f (t i) (x i) (u i))
    (hsep : ∀ i j, (∃ e : A i ≃* A j, ∀ z, e (g i z) = g j (e z)) → i = j)
    (S : Set (PairSlots d → Fin w → Fin p))
    (T : OuterRecords p n d w → (Fin w → Fin w → Fin p) →
      (PairSlots d → Fin w → Fin p) → Set (Fin s → ActionSlots w b → Fin p))
    (hS : ∀ i, (t i).2.2.1 ∈ S)
    (hT : ∀ i, (t i).2.2.2 ∈ T (t i).1 (t i).2.1.1 (t i).2.2.1)
    {C B : ℕ} (hc : Nat.card S ≤ C)
    (ha : ∀ o v, ∀ c ∈ S, Nat.card (T o v c) ≤ B) :
    Nat.card ι ≤ (n+1)^d * p^(n*d + w*w + n*d) * C * B := by
  classical
  let Ω := OuterRecords p n d w × (Fin w → Fin w → Fin p) × S
  let Δ := fun q : Ω => ↥(T q.1 q.2.1 q.2.2.val)
  let _ := Fintype.ofFinite Ω
  let code : ι → (Σ q : Ω, Δ q) := fun i =>
    ⟨((t i).1, (t i).2.1.1, ⟨(t i).2.2.1, hS i⟩), ⟨(t i).2.2.2, hT i⟩⟩
  let read : (Σ q : Ω, Δ q) → ActionRecord p n d w s b := fun z =>
    (z.1.1, z.1.2.1, z.1.2.2.val, z.2.val)
  have hs : ∀ i j, code i = code j →
      ∃ e : A i ≃* A j, ∀ k, e (x i k) = x j k := by
    intro i j hij
    obtain ⟨e, he, _⟩ := reconstruct_from_action_record (hn i) (hn j) (hw i) (hx i)
      (hx j) (hu i) (hspan i) (ht i) (ht j) (congrArg read hij)
    exact ⟨e, he⟩
  have hΩ : Nat.card Ω ≤ ((n+1)^d * p^(n*d)) * (p^(w*w) * C) := by
    dsimp only [Ω]
    rw [Nat.card_prod, Nat.card_prod]
    refine Nat.mul_le_mul (card_outerRecords_le _ _ _ _) (Nat.mul_le_mul ?_ hc)
    simp only [Nat.card_fun, Nat.card_fin, pow_mul, le_refl]
  have hΔ : Nat.card (Σ q : Ω, Δ q) ≤ Nat.card Ω * B := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Ω, B := Finset.sum_le_sum fun q _ => ha _ _ _ q.2.2.property
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  refine (marked_count_of_codes A x g code hn hx hs hsep).trans ?_
  refine (Nat.mul_le_mul_right _ (hΔ.trans (Nat.mul_le_mul_right _ hΩ))).trans_eq ?_
  rw [pow_add, pow_add]
  ac_rfl

end ConditionalCounts

section OmittedOutputs

variable {w b p : ℕ} {m : Fin w → ℕ}

theorem word_mem_tail {x : Fin w → G} {a : Digits m}
    (h : ∀ i, i.val < b → (a i).val = 0) : word x a ∈ tail x b := by
  apply (tail x b).list_prod_mem
  intro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  by_cases hi : i.val < b
  · rw [h i hi, pow_zero]
    exact (tail _ _).one_mem
  · exact (tail _ _).pow_mem (mem_tail (le_of_not_gt hi)) _

/-- Words whose digits can differ only at central letters agree modulo
the center, without any assumption about the other digits. -/
theorem word_difference_central {x : Fin w → G} {a a' : Digits m}
    (h : ∀ i, a i = a' i ∨ x i ∈ Subgroup.center G) :
    (word x a)⁻¹ * word x a' ∈ Subgroup.center G := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have he : word (fun i => q (x i)) a = word (fun i => q (x i)) a' := by
    unfold word
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rcases h i with hi | hi
    · rw [hi]
    · have hi' : q (x i) = 1 := (QuotientGroup.eq_one_iff _).mpr hi
      simp only [hi', one_pow]
  rw [← QuotientGroup.ker_mk' (Subgroup.center G), MonoidHom.mem_ker,
    map_mul, map_inv, map_word, map_word, he, inv_mul_cancel]

/-- A pair of ordered action words. For early inputs only, digits at
central outputs of the second group are allowed to differ. -/
def MatchAction (b p : ℕ) (u : Fin w → G) (v : Fin w → H) (x : G) (y : H) : Prop :=
  ∀ j, ∃ a a' : Digits (fun _ : Fin w => p),
    ⁅x, u j⁆ = word u a ∧ ⁅y, v j⁆ = word v a' ∧
    (∀ k, k.val < max b j.val → (a k).val = 0) ∧
    (∀ k, a k = a' k ∨ (j.val < b ∧ v k ∈ Subgroup.center H))

theorem partialCommutators_of_match {x : Fin d → G} {y : Fin d → H}
    {u : Fin w → G} {v : Fin w → H} (h : ∀ i, MatchAction b p u v (x i) (y i)) :
    PartialCommutators (MonoidHom.fst G H) (Set.range (fun i => (x i, y i)))
      (fun j => (u j, v j)) b := by
  rintro _ ⟨i, rfl⟩ j
  obtain ⟨a, a', hx, hy, h0, he⟩ := h i j
  let z := (word v a)⁻¹ * word v a'
  have hz : z ∈ Subgroup.center H :=
    word_difference_central (fun k => (he k).imp_right And.right)
  have hz' : ((1 : G), z) ∈ Subgroup.center (G × H) ⊓ (MonoidHom.fst G H).ker := by
    refine ⟨Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro g
    exact Prod.ext ((mul_one _).trans (one_mul _).symm) (Subgroup.mem_center_iff.mp hz g.2)
  refine ⟨_, word_mem_tail h0, (1, z), hz', ?_, ?_⟩
  · intro hj
    have haa : a = a' := by
      funext k
      exact (he k).resolve_right (fun hk => (not_lt.mpr hj) hk.1)
    exact Prod.ext rfl (show (word v a)⁻¹ * word v a' = 1 by rw [haa, inv_mul_cancel])
  · rw [pair_word]
    exact Prod.ext (hx.trans (mul_one _).symm) (hy.trans (mul_inv_cancel_left _ _).symm)

/-- The concrete output-by-output comparison for Section 3.1. In particular
it suffices to match all action slots except those at the last central
output on inputs before b. The two actual group laws are compared directly,
without first choosing an identification of the preceding quotient. -/
theorem omitted_output_comparison [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    {x : Fin d → G} {y : Fin d → H} {u : Fin w → G} {v : Fin w → H}
    (hp : 0 < p)
    (hU : Nat.card (tail u 0) = p ^ w) (hV : Nat.card (tail v 0) = p ^ w)
    (hspan : tail u 0 ≤ ⁅Subgroup.closure (Set.range x), Subgroup.closure (Set.range x)⁆)
    (hpow : ∀ i, ∃ a : Digits (fun _ : Fin w => p),
      u i ^ p = word u a ∧ v i ^ p = word v a ∧ (∀ j, j ≤ i → (a j).val = 0))
    (hc : ∀ i j, i < j → ∃ a : Digits (fun _ : Fin w => p),
      ⁅x i, x j⁆ = word u a ∧ ⁅y i, y j⁆ = word v a)
    (ha : ∀ i, MatchAction b p u v (x i) (y i)) :
    ∃ e : tail u 0 ≃* tail v 0, ∀ a : tail u 0, ∀ a' : tail v 0,
      (a.val, a'.val) ∈ tail (fun j => (u j, v j)) 0 → e a = a' := by
  let z := fun i => (u i, v i)
  let X := fun i => (x i, y i)
  have hf : (tail z 0).map (MonoidHom.fst G H) = tail u 0 := by
    rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp, tail_zero]
    rfl
  have hg : (tail z 0).map (MonoidHom.snd G H) = tail v 0 := by
    rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp, tail_zero]
    rfl
  have hcard : Nat.card (tail z 0) = p ^ w := by
    refine card_of_partial_commutators (MonoidHom.fst G H) hp ?_
      (partialCommutators_of_match ha) ?_ ?_ ?_
    · intro i
      obtain ⟨a, hau, hav, hs⟩ := hpow i
      have he : z i ^ p = word z a := by
        rw [show z = (fun j => (u j, v j)) from rfl, pair_word]
        exact Prod.ext hau hav
      rw [he, ← later_bot]
      exact word_mem_later _ _ hs
    · have hc' (i j : Fin d) (hij : i < j) : ⁅X i, X j⁆ ∈ tail z 0 := by
        obtain ⟨a, hau, hav⟩ := hc i j hij
        change (⁅x i, x j⁆, ⁅y i, y j⁆) ∈ tail z 0
        rw [hau, hav, ← pair_word]
        exact word_mem_tail (fun _ h => False.elim (Nat.not_lt_zero _ h))
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hc' i j hij
      · simp
      · rw [← commutatorElement_inv]
        exact (tail z 0).inv_mem (hc' j i hji)
    · rw [hf, Subgroup.map_commutator, MonoidHom.map_closure, ← Set.range_comp]
      exact hspan
    · rw [hf, hU]
  exact graph_on_subgroups hf hg (hcard.trans hU.symm).le (hcard.trans hV.symm).le

/-- In particular, all multiplication identities in ordered digits agree
when the conclusion of `omitted_output_comparison` holds. -/
theorem same_word_products {u : Fin w → G} {v : Fin w → H}
    (h : ∃ e : tail u 0 ≃* tail v 0, ∀ a : tail u 0, ∀ a' : tail v 0,
      (a.val, a'.val) ∈ tail (fun j => (u j, v j)) 0 → e a = a')
    (a b c : Digits m) :
    word u a * word u b = word u c ↔ word v a * word v b = word v c := by
  obtain ⟨e, he⟩ := h
  let U : Digits m → tail u 0 := fun t =>
    ⟨word u t, word_mem_tail (fun _ h => False.elim (Nat.not_lt_zero _ h))⟩
  let V : Digits m → tail v 0 := fun t =>
    ⟨word v t, word_mem_tail (fun _ h => False.elim (Nat.not_lt_zero _ h))⟩
  have ht (t : Digits m) : e (U t) = V t := by
    apply he
    change (word u t, word v t) ∈ _
    rw [← pair_word]
    exact word_mem_tail (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hx : U a * U b = U c ↔ V a * V b = V c := by
    rw [← e.injective.eq_iff, map_mul, ht, ht, ht]
  simpa only [Subtype.ext_iff, Subgroup.coe_mul, U, V] using hx

end OmittedOutputs

#print axioms same_word_products
#print axioms omitted_output_comparison
#print axioms partialCommutators_of_match
#print axioms marked_conditional_bound
#print axioms marked_group_bound
#print axioms coordinates_relativeFrattini
#print axioms marked_action_bound
#print axioms reconstruct_from_action_record
#print axioms card_actionRecord_le
#print axioms card_of_partial_commutators
#print axioms card_of_action_records
#print axioms marked_sparse_bound
#print axioms marked_count_of_codes
#print axioms exists_sparse_record
#print axioms reconstruct_from_sparse_record
#print axioms card_sparseRecord_le
#print axioms exists_outer_record
#print axioms card_outerRecords_le
#print axioms OuterRealizes.paired
#print axioms inner_laws_bound
#print axioms CentralCoordinates.tail_central
#print axioms CentralCoordinates.tail_card
#print axioms CentralCoordinates.word_equiv
#print axioms exists_central_coordinates
#print axioms CentralCoordinates.extend
#print axioms derived_eq_of_span
#print axioms central_step
#print axioms Cyclic.action_quotient
#print axioms ActionData.comm_equations
#print axioms card_bound
#print axioms paired_reconstruction
#print axioms reconstruct_marked
#print axioms reconstruct_sparse
#print axioms lift_from_previous
#print axioms partial_reconstruction
#print axioms Triangular.word_bijective
#print axioms Triangular.exists_record

#print axioms ActionData.central_difference
#print axioms ActionData.cyclic
#print axioms Cyclic.action_difference
#print axioms Cyclic.comm_difference

end Porc.Reconstruct
