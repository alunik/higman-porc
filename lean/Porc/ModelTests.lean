import Porc.ModelMass
import Porc.Quadratic

/-!
Pullback along an equivariant isomorphism preserves the measured eigenspaces.
For the explicit models the mixed cubic probes impose exactly the incidence
conditions on the dual images. This computation starts with arbitrary
surjections, without imposing incidence on them.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Cocycle

variable (k : Type*) [Field k] {G H : Type*} [Group G] [Group H]

def alongTwo (e : G ≃* H) : Z k H →ₗ[k] Z k G where
  toFun z := ⟨fun x y => z.val (e x) (e y), by
    refine ⟨fun x => ?_, fun x => ?_, fun x y w => ?_⟩
    · simp only [map_one]
      exact z.property.1 _
    · simp only [map_one]
      exact z.property.2.1 _
    · simp only [map_mul]
      exact z.property.2.2 _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restrict cohomology along a group isomorphism. -/
def along (e : G ≃* H) : E k H →ₗ[k] E k G :=
  (LinearMap.range (boundary k H)).mapQ _ (alongTwo k e) <| by
    rintro _ ⟨r,rfl⟩
    let t : N k G := ⟨fun x => r.val (e x), by
      change r.val (e 1) = 0
      rw [map_one]
      exact r.property⟩
    refine ⟨t,Subtype.ext ?_⟩
    funext x y
    change r.val (e (x * y)) - r.val (e x) - r.val (e y) =
      r.val (e x * e y) - r.val (e x) - r.val (e y)
    rw [map_mul]

theorem along_symm (e : G ≃* H) (v : E k H) : along k e.symm (along k e v) = v := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (boundary k H)).mkQ_surjective v
  change (LinearMap.range (boundary k H)).mkQ (alongTwo k e.symm (alongTwo k e z)) = _
  apply congrArg (LinearMap.range (boundary k H)).mkQ
  apply Subtype.ext
  funext x y
  change z.val (e (e.symm x)) (e (e.symm y)) = z.val x y
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable (g : MulAut G) (h : MulAut H)
  (e : G ≃* H) (he : ∀ x, e (g x) = h (e x))

include he in
theorem along_pull (v : E k H) : pull k g (along k e v) = along k e (pull k h v) := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (boundary k H)).mkQ_surjective v
  let Q := (LinearMap.range (boundary k G)).mkQ
  change Q (pullTwo g (alongTwo k e z)) = Q (alongTwo k e (pullTwo h z))
  apply congrArg Q
  apply Subtype.ext
  funext x y
  change z.val (e (g x)) (e (g y)) = z.val (h (e x)) (h (e y))
  rw [he, he]

abbrev PullKernel (g : MulAut G) (a : k) :=
  LinearMap.ker (pull k g - a • LinearMap.id)

def alongKernel (he : ∀ x, e (g x) = h (e x)) (a : k) :
    PullKernel k h a →ₗ[k] PullKernel k g a where
  toFun v := ⟨along k e v.val, by
    have hv := v.property
    change pull k h v.val - a • v.val = 0 at hv
    change pull k g (along k e v.val) - a • along k e v.val = 0
    rw [along_pull k g h e he, sub_eq_zero.mp hv, map_smul, sub_self]⟩
  map_add' v w := Subtype.ext (map_add (along k e) v.val w.val)
  map_smul' b v := Subtype.ext (map_smul (along k e) b v.val)

def kernelEquiv (he : ∀ x, e (g x) = h (e x)) (a : k) :
    PullKernel k h a ≃ₗ[k] PullKernel k g a where
  __ := alongKernel k g h e he a
  invFun := alongKernel k h g e.symm (fun y => e.injective (by
    rw [MulEquiv.apply_symm_apply, he, MulEquiv.apply_symm_apply])) a
  left_inv v := Subtype.ext (along_symm k e v.val)
  right_inv v := Subtype.ext (along_symm k e.symm v.val)

end Porc.Cocycle

namespace Porc.Measurement

open Weights
variable {p : ℕ} [Fact p.Prime]

theorem eigendim_equiv {G H : Type} [Group G] [Group H] (g : MulAut G) (h : MulAut H)
    (e : G ≃* H) (he : ∀ x, e (g x) = h (e x)) (a : (ZMod p)ˣ) :
    eigendim p g a = eigendim p h a :=
  congrArg (fun n : ℕ => (n : ℤ)) (Cocycle.kernelEquiv (ZMod p) g h e he a.val).finrank_eq.symm

/-- In an exact table the chosen representative of an output coordinate
has the same product as the requested ordered pair of slots. -/
theorem vector_at {z : Item p} (h : ExactTable z.labels) (s : Entry) :
    vector p z (π s) =
      @eigendim p _ _ z.obj.out.val.2 (GroupHistogram.automorphism z.obj.out) (prodLabel z s) := by
  have hs : σ p z (Function.surjInv onto (π s)) = σ p z s :=
    ((pattern z).mpr h _ _).mp (Function.surjInv_eq onto (π s))
  unfold vector Product.coordinates
  rw [hs, θ, dite_eq_left (Fact.out : p.Prime)]
  rfl

end Porc.Measurement

namespace Porc.Surjections

open Porc.Weights Porc.Incidence
open Porc.Measurement (Item Entry vector π eigendim x y tests)
open Module

variable {p : ℕ} [Fact p.Prime]

abbrev rawMaps (s : Families (ZMod p)) (i : Index) :
    V3 (ZMod p) →ₗ[ZMod p] Target (ZMod p) (dim i) :=
  (s i).val

def rawMarked (L : Labels (ZMod p)) (s : Families (ZMod p)) : MulAut (Model (rawMaps s)) :=
  Model.diag (rawMaps s) (xWeight L) (yWeight L)

/-- The isomorphism here is defined even if the dual images have not
yet been tested for incidence. -/
abbrev RawRealization {X : Type*} (L : Labels (ZMod p)) (s : Families (ZMod p))
    (z : GroupCount.FixedPairs X) :=
  {e : @MulEquiv (Model (rawMaps s)) X inferInstance z.val.2.toMul //
    ∀ a, e (rawMarked L s a) = z.val.1 (e a)}

section Transport

variable {z : Item p} {L : Labels (ZMod p)} {s : Families (ZMod p)}
  (e : RawRealization L s z.obj.out) (hl : z.labels = L.val)

include e hl

theorem raw_vector (q : Entry) :
    vector p z (π q) = eigendim p (rawMarked L s) (L.val q.1 * L.val q.2) := by
  have h : ExactTable z.labels := hl.symm ▸ L.property.1
  rw [Measurement.vector_at h q]
  have he := @Measurement.eigendim_equiv p _ _ _ _ z.obj.out.val.2
    (rawMarked L s) (GroupHistogram.automorphism z.obj.out) e.val e.property
    (Measurement.prodLabel z q)
  rw [← he, Measurement.prodLabel, hl]

theorem raw_cubic (i j : Fin 15) :
    vector p z (π (x, pair (some (.inl i)) (some (.inr j)))) =
      (finrank (ZMod p) (((images s).1 i).val ⊓ ((images s).2 j).val :
        Submodule (ZMod p) (Dual (ZMod p) (V3 (ZMod p)))) : ℤ) := by
  rw [raw_vector e hl]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (Probe.dimension_of_table (rawMaps s) (.inl i) (.inr j) L.val L.property.1 L.property.2
      (by simp) (s (.inl i)).property (s (.inr j)).property)

theorem raw_incidence :
    Incidence.Tests (fun i j : Fin 15 =>
      vector p z (π (x, pair (some (.inl i)) (some (.inr j)))) = 1) ↔
      Incidence.Tests (incidence (images s)) := by
  have he : (fun i j : Fin 15 =>
      vector p z (π (x, pair (some (.inl i)) (some (.inr j)))) = 1) =
      incidence (images s) := by
    funext i j
    rw [raw_cubic e hl]
    exact propext (by exact_mod_cast Iff.rfl)
  rw [he]

theorem realizes_of_raw (ht : tests (vector p z)) : realizes z :=
  ⟨L, hl, ⟨s, (raw_incidence e hl).mp ht.2.2⟩, ⟨e⟩⟩

theorem raw_quadratic (i : Index) :
    vector p z (π (x, y i)) = ((3 - dim i : ℕ) : ℤ) := by
  rw [raw_vector e hl]
  have h := Quadratic.dimension_of_table (rawMaps s) i L.val L.property.1 L.property.2
    (fun j => (s j).property)
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  exact congrArg (fun n : ℕ => (n : ℤ)) h

/-- On this family the two quadratic dimensions are automatic. Only the
mixed cubic tests constrain the maps. -/
theorem tests_iff : tests (vector p z) ↔ Incidence.Tests (incidence (images s)) := by
  refine ⟨fun h => (raw_incidence e hl).mp h.2.2, fun h => ?_⟩
  exact ⟨fun i => raw_quadratic e hl (.inl i), fun j => raw_quadratic e hl (.inr j),
    (raw_incidence e hl).mpr h⟩

end Transport

theorem realizes_tests {z : Item p} (h : realizes z) : tests (vector p z) := by
  obtain ⟨L,hl,s,⟨e⟩⟩ := h
  exact (tests_iff (z := z) (s := s.val) (L := L) e hl).mpr s.property

/-- The only remaining implication for classification is the existence of
a model with the given labels. No rank or incidence conditions need to be
imposed on the output surjections. -/
def RawClassification : Prop :=
  ∃ B : ℕ, ∀ p ≥ B, ∀ [Fact p.Prime], ∀ z : Item p, z.r.val = 45 →
    Measurement.chooseTop z → ExactTable z.labels → tests (vector p z) →
      ∃ L : Labels (ZMod p), z.labels = L.val ∧
        ∃ s : Families (ZMod p), Nonempty (RawRealization L s z.obj.out)

theorem classification_of_raw (h : RawClassification) : Classification := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B, ?_⟩
  intro p hp hprime z hz
  constructor
  · rintro ⟨ht,he,hv⟩
    obtain ⟨L,hl,s,⟨e⟩⟩ := hB p hp z hz ht he hv
    exact realizes_of_raw (z := z) e hl hv
  · intro hr
    exact ⟨realizes_chooseTop hr, realizes_exact hr, realizes_tests hr⟩

#print axioms Porc.Surjections.tests_iff
#print axioms Porc.Surjections.realizes_tests
#print axioms Porc.Surjections.classification_of_raw

#print axioms Porc.Measurement.eigendim_equiv
#print axioms Porc.Measurement.vector_at
#print axioms Porc.Surjections.raw_cubic
#print axioms Porc.Surjections.realizes_of_raw

end Porc.Surjections

