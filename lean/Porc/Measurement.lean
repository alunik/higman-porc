import Porc.GroupHistogram
import Porc.Cocycle
import Porc.LabelledMass
import Porc.Product

/-! A specific measurement on isomorphism classes of groups with an automorphism.
The residual length is allowed to run from 0 to 45. At 45 the order is p^78.
All product coordinates, including dummy labels, are retained. -/
noncomputable section
namespace Porc.Measurement
open Filter GroupHistogram Weights
open scoped Classical

abbrev I := Slot Alphabet
abbrev Entry := I × I
abbrev Vertex := Fin 15 ⊕ Fin 15

noncomputable instance slots : Fintype I := Fintype.ofFinite _
noncomputable instance slotOrder : LinearOrder I :=
  LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective

def mon (s : Entry) := s.1.val + s.2.val
abbrev Target := Set.range mon
def π : Entry → Target := Set.rangeFactorization mon
theorem onto : Function.Surjective π := Set.rangeFactorization_surjective

def x : I := letter none
def y (i : Vertex) : I := letter (some i)
def mult (j : I) : ℕ := if j = x then 3 else if j.val.card ≤ 1 then 1 else 0

def tests (u : Target → ℤ) : Prop :=
  (∀ i : Fin 15, u (π (x,y (.inl i))) = 2) ∧
  (∀ j : Fin 15, u (π (x,y (.inr j))) = 1) ∧
  Incidence.Tests (fun i j =>
    u (π (x,pair (some (.inl i)) (some (.inr j)))) = 1)

structure Item (p : ℕ) where
  r : Fin 46
  obj : Object (r.val+33) p
  labels : I → (ZMod p)ˣ

def chooseTop {p : ℕ} (z : Item p) : Prop :=
  Function.Injective z.labels ∧
  (∀ i, multiplicity _ p z.obj (z.labels i) = mult i) ∧
  (∀ a, a ∉ Set.range z.labels → multiplicity _ p z.obj a = 0)

def prodLabel {p : ℕ} (z : Item p) (s : Entry) := z.labels s.1 * z.labels s.2
abbrev Out {p : ℕ} (z : Item p) := Set.range (prodLabel z)
def σ (p : ℕ) (z : Item p) : Entry → Out z := Set.rangeFactorization (prodLabel z)
theorem onto' (p : ℕ) (z : Item p) : Function.Surjective (σ p z) :=
  Set.rangeFactorization_surjective


def eigendim (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    (g : MulAut G) (a : (ZMod p)ˣ) : ℤ :=
  Module.finrank (ZMod p) (LinearMap.ker (Cocycle.pull (ZMod p) g - (a : ZMod p) • LinearMap.id))

def θ (p : ℕ) (z : Item p) (c : Out z) : ℤ :=
  if hp : p.Prime then
    @eigendim p ⟨hp⟩ _ z.obj.out.val.2 (automorphism z.obj.out) c.val
  else 0

def wt (p : ℕ) (z : Item p) (r : ℕ) : ℚ :=
  if z.r.val = r then weight _ p z.obj else 0

instance finiteItems (p : ℕ) [Fact p.Prime] : Finite (Item p) := by
  let f : Item p → Σ r : Fin 46, Object (r.val+33) p × (I → (ZMod p)ˣ) :=
    fun z => ⟨z.r,z.obj,z.labels⟩
  apply Finite.of_injective f
  rintro ⟨r,o,l⟩ ⟨r',o',l'⟩ h
  simp only [f, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

def items (p : ℕ) : Finset (Item p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite (Item p)
    Finset.univ.filter chooseTop
  else ∅

def vector (p : ℕ) : Item p → Target → ℤ :=
  Product.coordinates onto (σ p) (θ p)

def mass (p : ℕ) : ℚ :=
  ∑ z ∈ (items p).filter (fun z => ExactTable z.labels ∧ tests (vector p z)), wt p z 45


theorem pattern {p : ℕ} (z : Item p) :
    Product.SamePattern π (σ p z) ↔ ExactTable z.labels := by
  simp only [Product.SamePattern, ExactTable, π, σ, Set.rangeFactorization,
    Subtype.mk.injEq, mon, prodLabel, Prod.forall]
  simp only [iff_comm]


def raw (r : ℕ) (v : Target → ℕ) (p : ℕ) : ℚ :=
  Product.rawSum π (σ p) (θ p) (items p) (wt p) (p : ℚ) (Gaussian.mu p) (Gaussian.G p) v r

def joint (u : Target → ℤ) (p : ℕ) : ℚ :=
  Product.jointMass onto (σ p) (θ p) (items p) (wt p) 45 u

theorem mass_sum (p : ℕ) (Θ : Finset (Target → ℤ))
    (hs : ∀ z ∈ items p, Product.SamePattern π (σ p z) → vector p z ∈ Θ) :
    mass p = ∑ u ∈ Θ.filter tests, joint u p := by
  have hi (u : Target → ℤ) :
      joint u p = ∑ z ∈ items p, if ExactTable z.labels then
        (if vector p z = u then wt p z 45 else 0) else 0 := by
    simp only [joint,Product.jointMass,Finset.sum_filter,pattern,vector]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ExactTable a.labels <;> by_cases hu : Product.coordinates onto (σ p) (θ p) a = u <;> simp [ha, hu]
  simp_rw [hi]
  unfold mass
  rw [Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases he : ExactTable z.labels
  · have hu := hs z hz ((pattern z).mpr he)
    simp only [he, ite_true, true_and]
    rw [Finset.sum_ite_eq]
    simp [hu]
  · simp [he]

def SupportBound : Prop :=
  ∃ Θ : Finset (Target → ℤ), ∀ᶠ p in onePrimes,
    ∀ z ∈ items p, Product.SamePattern π (σ p z) → vector p z ∈ Θ

theorem admissible (hb : SupportBound)
    (h : ∀ r ≤ 45, ∀ v : Target → ℕ, Function.Injective v → (∀ i, r < v i) →
      Admissible (raw r v)) : Admissible mass := by
  obtain ⟨Θ,hs⟩ := hb
  have hJ := Product.admissible_from_raw onto onto' θ items wt 45 Θ hs h
  apply (Admissible.sum (Θ.filter tests) (F := joint)
    (fun u hu => hJ 45 le_rfl u (Finset.mem_filter.mp hu).1)).congr
  filter_upwards [hs] with p hp
  exact (mass_sum p Θ hp).symm

#print axioms admissible
end Porc.Measurement
