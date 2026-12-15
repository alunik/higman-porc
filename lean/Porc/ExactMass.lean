import Porc.Gaussian
import Porc.GroupCount
import Porc.Cocycle

/-!
Exact kernel count in §3, formula (1).

The possible extension classes in each coordinate form a vector space H i.
The potential extra central kernel at a given weight lives in V i. These
spaces, and their dimensions, need not agree across weights. The Möbius
sum is taken before passing to endpoint orbits.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.ExactMass

open Finset Module Gaussian
open scoped Classical

variable {ι : Type*} (k : Type*) [Field k]

/-- A list of independent scalar classes for each weight. -/
abbrev Frames (H : ι → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] (c : ι → ℕ) :=
  ∀ i, {x : Fin (c i) → H i // LinearIndependent k x}

/-- Endpoint changes for an automorphism group Q of the quotient. -/
abbrev Endpoints (Q : Type*) (c : ι → ℕ) :=
  Q × (∀ i, Matrix.GeneralLinearGroup (Fin (c i)) k)

/-- Independent shear parameters, one in S i for every kernel coordinate. -/
abbrev Shears (S : ι → Type*) (c : ι → ℕ) := ∀ i, Fin (c i) → S i

section Counting
variable {H V : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {c : ι → ℕ}

/-- Restricting all entries to subspaces is equivalent to forming
independent frames within those subspaces. -/
def restrictedEquiv (U : ∀ i, Submodule k (H i)) :
    {x : Frames k H c // ∀ i j, (x i).val j ∈ U i} ≃
      Frames k (fun i => ↥(U i)) c where
  toFun x i :=
    let y : Fin (c i) → U i := fun j => ⟨(x.val i).val j, x.property i j⟩
    ⟨y, LinearIndependent.of_comp (U i).subtype (x.val i).property⟩
  invFun x :=
    ⟨fun i => ⟨(U i).subtype ∘ (x i).val,
      (x i).property.map' (U i).subtype (LinearMap.ker_eq_bot.mpr (U i).subtype_injective)⟩,
      fun i j => ((x i).val j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An exact class has no extra central kernel in any output weight. -/
abbrev Exact (A : Frames k H c → ∀ i, Submodule k (V i)) :=
  {x : Frames k H c // ∀ i, A x i = ⊥}

variable [Fintype k] [Fintype ι] [DecidableEq ι]
  [∀ i, Finite (H i)] [∀ i, Finite (V i)] [∀ i, Fintype (Submodule k (V i))]

/-- Detection with a different ambient space at every weight. -/
theorem detection (A : ∀ i, Submodule k (V i)) :
    (∑ Y : ∀ i, Submodule k (V i),
       if ∀ i, Y i ≤ A i then ∏ i, mu (Fintype.card k) (finrank k (Y i)) else 0) =
      if ∀ i, A i = ⊥ then 1 else 0 := by
  rw [← sum_filter, sum_subtype
    (p := fun Y : ∀ i, Submodule k (V i) => ∀ i, Y i ≤ A i) _ (fun _ => by simp)]
  let e := Equiv.subtypePiEquivPi (p := fun i (U : Submodule k (V i)) => U ≤ A i)
  let f (Y : ∀ i, {U : Submodule k (V i) // U ≤ A i}) :=
    ∏ i, mu (Fintype.card k) (finrank k (Y i).val)
  refine (e.sum_comp f).trans ?_
  unfold f
  rw [← Fintype.prod_sum (fun i (U : {U : Submodule k (V i) // U ≤ A i}) =>
        mu (Fintype.card k) (finrank k U.val))]
  simp_rw [sum_mu_le]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem card_test {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (Nat.card {x : X // P x} : ℚ) = ∑ x : X, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
  simp

/-- Möbius inversion and the count with all endpoint identifications fixed.
The hypothesis is precisely that every subspace lifting test holds
coordinate by coordinate in the indicated linear subspaces U. -/
theorem card_exact (A : Frames k H c → ∀ i, Submodule k (V i))
    (U : (∀ i, Submodule k (V i)) → ∀ i, Submodule k (H i))
    (htest : ∀ (x : Frames k H c) Y, (∀ i, Y i ≤ A x i) ↔
      ∀ i j, (x i).val j ∈ U Y i) :
    (Nat.card (Exact k A) : ℚ) =
      ∑ Y : ∀ i, Submodule k (V i), ∏ i,
       mu (Fintype.card k) (finrank k (Y i)) *
       lists (Fintype.card k) (finrank k (U Y i)) (c i) := by
  let := Fintype.ofFinite (Frames k H c)
  rw [card_test (fun x => ∀ i, A x i = ⊥)]
  have hsum (x : Frames k H c) := (detection k (A x)).symm
  refine (sum_congr rfl (fun x _ => hsum x)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  have he : (Nat.card {x : Frames k H c // ∀ i, Y i ≤ A x i} : ℚ) =
      ∏ i, lists (Fintype.card k) (finrank k (U Y i)) (c i) := by
    let e : {x : Frames k H c // ∀ i, Y i ≤ A x i} ≃
        {x : Frames k H c // ∀ i j, (x i).val j ∈ U Y i} :=
      Equiv.subtypeEquiv (Equiv.refl (Frames k H c)) (fun x => htest x Y)
    rw [Nat.card_congr (e.trans (restrictedEquiv k (U Y))), Nat.card_pi, Nat.cast_prod]
    exact prod_congr rfl (fun i _ => card_independent k (U Y i) (c i))
  rw [prod_mul_distrib, ← he, card_test, mul_sum]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

end Counting

section Normalization

variable [Fintype k] [Fintype ι] [DecidableEq ι] {c : ι → ℕ}
  {H V : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Finite (H i)] [∀ i, Finite (V i)] [∀ i, Fintype (Submodule k (V i))]

omit [DecidableEq ι] in
/-- Actual endpoint changes contribute the automorphism order of the
quotient and one general linear group for each weight. -/
theorem endpoints_card (Q : Type*) (c : ι → ℕ) :
    (Nat.card (Endpoints k Q c) : ℚ) =
      (Nat.card Q : ℚ) * ∏ i, G (Fintype.card k) (c i) := by
  rw [Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  exact congrArg (_ * ·) (prod_congr rfl (fun i _ => card_GL k (c i)))

omit [Field k] [DecidableEq ι] in
/-- A list of c i independent shear parameters at each weight. -/
theorem shears_card (S : ι → Type*) (c e : ι → ℕ)
    (hS : ∀ i, Nat.card (S i) = Fintype.card k ^ e i) :
    (Nat.card (Shears S c) : ℚ) = ∏ i, (Fintype.card k : ℚ) ^ (c i * e i) := by
  rw [Nat.card_pi, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.card_fun, Nat.card_fin, hS, ← pow_mul, Nat.cast_pow, Nat.mul_comm]

/-- Formula (1) at the level of labelled endpoint classes. -/
theorem normalized (Q : Type*) (S : ι → Type*) (e : ι → ℕ)
    (hS : ∀ i, Nat.card (S i) = Fintype.card k ^ e i)
    (A : Frames k H c → ∀ i, Submodule k (V i))
    (U : (∀ i, Submodule k (V i)) → ∀ i, Submodule k (H i))
    (htest : ∀ (x : Frames k H c) Y, (∀ i, Y i ≤ A x i) ↔
      ∀ i j, (x i).val j ∈ U Y i) :
    ((Nat.card (Exact k A) : ℚ) / Nat.card (Endpoints k Q c)) / Nat.card (Shears S c) =
    ((1 : ℚ) / Nat.card Q) * ∑ Y : ∀ i, Submodule k (V i), ∏ i,
       mu (Fintype.card k) (finrank k (Y i)) *
       (Fintype.card k : ℚ) ^ (-((c i : ℤ) * (e i : ℤ))) *
       coeff (Fintype.card k) (finrank k (U Y i)) (c i) := by
  rw [card_exact k A U htest, endpoints_card k Q, shears_card k S c e hS, sum_div,
    sum_div, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have h (i : ι) :
      mu (Fintype.card k) (finrank k (Y i)) *
        (Fintype.card k : ℚ) ^ (-((c i : ℤ) * (e i : ℤ))) *
        coeff (Fintype.card k) (finrank k (U Y i)) (c i) =
      (mu (Fintype.card k) (finrank k (Y i)) *
        lists (Fintype.card k) (finrank k (U Y i)) (c i)) /
        (G (Fintype.card k) (c i) * (Fintype.card k : ℚ) ^ (c i * e i)) := by
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, coeff]
    ring
  rw [prod_congr rfl (fun i _ => h i), prod_div_distrib, prod_mul_distrib
    (f := fun i => G (Fintype.card k) (c i))]
  ring

/-- The stabilizer in the endpoint action is the quotient of the middle
automorphism group by the shear subgroup. No individual lift test is
assumed invariant under the endpoint action. -/
theorem orbit_mass (Q : Type*) [Group Q] [Finite Q] (S : ι → Type*) (e : ι → ℕ)
    (hS : ∀ i, Nat.card (S i) = Fintype.card k ^ e i)
    (A : Frames k H c → ∀ i, Submodule k (V i))
    (U : (∀ i, Submodule k (V i)) → ∀ i, Submodule k (H i))
    (htest : ∀ (x : Frames k H c) Y, (∀ i, Y i ≤ A x i) ↔
      ∀ i j, (x i).val j ∈ U Y i)
    [MulAction (Endpoints k Q c) (Exact k A)]
    [Fintype (Quotient (MulAction.orbitRel (Endpoints k Q c) (Exact k A)))]
    (M : Exact k A → Type*) [∀ x, Group (M x)]
    (f : ∀ x, M x →* MulAction.stabilizer (Endpoints k Q c) x)
    (hf : ∀ x, Function.Surjective (f x))
    (hk : ∀ x, ↥(f x).ker ≃ Shears S c) :
    (∑ o : Quotient (MulAction.orbitRel (Endpoints k Q c) (Exact k A)),
      (1 : ℚ) / Nat.card (M o.out)) =
    ((1 : ℚ) / Nat.card Q) * ∑ Y : ∀ i, Submodule k (V i), ∏ i,
       mu (Fintype.card k) (finrank k (Y i)) *
       (Fintype.card k : ℚ) ^ (-((c i : ℤ) * (e i : ℤ))) *
       coeff (Fintype.card k) (finrank k (U Y i)) (c i) := by
  rw [← normalized k Q S e hS A U htest,
    ← GroupCount.sum_inv_stabilizer (Endpoints k Q c) (Exact k A), sum_div]
  refine sum_congr rfl fun o _ => ?_
  rw [← Subgroup.card_ker_mul_card_of_surjective (hf o.out), Nat.card_congr (hk o.out),
    Nat.cast_mul]
  ring

end Normalization

#print axioms detection
#print axioms card_exact
#print axioms normalized
#print axioms orbit_mass

section Scalar

open Cocycle

variable {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (g : MulAut G)
  (a b : (ZMod p)ˣ)

/-- The potential excess kernel in the quotient, written additively. -/
def Central := Additive ↥(Top.C p g b)

instance : AddCommGroup (Central p g b) :=
  let _ : CommGroup ↥(Top.C p g b) :=
    { (inferInstance : Group ↥(Top.C p g b)) with
      mul_comm := fun x y => Subtype.ext
        (Subgroup.mem_center_iff.mp (Top.Z_le_center p g b (Top.C_le_Z p g b y.property)) x) }
  inferInstanceAs (AddCommGroup (Additive ↥(Top.C p g b)))

instance : Module (ZMod p) (Central p g b) :=
  AddCommGroup.zmodModule (fun x => by
    change (x.toMul ^ p : ↥(Top.C p g b)) = 1
    exact Subtype.ext ((Top.mem_Z p g b).mp (Top.C_le_Z p g b x.toMul.property)).2.1)

instance [Finite G] : Finite (Central p g b) :=
  inferInstanceAs (Finite (Additive ↥(Top.C p g b)))

variable {p g a b}

/-- Projection to the base group, with the type of the central input explicit. -/
def elt (y : Central p g b) : G := y.toMul.val

theorem elt_mem (y : Central p g b) : elt y ∈ Top.C p g b := y.toMul.property

/-- Lifting in the scalar model depends only on the class. -/
theorem scalar_image_eq (d d' : ScalarPair g a) (b : (ZMod p)ˣ)
    (h : classOf d' = classOf d) :
    (Top.Z p d'.lift b).map d'.proj = (Top.Z p d.lift b).map d.proj := by
  obtain ⟨e⟩ := (class_eq_iff_iso d d').mp h
  rw [← Top.map_Z_equiv p b (g := d.lift) (g' := d'.lift) e.val e.property.2.2,
    Subgroup.map_map]
  congr 1
  exact MonoidHom.ext e.property.1

def representative (u : H g a) : ScalarPair g a := (class_surjective g a u).choose

theorem class_representative (u : H g a) : classOf (representative u) = u :=
  (class_surjective g a u).choose_spec

/-- The central elements that lift for a single scalar class. -/
def image (u : H g a) (b : (ZMod p)ˣ) : Submodule (ZMod p) (Central p g b) :=
  let d := representative u
  let L := (Top.Z p d.lift b).map d.proj
  AddSubgroup.toZModSubmodule p ({
    carrier := {y | elt y ∈ L}
    zero_mem' := L.one_mem
    add_mem' := fun hy hz => L.mul_mem hy hz
    neg_mem' := fun hy => L.inv_mem hy
  } : AddSubgroup (Central p g b))

theorem mem_image (d : ScalarPair g a) (y : Central p g b) :
    y ∈ image (classOf d) b ↔ elt y ∈ (Top.Z p d.lift b).map d.proj := by
  rw [← scalar_image_eq d (representative (classOf d)) b (class_representative _)]
  rfl


variable (g a)

private def zAt (x y : G) : Marked g a →ₗ[ZMod p] ZMod p where
  toFun m := (markedEquiv g a m).z x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tAt (x : G) : Marked g a →ₗ[ZMod p] ZMod p where
  toFun m := (markedEquiv g a m).t x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def powerAt (x : G) (n : ℕ) : Marked g a →ₗ[ZMod p] ZMod p :=
  ∑ i ∈ range n, zAt g a (x ^ i) x

private theorem powerAt_apply (x : G) (n : ℕ) (m : Marked g a) :
    powerAt g a x n m = (markedEquiv g a m).powerTerm x n := by
  rw [powerAt, LinearMap.sum_apply]
  rfl

/-- The three homogeneous tests on normalized cocycles with a marked lift. -/
def markedTest (y : Central p g b) : Submodule (ZMod p) (Marked g a) :=
  (⨅ z : G, LinearMap.ker (zAt g a (elt y) z - zAt g a z (elt y))) ⊓
  (LinearMap.ker (powerAt g a (elt y) p) ⊓
   ⨅ _ : a = b, LinearMap.ker (tAt g a (elt y) - powerAt g a (elt y) (b : ZMod p).val))

theorem mem_markedTest (y : Central p g b) (m : Marked g a) :
    m ∈ markedTest g a y ↔
      y ∈ image (classOf (markedEquiv g a m)) b := by
  let d := markedEquiv g a m
  have h : elt y ∈ (Top.Z p d.lift b).map d.proj ↔
      ∃ u, (⟨elt y, u⟩ : d.Total) ∈ Top.Z p d.lift b := by
    constructor
    · rintro ⟨⟨z,u⟩,hz,hzu⟩
      change z = elt y at hzu
      exact ⟨u,hzu ▸ hz⟩
    · rintro ⟨u,hu⟩
      exact ⟨⟨elt y,u⟩, hu, rfl⟩
  rw [mem_image, h, lifts_weight_iff p g a b d (elt y) (Top.C_le_Z p g b (elt_mem y))]
  simp only [markedTest, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero, powerAt_apply]
  rfl

/-- The subspace of scalar classes in which a given central element lifts. -/
def scalarTest (y : Central p g b) : Submodule (ZMod p) (H g a) :=
  (markedTest g a y).map (LinearMap.range (changes g a)).mkQ

variable {g a}

theorem mem_scalarTest (y : Central p g b) (u : H g a) :
    u ∈ scalarTest g a y ↔ y ∈ image u b := by
  have h (m : Marked g a) :
      classOf (markedEquiv g a m) = (LinearMap.range (changes g a)).mkQ m := by
    rw [classOf, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨m,hm, rfl⟩
    rw [← h]
    exact (mem_markedTest g a y m).mp hm
  · obtain ⟨m,rfl⟩ := (LinearMap.range (changes g a)).mkQ_surjective u
    intro hu
    exact ⟨m, (mem_markedTest g a y m).mpr (by rw [h]; exact hu), rfl⟩

end Scalar

section Family

open Cocycle

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : MulAut G)
    (w : ι → (ZMod p)ˣ) (c : ι → ℕ)

/-- Independent coordinate classes, grouped by weight. -/
abbrev Data := Frames (ZMod p) (fun i => H g (w i)) c

/-- Elements of the potential excess kernel admitting lifts in every coordinate. -/
def excess (x : Data g w c) (i : ι) : Submodule (ZMod p) (Central p g (w i)) :=
  ⨅ j, ⨅ l, image ((x j).val l) (w i)

/-- The space H_{Y,a} of scalar classes passing all tests Y. -/
def simultaneous (Y : ∀ i, Submodule (ZMod p) (Central p g (w i))) (j : ι) :
    Submodule (ZMod p) (H g (w j)) :=
  ⨅ i, ⨅ y : Y i, scalarTest g (w j) y.val

theorem simultaneous_iff (x : Data g w c) (Y : ∀ i, Submodule (ZMod p) (Central p g (w i))) :
    (∀ i, Y i ≤ excess g w c x i) ↔ ∀ j l, (x j).val l ∈ simultaneous g w Y j := by
  simp only [simultaneous, Submodule.mem_iInf, mem_scalarTest]
  constructor
  · intro h j l i y
    have hy := h i y.property
    simp only [excess, Submodule.mem_iInf] at hy
    exact hy j l
  · intro h i y hy
    simp only [excess, Submodule.mem_iInf]
    exact fun j l => h j l i ⟨y,hy⟩

/-- The shear of one scalar coordinate, fixing both endpoints. -/
abbrev Shear (i : ι) := ↥(LinearMap.ker (changes g (w i)))

theorem shear_order [Finite G] (i : ι) :
    Nat.card (Shear g w i) = Fintype.card (ZMod p) ^ Top.e p g (w i) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), finrank_ker_changes,
    Nat.card_eq_fintype_card]


/-- Automorphisms preserving the marked quotient. -/
abbrev QuotientAut := ↥(Subgroup.centralizer ({g} : Set (MulAut G)))

/-- The exact coordinate classes at the prescribed weights and multiplicities. -/
abbrev ExactData := Exact (ZMod p) (excess g w c)

variable [Finite G] [Fintype ι] [DecidableEq ι]

instance finiteClass (a : (ZMod p)ˣ) : Finite (H g a) := by
  let _ : Finite (Marked g a) := inferInstanceAs (Finite ↥(LinearMap.ker (defect g a)))
  exact Finite.of_surjective _ (LinearMap.range (changes g a)).mkQ_surjective

instance subFintype (a : (ZMod p)ˣ) :
    Fintype (Submodule (ZMod p) (Central p g a)) :=
  Fintype.ofFinite _

/-- Formula (1) with the actual quotient group, marked classes and central
lift tests. No hypothesis of linearity or dimension of the lift tests is used. -/
theorem exact_mass :
    ((Nat.card (ExactData g w c) : ℚ) / Nat.card (Endpoints (ZMod p) (QuotientAut g) c)) /
      Nat.card (Shears (Shear g w) c) =
    ((1 : ℚ) / Nat.card (QuotientAut g)) *
      ∑ Y : ∀ i, Submodule (ZMod p) (Central p g (w i)), ∏ i,
       mu p (finrank (ZMod p) (Y i)) *
       (p : ℚ) ^ (-((c i : ℤ) * (Top.e p g (w i) : ℤ))) *
       coeff p (finrank (ZMod p) (simultaneous g w Y i)) (c i) := by
  simpa only [ZMod.card] using
    normalized (ZMod p) (QuotientAut g) (Shear g w) (fun i => Top.e p g (w i))
      (shear_order g w) (excess g w c) (simultaneous g w) (simultaneous_iff g w c)

/-- Endpoint automorphism group of a fixed marked quotient and diagonal kernel. -/
abbrev AutEnds := Endpoints (ZMod p) (QuotientAut g) c

/-- Formula (1) as a sum over orbits, given the endpoint action,
its restriction homomorphism and the identification of its kernel. -/
theorem exact_orbit_mass
    [MulAction (AutEnds g c (p := p)) (ExactData g w c)]
    [Fintype (Quotient (MulAction.orbitRel (AutEnds g c (p := p)) (ExactData g w c)))]
    (M : ExactData g w c → Type*) [∀ x, Group (M x)]
    (f : ∀ x, M x →* MulAction.stabilizer (AutEnds g c (p := p)) x)
    (hf : ∀ x, Function.Surjective (f x))
    (hk : ∀ x, ↥(f x).ker ≃ Shears (Shear g w) c) :
    (∑ o : Quotient (MulAction.orbitRel (AutEnds g c (p := p)) (ExactData g w c)),
      (1 : ℚ) / Nat.card (M o.out)) =
    ((1 : ℚ) / Nat.card (QuotientAut g)) *
      ∑ Y : ∀ i, Submodule (ZMod p) (Central p g (w i)), ∏ i,
       mu p (finrank (ZMod p) (Y i)) *
       (p : ℚ) ^ (-((c i : ℤ) * (Top.e p g (w i) : ℤ))) *
       coeff p (finrank (ZMod p) (simultaneous g w Y i)) (c i) := by
  simpa only [ZMod.card] using
    orbit_mass (ZMod p) (QuotientAut g) (Shear g w) (fun i => Top.e p g (w i))
      (shear_order g w) (excess g w c) (simultaneous g w) (simultaneous_iff g w c)
      M f hf hk

end Family

#print axioms exact_mass
#print axioms exact_orbit_mass

#print axioms mem_scalarTest
#print axioms simultaneous_iff
#print axioms shear_order

end Porc.ExactMass
