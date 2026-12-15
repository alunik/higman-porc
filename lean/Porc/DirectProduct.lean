import Porc.Elementary
import Porc.Kernel
import Mathlib.LinearAlgebra.StdBasis

/-!
Scalar central extensions of a direct product. The mixed coordinate is the
commutator of two lifts from distinct factors. We retain the two groups as
its domain and express linearity by additivity for multiplication in each
argument. This avoids choosing bases of any Frattini quotients.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.DirectProduct

open Cocycle

variable {k A P : Type*} [Field k] [Group A] [Group P]

/-- Cross pairings with values in the additive group of the field. -/
def Mixed (k A P : Type*) [Field k] [Group A] [Group P] :
    Submodule k (A → P → k) where
  carrier := {B | (∀ x y u, B (x * y) u = B x u + B y u) ∧
    ∀ x u v, B x (u * v) = B x u + B x v}
  zero_mem' := ⟨fun _ _ _ => (zero_add _).symm, fun _ _ _ => (zero_add _).symm⟩
  add_mem' := by
    rintro B C ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    constructor <;> intros <;>
      simp only [Pi.add_apply, h₁, h₂, h₃, h₄] <;> abel
  smul_mem' := by
    rintro c B ⟨h₁, h₂⟩
    constructor <;> intros <;> simp only [Pi.smul_apply, h₁, h₂, smul_add]

theorem mixed_one_left (B : Mixed k A P) (u : P) : B.val 1 u = 0 := by
  have h := B.property.1 1 1 u
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem mixed_one_right (B : Mixed k A P) (x : A) : B.val x 1 = 0 := by
  have h := B.property.2 x 1 1
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private theorem skew_mul {G : Type*} [Group G] (z : Z k G) (d x y : G)
    (hx : d * x = x * d) (hy : d * y = y * d) :
    z.val d (x * y) - z.val (x * y) d =
      (z.val d x - z.val x d) + (z.val d y - z.val y d) := by
  have a := z.property.2.2 d x y
  have b := z.property.2.2 x y d
  have c := z.property.2.2 x d y
  rw [hx] at a
  rw [hy] at c
  linear_combination -a - b + c

/-- The difference of section products in the two orders. -/
def cross (z : Z k (A × P)) : Mixed k A P :=
  ⟨fun x u => z.val (x, 1) (1, u) - z.val (1, u) (x, 1), by
    constructor
    · intro x y u
      have h := skew_mul z (1, u) (x, 1) (y, 1) (by simp) (by simp)
      simp only [Prod.mk_mul_mk, one_mul] at h
      linear_combination -h
    · intro x u v
      have h := skew_mul z (x, 1) (1, u) (1, v) (by simp) (by simp)
      simpa only [Prod.mk_mul_mk, one_mul] using h⟩

/-- Restriction to the two factors and the mixed commutator. -/
def decompose (k A P : Type*) [Field k] [Group A] [Group P] :
    Z k (A × P) →ₗ[k] E k A × E k P × Mixed k A P where
  toFun z := ((LinearMap.range (boundary k A)).mkQ (inflateZ k (MonoidHom.inl A P) z),
    (LinearMap.range (boundary k P)).mkQ (inflateZ k (MonoidHom.inr A P) z), cross z)
  map_add' z w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (map_add (inflateZ k (MonoidHom.inl A P)) z w) ▸
        map_add (LinearMap.range (boundary k A)).mkQ _ _
    · exact (map_add (inflateZ k (MonoidHom.inr A P)) z w) ▸
        map_add (LinearMap.range (boundary k P)).mkQ _ _
    · apply Subtype.ext
      funext x u
      change z.val (x, 1) (1, u) + w.val (x, 1) (1, u) -
          (z.val (1, u) (x, 1) + w.val (1, u) (x, 1)) =
        (z.val (x, 1) (1, u) - z.val (1, u) (x, 1)) +
          (w.val (x, 1) (1, u) - w.val (1, u) (x, 1))
      abel
  map_smul' a z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_smul (LinearMap.range (boundary k A)).mkQ a (inflateZ k (MonoidHom.inl A P) z)
    · exact map_smul (LinearMap.range (boundary k P)).mkQ a (inflateZ k (MonoidHom.inr A P) z)
    · apply Subtype.ext
      funext x u
      exact (smul_sub a (z.val (x, 1) (1, u)) (z.val (1, u) (x, 1))).symm

/-- Multiplying lifts with the second factor first specifies a new section.
The change of section is r(x,u) = z((1,u),(x,1)). -/
theorem reconstruction (z : Z k (A × P)) (x y : A) (u v : P) :
    z.val (x, u) (y, v) =
      z.val (x, 1) (y, 1) + z.val (1, u) (1, v) + (cross z).val x v +
        (z.val (1, u * v) (x * y, 1) - z.val (1, u) (x, 1) - z.val (1, v) (y, 1)) := by
  have a := z.property.2.2 (1, u) (x, 1) (y, v)
  have b := z.property.2.2 (x, 1) (1, v) (y, 1)
  have c := z.property.2.2 (1, u) (1, v) (x * y, 1)
  have d := z.property.2.2 (1, v) (x, 1) (y, 1)
  simp only [Prod.mk_mul_mk, one_mul, mul_one] at a b c d
  simp only [cross]
  linear_combination a - b - c + d


theorem ker_decompose (k A P : Type*) [Field k] [Group A] [Group P] :
    LinearMap.ker (decompose k A P) = LinearMap.range (boundary k (A × P)) := by
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    have h₁ : (Submodule.Quotient.mk (inflateZ k (MonoidHom.inl A P) z) : E k A) = 0 :=
      congrArg Prod.fst hz
    have h₂ : (Submodule.Quotient.mk (inflateZ k (MonoidHom.inr A P) z) : E k P) = 0 :=
      congrArg (fun x => x.2.1) hz
    have hc : cross z = 0 := congrArg (fun x => x.2.2) hz
    rw [Submodule.Quotient.mk_eq_zero] at h₁ h₂
    obtain ⟨s, hs⟩ := h₁
    obtain ⟨t, ht⟩ := h₂
    let r (q : A × P) := s.val q.1 + t.val q.2 + z.val (1, q.2) (q.1, 1)
    have hr : r 1 = 0 := by
      have hs₀ : s.val 1 = 0 := s.property
      have ht₀ : t.val 1 = 0 := t.property
      change s.val 1 + t.val 1 + z.val 1 1 = 0
      rw [hs₀, ht₀, z.property.1, zero_add, zero_add]
    refine ⟨⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    funext q q'
    obtain ⟨x,u⟩ := q
    obtain ⟨y,v⟩ := q'
    have hxy : s.val (x * y) - s.val x - s.val y = z.val (x, 1) (y, 1) :=
      congrArg (fun w : Z k A => w.val x y) hs
    have huv : t.val (u * v) - t.val u - t.val v = z.val (1, u) (1, v) :=
      congrArg (fun w : Z k P => w.val u v) ht
    change r (x * y, u * v) - r (x, u) - r (y, v) = z.val (x, u) (y, v)
    rw [reconstruction, ← hxy, ← huv, hc]
    simp only [r, Submodule.coe_zero, Pi.zero_apply]
    abel
  · rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (Submodule.Quotient.mk (inflateZ k (MonoidHom.inl A P) (boundary k (A × P) r))
        : E k A) = 0
      rw [inflate_boundary, Submodule.Quotient.mk_eq_zero]
      exact ⟨_, rfl⟩
    · change (Submodule.Quotient.mk (inflateZ k (MonoidHom.inr A P) (boundary k (A × P) r))
        : E k P) = 0
      rw [inflate_boundary, Submodule.Quotient.mk_eq_zero]
      exact ⟨_, rfl⟩
    · apply Subtype.ext
      funext x u
      change (r.val ((x, 1) * (1, u)) - r.val (x, 1) - r.val (1, u)) -
        (r.val ((1, u) * (x, 1)) - r.val (1, u) - r.val (x, 1)) = 0
      simp only [Prod.mk_mul_mk, mul_one, one_mul]
      abel

/-- Independent cocycles on the factors together with a short mixed term. -/
def assemble (z : Z k A) (t : Z k P) (B : Mixed k A P) : Z k (A × P) :=
  ⟨fun q r => z.val q.1 r.1 + t.val q.2 r.2 + B.val q.1 r.2, by
    refine ⟨fun q => ?_, fun q => ?_, fun q r s => ?_⟩
    · simp [z.property.1, t.property.1, mixed_one_left]
    · simp [z.property.2.1, t.property.2.1, mixed_one_right]
    · simp only [Prod.fst_mul, Prod.snd_mul, B.property.1, B.property.2]
      linear_combination z.property.2.2 q.1 r.1 s.1 + t.property.2.2 q.2 r.2 s.2⟩

theorem decompose_assemble (z : Z k A) (t : Z k P) (B : Mixed k A P) :
    decompose k A P (assemble z t B) =
      (Submodule.Quotient.mk z, Submodule.Quotient.mk t, B) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply congrArg ((LinearMap.range (boundary k A)).mkQ)
    apply Subtype.ext
    funext x y
    change z.val x y + t.val 1 1 + B.val x 1 = z.val x y
    rw [t.property.1, mixed_one_right, add_zero, add_zero]
  · apply congrArg ((LinearMap.range (boundary k P)).mkQ)
    apply Subtype.ext
    funext u v
    change z.val 1 1 + t.val u v + B.val 1 v = t.val u v
    rw [z.property.1, mixed_one_left, zero_add, add_zero]
  · apply Subtype.ext
    funext x u
    change (z.val x 1 + t.val 1 u + B.val x u) -
      (z.val 1 x + t.val u 1 + B.val 1 1) = B.val x u
    simp [z.property.1, t.property.1, z.property.2.1, t.property.2.1, mixed_one_left]

theorem decompose_surjective (k A P : Type*) [Field k] [Group A] [Group P] :
    Function.Surjective (decompose k A P) := by
  rintro ⟨x, y, B⟩
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k A)).mkQ_surjective x
  obtain ⟨t, rfl⟩ := (LinearMap.range (boundary k P)).mkQ_surjective y
  exact ⟨assemble z t B, decompose_assemble z t B⟩

/-- A direct product contributes its two ordinary extension spaces and
one mixed pairing. Neither group needs to be abelian or finite. -/
def equiv (k A P : Type*) [Field k] [Group A] [Group P] :
    E k (A × P) ≃ₗ[k] E k A × E k P × Mixed k A P :=
  (Submodule.quotEquivOfEq _ _ (ker_decompose k A P).symm).trans
    ((decompose k A P).quotKerEquivOfSurjective (decompose_surjective k A P))

@[simp] theorem equiv_mk (z : Z k (A × P)) :
    equiv k A P (Submodule.Quotient.mk z) = decompose k A P z := rfl


variable {A' P' : Type*} [Group A'] [Group P']

/-- Direct pullback of a mixed pairing. -/
def precomp (k : Type*) [Field k] (f : A →* A') (h : P →* P') :
    Mixed k A' P' →ₗ[k] Mixed k A P where
  toFun B := ⟨fun x u => B.val (f x) (h u), by
    constructor
    · intro x y u
      simp only [map_mul, B.property.1]
    · intro x u v
      simp only [map_mul, B.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equiv_inflate (f : A →* A') (h : P →* P') (u : E k (A' × P')) :
    equiv k A P (inflate k (f.prodMap h) u) =
      (inflate k f (equiv k A' P' u).1, inflate k h (equiv k A' P' u).2.1,
        precomp k f h (equiv k A' P' u).2.2) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k (A' × P'))).mkQ_surjective u
  rw [Submodule.mkQ_apply, inflate_mk, equiv_mk, equiv_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply congrArg ((LinearMap.range (boundary k A)).mkQ)
    apply Subtype.ext
    funext x y
    change z.val (f x, h 1) (f y, h 1) = z.val (f x, 1) (f y, 1)
    rw [map_one]
  · apply congrArg ((LinearMap.range (boundary k P)).mkQ)
    apply Subtype.ext
    funext x y
    change z.val (f 1, h x) (f 1, h y) = z.val (1, h x) (1, h y)
    rw [map_one]
  · apply Subtype.ext
    funext x v
    change z.val (f x, h 1) (f 1, h v) - z.val (f 1, h v) (f x, h 1) =
      z.val (f x, 1) (1, h v) - z.val (1, h v) (f x, 1)
    rw [map_one, map_one]

theorem equiv_pull (g : MulAut A) (h : MulAut P) (u : E k (A × P)) :
    equiv k A P (pull k (MulEquiv.prodCongr g h) u) =
      (pull k g (equiv k A P u).1, pull k h (equiv k A P u).2.1,
        precomp k g.toMonoidHom h.toMonoidHom (equiv k A P u).2.2) :=
  equiv_inflate g.toMonoidHom h.toMonoidHom u

/-- The output-a condition on mixed pairings. -/
abbrev MixedEigen (g : MulAut A) (h : MulAut P) (a : kˣ) :=
  {B : Mixed k A P // ∀ x u, B.val (g x) (h u) = (a : k) * B.val x u}

abbrev eigen (g : MulAut A) (a : kˣ) :=
  LinearMap.ker (pull k g - (a : k) • LinearMap.id)

theorem mem_eigen_iff (g : MulAut A) (a : kˣ) (u : E k A) :
    u ∈ eigen g a ↔ pull k g u = (a : k) • u := by
  rw [eigen, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

private theorem precomp_eq_iff (g : MulAut A) (h : MulAut P) (a : kˣ) (B : Mixed k A P) :
    precomp k g.toMonoidHom h.toMonoidHom B = (a : k) • B ↔
      ∀ x u, B.val (g x) (h u) = (a : k) * B.val x u := by
  constructor
  · exact fun he x u => congrArg (fun C : Mixed k A P => C.val x u) he
  · exact fun he => Subtype.ext (funext fun x => funext (he x))

theorem mem_prod_iff (g : MulAut A) (h : MulAut P) (a : kˣ) (u : E k (A × P)) :
    u ∈ eigen (MulEquiv.prodCongr g h) a ↔
      (equiv k A P u).1 ∈ eigen g a ∧ (equiv k A P u).2.1 ∈ eigen h a ∧
        ∀ x v, (equiv k A P u).2.2.val (g x) (h v) =
          (a : k) * (equiv k A P u).2.2.val x v := by
  rw [mem_eigen_iff, ← (equiv k A P).injective.eq_iff, equiv_pull, map_smul,
    mem_eigen_iff, mem_eigen_iff, ← precomp_eq_iff]
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]

/-- Factorization of the spaces of actual eigenvectors. -/
def eigenEquiv (g : MulAut A) (h : MulAut P) (a : kˣ) :
    ↥(eigen (MulEquiv.prodCongr g h) a) ≃
      ↥(eigen g a) × ↥(eigen h a) × MixedEigen g h a := by
  refine (Equiv.subtypeEquiv (equiv k A P).toEquiv
    (q := fun v => v.1 ∈ eigen g a ∧ v.2.1 ∈ eigen h a ∧
      ∀ x u, v.2.2.val (g x) (h u) = (a : k) * v.2.2.val x u)
    (mem_prod_iff g h a)).trans ?_
  exact {
    toFun v := (⟨v.val.1, v.property.1⟩, ⟨v.val.2.1, v.property.2.1⟩, ⟨v.val.2.2, v.property.2.2⟩)
    invFun v := ⟨(v.1.val, v.2.1.val, v.2.2.val), v.1.property, v.2.1.property, v.2.2.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }


section Diagonal

open Module

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {ι : Type*}

/-- Each row is linear in an elementary second factor. -/
def row (B : Mixed (ZMod p) A (Multiplicative V)) (x : A) : V →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun u : V => B.val x (.ofAdd u))
    (fun u v => B.property.2 x (.ofAdd u) (.ofAdd v))).toZModLinearMap p

private theorem weight_iff (a w : kˣ) (x y : k) :
    (w : k) * y = (a : k) * x ↔ y = ((a / w : kˣ) : k) * x := by
  rw [Units.val_div_eq_div_val, div_mul_eq_mul_div, eq_div_iff (Units.ne_zero w), mul_comm y]

variable (b : Basis ι (ZMod p) V) (w : ι → (ZMod p)ˣ) (g : MulAut A)
  (h : MulAut (Multiplicative V))
  (hh : ∀ i, Elementary.linearOfMul p h.toMonoidHom (b i) = (w i : ZMod p) • b i)
  (a : (ZMod p)ˣ)

include hh in
private theorem eval_scalar (B : MixedEigen g h a) (i : ι) (x : A) :
    row B.val (g x) (b i) = ((a / w i : (ZMod p)ˣ) : ZMod p) * row B.val x (b i) := by
  apply (weight_iff a (w i) _ _).mp
  have hB : row B.val (g x) (Elementary.linearOfMul p h.toMonoidHom (b i)) =
      (a : ZMod p) * row B.val x (b i) :=
    B.property x (.ofAdd (b i))
  rw [hh, map_smul, smul_eq_mul] at hB
  exact hB

/-- The mixed eigenspace is a product of character spaces of the core,
one for each added basis vector. -/
def mixedEigenEquiv (hh : ∀ i, Elementary.linearOfMul p h.toMonoidHom (b i) =
    (w i : ZMod p) • b i) :
    MixedEigen g h a ≃ (∀ i, {χ : A → ZMod p // Top.IsChar p g (a / w i) χ}) := by
  let F (B : MixedEigen g h a) (i : ι) :
      {χ : A → ZMod p // Top.IsChar p g (a / w i) χ} :=
    ⟨fun x => row B.val x (b i), ⟨fun x y => B.val.property.1 x y (.ofAdd (b i)),
      eval_scalar b w g h hh a B i⟩⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro B C he
    apply Subtype.ext
    apply Subtype.ext
    funext x u
    have hrow : row B.val x = row C.val x := by
      apply b.ext
      intro i
      exact congrArg (fun χ : {χ : A → ZMod p // Top.IsChar p g (a / w i) χ} =>
        χ.val x) (congrFun he i)
    exact LinearMap.congr_fun hrow u.toAdd
  · intro χ
    let r (x : A) : V →ₗ[ZMod p] ZMod p := b.constr (ZMod p) (fun i => (χ i).val x)
    have hr (x : A) (i : ι) : r x (b i) = (χ i).val x := by simp [r]
    have hadd (x y : A) : r (x * y) = r x + r y := by
      apply b.ext
      intro i
      rw [LinearMap.add_apply, hr, hr, hr, (χ i).property.mul]
    let B : Mixed (ZMod p) A (Multiplicative V) :=
      ⟨fun x u => r x u.toAdd, by
        constructor
        · intro x y u
          exact LinearMap.congr_fun (hadd x y) u.toAdd
        · intro x u v
          exact map_add (r x) u.toAdd v.toAdd⟩
    have hB (x : A) (u : Multiplicative V) : B.val (g x) (h u) = (a : ZMod p) * B.val x u := by
      have he : (r (g x)).comp (Elementary.linearOfMul p h.toMonoidHom) =
          (a : ZMod p) • r x := by
        apply b.ext
        intro i
        rw [LinearMap.comp_apply, hh, map_smul, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, hr, hr, weight_iff]
        exact (χ i).property.scalar x
      exact LinearMap.congr_fun he u.toAdd
    refine ⟨⟨B, hB⟩, ?_⟩
    funext i
    exact Subtype.ext (funext fun x => hr x i)


variable [Finite A] [Fintype ι]

include hh in
theorem mixedEigen_card :
    Nat.card (MixedEigen g h a) = p ^ (∑ i, Top.e p g (a / w i)) := by
  rw [Nat.card_congr (mixedEigenEquiv b w g h a hh), Nat.card_pi]
  simp_rw [Top.card_char]
  rw [Finset.prod_pow_eq_pow_sum]

include hh in
/-- Arbitrary action on the core and a split diagonal action on the elementary
factor. This part is valid even in characteristic two. -/
theorem finrank_prod :
    finrank (ZMod p) (eigen (MulEquiv.prodCongr g h) a) =
      finrank (ZMod p) (eigen g a) +
        (finrank (ZMod p) (eigen h a) + ∑ i, Top.e p g (a / w i)) := by
  have : Finite V := Finite.of_injective b.equivFun b.equivFun.injective
  have hc := Nat.card_congr (eigenEquiv g h a)
  rw [Nat.card_prod, Nat.card_prod, mixedEigen_card b w g h hh] at hc
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, ← pow_add, ← pow_add] at hc
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hc

variable {Ω : Type*} [Fintype Ω] [LinearOrder Ω]

/-- Formula (5) for a product with an elementary factor presented in any
eigenbasis, with labels including every core top weight and the unit. -/
theorem finrank_shifted (hp : 2 < p) (labels : Ω → (ZMod p)ˣ)
    (hw : Function.Injective labels) (h1 : 1 ∈ Set.range labels) (f : ι → Ω)
    (h₀ : ∀ c, c ∉ Set.range labels → Top.e p g c = 0)
    (hb : ∀ j, Elementary.linearOfMul p h.toMonoidHom (b j) =
      (labels (f j) : ZMod p) • b j) :
    finrank (ZMod p) (eigen (MulEquiv.prodCongr g h) a) =
      finrank (ZMod p) (eigen g a) +
        (Elementary.M labels a (fun i =>
          Top.e p g (labels i) + Top.e p h (labels i) + if labels i = 1 then 1 else 0)
        - Elementary.M labels a (fun i =>
          Top.e p g (labels i) + if labels i = 1 then 1 else 0)) := by
  rw [finrank_prod b (labels ∘ f) g h hb a]
  exact congrArg (fun n => finrank (ZMod p) (eigen g a) + n)
    (Elementary.finrank_increment_sum g hp b labels hw h1 f h₀ h hb a)

end Diagonal


section Blocks

open Module
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω]

/-- Standard coordinate vectors are eigenvectors of the diagonal model. -/
theorem diagonal_basis (w : Ω → (ZMod p)ˣ) (i : Ω) :
    Elementary.linearOfMul p (AddEquiv.toMultiplicative (diagonal w)).toMonoidHom
      (Pi.basisFun (ZMod p) Ω i) = (w i : ZMod p) • Pi.basisFun (ZMod p) Ω i := by
  classical
  funext j
  change (w j : ZMod p) * Pi.basisFun (ZMod p) Ω i j =
    (w i : ZMod p) * Pi.basisFun (ZMod p) Ω i j
  by_cases hj : j = i
  · rw [hj]
  · simp [Pi.basisFun_apply, Pi.single_eq_of_ne hj]

theorem e_block (w : Ω → (ZMod p)ˣ) (hw : Function.Injective w) (m : Ω → ℕ) (i : Ω) :
    Top.e p (AddEquiv.toMultiplicative (diagonal (blockWeights w m))) (w i) = m i := by
  let f : (Σ i, Fin (m i)) → Ω := Sigma.fst
  rw [Elementary.e_fibers (Pi.basisFun (ZMod p) _) w hw f _ (diagonal_basis (blockWeights w m))]
  let e : Fin (m i) ≃ {j // f j = i} :=
    Equiv.ofBijective (fun t => ⟨⟨i, t⟩, rfl⟩) ⟨
      fun _ _ h => sigma_mk_injective (β := fun j : Ω => Fin (m j)) (i := i)
        (congrArg Subtype.val h), by
        rintro ⟨⟨j, t⟩, hj⟩
        change j = i at hj
        subst j
        exact ⟨t, rfl⟩⟩
  exact (Nat.card_congr e).symm.trans (Nat.card_fin _)

theorem e_block_other (w : Ω → (ZMod p)ˣ) (m : Ω → ℕ) (a : (ZMod p)ˣ)
    (ha : a ∉ Set.range w) :
    Top.e p (AddEquiv.toMultiplicative (diagonal (blockWeights w m))) a = 0 := by
  rw [Elementary.e_diagonal (Pi.basisFun (ZMod p) _) _ _ (diagonal_basis (blockWeights w m))]
  have : IsEmpty {j // blockWeights w m j = a} := ⟨fun j => ha ⟨j.val.1, j.property⟩⟩
  exact Nat.card_eq_zero.mpr (.inl this)

variable [LinearOrder Ω] [Finite A]

/-- The shifted dimension formula for the explicit block model. -/
theorem finrank_blocks (hp : 2 < p) (g : MulAut A) (w : Ω → (ZMod p)ˣ)
    (hw : Function.Injective w) (h1 : 1 ∈ Set.range w)
    (h₀ : ∀ c, c ∉ Set.range w → Top.e p g c = 0) (m : Ω → ℕ) (a : (ZMod p)ˣ) :
    finrank (ZMod p) (eigen (MulEquiv.prodCongr g
      (AddEquiv.toMultiplicative (diagonal (blockWeights w m)))) a) =
      finrank (ZMod p) (eigen g a) +
        (Elementary.M w a (fun i => Top.e p g (w i) + m i + if w i = 1 then 1 else 0)
         - Elementary.M w a (fun i => Top.e p g (w i) + if w i = 1 then 1 else 0)) := by
  have e := finrank_shifted (Pi.basisFun (ZMod p) (Σ i, Fin (m i))) g
    (AddEquiv.toMultiplicative (diagonal (blockWeights w m))) a hp w hw h1
    Sigma.fst h₀ (diagonal_basis (blockWeights w m))
  simpa only [e_block w hw] using e

end Blocks


section Single

open Module
variable {p : ℕ} [Fact p.Prime]

/-- A character of a direct product is uniquely determined by the two
characters obtained by restriction to the factors. -/
def charProdEquiv (g : MulAut A) (h : MulAut P) (a : (ZMod p)ˣ) :
    {χ : A × P → ZMod p // Top.IsChar p (MulEquiv.prodCongr g h) a χ} ≃
      {χ : A → ZMod p // Top.IsChar p g a χ} × {χ : P → ZMod p // Top.IsChar p h a χ} where
  toFun χ := by
    refine (⟨fun x => χ.val (x, 1), ⟨?_, ?_⟩⟩, ⟨fun u => χ.val (1, u), ⟨?_, ?_⟩⟩)
    · intro x y
      simpa using χ.property.mul (x, 1) (y, 1)
    · intro x
      have e := χ.property.scalar (x, 1)
      change χ.val (g x, h 1) = _ at e
      rwa [map_one] at e
    · intro u v
      simpa using χ.property.mul (1, u) (1, v)
    · intro u
      have e := χ.property.scalar (1, u)
      change χ.val (g 1, h u) = _ at e
      rwa [map_one] at e
  invFun χ := by
    refine ⟨fun q => χ.1.val q.1 + χ.2.val q.2, ⟨?_, ?_⟩⟩
    · intro x y
      simp only [Prod.fst_mul, Prod.snd_mul, χ.1.property.mul, χ.2.property.mul]
      abel
    · intro q
      change χ.1.val (g q.1) + χ.2.val (h q.2) = _
      rw [χ.1.property.scalar, χ.2.property.scalar, mul_add]
  left_inv χ := by
    apply Subtype.ext
    funext q
    change χ.val (q.1, 1) + χ.val (1, q.2) = χ.val q
    rw [← χ.property.mul]
    simp
  right_inv χ := by
    apply Prod.ext <;> apply Subtype.ext
    · funext x
      change χ.1.val x + χ.2.val 1 = _
      rw [χ.2.property.one, add_zero]
    · funext u
      change χ.1.val 1 + χ.2.val u = _
      rw [χ.1.property.one, zero_add]

variable [Finite A]

theorem e_prod [Finite P] (g : MulAut A) (h : MulAut P) (a : (ZMod p)ˣ) :
    Top.e p (MulEquiv.prodCongr g h) a = Top.e p g a + Top.e p h a := by
  have he := Nat.card_congr (charProdEquiv g h a)
  rw [Nat.card_prod, Top.card_char, Top.card_char, Top.card_char, ← pow_add] at he
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt he

private theorem single_card (w a : (ZMod p)ˣ) (s : ℕ) :
    Nat.card {_i : Fin s // w = a} = if w = a then s else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : w = a <;> simp [h]

theorem e_single (g : MulAut A) (w : (ZMod p)ˣ) (s : ℕ) (a : (ZMod p)ˣ) :
    Top.e p (MulEquiv.prodCongr g (AddEquiv.toMultiplicative
      (diagonal (fun _ : Fin s => w)))) a =
      Top.e p g a + if w = a then s else 0 := by
  rw [e_prod, Elementary.e_diagonal (Pi.basisFun (ZMod p) _) _ _
    (diagonal_basis (fun _ : Fin s => w)), single_card]

private theorem finrank_single_factor (hp : 2 < p) (w : (ZMod p)ˣ) (s : ℕ) :
    finrank (ZMod p) (eigen (AddEquiv.toMultiplicative
      (diagonal (fun _ : Fin s => w))) (w * w)) = s.choose 2 + if w = 1 then s else 0 := by
  have hpair : Nat.card {q : Fin s × Fin s // q.1 < q.2 ∧ w * w = w * w} = s.choose 2 := by
    rw [Elementary.pair_card (fun _ : Unit => w) (w * w) (fun _ : Fin s => ())]
    simp [Elementary.M, Elementary.fibers, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hww : w = w * w ↔ w = 1 := by
    constructor
    · intro he
      exact mul_left_cancel (he.symm.trans (mul_one w).symm)
    · rintro rfl
      exact (one_mul _).symm
  rw [eigen, Elementary.finrank_diagonal hp (Pi.basisFun (ZMod p) _)
    (fun _ : Fin s => w) _ (diagonal_basis _), hpair, single_card]
  simp only [hww]

/-- The single repeated-weight formula from §5 for the corrected dimension. -/
theorem finrank_single (hp : 2 < p) (g : MulAut A) (w : (ZMod p)ˣ) (s : ℕ) :
    finrank (ZMod p) (eigen (MulEquiv.prodCongr g (AddEquiv.toMultiplicative
      (diagonal (fun _ : Fin s => w)))) (w * w)) =
      finrank (ZMod p) (eigen g (w * w)) + Top.e p g w * s + s.choose 2 +
        (if w = 1 then s else 0) := by
  rw [finrank_prod (Pi.basisFun (ZMod p) _) (fun _ : Fin s => w) g _
    (diagonal_basis _) (w * w), finrank_single_factor hp]
  simp only [mul_div_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm s]
  omega

/-- For marked classes the weight-one case contributes the extra shear
coordinate as well as the power coordinate. -/
theorem finrank_H_single (hp : 2 < p) (g : MulAut A) (w : (ZMod p)ˣ) (s : ℕ) :
    finrank (ZMod p) (H (MulEquiv.prodCongr g (AddEquiv.toMultiplicative
      (diagonal (fun _ : Fin s => w)))) (w * w)) =
      finrank (ZMod p) (H g (w * w)) + Top.e p g w * s + s.choose 2 +
        2 * (if w = 1 then s else 0) := by
  have hw : w = w * w ↔ w = 1 := by
    constructor
    · intro he
      exact mul_left_cancel (he.symm.trans (mul_one w).symm)
    · rintro rfl
      exact (one_mul _).symm
  have hf := finrank_single hp g w s
  unfold eigen at hf
  rw [finrank_H_eq, finrank_H_eq, finrank_ker_changes, finrank_ker_changes, e_single, hf]
  simp only [hw]
  omega

end Single

/-- Formula (5) directly in terms of the two shifted multiplicity functions. -/
theorem finrank_blocks_shifted {p : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω]
    [LinearOrder Ω] [Finite A] (hp : 2 < p) (g : MulAut A) (w : Ω → (ZMod p)ˣ)
    (hw : Function.Injective w) (h1 : 1 ∈ Set.range w)
    (h₀ : ∀ c, c ∉ Set.range w → Top.e p g c = 0) (m : Ω → ℕ) (a : (ZMod p)ˣ) :
    let g' := MulEquiv.prodCongr g (AddEquiv.toMultiplicative (diagonal (blockWeights w m)))
    Module.finrank (ZMod p) (eigen g' a) =
      Module.finrank (ZMod p) (eigen g a) +
        (Elementary.M w a (fun i => Top.e p g' (w i) + if w i = 1 then 1 else 0)
         - Elementary.M w a (fun i => Top.e p g (w i) + if w i = 1 then 1 else 0)) := by
  simpa only [e_prod, e_block w hw] using finrank_blocks hp g w hw h1 h₀ m a

end Porc.DirectProduct

#print axioms Porc.DirectProduct.reconstruction
#print axioms Porc.DirectProduct.equiv
#print axioms Porc.DirectProduct.equiv_inflate
#print axioms Porc.DirectProduct.eigenEquiv
#print axioms Porc.DirectProduct.mixedEigenEquiv
#print axioms Porc.DirectProduct.finrank_prod
#print axioms Porc.DirectProduct.finrank_shifted
#print axioms Porc.DirectProduct.e_block
#print axioms Porc.DirectProduct.e_block_other
#print axioms Porc.DirectProduct.finrank_blocks
#print axioms Porc.DirectProduct.e_prod
#print axioms Porc.DirectProduct.e_single
#print axioms Porc.DirectProduct.finrank_single
#print axioms Porc.DirectProduct.finrank_H_single
#print axioms Porc.DirectProduct.finrank_blocks_shifted
