import Porc.Model

/-!
Recognition of the concrete group models from a diagonal central extension.

A lift of a single weight vector has a unique central correction making it
a weight vector for the automorphism. Products of weights control all
commutators of these corrected lifts. This constructs an equivariant group
isomorphism directly, without first forgetting the automorphism.
-/

set_option autoImplicit false
namespace Porc.Model
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {ι G : Type*} [Group G]

/-- A central extension with specified top and kernel coordinates. -/
structure CentralCoordinates (X : Type*) (D : ι → Type*) [AddCommGroup X]
    [Module (ZMod p) X] [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ) (g : MulAut G) where
  proj : G → X × (ι → ZMod p)
  inc : (∀ i, D i) → G
  proj_mul (a b) : proj (a*b) = proj a + proj b
  inc_add (z w) : inc (z+w) = inc z * inc w
  surj : Function.Surjective proj
  inj : Function.Injective inc
  ker (a) : proj a = 0 ↔ ∃ z, inc z = a
  central (z) : inc z ∈ Subgroup.center G
  proj_action (a) : proj (g a) = ((x : ZMod p) • (proj a).1,
    fun i => (y i : ZMod p) * (proj a).2 i)
  inc_action (z) : g (inc z) = inc (fun i => ((x : ZMod p) * (y i : ZMod p)) • z i)

namespace CentralCoordinates

variable {X : Type*} {D : ι → Type*} [AddCommGroup X]
    [Module (ZMod p) X] [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    {x : (ZMod p)ˣ} {y : ι → (ZMod p)ˣ} {g : MulAut G}
    (C : CentralCoordinates X D x y g)

private theorem toGroup_zero {T : Type*} [AddCommGroup T]
    {f : T → G} (hf : ∀ a b, f (a+b) = f a * f b) : f 0 = 1 :=
  mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [← hf, zero_add, mul_one])

private theorem toGroup_pow {T : Type*} [AddCommGroup T] [Module (ZMod p) T]
    {f : T → G} (hf : ∀ a b, f (a+b) = f a * f b) (v : T) (n : ℕ) :
    f v ^ n = f ((n : ZMod p) • v) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, toGroup_zero hf]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, hf]

@[simp] theorem inc_zero : C.inc 0 = 1 := toGroup_zero C.inc_add

@[simp] theorem proj_one : C.proj 1 = 0 := by
  exact add_left_cancel (show C.proj 1 + C.proj 1 = C.proj 1 + 0 by
    rw [← C.proj_mul, one_mul, add_zero])

@[simp] theorem proj_inc (z : ∀ i, D i) : C.proj (C.inc z) = 0 :=
  (C.ker _).mpr ⟨z, rfl⟩

theorem proj_inv (a : G) : C.proj a⁻¹ = -C.proj a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.proj_mul, inv_mul_cancel, C.proj_one]

theorem proj_pow (a : G) (n : ℕ) : C.proj (a ^ n) = (n : ZMod p) • C.proj a := by
  induction n with
  | zero => rw [pow_zero, C.proj_one, Nat.cast_zero, zero_smul]
  | succ n ih => rw [pow_succ, C.proj_mul, ih, Nat.cast_succ, add_smul, one_smul]

theorem commute_inc (a : G) (z : ∀ i, D i) : Commute a (C.inc z) :=
  Subgroup.mem_center_iff.mp (C.central z) a

theorem same_projection {a b : G} (h : C.proj a = C.proj b) : ∃ z, b = a * C.inc z := by
  have he : C.proj (a⁻¹*b) = 0 := by rw [C.proj_mul, C.proj_inv, h, neg_add_cancel]
  obtain ⟨z,hz⟩ := (C.ker _).mp he
  exact ⟨z, by rw [hz, mul_inv_cancel_left]⟩

theorem comm_output (a b : G) : ∃ z, C.inc z = ⁅a,b⁆ := by
  apply (C.ker _).mp
  rw [commutatorElement_def, C.proj_mul, C.proj_mul, C.proj_mul, C.proj_inv, C.proj_inv]
  abel

include C in
theorem commute_comm (a b c : G) : Commute a ⁅b,c⁆ := by
  obtain ⟨z, hz⟩ := C.comm_output b c
  rw [← hz]
  exact C.commute_inc _ _

include C in
theorem comm_mul_left (a b c : G) : ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (C.commute_comm a b c).eq,
    mul_inv_cancel_right, (C.commute_comm _ a c).eq]

include C in
theorem comm_mul_right (a b c : G) : ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, (C.commute_comm b a c).right_comm,
    mul_inv_cancel_right]

/-- Each generator weight is disjoint from every output weight. -/
def Avoids (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ) (b : (ZMod p)ˣ) : Prop :=
  ∀ i, x * y i ≠ b

private theorem scalar_vanish {T : Type*} [AddCommGroup T] [Module (ZMod p) T]
    {a b : (ZMod p)ˣ} (hne : a ≠ b) {v : T}
    (h : (a : ZMod p) • v = (b : ZMod p) • v) : v = 0 := by
  have e : ((a : ZMod p) - (b : ZMod p)) • v = 0 := by rw [sub_smul, h, sub_self]
  have hne' : (a : ZMod p) - (b : ZMod p) ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (Units.ext h)
  simpa [inv_smul_smul₀ hne'] using congrArg
    (fun t : T => ((a : ZMod p) - (b : ZMod p))⁻¹ • t) e

theorem exists_lift (b : (ZMod p)ˣ) (hb : Avoids x y b)
    (v : X × (ι → ZMod p))
    (hv : ((x : ZMod p) • v.1, fun i => (y i : ZMod p) * v.2 i) = (b : ZMod p) • v) :
    ∃! a, C.proj a = v ∧ g a = a ^ (b : ZMod p).val := by
  obtain ⟨u, hu⟩ := C.surj v
  have h : C.proj (u ^ (b : ZMod p).val) = C.proj (g u) := by
    rw [C.proj_pow, C.proj_action, hu, ZMod.natCast_zmod_val, hv]
  obtain ⟨z, hz⟩ := C.same_projection h
  let w (i : ι) := ((b : ZMod p) - (x : ZMod p) * (y i : ZMod p))⁻¹ • z i
  have hw : z + (fun i => ((x : ZMod p) * (y i : ZMod p)) • w i) =
      (b : ZMod p) • w := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, ← eq_sub_iff_add_eq, ← sub_smul]
    have hn : (b : ZMod p) - (x : ZMod p) * (y i : ZMod p) ≠ 0 :=
      sub_ne_zero.mpr fun h => hb i (Units.ext h.symm)
    exact (smul_inv_smul₀ hn (z i)).symm
  let a := u * C.inc w
  have ha : C.proj a = v := by unfold a; rw [C.proj_mul, C.proj_inc, add_zero, hu]
  have hag : g a = a ^ (b : ZMod p).val := by
    unfold a
    rw [map_mul, hz, C.inc_action, (C.commute_inc u w).mul_pow,
      toGroup_pow (p := p) C.inc_add, ZMod.natCast_zmod_val, mul_assoc, ← C.inc_add, hw]
  refine ⟨a, ⟨ha, hag⟩, ?_⟩
  rintro t ⟨ht,hgt⟩
  obtain ⟨d, rfl⟩ := C.same_projection (ha.trans ht.symm)
  rw [map_mul, hag, C.inc_action, (C.commute_inc a d).mul_pow,
    toGroup_pow (p := p) C.inc_add, ZMod.natCast_zmod_val] at hgt
  have he := C.inj (mul_left_cancel hgt)
  have hd : d = 0 := funext fun i => scalar_vanish (hb i) (congrFun he i)
  rw [hd, C.inc_zero, mul_one]

theorem comm_weight {b c : (ZMod p)ˣ} {a t : G}
    (ha : g a = a ^ (b : ZMod p).val) (ht : g t = t ^ (c : ZMod p).val) :
    ∃ z, C.inc z = ⁅a,t⁆ ∧ ∀ i, x * y i ≠ b*c → z i = 0 := by
  obtain ⟨z,hz⟩ := C.comm_output a t
  have he := congrArg g hz
  rw [C.inc_action, map_commutatorElement, ha, ht,
    ← (C.commute_comm a a _).commutatorElement_pow_left,
    ← (C.commute_comm t a t).commutatorElement_pow_right, ← pow_mul, ← hz,
    toGroup_pow (p := p) C.inc_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    mul_comm (c : ZMod p) (b : ZMod p)] at he
  exact ⟨z, hz, fun i h => scalar_vanish h (congrFun (C.inj he) i)⟩

include C in
theorem commute_of_weights {b c : (ZMod p)ˣ} {a t : G}
    (ha : g a = a ^ (b : ZMod p).val) (ht : g t = t ^ (c : ZMod p).val)
    (hbc : Avoids x y (b*c)) : Commute a t := by
  obtain ⟨z,hz,h⟩ := C.comm_weight (b := b) (c := c) ha ht
  rw [← commutatorElement_eq_one_iff_commute, ← hz, show z = 0 from funext fun i => h i (hbc i),
    C.inc_zero]

theorem axis_section {T : Type*} [AddCommGroup T] (b : (ZMod p)ˣ) (hb : Avoids x y b)
    (hbb : Avoids x y (b*b)) (j : T → X × (ι → ZMod p))
    (hj : ∀ u v, j (u+v) = j u + j v)
    (he : ∀ v, ((x : ZMod p) • (j v).1, fun i => (y i : ZMod p) * (j v).2 i) =
      (b : ZMod p) • j v) :
    ∃ f : T → G, (∀ u v, f (u+v) = f u * f v) ∧ (∀ u, C.proj (f u) = j u) ∧
      ∀ u, g (f u) = f u ^ (b : ZMod p).val := by
  have ht (v : T) := C.exists_lift b hb (j v) (he v)
  choose f hf using fun v => (ht v).exists
  refine ⟨f, ?_, fun v => (hf v).1, fun v => (hf v).2⟩
  intro u v
  apply (ht (u+v)).unique (hf (u+v))
  have hc := C.commute_of_weights (b := b) (c := b) (hf u).2 (hf v).2 hbb
  exact ⟨by rw [C.proj_mul, (hf u).1, (hf v).1, hj],
    by rw [map_mul, (hf u).2, (hf v).2, hc.mul_pow]⟩

section Generators
variable [DecidableEq ι]

/-- Sections of the individual generator spaces consisting of eigenvectors. -/
structure Axes where
  left : X → G
  right : ι → ZMod p → G
  left_add (r s) : left (r+s) = left r * left s
  right_add (i) (t u) : right i (t+u) = right i t * right i u
  left_proj (r) : C.proj (left r) = (r, 0)
  right_proj (i t) : C.proj (right i t) = (0, Pi.single i t)
  left_diag (r) : g (left r) = left r ^ (x : ZMod p).val
  right_diag (i t) : g (right i t) = right i t ^ (y i : ZMod p).val
  commute (i j t u) : Commute (right i t) (right j u)

theorem axes (hs : Separated x y) (hyy : ∀ i j k, x * y k ≠ y i * y j) :
    Nonempty C.Axes := by
  have h1 : Avoids x y x := fun i h => hs.z_ne_x i (congrArg Units.val h)
  have h2 : Avoids x y (x*x) := fun i h =>
    hs.x_ne_y i (congrArg Units.val (mul_left_cancel h).symm)
  obtain ⟨l,hl,hlp,hlg⟩ := C.axis_section x h1 h2 (fun r : X => (r,0))
    (by intro r s; simp) (by intro r; refine Prod.ext rfl ?_; funext i; simp)
  have h3 (i : ι) : Avoids x y (y i) := fun j h => hs.z_ne_y j i (congrArg Units.val h)
  have h4 (i : ι) (t : ZMod p) :
      ((x : ZMod p) • (0 : X), fun j => (y j : ZMod p) * (Pi.single i t : ι → ZMod p) j) =
        (y i : ZMod p) • ((0 : X), (Pi.single i t : ι → ZMod p)) := by
    apply Prod.ext
    · simp
    · funext j
      by_cases hij : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hij]
  choose u hm hp hg using fun i => C.axis_section (y i) (h3 i) (hyy i i)
    (fun t : ZMod p => (0, Pi.single i t))
    (by intro s t; simp [Pi.single_add]) (h4 i)
  exact ⟨⟨l, u, hl, hm, hlp, hp, hlg, hg, fun i j t v =>
    C.commute_of_weights (b := y i) (c := y j) (hg i t) (hg j v) (hyy i j)⟩⟩

variable {C} (A : C.Axes)

theorem Axes.left_action (r : X) : g (A.left r) = A.left ((x : ZMod p) • r) := by
  rw [A.left_diag, toGroup_pow (p := p) A.left_add, ZMod.natCast_zmod_val]

theorem Axes.right_action (i : ι) (t : ZMod p) :
    g (A.right i t) = A.right i ((y i : ZMod p) * t) := by
  rw [A.right_diag, toGroup_pow (p := p) (A.right_add i), ZMod.natCast_zmod_val, smul_eq_mul]

theorem Axes.mixed (hs : Separated x y) :
    ∃ β : ∀ i, X →ₗ[ZMod p] D i, ∀ i r t,
      ⁅A.left r,A.right i t⁆ = C.inc (Pi.single i (t • β i r)) := by
  have h0 (i : ι) (r : X) :
      ∃ z : D i, ⁅A.left r,A.right i 1⁆ = C.inc (Pi.single i z) := by
    obtain ⟨z,hz,h⟩ := C.comm_weight (b := x) (c := y i) (A.left_diag r) (A.right_diag i 1)
    refine ⟨z i, hz.symm.trans (congrArg C.inc ?_)⟩
    funext j
    by_cases hj : j = i
    · subst j; simp
    · rw [Pi.single_eq_of_ne hj]
      exact h j fun he => hs.y_ne_y j i hj (congrArg Units.val (mul_left_cancel he))
  choose z hz using h0
  have hadd (i : ι) (r s : X) : z i (r+s) = z i r + z i s := by
    have he := hz i (r+s)
    rw [A.left_add, C.comm_mul_left, hz, hz, ← C.inc_add] at he
    simpa using congrFun (C.inj he.symm) i
  let β (i : ι) := (AddMonoidHom.mk' (z i) (hadd i)).toZModLinearMap p
  refine ⟨β, fun i r t => ?_⟩
  have ht : A.right i t = A.right i 1 ^ t.val := by
    rw [toGroup_pow (p := p) (A.right_add i), ZMod.natCast_zmod_val, smul_eq_mul, mul_one]
  rw [ht, ← (C.commute_comm _ _ _).commutatorElement_pow_right, hz,
    toGroup_pow (p := p) C.inc_add, ZMod.natCast_zmod_val]
  apply congrArg C.inc
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · simp [Pi.single_eq_of_ne hj]

variable (β : ∀ i, X →ₗ[ZMod p] D i)

private structure PartialProduct (s : Finset ι) where
  val : (ι → ZMod p) → G
  add (t u) : val (t + u) = val t * val u
  proj (t) : C.proj (val t) = (0, ∑ i ∈ s, Pi.single i (t i))
  action (t) : g (val t) = val (fun i => (y i : ZMod p) * t i)
  comm (i u t) : Commute (A.right i u) (val t)
  mixed (r t) :
    ⁅A.left r,val t⁆ = C.inc (∑ i ∈ s, Pi.single i (t i • β i r))

private theorem Axes.partialProduct
    (hβ : ∀ i r t, ⁅A.left r,A.right i t⁆ = C.inc (Pi.single i (t • β i r)))
    (s : Finset ι) : Nonempty (PartialProduct A β s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, fun _ _ => (one_mul 1).symm, by intro t; simp; rfl,
      fun _ => map_one g, fun _ _ _ => Commute.one_right _, by intro r t; simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨H⟩ := ih
    refine ⟨⟨fun t => A.right i (t i) * H.val t, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t u
      rw [Pi.add_apply, A.right_add, H.add, mul_assoc, (H.comm i (u i) t).left_comm,
        ← mul_assoc]
    · intro t
      rw [C.proj_mul, A.right_proj, H.proj, Finset.sum_insert hi, Prod.mk_add_mk, zero_add]
    · intro t
      rw [map_mul, A.right_action, H.action]
    · intro j u t
      exact (A.commute j i u (t i)).mul_right (H.comm j u t)
    · intro r t
      rw [C.comm_mul_right, hβ, H.mixed, ← C.inc_add, Finset.sum_insert hi]

end Generators

/-- Two complementary sections with all the relations of the model. -/
structure Sections (β : ∀ i, X →ₗ[ZMod p] D i) where
  left : X → G
  right : (ι → ZMod p) → G
  left_add (r s) : left (r+s) = left r * left s
  right_add (t u) : right (t+u) = right t * right u
  left_proj (r) : C.proj (left r) = (r, 0)
  right_proj (t) : C.proj (right t) = (0, t)
  left_action (r) : g (left r) = left ((x : ZMod p) • r)
  right_action (t) : g (right t) = right (fun i => (y i : ZMod p) * t i)
  mixed (r t) : ⁅left r,right t⁆ = C.inc (fun i => t i • β i r)

private theorem sum_singles [DecidableEq ι] [Fintype ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] (v : ∀ i, U i) : (∑ i, Pi.single i (v i)) = v := by
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i v

theorem sections [Finite ι] (hs : Separated x y) (hyy : ∀ i j k, x * y k ≠ y i * y j) :
    ∃ β : ∀ i, X →ₗ[ZMod p] D i, Nonempty (C.Sections β) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨A⟩ := C.axes hs hyy
  obtain ⟨β,hβ⟩ := A.mixed hs
  obtain ⟨H⟩ := A.partialProduct β hβ Finset.univ
  exact ⟨β, ⟨⟨A.left, H.val, A.left_add, H.add, A.left_proj, fun t =>
    (H.proj t).trans (congrArg (Prod.mk 0) (sum_singles (U := fun _ => ZMod p) t)),
    A.left_action, H.action, fun r t =>
      (H.mixed r t).trans (congrArg C.inc (sum_singles (fun i => t i • β i r)))⟩⟩⟩

namespace Sections

variable {C} {β : ∀ i, X →ₗ[ZMod p] D i} (S : C.Sections β)

/-- Evaluate each triple in the order giving the specified cross term. -/
def evaluate (a : Model β) := S.right a.y * S.left a.r * C.inc a.z

theorem evaluate_proj (a : Model β) : C.proj (S.evaluate a) = (a.r, a.y) := by
  rw [evaluate, C.proj_mul, C.proj_mul, C.proj_inc, add_zero, S.left_proj, S.right_proj,
    Prod.mk_add_mk, zero_add, add_zero]

theorem evaluate_central (z : ∀ i, D i) : S.evaluate (Model.central β z) = C.inc z := by
  change S.right 0 * S.left 0 * C.inc z = C.inc z
  rw [toGroup_zero S.right_add, toGroup_zero S.left_add, one_mul, one_mul]

theorem evaluate_bijective : Function.Bijective S.evaluate := by
  constructor
  · intro a b he
    have h := congrArg C.proj he
    rw [S.evaluate_proj, S.evaluate_proj] at h
    obtain ⟨hr,hy⟩ := Prod.mk.inj h
    rw [evaluate, evaluate, hr, hy] at he
    exact Model.ext hr hy (C.inj (mul_left_cancel he))
  · intro a
    let b : Model β := ⟨(C.proj a).1, (C.proj a).2, 0⟩
    obtain ⟨z,hz⟩ := C.same_projection (a := S.evaluate b) (b := a) (S.evaluate_proj b)
    refine ⟨⟨b.r, b.y, z⟩, ?_⟩
    change S.right b.y * S.left b.r * C.inc z = a
    have h : S.evaluate b = S.right b.y * S.left b.r := by
      rw [evaluate, show b.z = 0 from rfl, C.inc_zero, mul_one]
    exact (hz.trans (congrArg (· * C.inc z) h)).symm

theorem evaluate_mul (a b : Model β) : S.evaluate (a*b) = S.evaluate a * S.evaluate b := by
  let z (i : ι) := b.y i • β i a.r
  have h : S.left a.r * S.right b.y = S.right b.y * S.left a.r * C.inc z := by
    rw [← (C.commute_inc (S.right b.y * S.left a.r) z).symm.eq]
    unfold z
    rw [← S.mixed, commutatorElement_def]
    simp [mul_assoc]
  have ht : S.right a.y * S.left a.r * (S.right b.y * S.left b.r) =
      S.right a.y * S.right b.y * (S.left a.r * S.left b.r) * C.inc z := by
    rw [← mul_assoc (S.right a.y * S.left a.r), mul_assoc (S.right a.y) (S.left a.r), h]
    simp only [mul_assoc, (C.commute_inc (S.left b.r) z).symm.eq]
  rw [evaluate, evaluate, evaluate, mul_r,
    show (a*b).y = a.y + b.y from rfl, show (a*b).z = a.z + b.z + z from rfl,
    S.right_add, S.left_add, add_comm (a.z + b.z), C.inc_add, C.inc_add,
    (C.commute_inc (S.right b.y * S.left b.r) a.z).symm.mul_mul_mul_comm, ht,
    mul_assoc _ (C.inc z)]

theorem evaluate_action (a : Model β) : S.evaluate (diag β x y a) = g (S.evaluate a) := by
  rw [evaluate, evaluate, map_mul, map_mul, C.inc_action, S.left_action, S.right_action]
  rfl

noncomputable def iso : Model β ≃* G :=
  MulEquiv.ofBijective (MonoidHom.mk' S.evaluate S.evaluate_mul) S.evaluate_bijective

theorem iso_action (a : Model β) : S.iso (diag β x y a) = g (S.iso a) := S.evaluate_action a

theorem iso_central (z : ∀ i, D i) : S.iso (Model.central β z) = C.inc z :=
  S.evaluate_central z

include S in
/-- If some coordinate map misses a vector then a character of the
corresponding quotient detects the central output of the whole group. -/
theorem surjective (hkill : ∀ f : G → ZMod p, (∀ u v, f (u*v) = f u + f v) →
      ∀ z, f (C.inc z) = 0) (i : ι) : Function.Surjective (β i) := by
  classical
  intro v
  let U := LinearMap.range (β i)
  change v ∈ U
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp
  intro φ
  let χ (a : G) := φ (U.mkQ ((S.iso.symm a).z i))
  have hχ (a b : G) : χ (a*b) = χ a + χ b := by
    have hu : U.mkQ ((S.iso.symm b).y i • β i (S.iso.symm a).r) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact U.smul_mem _ (LinearMap.mem_range_self _ _)
    unfold χ
    rw [map_mul, mul_z, map_add, hu, add_zero, map_add, map_add]
  have hz := hkill χ hχ (Pi.single i v)
  unfold χ at hz
  rw [← S.iso_central, MulEquiv.symm_apply_apply] at hz
  simpa [Model.central] using hz

end Sections

/-- Recognition from central coordinates and the annihilation of the
output by all additive characters. No assumption on the exponent of G,
or on the commutator form or the existence of a section, is needed. -/
theorem recognition [Finite ι] (hs : Separated x y) (hyy : ∀ i j k, x * y k ≠ y i * y j)
    (hkill : ∀ f : G → ZMod p, (∀ u v, f (u*v) = f u + f v) → ∀ z, f (C.inc z) = 0) :
    ∃ β : ∀ i, X →ₗ[ZMod p] D i, (∀ i, Function.Surjective (β i)) ∧
      Nonempty {e : Model β ≃* G // ∀ a, e (diag β x y a) = g (e a)} := by
  obtain ⟨β, ⟨S⟩⟩ := C.sections hs hyy
  exact ⟨β, S.surjective hkill, ⟨⟨S.iso, S.iso_action⟩⟩⟩

end CentralCoordinates
end Porc.Model

#print axioms Porc.Model.CentralCoordinates.exists_lift
#print axioms Porc.Model.CentralCoordinates.sections
#print axioms Porc.Model.CentralCoordinates.Sections.iso
#print axioms Porc.Model.CentralCoordinates.recognition
