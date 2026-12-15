import Porc.Top
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
Central group extensions with a marked automorphism.

The additive kernel is arbitrary. In the scalar case take the kernel to be the
additive group of the prime field and use a unit acting by multiplication.
A change by r sends (x,u) in the source to (x,u+r(x)) in the target.
-/

set_option autoImplicit false

namespace Porc.Cocycle

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- The normalized cocycle for multiplication, together with the correction
to the chosen lift of the two marked automorphisms. -/
@[ext] structure Pair (g : G ≃* G) (a : A ≃+ A) where
  z : G → G → A
  t : G → A
  z_one_left : ∀ x, z 1 x = 0
  z_one_right : ∀ x, z x 1 = 0
  cocycle : ∀ x y w, z x y + z (x * y) w = z y w + z x (y * w)
  t_one : t 1 = 0
  lift_eq : ∀ x y, z (g x) (g y) - a (z x y) = t (x * y) - t x - t y

/-- Multiplication by a unit, as an additive equivalence. -/
def scalar {k : Type*} [CommRing k] (a : kˣ) : k ≃+ k :=
  (LinearEquiv.smulOfUnit (M := k) a).toAddEquiv

@[simp] theorem scalar_apply {k : Type*} [CommRing k] (a : kˣ) (u : k) :
    scalar a u = (a : k) * u := rfl

abbrev ScalarPair {k : Type*} [CommRing k] (g : G ≃* G) (a : kˣ) :=
  Pair g (scalar a)

variable {g : G ≃* G} {a : A ≃+ A}

namespace Pair

attribute [simp] z_one_left z_one_right t_one

/-- The carrier of the extension, with separate fields for the two coordinates. -/
@[ext] structure Total (c : Pair g a) where
  base : G
  fiber : A

variable (c : Pair g a)

def coords : c.Total ≃ G × A where
  toFun p := (p.base, p.fiber)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite G] [Finite A] : Finite c.Total :=
  Finite.of_equiv (G × A) c.coords.symm

theorem card_total : Nat.card c.Total = Nat.card G * Nat.card A := by
  rw [Nat.card_congr c.coords, Nat.card_prod]

instance : Group c.Total where
  one := ⟨1, 0⟩
  mul p q := ⟨p.base * q.base, p.fiber + q.fiber + c.z p.base q.base⟩
  inv p := ⟨p.base⁻¹, -p.fiber - c.z p.base⁻¹ p.base⟩
  one_mul p := by
    apply Total.ext
    · exact one_mul p.base
    · change 0 + p.fiber + c.z 1 p.base = p.fiber
      simp
  mul_one p := by
    apply Total.ext
    · exact mul_one p.base
    · change p.fiber + 0 + c.z p.base 1 = p.fiber
      simp
  inv_mul_cancel p := by
    apply Total.ext
    · exact inv_mul_cancel p.base
    · change -p.fiber - c.z p.base⁻¹ p.base + p.fiber + c.z p.base⁻¹ p.base = 0
      abel
  mul_assoc p q r := by
    apply Total.ext
    · exact mul_assoc p.base q.base r.base
    · change p.fiber + q.fiber + c.z p.base q.base + r.fiber +
          c.z (p.base * q.base) r.base =
        p.fiber + (q.fiber + r.fiber + c.z q.base r.base) + c.z p.base (q.base * r.base)
      calc
        _ = (p.fiber + q.fiber + r.fiber) +
            (c.z p.base q.base + c.z (p.base * q.base) r.base) := by abel
        _ = _ := by rw [c.cocycle]; abel

variable {c} in
@[simp] theorem base_mul (p q : c.Total) : (p * q).base = p.base * q.base := rfl

variable {c} in
@[simp] theorem fiber_mul (p q : c.Total) :
    (p * q).fiber = p.fiber + q.fiber + c.z p.base q.base := rfl

@[simp] theorem base_one : (1 : c.Total).base = 1 := rfl
@[simp] theorem fiber_one : (1 : c.Total).fiber = 0 := rfl

def proj : c.Total →* G where
  toFun p := p.base
  map_one' := rfl
  map_mul' _ _ := rfl

def incl : Multiplicative A →* c.Total where
  toFun u := ⟨1, u.toAdd⟩
  map_one' := rfl
  map_mul' u v := by
    apply Total.ext
    · exact (one_mul 1).symm
    · change u.toAdd + v.toAdd = u.toAdd + v.toAdd + c.z 1 1
      simp

@[simp] theorem proj_apply (p : c.Total) : c.proj p = p.base := rfl
@[simp] theorem base_incl (u : Multiplicative A) : (c.incl u).base = 1 := rfl
@[simp] theorem fiber_incl (u : Multiplicative A) : (c.incl u).fiber = u.toAdd := rfl

/-- The extension is short exact, using the multiplicative tag on the kernel. -/
def seq : GroupExtension (Multiplicative A) c.Total G where
  inl := c.incl
  rightHom := c.proj
  inl_injective := fun _ _ h => congrArg (fun p : c.Total => Multiplicative.ofAdd p.fiber) h
  range_inl_eq_ker_rightHom := by
    ext p
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · intro h
      exact ⟨Multiplicative.ofAdd p.fiber, Total.ext h.symm rfl⟩
  rightHom_surjective x := ⟨⟨x, 0⟩, rfl⟩

theorem central (u : Multiplicative A) (p : c.Total) : c.incl u * p = p * c.incl u := by
  ext <;> simp [add_comm]

def sec (x : G) : c.Total := ⟨x, 0⟩

@[simp] theorem base_sec (x : G) : (c.sec x).base = x := rfl
@[simp] theorem fiber_sec (x : G) : (c.sec x).fiber = 0 := rfl
@[simp] theorem sec_one : c.sec 1 = 1 := rfl

theorem decompose (p : c.Total) :
    c.sec p.base * c.incl (Multiplicative.ofAdd p.fiber) = p := by
  ext <;> simp

/-- The automorphism of the extension is a genuine group automorphism. -/
def lift : c.Total ≃* c.Total where
  toFun p := ⟨g p.base, a p.fiber + c.t p.base⟩
  invFun p := ⟨g.symm p.base, a.symm (p.fiber - c.t (g.symm p.base))⟩
  left_inv p := by
    apply Total.ext
    · exact g.symm_apply_apply _
    · change a.symm (a p.fiber + c.t p.base - c.t (g.symm (g p.base))) = p.fiber
      simp
  right_inv p := by
    apply Total.ext
    · exact g.apply_symm_apply _
    · change a (a.symm (p.fiber - c.t (g.symm p.base))) + c.t (g.symm p.base) = p.fiber
      simp
  map_mul' p q := by
    apply Total.ext
    · exact map_mul g p.base q.base
    · change a (p * q).fiber + c.t (p * q).base =
        a p.fiber + c.t p.base + (a q.fiber + c.t q.base) + c.z (g p.base) (g q.base)
      rw [fiber_mul, base_mul, map_add, map_add, sub_eq_iff_eq_add.mp (c.lift_eq p.base q.base)]
      abel

@[simp] theorem base_lift (p : c.Total) : (c.lift p).base = g p.base := rfl
@[simp] theorem fiber_lift (p : c.Total) : (c.lift p).fiber = a p.fiber + c.t p.base := rfl

theorem lift_incl (u : A) :
    c.lift (c.incl (.ofAdd u)) = c.incl (.ofAdd (a u)) := by
  ext <;> simp

/-- Change coordinates by adding a normalized function to the fiber. -/
def change (r : G → A) (hr : r 1 = 0) : Pair g a where
  z x y := c.z x y + (r (x * y) - r x - r y)
  t x := c.t x + (r (g x) - a (r x))
  z_one_left x := by simp [hr]
  z_one_right x := by simp [hr]
  cocycle x y w := by
    rw [mul_assoc]
    calc
      _ = c.z x y + c.z (x * y) w + (r (x * (y * w)) - r x - r y - r w) := by abel
      _ = _ := by rw [c.cocycle]; abel
  t_one := by simp [hr]
  lift_eq x y := by
    rw [map_mul, map_add, map_sub, map_sub, sub_eq_iff_eq_add.mp (c.lift_eq x y)]
    abel

/-- Translation between the original total space and its new coordinates. -/
def changeEquiv (r : G → A) (hr : r 1 = 0) :
    c.Total ≃* (c.change r hr).Total where
  toFun p := ⟨p.base, p.fiber + r p.base⟩
  invFun p := ⟨p.base, p.fiber - r p.base⟩
  left_inv p := Total.ext rfl (add_sub_cancel_right p.fiber _)
  right_inv p := Total.ext rfl (sub_add_cancel p.fiber _)
  map_mul' p q := by
    apply Total.ext
    · rfl
    · change (p * q).fiber + r (p * q).base =
        p.fiber + r p.base + (q.fiber + r q.base) + (c.change r hr).z p.base q.base
      rw [fiber_mul, base_mul]
      dsimp [change]
      abel

theorem changeEquiv_lift (r : G → A) (hr : r 1 = 0) (p : c.Total) :
    c.changeEquiv r hr (c.lift p) = (c.change r hr).lift (c.changeEquiv r hr p) := by
  apply Total.ext
  · rfl
  · change a p.fiber + c.t p.base + r (g p.base) =
      a (p.fiber + r p.base) + (c.change r hr).t p.base
    dsimp [change]
    rw [map_add]
    abel

end Pair

end Porc.Cocycle

namespace Porc.Cocycle.Pair

variable {G A : Type*} [Group G] [AddCommGroup A]
variable {g : G ≃* G} {a : A ≃+ A}
variable (c d : Pair g a)

/-- Isomorphisms fixing the kernel and quotient and respecting both lifts. -/
abbrev Iso :=
  { e : c.Total ≃* d.Total //
    (∀ p, (e p).base = p.base) ∧
    (∀ u : Multiplicative A, e (c.incl u) = d.incl u) ∧
    (∀ p, e (c.lift p) = d.lift (e p)) }

/-- The translation groupoid between two normalized pairs. -/
def IsChange (r : G → A) : Prop :=
  r 1 = 0 ∧
  (∀ x y, d.z x y = c.z x y + (r (x * y) - r x - r y)) ∧
  (∀ x, d.t x = c.t x + (r (g x) - a (r x)))

theorem isChange_iff (r : G → A) :
    IsChange c d r ↔ ∃ hr : r 1 = 0, c.change r hr = d := by
  constructor
  · rintro ⟨hr, hz, ht⟩
    exact ⟨hr, Pair.ext (funext fun x => funext fun y => (hz x y).symm)
      (funext fun x => (ht x).symm)⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨hr, fun _ _ => rfl, fun _ => rfl⟩

/-- The stabilizing changes are exactly the equivariant additive characters. -/
theorem isChange_self (r : G → A) :
    IsChange c c r ↔ (∀ x y, r (x * y) = r x + r y) ∧ (∀ x, r (g x) = a (r x)) := by
  constructor
  · rintro ⟨_, hz, ht⟩
    constructor
    · intro x y
      have h : r (x * y) - r x - r y = 0 := add_left_cancel
        (show c.z x y + (r (x * y) - r x - r y) = c.z x y + 0 from
          (hz x y).symm.trans (add_zero _).symm)
      rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h
      exact h
    · intro x
      exact sub_eq_zero.mp (add_left_cancel
        (show c.t x + (r (g x) - a (r x)) = c.t x + 0 from
          (ht x).symm.trans (add_zero _).symm))
  · rintro ⟨hr, ha⟩
    have h1 : r 1 = 0 := by
      have h := hr 1 1
      rw [one_mul] at h
      exact add_left_cancel ((h.symm).trans (add_zero _).symm)
    refine ⟨h1, ?_, ?_⟩
    · intro x y
      rw [hr]
      abel
    · intro x
      simp [ha]

variable {c d}

def isoOfChange (r : G → A) (hr : IsChange c d r) : Iso c d := by
  let e : c.Total ≃* d.Total := {
    toFun := fun p => ⟨p.base, p.fiber + r p.base⟩
    invFun := fun p => ⟨p.base, p.fiber - r p.base⟩
    left_inv := fun p => Total.ext rfl (add_sub_cancel_right p.fiber _)
    right_inv := fun p => Total.ext rfl (sub_add_cancel p.fiber _)
    map_mul' := by
      intro p q
      apply Total.ext
      · rfl
      · change (p * q).fiber + r (p * q).base =
          p.fiber + r p.base + (q.fiber + r q.base) + d.z p.base q.base
        rw [fiber_mul, base_mul, hr.2.1]
        abel
  }
  refine ⟨e, fun _ => rfl, ?_, ?_⟩
  · intro u
    apply Total.ext
    · rfl
    · change u.toAdd + r 1 = u.toAdd
      rw [hr.1, add_zero]
  · intro p
    apply Total.ext
    · rfl
    · change a p.fiber + c.t p.base + r (g p.base) =
        a (p.fiber + r p.base) + d.t p.base
      rw [map_add, hr.2.2]
      abel

def shift (e : Iso c d) (x : G) : A := (e.val (c.sec x)).fiber

@[simp] theorem shift_one (e : Iso c d) : shift e 1 = 0 := by
  simp [shift]

theorem fiber_iso (e : Iso c d) (p : c.Total) :
    (e.val p).fiber = p.fiber + shift e p.base := by
  calc
    _ = (e.val (c.sec p.base * c.incl (Multiplicative.ofAdd p.fiber))).fiber := by
      rw [c.decompose]
    _ = _ := by rw [map_mul, e.property.2.1]; simp [shift, add_comm]

theorem isChange_shift (e : Iso c d) : IsChange c d (shift e) := by
  refine ⟨shift_one e, ?_, ?_⟩
  · intro x y
    have h := congrArg Total.fiber (map_mul e.val (c.sec x) (c.sec y))
    rw [fiber_iso, fiber_mul, base_mul, fiber_mul, e.property.1, e.property.1,
      base_sec, base_sec, fiber_sec, fiber_sec, zero_add, zero_add] at h
    change c.z x y + shift e (x * y) = shift e x + shift e y + d.z x y at h
    calc
      _ = c.z x y + shift e (x * y) - shift e x - shift e y := by rw [h]; abel
      _ = _ := by abel
  · intro x
    have h := congrArg Total.fiber (e.property.2.2 (c.sec x))
    rw [fiber_iso, fiber_lift, base_lift, fiber_lift, e.property.1, base_sec,
      fiber_sec, map_zero, zero_add] at h
    change c.t x + shift e (g x) = a (shift e x) + d.t x at h
    calc
      _ = c.t x + shift e (g x) - a (shift e x) := by rw [h]; abel
      _ = _ := by abel

/-- All lift-preserving equivalences over the two endpoints, with no quotient
taken on either side. This equivalence also computes their number. -/
def isoEquivChange (c d : Pair g a) :
    Iso c d ≃ { r : G → A // IsChange c d r } where
  toFun e := ⟨shift e, isChange_shift e⟩
  invFun r := isoOfChange r.val r.property
  left_inv e := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro p
    exact Total.ext (e.property.1 p).symm (fiber_iso e p).symm
  right_inv r := by
    apply Subtype.ext
    funext x
    change 0 + r.val x = r.val x
    exact zero_add _

theorem iso_iff (c d : Pair g a) :
    Nonempty (Iso c d) ↔ ∃ r : G → A, ∃ hr : r 1 = 0, c.change r hr = d := by
  constructor
  · rintro ⟨e⟩
    exact ⟨shift e, (isChange_iff _ _ _).mp (isChange_shift e)⟩
  · rintro ⟨r, h⟩
    exact ⟨isoOfChange r ((isChange_iff _ _ _).mpr h)⟩

end Porc.Cocycle.Pair

namespace Porc.Cocycle

variable {G A L : Type*} [Group G] [AddCommGroup A] [Group L]

/-- Every actual central extension with a compatible lift has the stated
coordinates, preserving the injection, projection and chosen automorphism. -/
theorem exists_pair (S : GroupExtension (Multiplicative A) L G)
    (g : G ≃* G) (a : A ≃+ A) (b : L ≃* L)
    (central : ∀ u v, S.inl u * v = v * S.inl u)
    (onKernel : ∀ u : A, b (S.inl (.ofAdd u)) = S.inl (.ofAdd (a u)))
    (over : ∀ v, S.rightHom (b v) = g (S.rightHom v)) :
    ∃ c : Pair g a, ∃ e : c.Total ≃* L,
      (∀ p, S.rightHom (e p) = p.base) ∧
      (∀ u, e (c.incl u) = S.inl u) ∧
      (∀ p, e (c.lift p) = b (e p)) := by
  let i : A → L := fun u => S.inl (.ofAdd u)
  have i_add : ∀ u v, i (u + v) = i u * i v :=
    fun u v => map_mul S.inl (.ofAdd u) (.ofAdd v)
  have i_zero : i 0 = 1 := map_one S.inl
  have i_inj : Function.Injective i := by
    intro u v h
    exact congrArg Multiplicative.toAdd (S.inl_injective h)
  let s : G → L := fun x => S.surjInvRightHom x * (S.surjInvRightHom 1)⁻¹
  have s_one : s 1 = 1 := mul_inv_cancel _
  have section_eq : ∀ x, S.rightHom (s x) = x := by
    intro x
    dsimp [s]
    rw [map_mul, map_inv, S.surjInvRightHom.rightHom_section,
      S.surjInvRightHom.rightHom_section, inv_one, mul_one]
  let f : G → A → L := fun x u => i u * s x
  have f_proj : ∀ x u, S.rightHom (f x u) = x := by
    intro x u
    dsimp [f, i]
    rw [map_mul, S.rightHom_inl, section_eq, one_mul]
  have f_inj : ∀ x, Function.Injective (f x) := by
    intro x u v h
    exact i_inj (mul_right_cancel h)
  have f_surj : ∀ x v, S.rightHom v = x → ∃ u, f x u = v := by
    intro x v hv
    have h : v * (s x)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        section_eq, hv, mul_inv_cancel]
    obtain ⟨u, hu⟩ := h
    refine ⟨u.toAdd, ?_⟩
    change S.inl u * s x = v
    rw [hu, inv_mul_cancel_right]
  have hz : ∀ x y, ∃ u, f (x * y) u = s x * s y :=
    fun x y => f_surj _ _ (by rw [map_mul, section_eq, section_eq])
  have ht : ∀ x, ∃ u, f (g x) u = b (s x) :=
    fun x => f_surj _ _ (by rw [over, section_eq])
  choose z hz using hz
  choose t ht using ht
  have f_zero : ∀ x, f x 0 = s x := fun x => by dsimp [f]; rw [i_zero, one_mul]
  have f_mul : ∀ x y u v, f x u * f y v = f (x * y) (u + v + z x y) := by
    intro x y u v
    change i u * s x * (i v * s y) = i (u + v + z x y) * s (x * y)
    rw [mul_assoc, ← mul_assoc (s x), ← central (.ofAdd v) (s x)]
    change i u * (i v * s x * s y) = _
    rw [mul_assoc (i v), ← mul_assoc, i_add, i_add,
      mul_assoc (i u * i v) (i (z x y))]
    exact congrArg (i u * i v * ·) (hz x y).symm
  have f_lift : ∀ x u, b (f x u) = f (g x) (a u + t x) := by
    intro x u
    change b (S.inl (.ofAdd u) * s x) = i (a u + t x) * s (g x)
    rw [map_mul, onKernel, i_add, mul_assoc]
    exact congrArg (i (a u) * ·) (ht x).symm
  have zl : ∀ x, z 1 x = 0 := by
    intro x
    apply f_inj (1 * x)
    rw [hz, f_zero, s_one, one_mul, one_mul]
  have zr : ∀ x, z x 1 = 0 := by
    intro x
    apply f_inj (x * 1)
    rw [hz, f_zero, s_one, mul_one, mul_one]
  have assoc : ∀ x y w, z x y + z (x * y) w = z y w + z x (y * w) := by
    intro x y w
    have h := mul_assoc (f x 0) (f y 0) (f w 0)
    simp only [f_mul, zero_add, add_zero, mul_assoc] at h
    exact f_inj _ h
  have t0 : t 1 = 0 := by
    apply f_inj (g 1)
    rw [ht, f_zero, s_one, map_one, map_one, s_one]
  have leq : ∀ x y, z (g x) (g y) - a (z x y) = t (x * y) - t x - t y := by
    intro x y
    have h := map_mul b (f x 0) (f y 0)
    simp only [f_mul, f_lift, map_zero, zero_add, map_mul] at h
    have he : a (z x y) + t (x * y) = t x + t y + z (g x) (g y) := f_inj _ h
    have he' := (eq_sub_iff_add_eq).mpr
      (show t (x * y) + a (z x y) = t x + t y + z (g x) (g y) from
        (add_comm _ _).trans he)
    rw [he']
    abel
  let c : Pair g a := ⟨z, t, zl, zr, assoc, t0, leq⟩
  let F : c.Total → L := fun p => f p.base p.fiber
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨x, u⟩ ⟨y, v⟩ h
      change f x u = f y v at h
      have hxy := congrArg S.rightHom h
      rw [f_proj, f_proj] at hxy
      subst y
      exact Pair.Total.ext rfl (f_inj x h)
    · intro v
      obtain ⟨u, hu⟩ := f_surj _ v rfl
      exact ⟨⟨S.rightHom v, u⟩, hu⟩
  let e : c.Total ≃* L := {
    toEquiv := Equiv.ofBijective F hF
    map_mul' := fun p q => (f_mul p.base q.base p.fiber q.fiber).symm
  }
  refine ⟨c, e, fun p => f_proj p.base p.fiber, ?_, fun p => (f_lift p.base p.fiber).symm⟩
  intro u
  change S.inl u * s 1 = S.inl u
  rw [s_one, mul_one]

end Porc.Cocycle

namespace Porc.Cocycle.Pair

variable {G A : Type*} [Group G] [AddCommGroup A]
variable {g : G ≃* G} {a : A ≃+ A} (c : Pair g a)

/-- The central coordinate accrued from multiplying n copies of a section value. -/
def powerTerm (x : G) (n : ℕ) : A := ∑ i ∈ Finset.range n, c.z (x ^ i) x

theorem pow_mk (x : G) (u : A) (n : ℕ) :
    (⟨x, u⟩ : c.Total) ^ n = ⟨x ^ n, n • u + c.powerTerm x n⟩ := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_smul, powerTerm, Finset.range_zero, Finset.sum_empty, add_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, succ_nsmul]
    apply Total.ext
    · rfl
    · change n • u + c.powerTerm x n + u + c.z (x ^ n) x =
        n • u + u + c.powerTerm x (n + 1)
      unfold powerTerm
      rw [Finset.sum_range_succ]
      abel

theorem central_iff (x : G) (u : A) :
    (∀ p : c.Total, (⟨x, u⟩ : c.Total) * p = p * ⟨x, u⟩) ↔
      (∀ y, x * y = y * x) ∧ (∀ y, c.z x y = c.z y x) := by
  constructor
  · intro h
    constructor
    · intro y
      exact congrArg Total.base (h (c.sec y))
    · intro y
      have e := congrArg Total.fiber (h (c.sec y))
      change u + 0 + c.z x y = 0 + u + c.z y x at e
      rw [add_zero, zero_add] at e
      exact add_left_cancel e
  · rintro ⟨hx, hz⟩ p
    apply Total.ext
    · exact hx p.base
    · change u + p.fiber + c.z x p.base = p.fiber + u + c.z p.base x
      rw [hz, add_comm u p.fiber]

theorem pow_eq_one_iff (x : G) (u : A) (n : ℕ) (hx : x ^ n = 1) (hu : n • u = 0) :
    (⟨x, u⟩ : c.Total) ^ n = 1 ↔ c.powerTerm x n = 0 := by
  rw [pow_mk, hx, hu, zero_add]
  exact ⟨fun h => congrArg Total.fiber h, fun h => Total.ext rfl h⟩

theorem lift_pow_iff (x : G) (u : A) (n : ℕ) (hx : g x = x ^ n) :
    c.lift ⟨x, u⟩ = (⟨x, u⟩ : c.Total) ^ n ↔
      a u + c.t x = n • u + c.powerTerm x n := by
  rw [pow_mk]
  exact ⟨fun h => congrArg Total.fiber h, fun h => Total.ext hx h⟩

variable {k : Type*} [Field k] {b : kˣ}

theorem scalar_lift_pow_iff (d : ScalarPair g b) (x : G) (u : k) (n : ℕ)
    (hx : g x = x ^ n) :
    d.lift ⟨x, u⟩ = (⟨x, u⟩ : d.Total) ^ n ↔
      ((b : k) - (n : k)) * u = d.powerTerm x n - d.t x := by
  rw [d.lift_pow_iff x u n hx, scalar_apply, nsmul_eq_mul, sub_mul, eq_sub_iff_add_eq,
    sub_add_eq_add_sub, sub_eq_iff_eq_add, add_comm (d.powerTerm x n)]

theorem scalar_lift_unique (d : ScalarPair g b) (x : G) (n : ℕ)
    (hx : g x = x ^ n) (hne : (b : k) ≠ (n : k)) :
    ∃! u : k, d.lift ⟨x, u⟩ = (⟨x, u⟩ : d.Total) ^ n := by
  have h0 := sub_ne_zero.mpr hne
  refine ⟨((b : k) - (n : k))⁻¹ * (d.powerTerm x n - d.t x), ?_, ?_⟩
  · apply (scalar_lift_pow_iff d x _ n hx).mpr
    rw [mul_inv_cancel_left₀ h0]
  · intro u hu
    rw [scalar_lift_pow_iff d x _ n hx] at hu
    rw [← hu, inv_mul_cancel_left₀ h0]

end Porc.Cocycle.Pair

namespace Porc.Cocycle

open LinearMap Module

noncomputable section

variable (k G : Type*) [Field k] [Group G]

/-- Normalized scalar one-cochains. -/
def normalized : Submodule k (G → k) where
  carrier := {r | r 1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f h hf hh
    change f 1 = 0 at hf
    change h 1 = 0 at hh
    change f 1 + h 1 = 0
    rw [hf, hh, add_zero]
  smul_mem' := by
    intro b f hf
    change f 1 = 0 at hf
    change b * f 1 = 0
    rw [hf, mul_zero]

/-- Ordinary normalized scalar two-cocycles for the trivial action. -/
def ordinary : Submodule k (G → G → k) where
  carrier := {z | (∀ x, z 1 x = 0) ∧ (∀ x, z x 1 = 0) ∧
    ∀ x y w, z x y + z (x * y) w = z y w + z x (y * w)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro z z' ⟨hz, hzr, hc⟩ ⟨hz', hzr', hc'⟩
    refine ⟨fun x => by simp [hz, hz'], fun x => by simp [hzr, hzr'], ?_⟩
    intro x y w
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hc, hc', add_add_add_comm]
  smul_mem' := by
    rintro b z ⟨hz, hzr, hc⟩
    refine ⟨fun x => by simp [hz], fun x => by simp [hzr], ?_⟩
    intro x y w
    simp only [Pi.smul_apply, ← smul_add, hc]

abbrev N := ↥(normalized k G)
abbrev Z := ↥(ordinary k G)

/-- The sign convention agrees with the change of coordinates in Pair.change. -/
def boundary : N k G →ₗ[k] Z k G where
  toFun r := ⟨fun x y => r.val (x * y) - r.val x - r.val y, by
    have h : r.val 1 = 0 := r.property
    refine ⟨fun x => by simp [h], fun x => by simp [h], ?_⟩
    intro x y w
    dsimp only
    rw [mul_assoc]
    abel⟩
  map_add' r s := by
    apply Subtype.ext
    funext x y
    change (r.val (x * y) + s.val (x * y)) - (r.val x + s.val x) - (r.val y + s.val y) =
      r.val (x * y) - r.val x - r.val y + (s.val (x * y) - s.val x - s.val y)
    abel
  map_smul' b r := by
    apply Subtype.ext
    funext x y
    change b • r.val (x * y) - b • r.val x - b • r.val y =
      b • (r.val (x * y) - r.val x - r.val y)
    rw [smul_sub, smul_sub]

/-- Ordinary scalar extension classes. -/
abbrev E := Z k G ⧸ LinearMap.range (boundary k G)

variable {k G} (g : G ≃* G) (b : kˣ)

def pullOne : N k G →ₗ[k] N k G where
  toFun r := ⟨fun x => r.val (g x), by
    change r.val (g 1) = 0
    rw [map_one]
    exact r.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullTwo : Z k G →ₗ[k] Z k G where
  toFun z := ⟨fun x y => z.val (g x) (g y), by
    refine ⟨fun x => ?_, fun x => ?_, fun x y w => ?_⟩
    · simp only [map_one]; exact z.property.1 _
    · simp only [map_one]; exact z.property.2.1 _
    · simp only [map_mul]; exact z.property.2.2 _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diffOne : N k G →ₗ[k] N k G :=
  pullOne g - (b : k) • LinearMap.id

def diffTwo : Z k G →ₗ[k] Z k G :=
  pullTwo g - (b : k) • LinearMap.id

theorem diff_boundary (r : N k G) :
    diffTwo g b (boundary k G r) = boundary k G (diffOne g b r) := by
  apply Subtype.ext
  funext x y
  change r.val (g x * g y) - r.val (g x) - r.val (g y) -
    (b : k) • (r.val (x * y) - r.val x - r.val y) =
    r.val (g (x * y)) - (b : k) • r.val (x * y) -
      (r.val (g x) - (b : k) • r.val x) - (r.val (g y) - (b : k) • r.val y)
  rw [map_mul, smul_sub, smul_sub]
  abel

/-- The operator g* − b on ordinary cohomology. -/
def induced : E k G →ₗ[k] E k G :=
  (LinearMap.range (boundary k G)).mapQ _ (diffTwo g b) <| by
    rintro _ ⟨r, rfl⟩
    exact ⟨diffOne g b r, (diff_boundary g b r).symm⟩

/-- The vanishing condition for an ordinary cocycle and a proposed lift. -/
def defect : (Z k G × N k G) →ₗ[k] Z k G :=
  (diffTwo g b).coprod (-(boundary k G))

/-- The vector space of normalized cocycles together with the lift correction. -/
def Marked := ↥(LinearMap.ker (defect g b))

instance : AddCommGroup (Marked g b) :=
  inferInstanceAs (AddCommGroup ↥(LinearMap.ker (defect g b)))

instance : Module k (Marked g b) :=
  inferInstanceAs (Module k ↥(LinearMap.ker (defect g b)))

instance [Finite G] : Module.Finite k (Marked g b) :=
  inferInstanceAs (Module.Finite k ↥(LinearMap.ker (defect g b)))

theorem mem_marked (v : Z k G × N k G) :
    v ∈ LinearMap.ker (defect g b) ↔ diffTwo g b v.1 = boundary k G v.2 := by
  change diffTwo g b v.1 + -(boundary k G v.2) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]

/-- The kernel data are precisely the normalized pairs used for the groups above. -/
def markedEquiv : Marked g b ≃ ScalarPair g b where
  toFun v := {
    z := v.val.1.val
    t := v.val.2.val
    z_one_left := v.val.1.property.1
    z_one_right := v.val.1.property.2.1
    cocycle := v.val.1.property.2.2
    t_one := v.val.2.property
    lift_eq := fun x y => congrFun (congrFun (congrArg Subtype.val
      ((mem_marked g b v.val).mp v.property)) x) y
  }
  invFun c := ⟨(⟨c.z, c.z_one_left, c.z_one_right, c.cocycle⟩, ⟨c.t, c.t_one⟩),
    (mem_marked g b _).mpr (Subtype.ext (funext fun x => funext fun y => c.lift_eq x y))⟩
  left_inv _ := rfl
  right_inv _ := rfl

def changes : N k G →ₗ[k] Marked g b :=
  ((boundary k G).prod (diffOne g b)).codRestrict _ (fun r =>
    (mem_marked g b _).mpr (diff_boundary g b r))

/-- Scalar extension classes with an automorphism lift at weight b. -/
abbrev H := Marked g b ⧸ LinearMap.range (changes g b)

theorem mem_ker_changes (r : N k G) :
    r ∈ LinearMap.ker (changes g b) ↔
      (∀ x y, r.val (x * y) = r.val x + r.val y) ∧
      (∀ x, r.val (g x) = (b : k) * r.val x) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h₁ := congrArg (fun v : Marked g b => v.val.1) h
    have h₂ := congrArg (fun v : Marked g b => v.val.2) h
    constructor
    · intro x y
      have hxy : r.val (x * y) - r.val x - r.val y = 0 :=
        congrFun (congrFun (congrArg Subtype.val h₁) x) y
      rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hxy
      exact hxy
    · intro x
      exact sub_eq_zero.mp (congrFun (congrArg Subtype.val h₂) x)
  · rintro ⟨hr, hg⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext x y
      change r.val (x * y) - r.val x - r.val y = 0
      rw [hr]
      abel
    · apply Subtype.ext
      funext x
      change r.val (g x) - (b : k) * r.val x = 0
      exact sub_eq_zero.mpr (hg x)

/-- The cokernel of the defect map computes the cokernel on ordinary classes. -/
def pass : E k G →ₗ[k] (Z k G ⧸ LinearMap.range (defect g b)) :=
  (LinearMap.range (boundary k G)).mapQ _ LinearMap.id <| by
    rintro _ ⟨r, rfl⟩
    refine ⟨(0, -r), ?_⟩
    change diffTwo g b 0 + -(boundary k G (-r)) = boundary k G r
    rw [map_zero, map_neg, neg_neg, zero_add]

theorem pass_surjective : Function.Surjective (pass g b) := by
  intro u
  obtain ⟨v, rfl⟩ := (LinearMap.range (defect g b)).mkQ_surjective u
  exact ⟨(LinearMap.range (boundary k G)).mkQ v, rfl⟩

theorem ker_pass : LinearMap.ker (pass g b) = LinearMap.range (induced g b) := by
  apply Submodule.ext
  intro x
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k G)).mkQ_surjective x
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk z : Z k G ⧸ LinearMap.range (defect g b)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨v, t⟩, h⟩
    refine ⟨(LinearMap.range (boundary k G)).mkQ v, ?_⟩
    change (Submodule.Quotient.mk (diffTwo g b v) : E k G) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    refine ⟨t, ?_⟩
    change diffTwo g b v + -(boundary k G t) = z at h
    rw [← h]
    abel
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := (LinearMap.range (boundary k G)).mkQ_surjective y
    change (Submodule.Quotient.mk (diffTwo g b v) : E k G) = Submodule.Quotient.mk z at hy
    rw [Submodule.Quotient.eq] at hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨(v, t), ?_⟩
    change diffTwo g b v + -(boundary k G t) = z
    rw [ht]
    abel

theorem finrank_H [Finite G] :
    finrank k (H g b) = finrank k (LinearMap.ker (induced g b)) +
      finrank k (LinearMap.ker (changes g b)) := by
  have h₁ := (pass g b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pass_surjective g b), finrank_top, ker_pass] at h₁
  have h₂ := (induced g b).finrank_range_add_finrank_ker
  have h₃ := (LinearMap.range (defect g b)).finrank_quotient_add_finrank
  have h₄ := (defect g b).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h₄
  have h₅ := (changes g b).finrank_range_add_finrank_ker
  have h₆ := (LinearMap.range (changes g b)).finrank_quotient_add_finrank
  change finrank k (H g b) + _ = finrank k (Marked g b) at h₆
  change _ + finrank k (Marked g b) = _ at h₄
  omega

end
end Porc.Cocycle

namespace Porc.Cocycle
noncomputable section

variable {k G : Type*} [Field k] [Group G] {g : G ≃* G} {b : kˣ}

/-- The class of an explicit normalized scalar pair. -/
def classOf (c : ScalarPair g b) : H g b :=
  (LinearMap.range (changes g b)).mkQ ((markedEquiv g b).symm c)

theorem mark_change (c : ScalarPair g b) (r : N k G) :
    (markedEquiv g b).symm (c.change r.val r.property) =
      (markedEquiv g b).symm c + changes g b r := rfl

theorem class_eq_iff_iso (c d : ScalarPair g b) :
    classOf d = classOf c ↔ Nonempty (Pair.Iso c d) := by
  rw [Pair.iso_iff]
  change (Submodule.Quotient.mk ((markedEquiv g b).symm d) : H g b) =
    Submodule.Quotient.mk ((markedEquiv g b).symm c) ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, r.property, (markedEquiv g b).symm.injective ?_⟩
    rw [mark_change, hr]
    abel
  · rintro ⟨r, h, rfl⟩
    let s : N k G := ⟨r, h⟩
    refine ⟨s, ?_⟩
    change changes g b s =
      (markedEquiv g b).symm (c.change s.val s.property) - (markedEquiv g b).symm c
    rw [mark_change]
    abel

theorem class_surjective (g : G ≃* G) (b : kˣ) :
    Function.Surjective (classOf (g := g) (b := b)) := by
  intro u
  obtain ⟨v, rfl⟩ := (LinearMap.range (changes g b)).mkQ_surjective u
  exact ⟨markedEquiv g b v, by rw [classOf, Equiv.symm_apply_apply]⟩

def autoEquivKer (c : ScalarPair g b) :
    Pair.Iso c c ≃ ↥(LinearMap.ker (changes g b)) :=
  (Pair.isoEquivChange c c).trans {
    toFun := fun r => ⟨⟨r.val, r.property.1⟩, (mem_ker_changes g b _).mpr
      ((Pair.isChange_self c _).mp r.property)⟩
    invFun := fun r => ⟨r.val.val, (Pair.isChange_self c _).mpr
      ((mem_ker_changes g b _).mp r.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

end
end Porc.Cocycle

namespace Porc.Cocycle
noncomputable section
open Module

variable (k : Type*) [Field k] {G : Type*} [Group G] (g : G ≃* G)

/-- Direct, simultaneous pullback on both coordinates of the ordinary cocycle. -/
def pull : E k G →ₗ[k] E k G :=
  (LinearMap.range (boundary k G)).mapQ _ (pullTwo g) <| by
    rintro _ ⟨r, rfl⟩
    refine ⟨pullOne g r, ?_⟩
    apply Subtype.ext
    funext x y
    change r.val (g (x * y)) - r.val (g x) - r.val (g y) =
      r.val (g x * g y) - r.val (g x) - r.val (g y)
    rw [map_mul]

variable {k} (b : kˣ)

theorem induced_eq : induced g b = pull k g - (b : k) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k G)).mkQ_surjective v
  let Q := (LinearMap.range (boundary k G)).mkQ
  change Q (pullTwo g z - (b : k) • z) = Q (pullTwo g z) - (b : k) • Q z
  rw [map_sub, map_smul]

theorem finrank_H_eq [Finite G] :
    finrank k (H g b) =
      finrank k (LinearMap.ker (pull k g - (b : k) • LinearMap.id)) +
      finrank k (LinearMap.ker (changes g b)) := by
  rw [finrank_H, induced_eq]

theorem card_auto [Finite G] (c : ScalarPair g b) :
    Nat.card (Pair.Iso c c) = Nat.card k ^ finrank k (LinearMap.ker (changes g b)) := by
  rw [Nat.card_congr (autoEquivKer c), Module.natCard_eq_pow_finrank (K := k)]

theorem card_H [Finite G] :
    Nat.card (H g b) = Nat.card k ^ (finrank k (LinearMap.ker (induced g b)) +
      finrank k (LinearMap.ker (changes g b))) := by
  rw [Module.natCard_eq_pow_finrank (K := k), finrank_H]

end
end Porc.Cocycle

namespace Porc.Cocycle
noncomputable section

open Module

variable {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (g : MulAut G)
  (a b : (ZMod p)ˣ)

/-- The shear kernel identifies with the equivariant character space used
in the definition of the split elementary quotient. -/
def kerChangesEquivChar :
    ↥(LinearMap.ker (changes g a)) ≃ {χ : G → ZMod p // Top.IsChar p g a χ} where
  toFun r :=
    let h := (mem_ker_changes g a _).mp r.property
    ⟨r.val.val, h.1, h.2⟩
  invFun χ := ⟨⟨χ.val, χ.property.one⟩, (mem_ker_changes g a _).mpr
    ⟨χ.property.mul, χ.property.scalar⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_ker_changes [Finite G] :
    finrank (ZMod p) (LinearMap.ker (changes g a)) = Top.e p g a := by
  have h := Nat.card_congr (kerChangesEquivChar p g a)
  rw [Top.card_char, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  have hlog := congrArg (Nat.log p) h
  simpa only [Nat.log_pow (Fact.out : p.Prime).one_lt] using hlog

theorem card_auto_zmod [Finite G] (c : ScalarPair g a) :
    Nat.card (Pair.Iso c c) = p ^ Top.e p g a := by
  rw [card_auto g a c, finrank_ker_changes, Nat.card_zmod]

/-- The corrected dimension counts actual eigenvectors on ordinary classes.
This does not require semisimplicity on the cochains or their quotient. -/
theorem corrected_eq [Finite G] :
    finrank (ZMod p) (H g a) - Top.e p g a =
      finrank (ZMod p) (LinearMap.ker (pull (ZMod p) g - (a : ZMod p) • LinearMap.id)) := by
  rw [finrank_H_eq, finrank_ker_changes, Nat.add_sub_cancel]

theorem mem_weight_iff (c : ScalarPair g a) (x : G) (hx : x ∈ Top.Z p g b) (u : ZMod p) :
    (⟨x, u⟩ : c.Total) ∈ Top.Z p c.lift b ↔
      (∀ y, c.z x y = c.z y x) ∧ c.powerTerm x p = 0 ∧
      ((a : ZMod p) - (b : ZMod p)) * u = c.powerTerm x (b : ZMod p).val - c.t x := by
  obtain ⟨hxc, hxp, hxg⟩ := (Top.mem_Z p g b).mp hx
  have hc : (⟨x, u⟩ : c.Total) ∈ Subgroup.center c.Total ↔ ∀ y, c.z x y = c.z y x := by
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      exact ((c.central_iff x u).mp (fun q => (h q).symm)).2
    · intro h q
      exact ((c.central_iff x u).mpr
        ⟨fun y => (Subgroup.mem_center_iff.mp hxc y).symm, h⟩ q).symm
  have hu : p • u = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [Top.mem_Z, hc, c.pow_eq_one_iff x u p hxp hu,
    Pair.scalar_lift_pow_iff c x u _ hxg, ZMod.natCast_zmod_val]

/-- The criterion on the cocycle for a given central element of weight b to
admit a central lift of the same weight in an extension by the line at a. -/
theorem lifts_weight_iff (c : ScalarPair g a) (x : G) (hx : x ∈ Top.Z p g b) :
    (∃ u, (⟨x, u⟩ : c.Total) ∈ Top.Z p c.lift b) ↔
      (∀ y, c.z x y = c.z y x) ∧ c.powerTerm x p = 0 ∧
      (a = b → c.t x = c.powerTerm x (b : ZMod p).val) := by
  simp only [mem_weight_iff p g a b c x hx]
  constructor
  · rintro ⟨u, h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun h => ?_⟩
    have he : (a : ZMod p) = (b : ZMod p) := congrArg Units.val h
    rw [he, sub_self, zero_mul] at h₃
    exact (sub_eq_zero.mp h₃.symm).symm
  · rintro ⟨h₁, h₂, h₃⟩
    by_cases h : a = b
    · exact ⟨0, h₁, h₂, by rw [mul_zero, h₃ h, sub_self]⟩
    · have h0 : (a : ZMod p) - (b : ZMod p) ≠ 0 :=
        sub_ne_zero.mpr fun he => h (Units.ext he)
      exact ⟨((a : ZMod p) - (b : ZMod p))⁻¹ * (c.powerTerm x (b : ZMod p).val - c.t x),
        h₁, h₂, mul_inv_cancel_left₀ h0 _⟩

end
end Porc.Cocycle

namespace Porc.Cocycle
noncomputable section

variable {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
  {g : G ≃* G} {a : A ≃+ A} {b : B ≃+ B}

/-- Apply an equivariant homomorphism to the kernel data. -/
def Pair.mapKernel (c : Pair g a) (l : A →+ B) (hl : ∀ u, l (a u) = b (l u)) :
    Pair g b where
  z x y := l (c.z x y)
  t x := l (c.t x)
  z_one_left x := by simp
  z_one_right x := by simp
  t_one := by simp
  cocycle x y w := by rw [← map_add, ← map_add, c.cocycle]
  lift_eq x y := by rw [← hl, ← map_sub, c.lift_eq, map_sub, map_sub]

theorem class_zero_iff {k : Type*} [Field k] {w : kˣ} (d : ScalarPair g w) :
    classOf d = 0 ↔ ∃ r : G → k, r 1 = 0 ∧
      (∀ x y, d.z x y = r (x * y) - r x - r y) ∧
      (∀ x, d.t x = r (g x) - (w : k) * r x) := by
  change (Submodule.Quotient.mk ((markedEquiv g w).symm d) : H g w) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, r.property, ?_, ?_⟩
    · intro x y
      exact (congrArg (fun v : Marked g w => v.val.1.val x y) hr).symm
    · intro x
      exact (congrArg (fun v : Marked g w => v.val.2.val x) hr).symm
  · rintro ⟨r, h1, hz, ht⟩
    refine ⟨⟨r, h1⟩, ?_⟩
    apply (markedEquiv g w).injective
    exact Pair.ext (funext fun x => funext fun y => (hz x y).symm)
      (funext fun x => (ht x).symm)

variable (p : ℕ) [Fact p.Prime] (c : Pair g a) (w : (ZMod p)ˣ)

/-- A character on the kernel extends precisely when the corresponding
scalar pushout has zero class in marked cohomology. -/
theorem extends_iff (l : A →+ ZMod p) (hl : ∀ u, l (a u) = scalar w (l u)) :
    (∃ χ : c.Total → ZMod p, Top.IsChar p c.lift w χ ∧
      ∀ u : A, χ (c.incl (.ofAdd u)) = l u) ↔ classOf (c.mapKernel l hl) = 0 := by
  rw [class_zero_iff]
  constructor
  · rintro ⟨χ, hχ, he⟩
    have hf (v : c.Total) : χ v = χ (c.sec v.base) + l v.fiber := by
      have h := hχ.mul (c.sec v.base) (c.incl (.ofAdd v.fiber))
      rw [c.decompose, he] at h
      exact h
    refine ⟨fun x => -χ (c.sec x), by simp [hχ.one], ?_, ?_⟩
    · intro x y
      have h := hχ.mul (c.sec x) (c.sec y)
      rw [hf (c.sec x * c.sec y), Pair.base_mul, Pair.fiber_mul, Pair.base_sec,
        Pair.base_sec, Pair.fiber_sec, Pair.fiber_sec, zero_add, zero_add] at h
      change l (c.z x y) = -χ (c.sec (x * y)) - -χ (c.sec x) - -χ (c.sec y)
      calc
        _ = χ (c.sec (x * y)) + l (c.z x y) - χ (c.sec (x * y)) := by abel
        _ = _ := by rw [h]; abel
    · intro x
      have h := hχ.scalar (c.sec x)
      rw [hf (c.lift (c.sec x)), Pair.base_lift, Pair.fiber_lift, Pair.base_sec,
        Pair.fiber_sec, map_zero, zero_add] at h
      change l (c.t x) = -χ (c.sec (g x)) - (w : ZMod p) * -χ (c.sec x)
      calc
        _ = χ (c.sec (g x)) + l (c.t x) - χ (c.sec (g x)) := by abel
        _ = _ := by rw [h, mul_neg]; abel
  · rintro ⟨r, hr, hz, ht⟩
    change ∀ x y, l (c.z x y) = r (x * y) - r x - r y at hz
    change ∀ x, l (c.t x) = r (g x) - (w : ZMod p) * r x at ht
    refine ⟨fun v => l v.fiber - r v.base, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      simp only [Pair.fiber_mul, Pair.base_mul, map_add, hz]
      abel
    · intro x
      simp only [Pair.fiber_lift, Pair.base_lift, map_add, hl, scalar_apply, ht, mul_sub]
      abel
    · intro u
      simp [hr]

/-- Functional version of independence of the extension classes, valid
for kernels with several weights and all finite groups. -/
theorem ker_le_D_iff :
    c.proj.ker ≤ Top.D p c.lift ↔
      ∀ (b : (ZMod p)ˣ) (l : A →+ ZMod p) (hl : ∀ u, l (a u) = scalar b (l u)),
        classOf (c.mapKernel l hl) = 0 → l = 0 := by
  constructor
  · intro hk b l hl h
    obtain ⟨χ, hχ, he⟩ := (extends_iff p c b l hl).mpr h
    ext u
    rw [← he]
    exact hχ.zero_of_mem_K (Top.D_le_K p c.lift b
      (hk (show c.incl (.ofAdd u) ∈ c.proj.ker from rfl)))
  · intro h v hv
    apply (Top.mem_D p c.lift).mpr
    intro b
    apply (Top.mem_K p c.lift b).mpr
    intro χ hχ
    let l : A →+ ZMod p := {
      toFun u := χ (c.incl (.ofAdd u))
      map_zero' := hχ.one
      map_add' x y := by rw [ofAdd_add, map_mul, hχ.mul]
    }
    have hl (u : A) : l (a u) = scalar b (l u) := by
      change χ (c.incl (.ofAdd (a u))) = (b : ZMod p) * χ (c.incl (.ofAdd u))
      rw [← c.lift_incl, hχ.scalar]
    have h0 : l = 0 := h b l hl ((extends_iff p c b l hl).mp ⟨χ, hχ, fun _ => rfl⟩)
    have hw : v = c.incl (.ofAdd v.fiber) := Pair.Total.ext hv rfl
    have he : χ v = l v.fiber := congrArg χ hw
    rw [he, h0]
    rfl

end
end Porc.Cocycle

/-! The comparison exact sequence on marked classes. -/

namespace Porc.Cocycle
noncomputable section

variable (k G : Type*) [Field k] [Group G]

/-- The normalized one-cochains which are homomorphisms. -/
def Characters := ↥(LinearMap.ker (boundary k G))

instance : AddCommGroup (Characters k G) :=
  inferInstanceAs (AddCommGroup ↥(LinearMap.ker (boundary k G)))

instance : Module k (Characters k G) :=
  inferInstanceAs (Module k ↥(LinearMap.ker (boundary k G)))

instance [Finite G] : Module.Finite k (Characters k G) :=
  inferInstanceAs (Module.Finite k ↥(LinearMap.ker (boundary k G)))

variable {k G} (g : G ≃* G) (b : kˣ)

/-- The difference of direct pullback and multiplication by the weight,
restricted to ordinary characters. -/
def charDiff : Characters k G →ₗ[k] Characters k G :=
  ((diffOne g b).comp (LinearMap.ker (boundary k G)).subtype).codRestrict _ <| by
    intro r
    rw [LinearMap.mem_ker]
    change boundary k G (diffOne g b r.val) = 0
    rw [← diff_boundary, LinearMap.mem_ker.mp r.property, map_zero]

/-- Keep the underlying extension split and change the lift by a character. -/
def fromCharData : Characters k G →ₗ[k] Marked g b where
  toFun r := ⟨(0, r.val), (mem_marked g b _).mpr
    ((map_zero (diffTwo g b)).trans (LinearMap.mem_ker.mp r.property).symm)⟩
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add (0 : Z k G)).symm rfl)
  map_smul' a _ := Subtype.ext (Prod.ext (show a • (0 : Z k G) = 0 from smul_zero _).symm rfl)

def fromChar : Characters k G →ₗ[k] H g b :=
  (LinearMap.range (changes g b)).mkQ.comp (fromCharData g b)

theorem ker_fromChar :
    LinearMap.ker (fromChar g b) = LinearMap.range (charDiff g b) := by
  apply Submodule.ext
  intro r
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk (fromCharData g b r) : H g b) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨s, hs⟩
    have h : boundary k G s = 0 := congrArg (fun v : Marked g b => v.val.1) hs
    exact ⟨⟨s, LinearMap.mem_ker.mpr h⟩,
      Subtype.ext (congrArg (fun v : Marked g b => v.val.2) hs)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.val, Subtype.ext (Prod.ext (LinearMap.mem_ker.mp s.property) rfl)⟩

def forgetData : Marked g b →ₗ[k] Z k G where
  toFun v := v.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discard the marking of a central extension. -/
def forget : H g b →ₗ[k] E k G :=
  (LinearMap.range (changes g b)).mapQ _ (forgetData g b) <| by
    rintro _ ⟨r, rfl⟩
    exact ⟨r, rfl⟩

@[simp] theorem forget_classOf (c : ScalarPair g b) :
    forget g b (classOf c) = Submodule.Quotient.mk
      (⟨c.z, c.z_one_left, c.z_one_right, c.cocycle⟩ : Z k G) := rfl

theorem ker_forget : LinearMap.ker (forget g b) = LinearMap.range (fromChar g b) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · obtain ⟨v, rfl⟩ := (LinearMap.range (changes g b)).mkQ_surjective x
    change (Submodule.Quotient.mk v.val.1 : E k G) = 0 → _
    rw [Submodule.Quotient.mk_eq_zero]
    rintro ⟨r, hr⟩
    have ht : v.val.2 - diffOne g b r ∈ LinearMap.ker (boundary k G) := by
      rw [LinearMap.mem_ker, map_sub, ← diff_boundary, hr,
        (mem_marked g b v.val).mp v.property, sub_self]
    let χ : Characters k G := ⟨_, ht⟩
    have hχ : fromCharData g b χ = v - changes g b r := by
      apply Subtype.ext
      apply Prod.ext
      · change (0 : Z k G) = v.val.1 - boundary k G r
        rw [hr, sub_self]
      · rfl
    refine ⟨χ, ?_⟩
    change (Submodule.Quotient.mk (fromCharData g b χ) : H g b) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq, hχ]
    exact ⟨-r, by rw [map_neg]; abel⟩
  · rintro ⟨χ, rfl⟩
    exact (LinearMap.range (boundary k G)).mkQ.map_zero

theorem range_forget : LinearMap.range (forget g b) = LinearMap.ker (induced g b) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := (LinearMap.range (changes g b)).mkQ_surjective y
    change (Submodule.Quotient.mk (diffTwo g b v.val.1) : E k G) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v.val.2, ((mem_marked g b v.val).mp v.property).symm⟩
  · obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k G)).mkQ_surjective x
    change (Submodule.Quotient.mk (diffTwo g b z) : E k G) = 0 → _
    rw [Submodule.Quotient.mk_eq_zero]
    rintro ⟨t, ht⟩
    exact ⟨(LinearMap.range (changes g b)).mkQ
      ⟨(z, t), (mem_marked g b _).mpr ht.symm⟩, rfl⟩

/-- The inclusion of the character cokernel in marked extension classes. -/
def includeCoker : (Characters k G ⧸ LinearMap.range (charDiff g b)) →ₗ[k] H g b :=
  (LinearMap.range (charDiff g b)).liftQ (fromChar g b) (ker_fromChar g b).ge

theorem includeCoker_injective : Function.Injective (includeCoker g b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x
  obtain ⟨r, rfl⟩ := (LinearMap.range (charDiff g b)).mkQ_surjective x
  change fromChar g b r = 0 → (Submodule.Quotient.mk r :
    Characters k G ⧸ LinearMap.range (charDiff g b)) = 0
  rw [Submodule.Quotient.mk_eq_zero, ← ker_fromChar, LinearMap.mem_ker]
  exact id

/-- The forgetful map onto the geometric weight space of ordinary classes. -/
def forgetToEigen : H g b →ₗ[k] LinearMap.ker (induced g b) :=
  (forget g b).codRestrict _ <| by
    intro x
    rw [← range_forget]
    exact ⟨x, rfl⟩

theorem forgetToEigen_surjective : Function.Surjective (forgetToEigen g b) := by
  intro x
  have hx : x.val ∈ LinearMap.range (forget g b) := (range_forget g b).ge x.property
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

theorem exact_forgetToEigen :
    LinearMap.range (includeCoker g b) = LinearMap.ker (forgetToEigen g b) := by
  apply Submodule.ext
  intro x
  have h : x ∈ LinearMap.ker (forgetToEigen g b) ↔ x ∈ LinearMap.ker (forget g b) := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  rw [h, ker_forget]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨r, rfl⟩ := (LinearMap.range (charDiff g b)).mkQ_surjective u
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(LinearMap.range (charDiff g b)).mkQ r, rfl⟩

end
end Porc.Cocycle

#print axioms Porc.Cocycle.includeCoker_injective
#print axioms Porc.Cocycle.forgetToEigen_surjective
#print axioms Porc.Cocycle.exact_forgetToEigen
#print axioms Porc.Cocycle.Pair.seq
#print axioms Porc.Cocycle.Pair.lift
#print axioms Porc.Cocycle.Pair.changeEquiv_lift
#print axioms Porc.Cocycle.Pair.isoEquivChange
#print axioms Porc.Cocycle.Pair.isChange_self
#print axioms Porc.Cocycle.exists_pair
#print axioms Porc.Cocycle.Pair.pow_mk
#print axioms Porc.Cocycle.Pair.scalar_lift_unique
#print axioms Porc.Cocycle.finrank_H
#print axioms Porc.Cocycle.class_eq_iff_iso
#print axioms Porc.Cocycle.autoEquivKer
#print axioms Porc.Cocycle.finrank_H_eq
#print axioms Porc.Cocycle.card_auto
#print axioms Porc.Cocycle.corrected_eq
#print axioms Porc.Cocycle.lifts_weight_iff
#print axioms Porc.Cocycle.ker_le_D_iff
