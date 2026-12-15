import Porc.Cocycle

/-!
# Pullback and inflation of scalar extension classes

The quotient is presented by a surjective homomorphism. All cochains are
normalized. The formulas work without any semisimplicity assumption.
-/

set_option autoImplicit false

namespace Porc.Cocycle
noncomputable section

variable (k : Type*) [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)

/-- Pull back ordinary normalized one-cochains along a homomorphism. -/
def inflateN : N k Q →ₗ[k] N k G where
  toFun r := ⟨fun x => r.val (π x), by
    change r.val (π 1) = 0
    rw [map_one]
    exact r.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pull back ordinary normalized two-cocycles. -/
def inflateZ : Z k Q →ₗ[k] Z k G where
  toFun z := ⟨fun x y => z.val (π x) (π y), by
    refine ⟨fun x => ?_, fun x => ?_, fun x y w => ?_⟩
    · simp only [map_one]; exact z.property.1 _
    · simp only [map_one]; exact z.property.2.1 _
    · simp only [map_mul]; exact z.property.2.2 _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem inflateN_apply (r : N k Q) (x : G) :
    (inflateN k π r).val x = r.val (π x) := rfl

@[simp] theorem inflateZ_apply (z : Z k Q) (x y : G) :
    (inflateZ k π z).val x y = z.val (π x) (π y) := rfl

theorem inflate_boundary (r : N k Q) :
    inflateZ k π (boundary k Q r) = boundary k G (inflateN k π r) := by
  apply Subtype.ext
  funext x y
  change r.val (π x * π y) - r.val (π x) - r.val (π y) =
    r.val (π (x * y)) - r.val (π x) - r.val (π y)
  rw [map_mul]

/-- Pull back ordinary extension classes. -/
def inflate : E k Q →ₗ[k] E k G :=
  (LinearMap.range (boundary k Q)).mapQ _ (inflateZ k π) <| by
    rintro _ ⟨r, rfl⟩
    exact ⟨inflateN k π r, (inflate_boundary k π r).symm⟩

@[simp] theorem inflate_mk (z : Z k Q) :
    inflate k π (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (inflateZ k π z) := rfl

theorem inflate_pull (g : G ≃* G) (h : Q ≃* Q) (comm : ∀ x, π (g x) = h (π x))
    (x : E k Q) : inflate k π (pull k h x) = pull k g (inflate k π x) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundary k Q)).mkQ_surjective x
  apply congrArg ((LinearMap.range (boundary k G)).mkQ)
    (show inflateZ k π (pullTwo h z) = pullTwo g (inflateZ k π z) from ?_)
  apply Subtype.ext
  funext x y
  change z.val (h (π x)) (h (π y)) = z.val (π (g x)) (π (g y))
  rw [comm, comm]

theorem inflateN_injective (hπ : Function.Surjective π) : Function.Injective (inflateN k π) := by
  intro r s h
  apply Subtype.ext
  funext q
  obtain ⟨x, rfl⟩ := hπ q
  exact congrFun (congrArg Subtype.val h) x

theorem inflateZ_injective (hπ : Function.Surjective π) : Function.Injective (inflateZ k π) := by
  intro r s h
  apply Subtype.ext
  funext q q'
  obtain ⟨x, rfl⟩ := hπ q
  obtain ⟨y, rfl⟩ := hπ q'
  exact congrFun (congrFun (congrArg Subtype.val h) x) y

/-- Descent from constancy on fibres. A section need not preserve the identity. -/
theorem exists_inflateN_of_const (hπ : Function.Surjective π) (r : N k G)
    (hr : ∀ x y, π x = π y → r.val x = r.val y) :
    ∃ s : N k Q, inflateN k π s = r := by
  choose s hs using hπ
  have he (x : G) : r.val (s (π x)) = r.val x := hr _ _ (hs _)
  have h1 : r.val (s 1) = 0 := (hr _ 1 ((hs _).trans (map_one π).symm)).trans r.property
  exact ⟨⟨fun q => r.val (s q), h1⟩, Subtype.ext (funext he)⟩

theorem exists_inflateZ_of_const (hπ : Function.Surjective π) (z : Z k G)
    (hz : ∀ x y x' y', π x = π x' → π y = π y' → z.val x y = z.val x' y') :
    ∃ w : Z k Q, inflateZ k π w = z := by
  have hsurj := hπ
  choose s hs using hsurj
  let w (x y : Q) := z.val (s x) (s y)
  have he (x y : G) : w (π x) (π y) = z.val x y := hz _ _ _ _ (hs _) (hs _)
  refine ⟨⟨w, ?_⟩, Subtype.ext (funext fun x => funext (he x))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := hπ q
    rw [← map_one π, he, z.property.1]
  · intro q
    obtain ⟨x, rfl⟩ := hπ q
    rw [← map_one π, he, z.property.2.1]
  · intro a b c
    obtain ⟨x, rfl⟩ := hπ a
    obtain ⟨y, rfl⟩ := hπ b
    obtain ⟨u, rfl⟩ := hπ c
    simp only [← map_mul, he, z.property.2.2]

/-- A normalized cocycle descends exactly when it vanishes if one argument
is in the kernel. The forward implication only uses normalization. -/
theorem exists_inflateZ (hπ : Function.Surjective π) (z : Z k G)
    (hz : ∀ d ∈ π.ker, ∀ x, z.val d x = 0 ∧ z.val x d = 0) :
    ∃ w : Z k Q, inflateZ k π w = z := by
  apply exists_inflateZ_of_const k π hπ z
  intro x y x' y' hx hy
  have hd : x * x'⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel]
  have he : y⁻¹ * y' ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  have h₁ := z.property.2.2 (x * x'⁻¹) x' y
  rw [(hz _ hd _).1, (hz _ hd _).1, zero_add, add_zero, inv_mul_cancel_right] at h₁
  have h₂ := z.property.2.2 x' y (y⁻¹ * y')
  rw [(hz _ he _).2, (hz _ he _).2, zero_add, add_zero, mul_inv_cancel_left] at h₂
  exact h₁.trans h₂

end
end Porc.Cocycle

/-! Marked inflation and exact descent of normalized cochains. -/

namespace Porc.Cocycle
noncomputable section

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x)) (b : kˣ)

include comm in
theorem inflate_diffOne (r : N k Q) :
    inflateN k π (diffOne h b r) = diffOne g b (inflateN k π r) := by
  apply Subtype.ext
  funext x
  change r.val (h (π x)) - (b : k) * r.val (π x) =
    r.val (π (g x)) - (b : k) * r.val (π x)
  rw [comm]

include comm in
theorem inflate_diffTwo (z : Z k Q) :
    inflateZ k π (diffTwo h b z) = diffTwo g b (inflateZ k π z) := by
  apply Subtype.ext
  funext x y
  change z.val (h (π x)) (h (π y)) - (b : k) * z.val (π x) (π y) =
    z.val (π (g x)) (π (g y)) - (b : k) * z.val (π x) (π y)
  rw [comm, comm]

/-- Pull back both the cocycle and the lift correction. -/
def inflateMarked (comm : ∀ x, π (g x) = h (π x)) : Marked h b →ₗ[k] Marked g b where
  toFun v := ⟨(inflateZ k π v.val.1, inflateN k π v.val.2), (mem_marked g b _).mpr <| by
    change diffTwo g b (inflateZ k π v.val.1) = boundary k G (inflateN k π v.val.2)
    rw [← inflate_diffTwo π comm, (mem_marked h b v.val).mp v.property, inflate_boundary]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inflateMarked_injective (hπ : Function.Surjective π) :
    Function.Injective (inflateMarked π b comm) := by
  intro v w e
  apply Subtype.ext
  exact Prod.ext (inflateZ_injective k π hπ (congrArg (fun y : Marked g b => y.val.1) e))
    (inflateN_injective k π hπ (congrArg (fun y : Marked g b => y.val.2) e))

theorem inflate_changes (r : N k Q) :
    inflateMarked π b comm (changes h b r) = changes g b (inflateN k π r) :=
  Subtype.ext (Prod.ext (inflate_boundary k π r) (inflate_diffOne π comm b r))

/-- Inflation on marked extension classes for an equivariant homomorphism. -/
def inflateH (comm : ∀ x, π (g x) = h (π x)) : H h b →ₗ[k] H g b :=
  (LinearMap.range (changes h b)).mapQ _ (inflateMarked π b comm) <| by
    rintro _ ⟨r, rfl⟩
    exact ⟨inflateN k π r, (inflate_changes π comm b r).symm⟩

@[simp] theorem inflateH_mk (v : Marked h b) :
    inflateH π b comm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (inflateMarked π b comm v) := rfl

theorem inflate_forget (x : H h b) :
    inflate k π (forget h b x) = forget g b (inflateH π b comm x) := by
  obtain ⟨v, rfl⟩ := (LinearMap.range (changes h b)).mkQ_surjective x
  rfl

/-- Descent of the pair requires no splitting of cochains as representations. -/
theorem exists_inflateMarked (hπ : Function.Surjective π) (v : Marked g b)
    (hz : ∀ d ∈ π.ker, ∀ x, v.val.1.val d x = 0 ∧ v.val.1.val x d = 0)
    (ht : ∀ d ∈ π.ker, v.val.2.val d = 0) :
    ∃ w : Marked h b, inflateMarked π b comm w = v := by
  obtain ⟨z, he⟩ := exists_inflateZ k π hπ v.val.1 hz
  have hs : ∀ x y, π x = π y → v.val.2.val x = v.val.2.val y := by
    intro x y hxy
    have hd : y⁻¹ * x ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    have hgd : g (y⁻¹ * x) ∈ π.ker := by
      rw [MonoidHom.mem_ker, comm, MonoidHom.mem_ker.mp hd, map_one]
    have hl := (markedEquiv g b v).lift_eq y (y⁻¹ * x)
    change v.val.1.val (g y) (g (y⁻¹ * x)) - (b : k) * v.val.1.val y (y⁻¹ * x) =
      v.val.2.val (y * (y⁻¹ * x)) - v.val.2.val y - v.val.2.val (y⁻¹ * x) at hl
    rw [(hz _ hgd _).2, (hz _ hd _).2, ht _ hd, mul_inv_cancel_left, mul_zero,
      sub_zero, sub_zero] at hl
    exact sub_eq_zero.mp hl.symm
  obtain ⟨t, ht'⟩ := exists_inflateN_of_const k π hπ v.val.2 hs
  have hv : diffTwo h b z = boundary k Q t := by
    apply inflateZ_injective k π hπ
    rw [inflate_diffTwo π comm, inflate_boundary, he, ht']
    exact (mem_marked g b v.val).mp v.property
  exact ⟨⟨(z, t), (mem_marked h b _).mpr hv⟩, Subtype.ext (Prod.ext he ht')⟩

/-- The action induced on the kernel of an equivariant homomorphism. -/
def kernelAut (comm : ∀ x, π (g x) = h (π x)) : MulAut π.ker where
  toFun x := ⟨g x, by
    rw [MonoidHom.mem_ker, comm, MonoidHom.mem_ker.mp x.property, map_one]⟩
  invFun x := ⟨g.symm x, by
    rw [MonoidHom.mem_ker]
    apply h.injective
    rw [← comm, g.apply_symm_apply, MonoidHom.mem_ker.mp x.property, map_one]⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)

@[simp] theorem kernelAut_apply (d : π.ker) :
    (kernelAut π comm d).val = g d.val := rfl

end
end Porc.Cocycle

#print axioms Porc.Cocycle.inflate_forget
#print axioms Porc.Cocycle.exists_inflateMarked

namespace Porc.Cocycle
noncomputable section

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x)) (b : kˣ)

/-- Extend a splitting over the kernel to a normalized section compatible
with right translation by every element of the kernel. -/
theorem extend_section (hπ : Function.Surjective π) (z : Z k G) (χ : N k π.ker)
    (hχ : ∀ d e : π.ker, χ.val (d * e) = χ.val d + χ.val e + z.val d e) :
    ∃ r : N k G, inflateN k π.ker.subtype r = χ ∧
      ∀ (x : G) (d : π.ker), r.val (x * d) = r.val x + χ.val d + z.val x d := by
  classical
  choose u hu using hπ
  let s (q : Q) := if q = 1 then 1 else u q
  have hs (q : Q) : π (s q) = q := by
    by_cases hq : q = 1
    · simp [s, hq]
    · simp [s, hq, hu]
  let δ (x : G) : π.ker := ⟨(s (π x))⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩
  let r (x : G) := χ.val (δ x) + z.val (s (π x)) (δ x)
  have hd (d : π.ker) : r d = χ.val d := by
    have hsd : s (π d) = 1 := by simp [MonoidHom.mem_ker.mp d.property, s]
    have he : δ d = d := by
      apply Subtype.ext
      change (s (π d))⁻¹ * d.val = d.val
      rw [hsd, inv_one, one_mul]
    unfold r
    rw [he, hsd, z.property.1, add_zero]
  have h1 : r 1 = 0 := (hd 1).trans χ.property
  refine ⟨⟨r, h1⟩, Subtype.ext (funext hd), ?_⟩
  intro x d
  have hx : π (x * d) = π x := by rw [map_mul, MonoidHom.mem_ker.mp d.property, mul_one]
  have he : δ (x * d) = δ x * d := by
    apply Subtype.ext
    change (s (π (x * d)))⁻¹ * (x * d) = ((s (π x))⁻¹ * x) * d
    rw [hx, mul_assoc]
  have hδ : s (π x) * (δ x).val = x := mul_inv_cancel_left _ _
  have hc := z.property.2.2 (s (π x)) (δ x) d
  rw [hδ] at hc
  change r (x * d) = r x + χ.val d + z.val x d
  unfold r
  rw [he, hx, hχ, Subgroup.coe_mul, add_assoc (χ.val (δ x) + χ.val d), ← hc]
  abel

/-- Coordinates of a central equivariant splitting over the kernel. -/
structure KernelLift (v : Marked g b) (χ : N k π.ker) : Prop where
  symm : ∀ (d : π.ker) (x : G), v.val.1.val d x = v.val.1.val x d
  mul : ∀ d e : π.ker, χ.val (d * e) = χ.val d + χ.val e + v.val.1.val d e
  equiv : ∀ d : π.ker, χ.val (kernelAut π comm d) = (b : k) * χ.val d + v.val.2.val d

/-- An explicit change of splitting makes the given pair descend. The
restriction of the change to the kernel is specified, which also computes
the kernel of inflation. -/
theorem descendWithLift (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center G)
    (v : Marked g b) (χ : N k π.ker) (hl : KernelLift π comm b v χ) :
    ∃ (w : Marked h b) (r : N k G), inflateN k π.ker.subtype r = χ ∧
      inflateMarked π b comm w = v - changes g b r := by
  obtain ⟨r, hr, hr'⟩ := extend_section π hπ v.val.1 χ hl.mul
  have he (d : π.ker) : r.val d = χ.val d := congrFun (congrArg Subtype.val hr) d
  have hz : ∀ d ∈ π.ker, ∀ x, (v - changes g b r).val.1.val d x = 0 ∧
      (v - changes g b r).val.1.val x d = 0 := by
    intro d hd x
    let e : π.ker := ⟨d, hd⟩
    have hcomm : x * d = d * x := Subgroup.mem_center_iff.mp (hc hd) x
    change v.val.1.val e x - (r.val (d * x) - r.val e - r.val x) = 0 ∧
      v.val.1.val x e - (r.val (x * e) - r.val x - r.val e) = 0
    rw [← hcomm, hl.symm e x, hr' x e, he e]
    constructor <;> abel
  have ht : ∀ d ∈ π.ker, (v - changes g b r).val.2.val d = 0 := by
    intro d hd
    let e : π.ker := ⟨d, hd⟩
    change v.val.2.val e - (r.val (kernelAut π comm e) - (b : k) * r.val e) = 0
    rw [he, he, hl.equiv]
    abel
  obtain ⟨w, hw⟩ := exists_inflateMarked π comm b hπ _ hz ht
  exact ⟨w, r, hr, hw⟩

end
end Porc.Cocycle
#print axioms Porc.Cocycle.descendWithLift

namespace Porc.Cocycle
noncomputable section

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x)) (b : kˣ)

/-- A class is inflated if and only if it admits a central equivariant
lifting of the kernel. Here the lifting is given by its fibre coordinates. -/
theorem mem_range_inflateH_iff (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center G)
    (v : Marked g b) :
    (Submodule.Quotient.mk v : H g b) ∈ LinearMap.range (inflateH π b comm) ↔
      ∃ χ : N k π.ker, KernelLift π comm b v χ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := (LinearMap.range (changes h b)).mkQ_surjective x
    have he : (Submodule.Quotient.mk v : H g b) =
        Submodule.Quotient.mk (inflateMarked π b comm w) := hx.symm
    rw [Submodule.Quotient.eq] at he
    obtain ⟨r, hr⟩ := he
    have hz (x y : G) : r.val (x * y) - r.val x - r.val y =
        v.val.1.val x y - w.val.1.val (π x) (π y) :=
      congrArg (fun u : Marked g b => u.val.1.val x y) hr
    have ht (d : π.ker) : r.val (g d) - (b : k) * r.val d =
        v.val.2.val d - w.val.2.val (π d) :=
      congrArg (fun u : Marked g b => u.val.2.val d) hr
    have hxd (x : G) (d : π.ker) :
        r.val (x * d) - r.val x - r.val d = v.val.1.val x d := by
      rw [hz, MonoidHom.mem_ker.mp d.property, w.val.1.property.2.1, sub_zero]
    refine ⟨inflateN k π.ker.subtype r, ?_, ?_, ?_⟩
    · intro d x
      have hdx : x * d = d * x := Subgroup.mem_center_iff.mp (hc d.property) x
      have he' := hz d x
      rw [MonoidHom.mem_ker.mp d.property, w.val.1.property.1, sub_zero] at he'
      rw [← he', ← hxd, hdx]
      abel
    · intro d e
      change r.val (d.val * e.val) = r.val d + r.val e + v.val.1.val d e
      rw [← hxd]
      abel
    · intro d
      change r.val (g d) = (b : k) * r.val d + v.val.2.val d
      have ht' := ht d
      rw [MonoidHom.mem_ker.mp d.property, show w.val.2.val 1 = 0 from w.val.2.property,
        sub_zero] at ht'
      rw [← ht']
      abel
  · rintro ⟨χ, hχ⟩
    obtain ⟨w, r, _, hw⟩ := descendWithLift π comm b hπ hc v χ hχ
    refine ⟨(LinearMap.range (changes h b)).mkQ w, ?_⟩
    change (Submodule.Quotient.mk (inflateMarked π b comm w) : H g b) =
      Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq, hw]
    exact ⟨-r, by rw [map_neg]; abel⟩

/-- The genuine group-theoretic description of the image of inflation.
A lift of the kernel has to be a homomorphism, central and equivariant. -/
theorem class_mem_range_inflateH_iff (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) (c : ScalarPair g b) :
    classOf c ∈ LinearMap.range (inflateH π b comm) ↔
      ∃ σ : π.ker →* c.Total, (∀ d, (σ d).base = d.val) ∧
        (∀ d x, σ d * x = x * σ d) ∧
        (∀ d, σ (kernelAut π comm d) = c.lift (σ d)) := by
  rw [show classOf c = (Submodule.Quotient.mk ((markedEquiv g b).symm c) : H g b)
    from rfl, mem_range_inflateH_iff π comm b hπ hc]
  constructor
  · rintro ⟨χ, hl⟩
    let σ : π.ker →* c.Total := {
      toFun d := ⟨d, χ.val d⟩
      map_one' := Pair.Total.ext rfl χ.property
      map_mul' d e := Pair.Total.ext rfl (hl.mul d e) }
    refine ⟨σ, fun _ => rfl, ?_, fun d => Pair.Total.ext rfl (hl.equiv d)⟩
    intro d
    apply (c.central_iff d.val (χ.val d)).mpr
    exact ⟨fun x => (Subgroup.mem_center_iff.mp (hc d.property) x).symm, hl.symm d⟩
  · rintro ⟨σ, hσ, hcσ, hgσ⟩
    let χ : N k π.ker := ⟨fun d => (σ d).fiber, by
      change (σ 1).fiber = 0
      rw [map_one, Pair.fiber_one]⟩
    refine ⟨χ, ?_, ?_, ?_⟩
    · intro d x
      have he : (σ d).base = d := hσ d
      have hh := ((c.central_iff (σ d).base (σ d).fiber).mp (hcσ d)).2 x
      rw [he] at hh
      exact hh
    · intro d e
      change (σ (d * e)).fiber = (σ d).fiber + (σ e).fiber + c.z d e
      rw [map_mul, Pair.fiber_mul, hσ, hσ]
    · intro d
      change (σ (kernelAut π comm d)).fiber = (b : k) * (σ d).fiber + c.t d
      rw [hgσ, Pair.fiber_lift, scalar_apply, hσ]

end
end Porc.Cocycle

#print axioms Porc.Cocycle.class_mem_range_inflateH_iff

/-! The kernel of marked inflation by restriction of a trivialization. -/

namespace Porc.Cocycle
noncomputable section
open Module

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x)) (b : kˣ)

/-- The graph of the transgression, recorded before uniqueness has been
proved. A change trivializing the inflation restricts to a character. -/
def trivializations (comm : ∀ x, π (g x) = h (π x)) :
    Submodule k (H h b × N k π.ker) where
  carrier := {x | ∃ (w : Marked h b) (r : N k G),
    (Submodule.Quotient.mk w : H h b) = x.1 ∧ inflateN k π.ker.subtype r = x.2 ∧
      changes g b r = inflateMarked π b comm w}
  zero_mem' := ⟨0, 0, (LinearMap.range (changes h b)).mkQ.map_zero,
    map_zero _, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨v, r, hv, hr, ev⟩ ⟨w, s, hw, hs, ew⟩
    refine ⟨v + w, r + s, ?_, ?_, ?_⟩
    · change (LinearMap.range (changes h b)).mkQ (v + w) = x.1 + y.1
      rw [map_add]
      exact congrArg₂ (· + ·) hv hw
    · rw [map_add, hr, hs]; rfl
    · rw [map_add, ev, ew, map_add]
  smul_mem' := by
    rintro a x ⟨v, r, hv, hr, ev⟩
    refine ⟨a • v, a • r, ?_, ?_, ?_⟩
    · change (LinearMap.range (changes h b)).mkQ (a • v) = a • x.1
      rw [map_smul]
      exact congrArg (a • ·) hv
    · rw [map_smul, hr]; rfl
    · rw [map_smul, ev, map_smul]

theorem mem_trivializations_iff (x : H h b) (χ : N k π.ker) :
    (x, χ) ∈ trivializations π b comm ↔ ∃ (w : Marked h b) (r : N k G),
      (Submodule.Quotient.mk w : H h b) = x ∧ inflateN k π.ker.subtype r = χ ∧
        changes g b r = inflateMarked π b comm w := Iff.rfl

theorem mem_ker_inflateH_iff (x : H h b) :
    x ∈ LinearMap.ker (inflateH π b comm) ↔
      ∃ χ : N k π.ker, (x, χ) ∈ trivializations π b comm := by
  rw [LinearMap.mem_ker]
  constructor
  · obtain ⟨w, rfl⟩ := (LinearMap.range (changes h b)).mkQ_surjective x
    change (Submodule.Quotient.mk (inflateMarked π b comm w) : H g b) = 0 → _
    rw [Submodule.Quotient.mk_eq_zero]
    rintro ⟨r, hr⟩
    exact ⟨_, w, r, rfl, rfl, hr⟩
  · rintro ⟨χ, hl⟩
    obtain ⟨w, r, rfl, _, hr⟩ := (mem_trivializations_iff π comm b x χ).mp hl
    rw [inflateH_mk, Submodule.Quotient.mk_eq_zero]
    exact ⟨r, hr⟩

theorem restrict_mem_ker_changes (x : H h b) (χ : N k π.ker)
    (hx : (x, χ) ∈ trivializations π b comm) :
    χ ∈ LinearMap.ker (changes (kernelAut π comm) b) := by
  obtain ⟨w, r, rfl, rfl, hr⟩ := (mem_trivializations_iff π comm b x χ).mp hx
  rw [mem_ker_changes]
  constructor
  · intro d e
    have he : r.val (d.val * e.val) - r.val d - r.val e = w.val.1.val (π d) (π e) :=
      congrArg (fun u : Marked g b => u.val.1.val d e) hr
    rw [MonoidHom.mem_ker.mp d.property, w.val.1.property.1, sub_eq_zero,
      sub_eq_iff_eq_add, add_comm] at he
    exact he
  · intro d
    have he : r.val (g d) - (b : k) * r.val d = w.val.2.val (π d) :=
      congrArg (fun u : Marked g b => u.val.2.val d) hr
    rw [MonoidHom.mem_ker.mp d.property, show w.val.2.val 1 = 0 from w.val.2.property] at he
    exact sub_eq_zero.mp he

theorem trivializations_surj (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center G)
    (χ : N k π.ker) (hχ : χ ∈ LinearMap.ker (changes (kernelAut π comm) b)) :
    ∃ x : H h b, (x, χ) ∈ trivializations π b comm := by
  obtain ⟨hm, hg⟩ := (mem_ker_changes _ _ _).mp hχ
  have hl : KernelLift π comm b 0 χ := by
    refine ⟨fun _ _ => rfl, fun d e => ?_, fun d => ?_⟩
    · exact (hm d e).trans (add_zero _).symm
    · exact (hg d).trans (add_zero _).symm
  obtain ⟨w, r, hr, hw⟩ := descendWithLift π comm b hπ hc 0 χ hl
  refine ⟨Submodule.Quotient.mk (-w), -w, r, rfl, hr, ?_⟩
  rw [map_neg, hw, zero_sub, neg_neg]

end
end Porc.Cocycle

#print axioms Porc.Cocycle.trivializations_surj

namespace Porc.Cocycle
noncomputable section

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x)) (b : kˣ)

theorem exists_inflateN_of_boundary (hπ : Function.Surjective π) (z : Z k Q) (r : N k G)
    (hr : inflateN k π.ker.subtype r = 0) (hz : boundary k G r = inflateZ k π z) :
    ∃ s : N k Q, inflateN k π s = r := by
  apply exists_inflateN_of_const k π hπ r
  intro x y hxy
  have hd : y⁻¹ * x ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
  have hrd : r.val (y⁻¹ * x) = 0 := congrArg (fun u : N k π.ker => u.val ⟨_, hd⟩) hr
  have he : r.val (y * (y⁻¹ * x)) - r.val y - r.val (y⁻¹ * x) =
      z.val (π y) (π (y⁻¹ * x)) := congrArg (fun u : Z k G => u.val y (y⁻¹ * x)) hz
  rw [MonoidHom.mem_ker.mp hd, z.property.2.1, hrd, sub_zero, mul_inv_cancel_left] at he
  exact sub_eq_zero.mp he

theorem restrict_inflateN (s : N k Q) :
    inflateN k π.ker.subtype (inflateN k π s) = 0 := by
  apply Subtype.ext
  funext d
  change s.val (π d) = 0
  rw [MonoidHom.mem_ker.mp d.property]
  exact s.property

theorem trivializations_left_zero
    (hk : ∀ r ∈ LinearMap.ker (changes g b), inflateN k π.ker.subtype r = 0)
    (χ : N k π.ker) (hx : (0, χ) ∈ trivializations π b comm) : χ = 0 := by
  obtain ⟨w, r, hw, rfl, hr⟩ := (mem_trivializations_iff π comm b 0 χ).mp hx
  rw [Submodule.Quotient.mk_eq_zero] at hw
  obtain ⟨s, rfl⟩ := hw
  have he : r - inflateN k π s ∈ LinearMap.ker (changes g b) := by
    rw [LinearMap.mem_ker, map_sub, hr, inflate_changes, sub_self]
  have h0 := hk _ he
  rwa [map_sub, restrict_inflateN, sub_zero] at h0

theorem trivializations_right_zero (hπ : Function.Surjective π)
    (x : H h b) (hx : (x, 0) ∈ trivializations π b comm) : x = 0 := by
  obtain ⟨w, r, rfl, hr, hw⟩ := (mem_trivializations_iff π comm b x 0).mp hx
  obtain ⟨s, rfl⟩ := exists_inflateN_of_boundary π hπ w.val.1 r hr
    (congrArg (fun v : Marked g b => v.val.1) hw)
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨s, inflateMarked_injective π comm b hπ ?_⟩
  rw [inflate_changes, hw]

/-- Viewing the graph over the inflation kernel does not identify different
characters, provided all equivariant characters of G vanish on the kernel. -/
def trivializationsLeft
    (hk : ∀ r ∈ LinearMap.ker (changes g b), inflateN k π.ker.subtype r = 0) :
    ↥(trivializations π b comm) ≃ₗ[k] LinearMap.ker (inflateH π b comm) :=
  let f : ↥(trivializations π b comm) →ₗ[k] LinearMap.ker (inflateH π b comm) :=
    ((LinearMap.fst k (H h b) (N k π.ker)).comp (trivializations π b comm).subtype).codRestrict _
      (fun v => (mem_ker_inflateH_iff π comm b v.val.1).mpr ⟨v.val.2, v.property⟩)
  LinearEquiv.ofBijective f <| by
    constructor
    · intro u v huv
      have hx : u.val.1 = v.val.1 := congrArg Subtype.val huv
      have hχ : (0, u.val.2 - v.val.2) ∈ trivializations π b comm := by
        have he := (trivializations π b comm).sub_mem u.property v.property
        change (u.val.1 - v.val.1, u.val.2 - v.val.2) ∈ trivializations π b comm at he
        rwa [hx, sub_self] at he
      exact Subtype.ext (Prod.ext hx (sub_eq_zero.mp
        (trivializations_left_zero π comm b hk _ hχ)))
    · intro x
      obtain ⟨χ, hχ⟩ := (mem_ker_inflateH_iff π comm b x.val).mp x.property
      exact ⟨⟨(x.val, χ), hχ⟩, rfl⟩

/-- Restricting a trivialization to a central kernel identifies the graph
with the space of equivariant characters of that kernel. -/
def trivializationsRight (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center G) :
    ↥(trivializations π b comm) ≃ₗ[k] LinearMap.ker (changes (kernelAut π comm) b) :=
  let f : ↥(trivializations π b comm) →ₗ[k] LinearMap.ker (changes (kernelAut π comm) b) :=
    ((LinearMap.snd k (H h b) (N k π.ker)).comp (trivializations π b comm).subtype).codRestrict _
      (fun v => restrict_mem_ker_changes π comm b v.val.1 v.val.2 v.property)
  LinearEquiv.ofBijective f <| by
    constructor
    · intro u v huv
      have hχ : u.val.2 = v.val.2 := congrArg Subtype.val huv
      have hx : (u.val.1 - v.val.1, 0) ∈ trivializations π b comm := by
        have he := (trivializations π b comm).sub_mem u.property v.property
        change (u.val.1 - v.val.1, u.val.2 - v.val.2) ∈ trivializations π b comm at he
        rwa [hχ, sub_self] at he
      exact Subtype.ext (Prod.ext (sub_eq_zero.mp
        (trivializations_right_zero π comm b hπ _ hx)) hχ)
    · intro χ
      obtain ⟨x, hx⟩ := trivializations_surj π comm b hπ hc χ.val χ.property
      exact ⟨⟨(x, χ.val), hx⟩, rfl⟩

/-- Explicit linear equivalence between the inflation kernel and the
equivariant characters of the central subgroup. -/
def kerInflateHEquiv (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center G)
    (hk : ∀ r ∈ LinearMap.ker (changes g b), inflateN k π.ker.subtype r = 0) :
    ↥(LinearMap.ker (inflateH π b comm)) ≃ₗ[k] LinearMap.ker (changes (kernelAut π comm) b) :=
  (trivializationsLeft π comm b hk).symm.trans (trivializationsRight π comm b hπ hc)

end
end Porc.Cocycle

#print axioms Porc.Cocycle.kerInflateHEquiv

namespace Porc.Cocycle
noncomputable section

open Module

variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
  {g : G ≃* G} {h : Q ≃* Q} (comm : ∀ x, π (g x) = h (π x))
  (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ)

theorem finrank_ker_inflateH [Finite G] [Finite Q] (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) (hk : π.ker ≤ Top.K p g a) :
    finrank (ZMod p) (LinearMap.ker (inflateH π a comm)) = Top.e p (kernelAut π comm) a := by
  rw [← finrank_ker_changes]
  apply LinearEquiv.finrank_eq
  refine kerInflateHEquiv π comm a hπ hc ?_
  intro r hr
  have hχ : Top.IsChar p g a r.val :=
    ⟨((mem_ker_changes g a r).mp hr).1, ((mem_ker_changes g a r).mp hr).2⟩
  exact Subtype.ext (funext fun d => hχ.zero_of_mem_K (hk d.property))

/-- An additive form of the corrected dimension identity which retains
the sign if the corrected dimension is negative. -/
theorem finrank_range_inflateH [Finite G] [Finite Q] (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) (hk : π.ker ≤ Top.K p g a) :
    finrank (ZMod p) (LinearMap.range (inflateH π a comm)) + Top.e p (kernelAut π comm) a =
      finrank (ZMod p) (LinearMap.ker (pull (ZMod p) h - (a : ZMod p) • LinearMap.id)) +
        Top.e p g a := by
  rw [← finrank_ker_inflateH π comm p a hπ hc hk,
    LinearMap.finrank_range_add_finrank_ker, finrank_H_eq, finrank_ker_changes,
    Top.e_eq_of_ker_le_K a hπ comm hk]

/-- The quotient dimension formula for marked inflation with signed
correction terms. -/
theorem corrected_inflateH [Finite G] [Finite Q] (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) (hk : π.ker ≤ Top.K p g a) :
    (finrank (ZMod p) (LinearMap.range (inflateH π a comm)) : ℤ) - Top.e p g a =
      (finrank (ZMod p) (LinearMap.ker (pull (ZMod p) h - (a : ZMod p) • LinearMap.id)) : ℤ) -
        Top.e p (kernelAut π comm) a := by
  have he := finrank_range_inflateH π comm p a hπ hc hk
  omega

end
end Porc.Cocycle

#print axioms Porc.Cocycle.corrected_inflateH
#print axioms Porc.Cocycle.inflate_pull
#print axioms Porc.Cocycle.exists_inflateZ
