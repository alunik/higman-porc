import Porc.FrameBase

/-! Counting the fixed-law frames in the last step of the tail bound. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameSlots
open Variation Reconstruct Automorphism Defect FrameBase
open scoped Classical

variable {p t d c v : ℕ} [Fact p.Prime] {W : Type*} [Group W]
  {incl : Multiplicative (Vec p c) →* W} {T : Fin (p^v) → W}

private abbrev Admissible (d : ℕ) (incl : Multiplicative (Vec p c) →* W)
    (T : Fin (p^v) → W) := {F // Good (d := d) incl T F}

private theorem action_fixed (F : Admissible d incl T) (i : Fin d) (u : Multiplicative (Vec p c)) :
    F.val.action i (incl u) = incl u := by
  obtain ⟨G,inst,g,z,⟨R⟩⟩ := F.property.real
  rw [← DFunLike.congr_fun F.property.inclusion u]
  apply R.data.inj
  rw [R.data.act, Subgroup.mem_center_iff.mp (R.central u), mul_inv_cancel_right]

private def onW (F : Admissible d incl T) : W →* W where
  toFun := F.val.onW
  map_one' := by
    obtain ⟨G,inst,g,z,⟨R⟩⟩ := F.property.real
    apply R.data.inj
    rw [← R.onW, map_one, map_one]
  map_mul' x y := by
    obtain ⟨G,inst,g,z,⟨R⟩⟩ := F.property.real
    apply R.data.inj
    rw [← R.onW, map_mul, map_mul, map_mul, R.onW, R.onW]

private theorem P_eq (F : Admissible d incl T) (i : Fin d) :
    F.val.P (F.val.basis i) =
      (word (fun j => Multiplicative.ofAdd (F.val.basis j)) (F.val.mark i)).toAdd := by
  obtain ⟨G,inst,g,z,⟨R⟩⟩ := F.property.real
  rw [← R.onV, R.words, map_mul, R.ker, mul_one, map_word]
  have he : (fun j => R.π (R.x j)) = fun j => Multiplicative.ofAdd (F.val.basis j) :=
    funext fun j => congrArg Multiplicative.ofAdd (R.lifts j)
  rw [he]

private theorem Q_eq (F : Admissible d incl T) (x : Vec p c) :
    F.val.incl (.ofAdd (F.val.Q x)) = F.val.onW (F.val.incl (.ofAdd x)) := by
  obtain ⟨G,inst,g,z,⟨R⟩⟩ := F.property.real
  apply R.data.inj
  rw [← R.onC, R.onW]

private theorem ext_frame (F H : Admissible d incl T)
    (ha : F.val.action = H.val.action) (hr : F.val.residue = H.val.residue)
    (hp : F.val.power = H.val.power) (hm : F.val.mark = H.val.mark)
    (ho : F.val.offset = H.val.offset) (hw : F.val.onW = H.val.onW) : F = H := by
  have hb := F.property.basis.trans H.property.basis.symm
  have hi := F.property.inclusion.trans H.property.inclusion.symm
  have hP : F.val.P = H.val.P := by
    apply LinearEquiv.toLinearMap_injective
    apply F.val.basis.ext
    intro i
    change F.val.P (F.val.basis i) = H.val.P (F.val.basis i)
    rw [P_eq, hb, hm, P_eq]
  have hQ : F.val.Q = H.val.Q := by
    ext x : 1
    apply Multiplicative.ofAdd.injective
    apply F.val.inj
    rw [Q_eq, hi, hw, Q_eq]
  apply Subtype.ext
  revert ha hr hp hm ho hw hb hi hP hQ
  cases F.val
  cases H.val
  simp only [Frame.mk.injEq]
  intros
  subst_vars
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

instance finite [Finite W] : Finite {F // Good (d := d) incl T F} := by
  let f := fun F : Admissible d incl T =>
    (fun (i : Fin d) (w : W) => F.val.action i w, F.val.residue, F.val.power,
      F.val.mark, F.val.offset, F.val.onW)
  apply Finite.of_injective f
  intro F H he
  simp only [f, Prod.mk.injEq] at he
  exact ext_frame F H (funext fun i => MulEquiv.ext fun w => congrFun (congrFun he.1 i) w)
    he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2

private theorem detects [Finite W] (hW : Nat.card W = p^t) (hc : c ≤ t)
    (incl : Multiplicative (Vec p c) →* W) (hinj : Function.Injective incl)
    (hcen : incl.range ≤ Subgroup.center W) :
    ∃ x : Fin (t-c) → W, ∀ a b : MulAut W, (∀ u, a (incl u) = incl u) →
      (∀ u, b (incl u) = incl u) → (∀ i, a (x i) = b (x i)) → a = b := by
  have : incl.range.Normal := Subgroup.normal_of_le_center hcen
  let q := QuotientGroup.mk' incl.range
  have hq : Nat.card (W ⧸ incl.range) = p^(t-c) := by
    have hi : Nat.card incl.range = p^c := by
      change Nat.card (Set.range incl) = _
      rw [← Nat.card_congr (Equiv.ofInjective incl hinj),
        Nat.card_congr Multiplicative.toAdd, Vec, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos c)
    rw [← pow_add, Nat.sub_add_cancel hc, ← hi, ← Subgroup.card_eq_card_quotient_mul_card_subgroup,
      hW]
  obtain ⟨z⟩ := Denominator.generators_of_length hq le_rfl
  choose x hx using fun i => QuotientGroup.mk'_surjective incl.range (z.val i)
  have hgen : (Subgroup.closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp,
      show q ∘ x = z.val from funext hx, z.property]
  refine ⟨x, ?_⟩
  intro a b ha hb he
  apply MulEquiv.ext
  intro w
  obtain ⟨y,hy,hyw⟩ := (show q w ∈ (Subgroup.closure (Set.range x)).map q by
    rw [hgen]; exact Subgroup.mem_top _)
  have hmem : y⁻¹ * w ∈ incl.range := by
    rw [← QuotientGroup.ker_mk' incl.range, MonoidHom.mem_ker]
    change q (y⁻¹ * w) = 1
    rw [map_mul, map_inv, hyw, inv_mul_cancel]
  obtain ⟨u,hu⟩ := hmem
  have hh : a y = b y := MonoidHom.eqOn_closure (f := a.toMonoidHom) (g := b.toMonoidHom)
    (by rintro _ ⟨i,rfl⟩; exact he i) hy
  rw [show w = y * incl u by rw [hu, mul_inv_cancel_left],map_mul,map_mul,ha,hb,hh]

/-- The residue transversal has at most p^(t-c) entries. The marked word
data determine both linear actions via the realization. -/
theorem card [Finite W] (hW : Nat.card W = p^t) (hc : c ≤ t)
    (incl : Multiplicative (Vec p c) →* W) (hinj : Function.Injective incl)
    (hcen : incl.range ≤ Subgroup.center W) (T : Fin (p^(t-c)) → W)
    (_hT : ∀ w, ∃ j u, w = T j * incl u) :
    Nat.card {F // Good (d := d) incl T F} ≤
      p^(d*(t-c)*t + d*t + (t-c)*d.choose 2 + (d+t)^2) := by
  obtain ⟨x,hx⟩ := detects hW hc incl hinj hcen
  obtain ⟨z⟩ := Denominator.generators_of_length hW le_rfl
  choose r hr using fun (F : Admissible d incl T) j => F.property.residue j
  let code := fun F : Admissible d incl T =>
    (fun (i : Fin d) (j : Fin (t-c)) => F.val.action i (x j), r F, F.val.power,
      F.val.mark, F.val.offset, fun i => F.val.onW (z.val i))
  have hi : Function.Injective code := by
    intro F H he
    simp only [code, Prod.mk.injEq] at he
    refine ext_frame F H ?_ ?_ he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 ?_
    · exact funext fun i => hx _ _ (action_fixed F i) (action_fixed H i)
        (fun j => congrFun (congrFun he.1 i) j)
    · funext j
      rw [← hr F j, ← hr H j, he.2.1]
    · have hh : onW F = onW H := by
        apply MonoidHom.eq_of_eqOn_dense z.property
        rintro _ ⟨i,rfl⟩
        exact congrFun he.2.2.2.2.2 i
      exact congrArg (fun f : W →* W => (f : W → W)) hh
  have hu : Nat.card (Upper (Fin d)) = d.choose 2 := by
    unfold Upper
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
      Fintype.card_fin]
  apply (Nat.card_le_card_of_injective code hi).trans
  simp only [Nat.card_prod, Digits, Nat.card_fun, Nat.card_fin, hu, hW, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  nlinarith [Nat.zero_le (d*t)]

#print axioms card
end Porc.FrameSlots
