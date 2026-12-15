import Porc.Top
import Porc.Denominator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Ranks of the split quotient and splitting of the visible central summands.
-/

set_option autoImplicit false

namespace Porc.Top

variable {G : Type*} [Group G]
variable (p : ℕ) [Fact p.Prime] (g : MulAut G)

theorem sum_e_le {n : ℕ} (h : Nat.card G = p ^ n) :
    ∑ a : (ZMod p)ˣ, e p g a ≤ n := by
  have hp := (Fact.out : p.Prime)
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  rw [← card_quotient_D, ← h]
  exact Nat.le_of_dvd Nat.card_pos (D p g).card_quotient_dvd_card

theorem card_D {n : ℕ} (h : Nat.card G = p ^ n) :
    Nat.card (D p g) = p ^ (n - ∑ a : (ZMod p)ˣ, e p g a) := by
  have hp := (Fact.out : p.Prime)
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ ∑ a, e p g a from pow_pos hp.pos _)
  rw [← pow_add, Nat.add_sub_of_le (sum_e_le p g h), ← card_quotient_D,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, h]

theorem e_le (a : (ZMod p)ˣ) {n : ℕ} (h : Nat.card G = p ^ n) : e p g a ≤ n :=
  le_trans (Finset.single_le_sum (f := e p g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (sum_e_le p g h)

theorem card_K (a : (ZMod p)ˣ) {n : ℕ} (h : Nat.card G = p ^ n) :
    Nat.card (K p g a) = p ^ (n - e p g a) := by
  have hp := (Fact.out : p.Prime)
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ e p g a from pow_pos hp.pos _)
  rw [← pow_add, Nat.add_sub_of_le (e_le p g a h), ← card_quotient_K,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, h]


private theorem linear_section {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] (f : V →+ W) :
    ∃ t : W →+ V, ∀ x : V, f (t (f x)) = f x := by
  let u := f.toZModLinearMap p
  obtain ⟨v, hv⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨w, hw⟩ :=
    (LinearMap.range u).subtype.exists_leftInverse_of_injective (LinearMap.range u).ker_subtype
  refine ⟨(v.comp w).toAddMonoidHom, ?_⟩
  intro x
  have hw' : w (u x) = u.rangeRestrict x := LinearMap.ext_iff.mp hw (u.rangeRestrict x)
  have hv' : u.rangeRestrict (v (u.rangeRestrict x)) = u.rangeRestrict x :=
    LinearMap.ext_iff.mp hv (u.rangeRestrict x)
  change u (v (w (u x))) = u x
  rw [hw']
  exact congrArg Subtype.val hv'

private theorem elementary_section {V W : Type*} [CommGroup V] [CommGroup W]
    (hV : ∀ x : V, x ^ p = 1) (hW : ∀ x : W, x ^ p = 1) (f : V →* W) :
    ∃ t : W →* V, ∀ x : V, f (t (f x)) = f x := by
  let mV : Module (ZMod p) (Additive V) :=
    AddCommGroup.zmodModule fun x => hV x.toMul
  let mW : Module (ZMod p) (Additive W) :=
    AddCommGroup.zmodModule fun x => hW x.toMul
  obtain ⟨t, ht⟩ := linear_section p f.toAdditive
  exact ⟨MonoidHom.toAdditive.symm t, fun x => congrArg Additive.toMul (ht (Additive.ofMul x))⟩

theorem Z_comm (p : ℕ) (a : (ZMod p)ˣ) (x y : Z p g a) : x * y = y * x :=
  Subtype.ext (Subgroup.mem_center_iff.mp (Z_le_center p g a y.property) x.val)

/-- A weight section of the central image, extended by zero on a complement. -/
theorem central_projection (a : (ZMod p)ˣ) :
    ∃ r : G →* G, (∀ x, r x ∈ Z p g a) ∧
      (∀ x, r (g x) = g (r x)) ∧ (∀ x ∈ K p g a, r x = 1) ∧
      ∀ x ∈ Z p g a, QuotientGroup.mk' (K p g a) (r x) = QuotientGroup.mk' (K p g a) x := by
  let _ : CommGroup (Z p g a) :=
    { (inferInstance : Group (Z p g a)) with mul_comm := Z_comm g p a }
  let _ := quotientCommGroup p g a
  let q := QuotientGroup.mk' (K p g a)
  let ι := (Z p g a).subtype
  have hz : ∀ y : Z p g a, y ^ p = 1 := fun y =>
    Subtype.ext (((mem_Z p g a).mp y.property).2.1)
  obtain ⟨t, ht⟩ := elementary_section p hz (quotient_pow p g a) (q.comp ι)
  let r := ι.comp (t.comp q)
  refine ⟨r, fun x => (t (q x)).property, ?_, ?_, ?_⟩
  · intro x
    have he := ((mem_Z p g a).mp (t (q x)).property).2.2
    change ι (t (q (g x))) = g (t (q x)).val
    have hq : q (g x) = q x ^ (a : ZMod p).val := quotient_scalar p g a x
    rw [hq, map_pow, map_pow, he]
    rfl
  · intro x hx
    have hq : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change ι (t (q x)) = 1
    rw [hq, map_one, map_one]
  · intro x hx
    exact ht ⟨x, hx⟩

/-- A central endomorphism preserving the selected central weight images. -/
structure CentralSplit (s : Finset (ZMod p)ˣ) where
  r : G →* G
  image (x : G) : r x ∈ ⨆ a ∈ s, Z p g a
  equivariant (x : G) : r (g x) = g (r x)
  kill (x : G) : (∀ a ∈ s, x ∈ K p g a) → r x = 1
  same (a : (ZMod p)ˣ) : a ∈ s → ∀ x ∈ Z p g a,
    QuotientGroup.mk' (K p g a) (r x) = QuotientGroup.mk' (K p g a) x

namespace CentralSplit

variable {p g} {s : Finset (ZMod p)ˣ} (R : CentralSplit p g s)

theorem central (x : G) : R.r x ∈ Subgroup.center G :=
  (show (⨆ a ∈ s, Z p g a) ≤ Subgroup.center G from
    iSup_le fun a => iSup_le fun _ => Z_le_center p g a) (R.image x)

theorem preserve (a : (ZMod p)ˣ) {x : G} (hx : x ∈ Z p g a) : R.r x ∈ Z p g a := by
  obtain ⟨_, hp, hg⟩ := (mem_Z p g a).mp hx
  apply (mem_Z p g a).mpr
  exact ⟨R.central x, by rw [← map_pow, hp, map_one], by rw [← R.equivariant, hg, map_pow]⟩

/-- The projection preserves every selected component on the whole central sum. -/
theorem same_sum (a : (ZMod p)ˣ) (ha : a ∈ s) {x : G} (hx : x ∈ ⨆ b ∈ s, Z p g b) :
    QuotientGroup.mk' (K p g a) (R.r x) = QuotientGroup.mk' (K p g a) x := by
  let q := QuotientGroup.mk' (K p g a)
  suffices (⨆ b ∈ s, Z p g b) ≤ (q.comp R.r).eqLocus q from this hx
  refine iSup_le fun b => iSup_le fun _ => ?_
  intro y hy
  change q (R.r y) = q y
  by_cases hb : b = a
  · subst b
    exact R.same a ha y hy
  · exact ((QuotientGroup.eq_one_iff _).mpr (Z_le_K_of_ne hb (R.preserve b hy))).trans
      ((QuotientGroup.eq_one_iff _).mpr (Z_le_K_of_ne hb hy)).symm

theorem retract (S : CentralSplit p g s) {x : G} (hx : x ∈ ⨆ b ∈ s, Z p g b) :
    R.r (S.r x) = R.r x := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply R.kill
  intro a ha
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' (K p g a) (S.r x * x⁻¹) = 1
  rw [map_mul, map_inv, S.same_sum a ha hx, mul_inv_cancel]

theorem exists_split (p : ℕ) [Fact p.Prime] (g : MulAut G) (s : Finset (ZMod p)ˣ) :
    Nonempty (CentralSplit p g s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨1, fun _ => Subgroup.one_mem _, by simp, fun _ _ => rfl, by simp⟩⟩
  | @insert a s ha ih =>
    obtain ⟨R⟩ := ih
    obtain ⟨t, ht, he, hk, hs⟩ := central_projection p g a
    let r : G →* G := {
      toFun x := t x * R.r x
      map_one' := by rw [map_one, map_one, one_mul]
      map_mul' x y := by
        rw [map_mul, map_mul]
        have hc : Commute (t y) (R.r x) := Subgroup.mem_center_iff.mp (R.central x) (t y)
        exact hc.mul_mul_mul_comm _ _ }
    refine ⟨⟨r, ?_, ?_, ?_, ?_⟩⟩
    · intro x
      rw [Finset.iSup_insert]
      exact Subgroup.mul_mem_sup (ht x) (R.image x)
    · intro x
      change t (g x) * R.r (g x) = g (t x * R.r x)
      rw [he, R.equivariant, map_mul]
    · intro x hx
      change t x * R.r x = 1
      rw [hk x (hx a (Finset.mem_insert_self _ _)),
        R.kill x (fun b hb => hx b (Finset.mem_insert_of_mem hb)), one_mul]
    · intro b hb x hx
      change QuotientGroup.mk' (K p g b) (t x * R.r x) = _
      rw [map_mul]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · have hR : R.r x = 1 :=
          R.kill x fun c hc => Z_le_K_of_ne (by rintro rfl; exact ha hc) hx
        rw [hR, map_one, mul_one, hs x hx]
      · have ht' : QuotientGroup.mk' (K p g b) (t x) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Z_le_K_of_ne (by rintro rfl; exact ha hb) (ht x))
        rw [ht', one_mul, R.same b hb x hx]

/-- Squaring makes the chosen endomorphism idempotent without changing its central image. -/
def projection : G →* G := R.r.comp R.r

theorem idem (x : G) : R.projection (R.projection x) = R.projection x := by
  change R.r (R.r (R.r (R.r x))) = R.r (R.r x)
  rw [R.retract R (R.image (R.r x)), R.retract R (R.image x)]


theorem projection_eqv (x : G) : R.projection (g x) = g (R.projection x) := by
  simp only [projection, MonoidHom.comp_apply, R.equivariant]

theorem projection_central (x : G) : R.projection x ∈ Subgroup.center G := R.central _

theorem projection_same (a : (ZMod p)ˣ) (ha : a ∈ s) {x : G} (hx : x ∈ Z p g a) :
    QuotientGroup.mk' (K p g a) (R.projection x) = QuotientGroup.mk' (K p g a) x :=
  (R.same_sum a ha (R.image x)).trans (R.same a ha _ hx)

abbrev core : Subgroup G := R.projection.ker
abbrev summand : Subgroup G := R.projection.range

theorem core_mem {x : G} : x ∈ R.core ↔ R.projection x = 1 := MonoidHom.mem_ker

theorem summand_mem {x : G} : x ∈ R.summand ↔ R.projection x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact R.idem y
  · exact fun h => ⟨x, h⟩

theorem summand_le : R.summand ≤ ⨆ a ∈ s, Z p g a := by
  rintro _ ⟨y, rfl⟩
  exact R.image _

theorem summand_central : R.summand ≤ Subgroup.center G := by
  rintro _ ⟨y, rfl⟩
  exact R.projection_central _

theorem le_core (x : G) (hx : ∀ a ∈ s, x ∈ K p g a) : x ∈ R.core := by
  change R.r (R.r x) = 1
  rw [R.kill x hx, map_one]

theorem D_le_core : D p g ≤ R.core := fun x hx =>
  R.le_core x fun a _ => D_le_K p g a hx

theorem stable_core : R.core.map g.toMonoidHom = R.core := by
  ext x
  rw [Subgroup.mem_map_equiv, R.core_mem, R.core_mem, ← g.injective.eq_iff,
    ← R.projection_eqv, g.apply_symm_apply, map_one]

theorem stable_summand : R.summand.map g.toMonoidHom = R.summand := by
  ext x
  rw [Subgroup.mem_map_equiv, R.summand_mem, R.summand_mem, ← g.injective.eq_iff,
    ← R.projection_eqv, g.apply_symm_apply]

def coreAut : MulAut R.core :=
  (g.subgroupMap R.core).trans (MulEquiv.subgroupCongr R.stable_core)

def summandAut : MulAut R.summand :=
  (g.subgroupMap R.summand).trans (MulEquiv.subgroupCongr R.stable_summand)

theorem coreAut_apply (x : R.core) : (R.coreAut x).val = g x.val := rfl

theorem summandAut_apply (x : R.summand) : (R.summandAut x).val = g x.val := rfl

/-- Complementary projection to the core. -/
def toCore : G →* R.core where
  toFun x := ⟨x * (R.projection x)⁻¹, by
    rw [R.core_mem, map_mul, map_inv, R.idem, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by change 1 * (R.projection 1)⁻¹ = 1; simp)
  map_mul' x y := by
    apply Subtype.ext
    change x * y * (R.projection (x * y))⁻¹ =
      x * (R.projection x)⁻¹ * (y * (R.projection y)⁻¹)
    have hc : Commute y (R.projection x)⁻¹ :=
      Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (R.projection_central x)) _
    have hd : Commute (R.projection y)⁻¹ (R.projection x)⁻¹ :=
      Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (R.projection_central x)) _
    rw [map_mul, mul_inv_rev, hd.eq, hc.mul_mul_mul_comm]

theorem toCore_apply (x : G) : (R.toCore x).val = x * (R.projection x)⁻¹ := rfl

theorem toCore_fixed (x : R.core) : R.toCore x.val = x := by
  apply Subtype.ext
  rw [R.toCore_apply, R.core_mem.mp x.property, inv_one, mul_one]

theorem toCore_eqv (x : G) : R.toCore (g x) = R.coreAut (R.toCore x) := by
  apply Subtype.ext
  rw [R.toCore_apply, R.coreAut_apply, R.toCore_apply, map_mul, map_inv, R.projection_eqv]

theorem toCore_surjective : Function.Surjective R.toCore := fun x => ⟨x.val, R.toCore_fixed x⟩

/-- Multiplication identifies the core times the central summand with the original group. -/
def productEquiv : R.core × R.summand ≃* G where
  toFun v := v.1.val * v.2.val
  invFun x := (R.toCore x, R.projection.rangeRestrict x)
  left_inv v := by
    have h : R.projection (v.1.val * v.2.val) = v.2.val := by
      rw [map_mul, R.core_mem.mp v.1.property, R.summand_mem.mp v.2.property, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (R.toCore (v.1.val * v.2.val)).val = v.1.val
      rw [R.toCore_apply, h, mul_inv_cancel_right]
    · exact Subtype.ext h
  right_inv x := by
    change x * (R.projection x)⁻¹ * R.projection x = x
    rw [inv_mul_cancel_right]
  map_mul' x y := by
    have hc : Commute y.1.val x.2.val :=
      Subgroup.mem_center_iff.mp (R.summand_central x.2.property) _
    exact hc.mul_mul_mul_comm _ _

theorem productEquiv_eqv (x : R.core × R.summand) :
    R.productEquiv (R.coreAut x.1, R.summandAut x.2) = g (R.productEquiv x) :=
  (map_mul g x.1.val x.2.val).symm

theorem core_central (x : R.core) (hx : x ∈ Subgroup.center R.core) :
    x.val ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨⟨u, v⟩, rfl⟩ := R.productEquiv.surjective y
  have hu : Commute u.val x.val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hx u)
  have hv : Commute v.val x.val :=
    (show Commute x.val v.val from Subgroup.mem_center_iff.mp (R.summand_central v.property) _).symm
  exact (hu.mul_left hv).eq

/-- The core has no visible central line of any selected weight. -/
theorem core_reduced (a : (ZMod p)ˣ) (ha : a ∈ s) :
    Z p R.coreAut a ≤ K p R.coreAut a := by
  intro x hx
  obtain ⟨hz, hp, he⟩ := (mem_Z p R.coreAut a).mp hx
  have h : x.val ∈ Z p g a := (mem_Z p g a).mpr
    ⟨R.core_central x hz, congrArg Subtype.val hp, congrArg Subtype.val he⟩
  have hk : x.val ∈ K p g a := by
    have hq := R.projection_same a ha h
    rw [R.core_mem.mp x.property, map_one] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq.symm
  exact map_K_le p a R.toCore_eqv ⟨x.val, hk, R.toCore_fixed x⟩


theorem projection_retract (S : CentralSplit p g s) {x : G}
    (hx : x ∈ ⨆ b ∈ s, Z p g b) : R.projection (S.projection x) = R.projection x := by
  change R.r (R.r (S.r (S.r x))) = R.r (R.r x)
  rw [R.retract S (S.image x), R.retract S hx]

/-- A core is independent up to equivariant isomorphism of the choices of sections. -/
def coreEquiv (S : CentralSplit p g s) : R.core ≃* S.core where
  toFun x := S.toCore x.val
  invFun y := ⟨y.val * (S.projection (R.projection y.val))⁻¹, by
    rw [R.core_mem, map_mul, map_inv, R.projection_retract S (x := R.projection y.val) (R.image _), R.idem,
      mul_inv_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    change (S.toCore x.val).val * (S.projection (R.projection (S.toCore x.val).val))⁻¹ = x.val
    have hR : R.projection (S.toCore x.val).val = (R.projection (S.projection x.val))⁻¹ := by
      rw [S.toCore_apply, map_mul, R.core_mem.mp x.property, one_mul, map_inv]
    rw [hR, map_inv, S.projection_retract R (x := S.projection x.val) (S.image _), S.idem, inv_inv, S.toCore_apply,
      inv_mul_cancel_right]
  right_inv y := by
    have hv : S.toCore (S.projection (R.projection y.val)) = 1 := by
      apply Subtype.ext
      rw [S.toCore_apply, S.idem, mul_inv_cancel]
      rfl
    change S.toCore (y.val * (S.projection (R.projection y.val))⁻¹) = y
    rw [map_mul, map_inv, hv, inv_one, mul_one, S.toCore_fixed]
  map_mul' x y := map_mul S.toCore x.val y.val

theorem coreEquiv_eqv (S : CentralSplit p g s) (x : R.core) :
    R.coreEquiv S (R.coreAut x) = S.coreAut (R.coreEquiv S x) := S.toCore_eqv _

theorem core_Z_iff (a : (ZMod p)ˣ) (x : R.core) :
    x ∈ Z p R.coreAut a ↔ x.val ∈ Z p g a := by
  rw [mem_Z, mem_Z]
  constructor
  · rintro ⟨hz, hp, he⟩
    exact ⟨R.core_central x hz, congrArg Subtype.val hp, congrArg Subtype.val he⟩
  · rintro ⟨hz, hp, he⟩
    exact ⟨Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp hz y.val),
      Subtype.ext hp, Subtype.ext he⟩

theorem core_D_iff (x : R.core) : x ∈ D p R.coreAut ↔ x.val ∈ D p g := by
  constructor
  · exact fun hx => map_D_le p (f := R.core.subtype) (g := R.coreAut) (g' := g)
      (fun _ => rfl) ⟨x, hx, rfl⟩
  · exact fun hx => map_D_le p R.toCore_eqv ⟨x.val, hx, R.toCore_fixed x⟩

theorem core_C (a : (ZMod p)ˣ) : (C p R.coreAut a).map R.core.subtype = C p g a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(R.core_Z_iff a y).mp hy.1, (R.core_D_iff y).mp hy.2⟩
  · intro hx
    let y : R.core := ⟨x, R.D_le_core hx.2⟩
    exact ⟨y, ⟨(R.core_Z_iff a y).mpr hx.1, (R.core_D_iff y).mpr hx.2⟩, rfl⟩

/-- The full central sum maps to zero in each selected weight quotient of the core. -/
theorem central_sum_le (a : (ZMod p)ˣ) (ha : a ∈ s) :
    (⨆ b, Z p g b) ≤ (K p R.coreAut a).comap R.toCore := by
  refine iSup_le fun b => ?_
  intro x hx
  have hz : R.toCore x ∈ Z p R.coreAut b :=
    map_Z_le p b R.toCore_surjective R.toCore_eqv ⟨x, hx, rfl⟩
  by_cases hba : b = a
  · subst b
    exact R.core_reduced a ha hz
  · exact Z_le_K_of_ne hba hz

theorem core_single_bound [Finite G] (a : (ZMod p)ˣ) (ha : a ∈ s) {d : ℕ}
    (h : (⨆ b, Z p g b).index ≤ p ^ d) : e p R.coreAut a ≤ d := by
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← card_quotient_K, ← Subgroup.index_eq_card,
    ← Subgroup.index_comap_of_surjective _ R.toCore_surjective]
  exact (Subgroup.index_antitone (R.central_sum_le a ha)).trans h

theorem core_all_bound [Finite G] (R : CentralSplit p g Finset.univ) {d : ℕ}
    (h : (⨆ b, Z p g b).index ≤ p ^ d) : ∑ a, e p R.coreAut a ≤ d := by
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← card_quotient_D, ← Subgroup.index_eq_card,
    ← Subgroup.index_comap_of_surjective _ R.toCore_surjective]
  apply le_trans _ h
  apply Subgroup.index_antitone
  intro x hx
  exact (mem_D p R.coreAut).mpr fun a => R.central_sum_le a (Finset.mem_univ a) hx

end CentralSplit

#print axioms CentralSplit.coreEquiv
#print axioms CentralSplit.core_all_bound

#print axioms CentralSplit.productEquiv
#print axioms CentralSplit.core_reduced

#print axioms CentralSplit.exists_split
#print axioms CentralSplit.idem

/-- Geometric sums on a central element of exponent dividing p. -/
private theorem central_average (a : (ZMod p)ˣ) (x : G) (hz : x ∈ Subgroup.center G)
    (hp : x ^ p = 1) (n : ℕ)
    (P : ℕ → G → Prop) (h0 : P 0 1)
    (hs : ∀ m y, P m y → P (m+1) (g y * x ^ ((a : ZMod p).val ^ m))) :
    ∃ y : G, P n y ∧ y ∈ Subgroup.center G ∧ y ^ p = 1 ∧
      g y * x ^ ((a : ZMod p).val ^ n) = (g ^ n) x * y ^ (a : ZMod p).val ∧
      ∀ χ, IsChar p g a χ → (a : ZMod p) * χ y = n * (a : ZMod p) ^ n * χ x := by
  have central (z : G) (h : z ∈ Subgroup.center G) : g z ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨w, rfl⟩ := g.surjective t
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp h]
  induction n with
  | zero =>
    refine ⟨1, h0, (Subgroup.center G).one_mem, one_pow _, ?_, ?_⟩
    · rw [map_one, one_pow, pow_zero, pow_one, one_mul, mul_one, pow_zero]
      rfl
    · intro χ hχ
      rw [hχ.one, mul_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    obtain ⟨y, hpy, hy, hyP, he, hc⟩ := ih
    let A := (a : ZMod p).val
    let u := g y * x ^ (A ^ n)
    have hxy : Commute (g y) (x ^ (A ^ n)) :=
      Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hz _) _
    refine ⟨u, hs n y hpy, (Subgroup.center G).mul_mem (central y hy)
      ((Subgroup.center G).pow_mem hz _), ?_, ?_, ?_⟩
    · change (g y * x ^ (A ^ n)) ^ p = 1
      rw [hxy.mul_pow, ← map_pow, hyP, map_one, one_mul, pow_right_comm, hp, one_pow]
    · have hu : g u = g ((g ^ n) x) * (g y) ^ A := by
        rw [show u = (g ^ n) x * y ^ A from he, map_mul, map_pow]
      rw [hu, pow_succ' g, pow_succ (a : ZMod p).val, pow_mul, mul_assoc]
      change g ((g ^ n) x) * ((g y) ^ A * (x ^ (A ^ n)) ^ A) =
        g ((g ^ n) x) * (g y * x ^ (A ^ n)) ^ A
      rw [hxy.mul_pow]
    · intro χ hχ
      have hcast : (↑(A ^ n) : ZMod p) = (a : ZMod p) ^ n := by
        rw [Nat.cast_pow, show (A : ZMod p) = a from ZMod.natCast_zmod_val _]
      change (a : ZMod p) * χ (g y * x ^ (A ^ n)) = _
      rw [hχ.mul, hχ.scalar, hc χ hχ, hχ.pow, hcast, Nat.cast_succ, pow_succ]
      ring

private theorem average_eigen (a : (ZMod p)ˣ) {x : G} (hz : x ∈ Subgroup.center G)
    (hp : x ^ p = 1) (hf : (g ^ (p - 1)) x = x)
    (P : ℕ → G → Prop) (h0 : P 0 1)
    (hs : ∀ m y, P m y → P (m+1) (g y * x ^ ((a : ZMod p).val ^ m))) :
    ∃ u ∈ Z p g a, P (p-1) u ∧
      ∀ χ, IsChar p g a χ → (a : ZMod p) * χ u =
        ((p-1 : ℕ) : ZMod p) * (a : ZMod p) ^ (p-1) * χ x := by
  obtain ⟨u, hpu, hu, hp', he, hc⟩ := central_average p g a x hz hp (p - 1) P h0 hs
  have hpow : x ^ ((a : ZMod p).val ^ (p - 1)) = x := by
    by_cases h : x = 1
    · simp [h]
    rw [← pow_mod_orderOf, orderOf_eq_prime hp h, ← ZMod.val_natCast, Nat.cast_pow,
      ZMod.natCast_zmod_val, ZMod.pow_card_sub_one_eq_one a.ne_zero,
      ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]
  have huZ : u ∈ Z p g a := by
    rw [hpow, hf, Subgroup.mem_center_iff.mp hz (g u)] at he
    exact (mem_Z p g a).mpr ⟨hu, hp', mul_left_cancel he⟩
  exact ⟨u, huZ, hpu, hc⟩

/-- Project fixed central p-torsion onto a chosen weight without changing its top image. -/
theorem exists_Z_same (a : (ZMod p)ˣ) {x : G} (hz : x ∈ Subgroup.center G)
    (hp : x ^ p = 1) (hf : (g ^ (p - 1)) x = x) :
    ∃ y ∈ Z p g a, QuotientGroup.mk' (K p g a) y = QuotientGroup.mk' (K p g a) x := by
  obtain ⟨u, huZ, _, hc⟩ := average_eigen p g a hz hp hf (fun _ _ => True) trivial
    (fun _ _ _ => trivial)
  refine ⟨(u ^ (a : ZMod p).val)⁻¹, (Z p g a).inv_mem ((Z p g a).pow_mem huZ _), ?_⟩
  apply quotient_eq_iff.mpr
  intro χ hχ
  rw [hχ.inv, hχ.pow, ZMod.natCast_zmod_val, hc χ hχ, Nat.cast_sub
    (Fact.out : p.Prime).one_lt.le, ZMod.natCast_self, Nat.cast_one,
    ZMod.pow_card_sub_one_eq_one a.ne_zero, mul_one, zero_sub, neg_mul, one_mul, neg_neg]

namespace CentralSplit

variable {p g} {s : Finset (ZMod p)ˣ} (R : CentralSplit p g s)

theorem fixed_top_killed (a : (ZMod p)ˣ) (ha : a ∈ s) {x : G} (hz : x ∈ Subgroup.center G)
    (hp : x ^ p = 1) (hf : (g ^ (p - 1)) x = x) : R.toCore x ∈ K p R.coreAut a := by
  obtain ⟨y, hy, hq⟩ := exists_Z_same p g a hz hp hf
  have hxy : x * y⁻¹ ∈ K p g a := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (K p g a) (x * y⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  have hu : R.toCore (x * y⁻¹) ∈ K p R.coreAut a :=
    map_K_le p a R.toCore_eqv ⟨_, hxy, rfl⟩
  have hv : R.toCore y ∈ K p R.coreAut a :=
    R.core_reduced a ha (map_Z_le p a R.toCore_surjective R.toCore_eqv ⟨y, hy, rfl⟩)
  simpa only [← map_mul, inv_mul_cancel_right] using (K p R.coreAut a).mul_mem hu hv

end CentralSplit

#print axioms CentralSplit.fixed_top_killed

namespace CoreBound

open Subgroup
open scoped commutatorElement

variable {p} [Finite G] {n r b : ℕ}

private theorem smaller_power {x : ℕ} (hd : x ∣ p ^ n) (hx : x < p ^ (b + 1)) :
    x ≤ p ^ b := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr
    (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hx))

/-- The conjugation action on the residual kernel costs at most r^2. -/
theorem residual_centralizer (N : Subgroup G) [N.Normal] (hN : Nat.card N = p ^ r) :
    (centralizer (N : Set G)).index ≤ p ^ (r * r) := by
  let f : G →* MulAut N := MulAut.conjNormal
  have ht : f.ker ≤ centralizer (N : Set G) := by
    intro x hx
    apply mem_centralizer_iff.mpr
    intro z hz
    have h : f x = 1 := hx
    have he : x * z * x⁻¹ = z :=
      congrArg (fun u : MulAut N => (u ⟨z, hz⟩).val) h
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  apply (index_antitone ht).trans
  apply le_trans _ (Porc.Denominator.card_aut_le hN)
  exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective f)

/-- Every conjugacy class injects into the kernel of an abelian quotient. -/
theorem centralizer_index (N : Subgroup G) (hc : ∀ x y : G, ⁅x, y⁆ ∈ N) (x : G) :
    (centralizer {x}).index ≤ Nat.card N := by
  rw [Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq]
  have h : ∀ u : conjugatesOf x, u.val * x⁻¹ ∈ N := by
    rintro ⟨u, hu⟩
    obtain ⟨y, rfl⟩ := isConj_iff.mp hu
    exact hc y x
  apply Nat.card_le_card_of_injective (fun u : conjugatesOf x => (⟨_, h u⟩ : N))
  intro x y hxy
  exact Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))

/-- Each new generator outside H costs at most r further dimensions in the
common centralizer. This induction avoids a choice of generating tuple. -/
theorem center_index_aux (hG : Nat.card G = p ^ n)
    (hc : ∀ x : G, (centralizer {x}).index ≤ p ^ r) (H U : Subgroup G)
    (hU : H ≤ centralizer (U : Set G)) (hH : H.index ≤ p ^ b) :
    (U ⊓ center G).index ≤ U.index * p ^ (r * b) := by
  induction b generalizing H U with
  | zero =>
    rw [pow_zero] at hH
    have htop : H = ⊤ := index_eq_one.mp (le_antisymm hH H.index_pos)
    have hu : U ≤ center G := by
      intro x hx
      exact mem_center_iff.mpr fun y =>
        (mem_centralizer_iff.mp (hU (show y ∈ H from htop ▸ mem_top y)) x hx).symm
    rw [inf_eq_left.mpr hu, mul_zero, pow_zero, mul_one]
  | succ b ih =>
    by_cases h : H = ⊤
    · exact (ih H U hU (by rw [h, index_top]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Nat.mul_le_mul_left _ (Nat.le_succ _))))
    obtain ⟨x, hx⟩ := not_forall.mp (mt (Subgroup.eq_top_iff' H).mpr h)
    let V := U ⊓ centralizer ({x} : Set G)
    let J := centralizer (V : Set G)
    have hlt : H < J := by
      refine lt_of_le_not_ge (hU.trans (centralizer_le (show (V : Set G) ⊆ U from
        fun _ hv => hv.1))) fun hj => hx (hj ?_)
      apply mem_centralizer_iff.mpr
      intro y hy
      exact (show Commute y x from mem_centralizer_singleton_iff.mp hy.2).eq
    have hj : J.index ≤ p ^ b := by
      apply smaller_power (n := n)
      · rw [← hG]
        exact J.card_quotient_dvd_card
      · exact (index_strictAnti hlt).trans_le hH
    have he : V ⊓ center G = U ⊓ center G := by
      unfold V
      rw [inf_assoc, inf_eq_right.mpr (center_le_centralizer _)]
    rw [← he]
    apply (ih J V le_rfl hj).trans
    calc
      _ ≤ (U.index * p ^ r) * p ^ (r * b) :=
        Nat.mul_le_mul_right _ (index_inf_le.trans (Nat.mul_le_mul_left _ (hc x)))
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm r]

theorem center_index (hG : Nat.card G = p ^ n)
    (hc : ∀ x : G, (centralizer {x}).index ≤ p ^ r) (U : Subgroup G)
    (hu : ∀ x ∈ U, ∀ y ∈ U, Commute x y) (hi : U.index ≤ p ^ b) :
    (U ⊓ center G).index ≤ p ^ ((r + 1) * b) := by
  have hU : U ≤ centralizer (U : Set G) := fun x hx =>
    mem_centralizer_iff.mpr fun y hy => (hu y hy x hx).eq
  apply (center_index_aux hG hc U U hU hi).trans
  rw [add_mul, one_mul, Nat.add_comm, pow_add]
  exact Nat.mul_le_mul_right _ hi


variable {L : Type*} [Group L] {π : L →* G}

omit [Finite G] in
private theorem conj_comm_of_ker (hker : π.ker ≤ center L) (v x y : L)
    (hx : Commute (π x) (π v)) (hy : Commute (π y) (π v)) :
    ⁅x, y⁆ ∈ centralizer {v} := by
  have hz (w : L) (hw : Commute (π w) (π v)) : ⁅v, w⁆ ∈ center L := by
    apply hker
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact hw.symm.commutator_eq
  have h1 := hz x hx
  have h2 := hz y hy
  apply mem_centralizer_singleton_iff.mpr
  apply Commute.symm
  change v * ⁅x, y⁆ = ⁅x, y⁆ * v
  rw [← mul_inv_eq_iff_eq_mul, conjugate_commutatorElement]
  change ⁅MulAut.conj v x, MulAut.conj v y⁆ = _
  rw [conj_eq_commutatorElement_mul, conj_eq_commutatorElement_mul,
    commutatorElement_mul_left_eq_conj_mul,
    (show Commute ⁅v, x⁆ ⁅x, ⁅v, y⁆ * y⁆ from
      (show Commute _ _ from mem_center_iff.mp h1 _).symm).eq,
    mul_inv_cancel_right, (show Commute ⁅v, x⁆ (⁅v, y⁆ * y) from
      (show Commute _ _ from mem_center_iff.mp h1 _).symm).commutator_eq, mul_one,
    commutatorElement_mul_right_eq_mul_conj,
    (show Commute x ⁅v, y⁆ from mem_center_iff.mp h2 x).commutator_eq, one_mul,
    (show Commute ⁅v, y⁆ ⁅x, y⁆ from (show Commute _ _ from mem_center_iff.mp h2 _).symm).eq,
    mul_inv_cancel_right]

/-- At most b centralizer tests reduce a lifted commutator image of order
at most p^b to the identity. The image may be tested modulo any central kernel. -/
theorem abelian_shrink (hG : Nat.card G = p ^ n)
    (hc : ∀ x : G, (centralizer {x}).index ≤ p ^ r)
    (hπ : Function.Surjective π) (hker : π.ker ≤ center L)
    (S : Subgroup G) (B : Subgroup L)
    (hb : Nat.card (B.map π) ≤ p ^ b)
    (hcomm : ∀ x y, π x ∈ S → π y ∈ S → ⁅x,y⁆ ∈ B)
    (hsep : ∀ z ∈ B, z ∈ center L → π z = 1) :
    ∃ U ≤ S, U.index ≤ S.index * p ^ (r * b) ∧
      ∀ x ∈ U, ∀ y ∈ U, Commute x y := by
  have finished (V : Subgroup G) (W : Subgroup L)
      (hv : ∀ x y, π x ∈ V → π y ∈ V → ⁅x,y⁆ ∈ W)
      (hw : W.map π = ⊥) : ∀ x ∈ V, ∀ y ∈ V, Commute x y := by
    intro x hx y hy
    obtain ⟨u, rfl⟩ := hπ x
    obtain ⟨v, rfl⟩ := hπ y
    have h : π ⁅u,v⁆ ∈ W.map π := ⟨_, hv u v hx hy, rfl⟩
    rw [hw, mem_bot, map_commutatorElement] at h
    exact commutatorElement_eq_one_iff_commute.mp h
  induction b generalizing S B with
  | zero =>
    have he : B.map π = ⊥ := Subgroup.card_eq_one.mp
      (le_antisymm (by simpa using hb) Nat.card_pos)
    exact ⟨S, le_rfl, by simp, finished S B hcomm he⟩
  | succ b ih =>
    by_cases he : B.map π = ⊥
    · exact ⟨S, le_rfl, Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _),
        finished S B hcomm he⟩
    obtain ⟨u, hu, hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr he)
    obtain ⟨z, hz, rfl⟩ := hu
    have hnc : z ∉ center L := fun ht => hne (mem_bot.mpr (hsep z hz ht))
    obtain ⟨v, hv⟩ := not_forall.mp (mt mem_center_iff.mpr hnc)
    let W := B ⊓ centralizer ({v} : Set L)
    let V := S ⊓ centralizer ({π v} : Set G)
    have hlt : W.map π < B.map π := by
      refine lt_of_le_not_ge (Subgroup.map_mono inf_le_left) fun h => ?_
      obtain ⟨w, hw, hwz⟩ := h (show π z ∈ B.map π from ⟨z, hz, rfl⟩)
      have hz' : w⁻¹ * z ∈ center L :=
        hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hwz, inv_mul_cancel])
      have hc' : Commute v w := (mem_centralizer_singleton_iff.mp hw.2).symm
      have hc'' : Commute v (w⁻¹ * z) := mem_center_iff.mp hz' v
      exact hv (by simpa only [mul_inv_cancel_left] using (hc'.mul_right hc'').eq)

    have hw : Nat.card (W.map π) ≤ p ^ b := by
      apply smaller_power (n := n)
      · rw [← hG]
        exact (W.map π).card_subgroup_dvd_card
      · exact (card_lt_of_lt hlt).trans_le hb
    have hvw : ∀ x y, π x ∈ V → π y ∈ V → ⁅x,y⁆ ∈ W :=
      fun x y hx hy => ⟨hcomm x y hx.1 hy.1,
        conj_comm_of_ker hker v x y (mem_centralizer_singleton_iff.mp hx.2)
          (mem_centralizer_singleton_iff.mp hy.2)⟩
    obtain ⟨U, hU, hi, hcomm'⟩ := ih V W hw hvw (fun z hz => hsep z hz.1)
    refine ⟨U, hU.trans inf_le_left, hi.trans ?_, hcomm'⟩
    calc
      _ ≤ (S.index * p ^ r) * p ^ (r * b) :=
        Nat.mul_le_mul_right _ (index_inf_le.trans (Nat.mul_le_mul_left _ (hc (π v))))
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm r]


omit [Finite G] in
private theorem power_formula {x y : G} (hx : Commute x ⁅y,x⁆)
    (hy : Commute y ⁅y,x⁆) (n : ℕ) :
    (x * y) ^ n = ⁅y,x⁆ ^ (n.choose 2) * (x ^ n * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : y ^ n * x = ⁅y,x⁆ ^ n * (x * y ^ n) := by
      rw [hy.commutatorElement_pow_left, commutatorElement_def]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    rw [pow_succ, ih, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      Nat.add_comm n, pow_add, pow_succ x, pow_succ y]
    simp only [mul_assoc]
    rw [← mul_assoc (y ^ n), h, mul_assoc (⁅y,x⁆ ^ n),
      (hx.pow_left n |>.pow_right n).left_comm]
    simp only [mul_assoc]

omit [Finite G] in
theorem pow_mul_on_centralizer (hp : 2 < p) (N : Subgroup G)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ N) (hw : ∀ x : G, x ^ p ∈ N) {x y : G}
    (hx : x ∈ centralizer (N : Set G)) (hy : y ∈ centralizer (N : Set G)) :
    (x * y) ^ p = x ^ p * y ^ p := by
  have hx' : Commute x ⁅y,x⁆ := (mem_centralizer_iff.mp hx _ (hc y x)).symm
  have hy' : Commute y ⁅y,x⁆ := (mem_centralizer_iff.mp hy _ (hc y x)).symm
  have ht : ⁅y,x⁆ ^ p = 1 := by
    rw [hy'.commutatorElement_pow_left]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp hx _ (hw y))
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [power_formula hx' hy', hm, pow_mul, ht, one_pow, one_mul]

/-- The exponent-p subgroup of the centralizer that is fixed by g^(p-1). -/
def fixedPart (hp : 2 < p) (N : Subgroup G)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ N) (hw : ∀ x : G, x ^ p ∈ N) : Subgroup G where
  carrier := {x | x ∈ centralizer (N : Set G) ∧ x ^ p = 1 ∧ (g ^ (p - 1)) x = x}
  one_mem' := ⟨Subgroup.one_mem _, one_pow _, map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx,hpx,hfx⟩ ⟨hy,hpy,hfy⟩
    refine ⟨Subgroup.mul_mem _ hx hy, ?_, ?_⟩
    · rw [pow_mul_on_centralizer hp N hc hw hx hy, hpx, hpy, one_mul]
    · rw [map_mul, hfx, hfy]
  inv_mem' := by
    rintro x ⟨hx,hpx,hfx⟩
    exact ⟨Subgroup.inv_mem _ hx, by rw [inv_pow, hpx, inv_one], by rw [map_inv, hfx]⟩

omit [Finite G] in
private theorem relIndex_bound {V : Type*} [Finite V] (T H : Subgroup G) (f : H → V)
    (hf : ∀ x y : H, f x = f y → x.val⁻¹ * y.val ∈ T) :
    T.relIndex H ≤ Nat.card V := by
  choose u hu using (QuotientGroup.mk_surjective (s := T.subgroupOf H))
  apply Nat.card_le_card_of_injective (fun z => f (u z))
  intro x y hxy
  exact (hu x).symm.trans (((QuotientGroup.eq (s := T.subgroupOf H) (a := u x) (b := u y)).mpr (hf _ _ hxy)).trans (hu y))

theorem fixedPart_index (hp : 2 < p) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p ^ r) (hc : ∀ x y : G, ⁅x,y⁆ ∈ N)
    (hw : ∀ x : G, x ^ p ∈ N) (hf : ∀ x : G, (g ^ (p-1)) x * x⁻¹ ∈ N) :
    (fixedPart g hp N hc hw).index ≤ p ^ (r*r + 2*r) := by
  let H := centralizer (N : Set G)
  let S := fixedPart g hp N hc hw
  let f : H → N × N := fun x => (⟨_, hw x.val⟩, ⟨_, hf x.val⟩)
  have hi : S.relIndex H ≤ Nat.card (N × N) := by
    apply relIndex_bound S H f
    intro x y he
    have he1 : x.val ^ p = y.val ^ p :=
      congrArg (fun v : N × N => v.1.val) he
    have he2 : (g ^ (p-1)) x.val * x.val⁻¹ = (g ^ (p-1)) y.val * y.val⁻¹ :=
      congrArg (fun v : N × N => v.2.val) he
    refine ⟨H.mul_mem (H.inv_mem x.property) y.property, ?_, ?_⟩
    · rw [pow_mul_on_centralizer hp N hc hw (H.inv_mem x.property) y.property,
        inv_pow, he1, inv_mul_cancel]
    · rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, he2,
        inv_mul_cancel_right]

  rw [Nat.card_prod, hN] at hi
  have hle : S ≤ H := fun _ hx => hx.1
  rw [← relIndex_mul_index hle]
  apply (Nat.mul_le_mul hi (residual_centralizer N hN)).trans
  rw [← pow_add, ← pow_add, Nat.add_comm (r + r), two_mul]

/-- The common argument for one marked weight and the whole split top.
The central intersection condition is on the lifted derived subgroup. -/
theorem exists_large_fixed_center (hG : Nat.card G = p ^ n) (hp : 2 < p)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = p ^ r)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ N) (hw : ∀ x : G, x ^ p ∈ N)
    (hf : ∀ x : G, (g ^ (p-1)) x * x⁻¹ ∈ N)
    (hπ : Function.Surjective π) (hker : π.ker ≤ center L)
    (hsep : let T := (fixedPart g hp N hc hw).comap π
            ∀ z ∈ ⁅T,T⁆, z ∈ center L → π z = 1) :
    ∃ V : Subgroup G, V.index ≤ p ^ (2*r*(r+1)^2) ∧
      ∀ x ∈ V, x ∈ center G ∧ x ^ p = 1 ∧ (g ^ (p-1)) x = x := by
  let S := fixedPart g hp N hc hw
  let T := S.comap π
  let B := ⁅T,T⁆
  have ht : B.map π ≤ N := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact hc (π x) (π y)
  have hb : Nat.card (B.map π) ≤ p ^ r :=
    (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le ht)).trans hN.le
  have hi (x : G) : (centralizer {x}).index ≤ p ^ r :=
    (centralizer_index N hc x).trans hN.le
  obtain ⟨U, hU, hu, ha⟩ := abelian_shrink hG hi hπ hker S B hb
    (fun _ _ hx hy => Subgroup.commutator_mem_commutator hx hy) hsep
  have hi' : U.index ≤ p ^ ((r*r + 2*r) + r*r) := by
    rw [pow_add]
    exact hu.trans (Nat.mul_le_mul_right _ (fixedPart_index g hp N hN hc hw hf))
  refine ⟨U ⊓ center G, ?_, fun x hx => ⟨hx.2, (hU hx.1).2⟩⟩
  have he : 2*r*(r+1)^2 = (r+1)*((r*r + 2*r) + r*r) := by ring
  rw [he]
  exact center_index hG hi U ha hi'


omit [Finite G] in
theorem lifted_generator_pow (hp : 2 < p) (hker : π.ker ≤ center L)
    (hk : ∀ z ∈ π.ker, z ^ p = 1) {x y : L} (hx : π x ^ p = 1)
    (hc : Commute (π x) ⁅π x, π y⁆) : ⁅x,y⁆ ^ p = 1 := by
  let u := MulAut.conj y x
  have he : ⁅x,y⁆ = x * u⁻¹ := by
    simp only [u, MulAut.conj_apply, commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
  have hxz : x ^ p ∈ center L := hker (by rw [MonoidHom.mem_ker, map_pow, hx])
  have hpu : u ^ p = x ^ p := by
    unfold u
    rw [← map_pow, MulAut.conj_apply, mem_center_iff.mp hxz, mul_inv_cancel_right]
  have hu : Commute (π x) (π u⁻¹) := by
    have h := hc.eq
    rw [← map_commutatorElement π, he, map_mul, mul_assoc (π x) (π u⁻¹)] at h
    exact mul_left_cancel h
  have hm : ⁅u⁻¹,x⁆ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, hu.symm.commutator_eq]
  have hz := hker hm
  obtain ⟨j, hj⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [he, power_formula (mem_center_iff.mp hz x) (mem_center_iff.mp hz u⁻¹),
    hj, pow_mul, hk _ hm, one_pow, one_mul, inv_pow, hpu, mul_inv_cancel]

omit [Finite G] in
theorem lifted_derived_pow (hp : 2 < p) (hker : π.ker ≤ center L)
    (hk : ∀ z ∈ π.ker, z ^ p = 1) (S N : Subgroup G)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ N) (hs : S ≤ centralizer (N : Set G))
    (hw : ∀ x ∈ S, x ^ p = 1) :
    ∀ z ∈ ⁅S.comap π, S.comap π⁆, z ^ p = 1 := by
  let T := S.comap π
  let B := ⁅T,T⁆
  have hB : B ≤ N.comap π := by
    refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
    rw [mem_comap, map_commutatorElement]
    exact hc _ _
  have comm (z : L) (hz : z ∈ B) : B ≤ centralizer {z} := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact conj_comm_of_ker hker z x y
      (mem_centralizer_iff.mp (hs hx) _ (hB hz)).symm
      (mem_centralizer_iff.mp (hs hy) _ (hB hz)).symm

  intro z hz
  rw [Subgroup.commutator_def] at hz
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact lifted_generator_pow hp hker hk (hw _ hx)
      (mem_centralizer_iff.mp (hs hx) _ (hc _ _)).symm
  | one => exact one_pow _
  | mul x y hx hy iu iv =>
    have he : Commute x y := mem_centralizer_singleton_iff.mp (comm y hy hx)
    rw [he.mul_pow, iu, iv, one_mul]
  | inv x _ ix => rw [inv_pow, ix, inv_one]

omit [Finite G] in
private theorem comm_of_central_factor {x y u v : L}
    (hx : x * u⁻¹ ∈ center L) (hy : y * v⁻¹ ∈ center L) :
    ⁅x,y⁆ = ⁅u,v⁆ := by
  have left (z t w : L) (h : z * t⁻¹ ∈ center L) : ⁅z,w⁆ = ⁅t,w⁆ := by
    let a := z * t⁻¹
    have hm : a * t = z := inv_mul_cancel_right _ _
    have ha (x : L) : Commute a x := (show Commute x a from mem_center_iff.mp h x).symm
    conv_lhs => rw [← hm]
    rw [commutatorElement_mul_left_eq_conj_mul, (ha _).eq, mul_inv_cancel_right,
      (ha w).commutator_eq, mul_one]
  rw [left x u y hx, ← commutatorElement_inv y u, left y v u hy, commutatorElement_inv]

omit [Finite G] in
theorem lifted_derived_fixed (hker : π.ker ≤ center L)
    (h : MulAut L) (T : Subgroup L) (ht : ∀ x ∈ T, π (h x) = π x) :
    ∀ z ∈ ⁅T,T⁆, h z = z := by
  have hm (x : L) (hx : x ∈ T) : h x * x⁻¹ ∈ center L :=
    hker (by rw [MonoidHom.mem_ker, map_mul, ht x hx, map_inv, mul_inv_cancel])
  suffices ⁅T,T⁆ ≤ h.toMonoidHom.eqLocus (MonoidHom.id L) from fun _ hz => this hz
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change h ⁅x,y⁆ = ⁅x,y⁆
  rw [map_commutatorElement]
  exact comm_of_central_factor (hm x hx) (hm y hy)

omit [Finite G] in
private theorem isolated (a : (ZMod p)ˣ) (x : G) :
    ∃ y : G, QuotientGroup.mk' (K p g a) y = QuotientGroup.mk' (K p g a) x ∧
      (∀ b : (ZMod p)ˣ, b ≠ a → y ∈ K p g b) ∧ g y * (y ^ (a : ZMod p).val)⁻¹ ∈ D p g := by
  classical
  let z : (b : (ZMod p)ˣ) → G ⧸ K p g b :=
    fun b => if b = a then QuotientGroup.mk' (K p g b) x else 1
  obtain ⟨y, he⟩ := splitProjection_surjective (p := p) (g := g) z
  have h (b : (ZMod p)ˣ) : QuotientGroup.mk' (K p g b) y = z b := congrFun he b
  have hi (b : (ZMod p)ˣ) (hb : b ≠ a) : y ∈ K p g b :=
    (QuotientGroup.eq_one_iff _).mp ((h b).trans (ite_eq_right hb))
  refine ⟨y, (h a).trans (ite_eq_left rfl), hi, (mem_D p g).mpr fun b => ?_⟩
  by_cases hb : b = a
  · subst b
    exact scalar_mem_K p g a y
  · have hy : g y ∈ K p g b := by
      rw [← stable_K p g b]
      exact ⟨y, hi b hb, rfl⟩
    exact (K p g b).mul_mem hy ((K p g b).inv_mem ((K p g b).pow_mem (hi b hb) _))

omit [Finite G] in
/-- Eigenvectors modulo M generate together with M whenever the selected
weight quotients separate the cosets of M. -/
theorem generated (s : Finset (ZMod p)ˣ) (M H : Subgroup G)
    (hM : ∀ x, (∀ a ∈ s, x ∈ K p g a) → x ∈ M)
    (hMH : M ≤ H)
    (hs : ∀ a ∈ s, ∀ x : G, g x * (x ^ (a : ZMod p).val)⁻¹ ∈ M → x ∈ H) :
    H = ⊤ := by
  classical
  apply (Subgroup.eq_top_iff' H).mpr
  intro x
  have aux (t : Finset (ZMod p)ˣ) (ht : t ⊆ s) :
      ∃ y ∈ H, ∀ a ∈ t, QuotientGroup.mk' (K p g a) y = QuotientGroup.mk' (K p g a) x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, H.one_mem, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨y, hy, he⟩ := ih (fun _ hb => ht (Finset.mem_insert_of_mem hb))
      obtain ⟨z, hz, hv, hd⟩ := isolated g a (y⁻¹ * x)
      have hz' := hs a (ht (Finset.mem_insert_self _ _)) z
        (hM _ (fun b _ => D_le_K p g b hd))

      refine ⟨y * z, H.mul_mem hy hz', ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · rw [map_mul, hz, ← map_mul, mul_inv_cancel_left]
      · have hq : QuotientGroup.mk' (K p g b) z = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hv b (fun h => ha (h ▸ hb')))
        rw [map_mul, hq, mul_one, he b hb']
  obtain ⟨y, hy, he⟩ := aux s (Finset.Subset.refl s)
  have hxy : x * y⁻¹ ∈ M := by
    apply hM
    intro a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (K p g a) (x * y⁻¹) = 1
    rw [map_mul, map_inv, he a ha, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using H.mul_mem (hMH hxy) hy


omit [Finite G] in
private theorem pow_mod_p (x : G) (hx : x ^ p = 1) (n : ℕ) : x ^ n = x ^ (n % p) := by
  by_cases he : x = 1
  · simp [he]
  rw [← pow_mod_orderOf x n, orderOf_eq_prime hx he]

omit [Finite G] in
theorem comm_weights (s Ω : Finset (ZMod p)ˣ) (M : Subgroup G)
    (hM : ∀ x, (∀ a ∈ s, x ∈ K p g a) → x ∈ M)
    (hz : M ≤ center G) (hc : ∀ x y : G, ⁅x,y⁆ ∈ M) (hp : ∀ x : G, x ^ p = 1)
    (hom : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ Ω) (x y : G) :
    ⁅x,y⁆ ∈ ⨆ c ∈ Ω, Z p g c := by
  let W := ⨆ c ∈ Ω, Z p g c
  have hw : W.Normal := normal_of_le_center
    (iSup_le fun c => iSup_le fun _ => Z_le_center p g c)
  let q := QuotientGroup.mk' W
  have scalar (a : (ZMod p)ˣ) (ha : a ∈ s) (v : G)
      (hv : g v * (v ^ (a : ZMod p).val)⁻¹ ∈ M) (b : (ZMod p)ˣ) (hb : b ∈ s)
      (w : G) (hw' : g w * (w ^ (b : ZMod p).val)⁻¹ ∈ M) :
      Commute (q v) (q w) := by
    have he := hz (hc v w)
    have hv' : Commute v ⁅v,w⁆ := mem_center_iff.mp he v
    have hw'' : Commute w ⁅v,w⁆ := mem_center_iff.mp he w
    have hpow : Commute w ⁅v ^ (a : ZMod p).val,w⁆ := by
      rw [← hv'.commutatorElement_pow_left]
      exact hw''.pow_right _
    have hsc : g ⁅v,w⁆ = ⁅v,w⁆ ^ ((a * b : (ZMod p)ˣ) : ZMod p).val := by
      rw [map_commutatorElement, comm_of_central_factor (hz hv) (hz hw'),
        ← hpow.commutatorElement_pow_right, ← hv'.commutatorElement_pow_left,
        ← pow_mul, pow_mod_p _ (hp _) ((a : ZMod p).val * (b : ZMod p).val),
        ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        Units.val_mul]
    have hmem : ⁅v,w⁆ ∈ W :=
      (le_iSup₂_of_le (a * b) (hom a ha b hb) le_rfl : Z p g (a * b) ≤ W)
        ((mem_Z _ _ _).mpr ⟨he, hp _, hsc⟩)
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hmem

  have center_m : M ≤ (center (G ⧸ W)).comap q := by
    intro v hv
    apply mem_center_iff.mpr
    intro t
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective W t
    exact (show Commute w v from mem_center_iff.mp (hz hv) w).map q
  have htop : (center (G ⧸ W)).comap q = ⊤ := by
    apply generated g s M _ hM center_m
    intro a ha v hv
    apply mem_center_iff.mpr
    intro t
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective W t
    have htop' : (centralizer {q v}).comap q = ⊤ := by
      apply generated g s M _ hM
      · exact fun z hz' => center_le_centralizer _ (center_m hz')
      · intro b hb w hw'
        exact mem_centralizer_singleton_iff.mpr (scalar b hb w hw' a ha v hv)
    have h : q w ∈ centralizer {q v} := (Subgroup.eq_top_iff' _).mp htop' w
    exact mem_centralizer_singleton_iff.mp h
  have hy : q y ∈ center (G ⧸ W) := (Subgroup.eq_top_iff' _).mp htop y
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mem_center_iff.mp hy _


omit [Finite G] in
private theorem kill_scalar (u : MulAut L) (he : ∀ x, π (u x) = g (π x))
    (a : (ZMod p)ˣ) (hk : C p u a ≤ π.ker) {x : L} (hz : x ∈ center L)
    (hp : x ^ p = 1) (hf : (u ^ (p - 1)) x = x) (hd : x ∈ D p u)
    (hsc : g (π x) = (π x) ^ (a : ZMod p).val) : π x = 1 := by
  let A := (a : ZMod p).val
  let P : ℕ → L → Prop := fun j y => y ∈ D p u ∧
    ∃ k : ℕ, π y = π x ^ k ∧ k*A = j*(A^j)
  have h0 : P 0 1 := ⟨Subgroup.one_mem _, 0, by simp, by simp⟩
  have hs : ∀ j y, P j y → P (j+1) (u y * x ^ (A ^ j)) := by
    rintro j y ⟨hy, k, hyk, hk'⟩
    have hdu : u y ∈ D p u := by
      rw [← stable_D p u]
      exact ⟨y, hy, rfl⟩
    refine ⟨(D p u).mul_mem hdu ((D p u).pow_mem hd _), k*A + A^j, ?_, ?_⟩
    · rw [map_mul, he, hyk, map_pow, hsc, map_pow, ← pow_mul, pow_add, Nat.mul_comm k A]
    · rw [hk', pow_succ]
      ring
  obtain ⟨y, hy, ⟨hyd, k, hyk, hk'⟩, _⟩ := average_eigen p u a hz hp hf P h0 hs
  have h1 : π y = 1 := hk ⟨hy, hyd⟩
  have hx : (π x) ^ p = 1 := by rw [← map_pow, hp, map_one]
  by_contra hne
  have hdk := orderOf_dvd_of_pow_eq_one (hyk.symm.trans h1)
  rw [orderOf_eq_prime hx hne] at hdk
  have hzero : ((k*A : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left hdk A)
  rw [hk', Nat.cast_mul, Nat.cast_sub (Fact.out : p.Prime).one_lt.le,
    ZMod.natCast_self, Nat.cast_one, Nat.cast_pow, show (A : ZMod p) = a from
    ZMod.natCast_zmod_val _, ZMod.pow_card_sub_one_eq_one a.ne_zero, mul_one, zero_sub,
    neg_eq_zero] at hzero
  exact one_ne_zero hzero

omit [Finite G] in
private theorem drop_weight (a : (ZMod p)ˣ) (t : Finset (ZMod p)ˣ) {y : G}
    (hy : y ∈ ⨆ b ∈ insert a t, Z p g b) :
    g y * (y ^ (a : ZMod p).val)⁻¹ ∈ ⨆ b ∈ t, Z p g b := by
  classical
  rw [Finset.iSup_insert] at hy
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup_of_normal_left.mp hy
  let W := ⨆ b ∈ t, Z p g b
  have hs : W.map g.toMonoidHom = W := by
    simp only [W, Subgroup.map_iSup, stable_Z]
  have hgw : g w ∈ W := hs ▸ (show g w ∈ W.map g.toMonoidHom from ⟨w, hw, rfl⟩)
  have hz := Z_le_center p g a hv
  have hcomm : Commute v w := (mem_center_iff.mp hz w).symm
  have hp := ((mem_Z p g a).mp hv).2.2
  have hcz : Commute (v ^ (a : ZMod p).val) (g w * (w ^ (a : ZMod p).val)⁻¹) :=
    (mem_center_iff.mp ((center G).pow_mem hz _) _).symm
  rw [map_mul, hp, hcomm.mul_pow, mul_inv_rev, ← mul_assoc, mul_assoc _ (g w),
    hcz.eq, mul_inv_cancel_right]
  exact W.mul_mem hgw (W.inv_mem (W.pow_mem hw _))

omit [Finite G] in
theorem kill_span (u : MulAut L) (he : ∀ x, π (u x) = g (π x))
    (S : Subgroup G) (v : MulAut S) (hv : ∀ y : S, (v y).val = g y.val)
    (Ω : Finset (ZMod p)ˣ) (hk : ∀ a ∈ Ω, C p u a ≤ π.ker) {x : L}
    (hz : x ∈ center L) (hp : x ^ p = 1) (hf : (u ^ (p - 1)) x = x) (hd : x ∈ D p u)
    (hspan : π x ∈ (⨆ a ∈ Ω, Z p v a).map S.subtype) : π x = 1 := by
  classical
  induction Ω using Finset.induction_on generalizing x with
  | empty => simpa using hspan
  | @insert a t _ ih =>
    let A := (a : ZMod p).val
    let w := u x * (x ^ A)⁻¹
    have hux : u x ∈ center L := by
      apply mem_center_iff.mpr
      intro y
      obtain ⟨z, rfl⟩ := u.surjective y
      rw [← map_mul, ← map_mul, mem_center_iff.mp hz]
    have hwz : w ∈ center L := (center L).mul_mem hux ((center L).inv_mem ((center L).pow_mem hz _))

    have hwp : w ^ p = 1 := by
      have hc : Commute (u x) (x ^ A)⁻¹ :=
        mem_center_iff.mp ((center L).inv_mem ((center L).pow_mem hz _)) _
      unfold w
      rw [hc.mul_pow, ← map_pow, hp, map_one, one_mul, inv_pow, pow_right_comm, hp,
        one_pow, inv_one]
    have hwf : (u ^ (p-1)) w = w := by
      have hu : (u ^ (p-1)) (u x) = u ((u ^ (p-1)) x) :=
        congrArg (fun b : MulAut L => b x) ((Commute.refl u).pow_left (p-1)).eq
      unfold w
      rw [map_mul, hu, map_inv, map_pow, hf]
    have hwd : w ∈ D p u := by
      have hdu : u x ∈ D p u := by
        rw [← stable_D p u]
        exact ⟨x, hd, rfl⟩
      exact (D p u).mul_mem hdu ((D p u).inv_mem ((D p u).pow_mem hd _))
    obtain ⟨y, hy, hyx⟩ := hspan
    have hws : π w ∈ (⨆ b ∈ t, Z p v b).map S.subtype := by
      refine ⟨_, drop_weight v a t hy, ?_⟩
      change (v y).val * (y.val ^ A)⁻¹ = π (u x * (x ^ A)⁻¹)
      change y.val = π x at hyx
      rw [hv, hyx, map_mul, he, map_inv, map_pow]
    have hw := ih (fun b hb => hk b (Finset.mem_insert_of_mem hb)) hwz hwp hwf hwd hws
    unfold w at hw
    rw [map_mul, he, map_inv, map_pow, mul_inv_eq_one] at hw
    exact kill_scalar g u he a (hk a (Finset.mem_insert_self _ _)) hz hp hf hd hw

end CoreBound

#print axioms CoreBound.kill_span

#print axioms CoreBound.comm_weights

#print axioms CoreBound.lifted_derived_pow
#print axioms CoreBound.generated

#print axioms CoreBound.exists_large_fixed_center

#print axioms CoreBound.abelian_shrink

#print axioms CoreBound.center_index
#print axioms CoreBound.residual_centralizer
#print axioms sum_e_le
#print axioms card_D
#print axioms card_K

end Porc.Top
