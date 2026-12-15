import Porc.Realization
import Porc.TopBound

/-!
Counting the automorphisms of a marked group after splitting off central
lines. A reduced core has the property that every equivariant map to the
summand kills the image of every central equivariant map from the summand.
This gives a bijection with four independent choices of matrix blocks.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.SplitWeight
open Finset Endpoint ExactMass Cocycle
open scoped Classical

variable {G P : Type*} [Group G] [CommGroup P]

section Blocks

/-- The outgoing block of a marked homomorphism. -/
abbrev Outgoing (g : MulAut G) (h : MulAut P) :=
  {b : G →* P // ∀ x, b (g x) = h (b x)}

/-- The block from the central summand into the core must have central image. -/
abbrev Incoming (g : MulAut G) (h : MulAut P) :=
  {c : P →* G // (∀ y, c (h y) = g (c y)) ∧ ∀ y, c y ∈ Subgroup.center G}

abbrev Blocks (g : MulAut G) (h : MulAut P) :=
  (MarkedIso g g × MarkedIso h h) × (Outgoing g h × Incoming g h)

variable {g : MulAut G} {h : MulAut P}

/-- All composites from the summand to itself via the core are trivial. -/
def Reduced (g : MulAut G) (h : MulAut P) : Prop :=
  ∀ (b : Outgoing g h) (c : Incoming g h) (y : P), b.val (c.val y) = 1

private def join (v : Blocks g h) : G × P →* G × P where
  toFun xy := (v.1.1.val xy.1 * v.2.2.val xy.2, v.2.1.val xy.1 * v.1.2.val xy.2)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      have hc : Commute (v.1.1.val y.1) (v.2.2.val x.2) :=
        Subgroup.mem_center_iff.mp (v.2.2.property.2 x.2) _
      exact hc.mul_mul_mul_comm _ _
    · simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _

private theorem join_bijective [Finite G] [Finite P] (hr : Reduced g h)
    (v : Blocks g h) : Function.Bijective (join v) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨x,y⟩ he
  have h1 : v.1.1.val x * v.2.2.val y = 1 := congrArg Prod.fst he
  have h2 : v.2.1.val x * v.1.2.val y = 1 := congrArg Prod.snd he
  let b : Outgoing g h :=
    ⟨v.2.1.val.comp v.1.1.symm.val.toMonoidHom, fun z => by
      change v.2.1.val (v.1.1.symm.val (g z)) = h (v.2.1.val (v.1.1.symm.val z))
      rw [v.1.1.symm.property, v.2.1.property]⟩
  have hb : v.2.1.val x = 1 := by
    have e := congrArg b.val h1
    rw [map_mul, hr b v.2.2 y, mul_one, map_one] at e
    change v.2.1.val (v.1.1.val.symm (v.1.1.val x)) = 1 at e
    rwa [MulEquiv.symm_apply_apply] at e
  rw [hb, one_mul] at h2
  have hy := (map_eq_one_iff _ v.1.2.val.injective).mp h2
  rw [hy, map_one, mul_one] at h1
  exact Prod.ext ((map_eq_one_iff _ v.1.1.val.injective).mp h1) hy

private def assemble [Finite G] [Finite P] (hr : Reduced g h) (v : Blocks g h) :
    MarkedIso (MulEquiv.prodCongr g h) (MulEquiv.prodCongr g h) :=
  ⟨MulEquiv.ofBijective (join v) (join_bijective hr v), by
    rintro ⟨x,y⟩
    change (v.1.1.val (g x) * v.2.2.val (h y), v.2.1.val (g x) * v.1.2.val (h y)) =
      (g (v.1.1.val x * v.2.2.val y), h (v.2.1.val x * v.1.2.val y))
    rw [v.1.1.property, v.2.2.property.1, v.2.1.property, v.1.2.property, map_mul, map_mul]⟩

private abbrev Both (g : MulAut G) (h : MulAut P) :=
  MarkedIso (MulEquiv.prodCongr g h) (MulEquiv.prodCongr g h)

private def outBlock (u : Both g h) : Outgoing g h :=
  ⟨(MonoidHom.snd G P).comp (u.val.toMonoidHom.comp (MonoidHom.inl G P)), by
    intro x
    have he := congrArg Prod.snd (u.property (x,1))
    change (u.val (g x, h 1)).2 = h (u.val (x,1)).2 at he
    rw [map_one] at he
    exact he⟩

private def inBlock (u : Both g h) : Incoming g h :=
  ⟨(MonoidHom.fst G P).comp (u.val.toMonoidHom.comp (MonoidHom.inr G P)), by
    constructor
    · intro y
      have he := congrArg Prod.fst (u.property (1,y))
      change (u.val (g 1, h y)).1 = g (u.val (1,y)).1 at he
      rw [map_one] at he
      exact he
    · intro y
      apply Subgroup.mem_center_iff.mpr
      intro x
      obtain ⟨z,hz⟩ := u.val.surjective (x,1)
      have hc : z * (1,y) = (1,y) * z := Prod.ext (by simp) (mul_comm _ _)
      have he := congrArg u.val hc
      rw [map_mul, map_mul, hz] at he
      exact congrArg Prod.fst he⟩

private def fstBlock (u : Both g h) : G →* G :=
  (MonoidHom.fst G P).comp (u.val.toMonoidHom.comp (MonoidHom.inl G P))

private def sndBlock (u : Both g h) : P →* P :=
  (MonoidHom.snd G P).comp (u.val.toMonoidHom.comp (MonoidHom.inr G P))

private theorem decompose (u : Both g h) (x : G) (y : P) :
    u.val (x,y) =
      (fstBlock u x * (inBlock u).val y, (outBlock u).val x * sndBlock u y) := by
  have hxy : (x,y) = (x,1) * (1,y) := by simp
  rw [hxy, map_mul]
  rfl

private theorem fstBlock_bijective [Finite G] (hr : Reduced g h) (u : Both g h) :
    Function.Bijective (fstBlock u) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have e : u.symm.val (u.val (x,1)) = (x,1) := u.val.symm_apply_apply _
  rw [decompose u, hx, map_one, map_one, one_mul, mul_one, decompose u.symm,
    map_one, one_mul] at e
  have he : (inBlock u.symm).val ((outBlock u).val x) = x := congrArg Prod.fst e
  have hb : (outBlock u).val x = 1 :=
    (congrArg (outBlock u).val he).symm.trans (hr _ _ _)
  rw [hb, map_one] at he
  exact he.symm

private theorem sndBlock_bijective [Finite P] (hr : Reduced g h) (u : Both g h) :
    Function.Bijective (sndBlock u) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  have e : u.symm.val (u.val (1,y)) = (1,y) := u.val.symm_apply_apply _
  rw [decompose u, hy, map_one, map_one, one_mul, one_mul, decompose u.symm,
    hr (outBlock u.symm) (inBlock u) y, map_one, map_one, one_mul] at e
  exact (congrArg Prod.snd e).symm

private def extract [Finite G] [Finite P] (hr : Reduced g h) (u : Both g h) :
    Blocks g h :=
  ((⟨MulEquiv.ofBijective (fstBlock u) (fstBlock_bijective hr u), by
      intro x
      have he := congrArg Prod.fst (u.property (x,1))
      change (u.val (g x, h 1)).1 = g (u.val (x,1)).1 at he
      rw [map_one] at he
      exact he⟩,
    ⟨MulEquiv.ofBijective (sndBlock u) (sndBlock_bijective hr u), by
      intro y
      have he := congrArg Prod.snd (u.property (1,y))
      change (u.val (g 1, h y)).2 = h (u.val (1,y)).2 at he
      rw [map_one] at he
      exact he⟩),
    outBlock u, inBlock u)

/-- In a reduced product the two diagonal blocks are invertible, and the
four blocks can be chosen independently. -/
def blocksEquiv [Finite G] [Finite P] (hr : Reduced g h) :
    MarkedIso (MulEquiv.prodCongr g h) (MulEquiv.prodCongr g h) ≃ Blocks g h where
  toFun := extract hr
  invFun := assemble hr
  left_inv u := by
    refine Subtype.ext (MulEquiv.ext ?_)
    rintro ⟨x,y⟩
    exact (decompose u x y).symm
  right_inv v := by
    apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
    · apply MulEquiv.ext
      intro x
      change v.1.1.val x * v.2.2.val 1 = v.1.1.val x
      rw [map_one, mul_one]
    · apply MulEquiv.ext
      intro y
      change v.2.1.val 1 * v.1.2.val y = v.1.2.val y
      rw [map_one, one_mul]
    · apply MonoidHom.ext
      intro x
      change v.2.1.val x * v.1.2.val 1 = v.2.1.val x
      rw [map_one, mul_one]
    · apply MonoidHom.ext
      intro y
      change v.1.1.val 1 * v.2.2.val y = v.2.2.val y
      rw [map_one, one_mul]

end Blocks

#print axioms blocksEquiv

section Coordinates

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- An elementary group with the indicated coordinate weights. -/
abbrev Vector (p : ℕ) (ι : Type*) := Multiplicative (ι → ZMod p)

abbrev action (b : ι → (ZMod p)ˣ) : MulAut (Vector p ι) :=
  AddEquiv.toMultiplicative (diagonal b)

def z (p : ℕ) (g : MulAut G) (a : (ZMod p)ˣ) : ℕ :=
  Nat.log p (Nat.card (Top.Z p g a))

private theorem elementary_card (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V]
    [Finite V] [Module (ZMod p) V] :
    Nat.card V = p ^ Nat.log p (Nat.card V) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem card_Z [Finite G] (g : MulAut G) (a : (ZMod p)ˣ) :
    Nat.card (Top.Z p g a) = p ^ z p g a := by
  let _ : CommGroup (Top.Z p g a) :=
    { (inferInstance : Group (Top.Z p g a)) with mul_comm := Top.Z_comm g p a }
  let _ : Module (ZMod p) (Additive (Top.Z p g a)) :=
    AddCommGroup.zmodModule (fun x => show x.toMul ^ p = 1 from
      Subtype.ext ((Top.mem_Z p g a).mp x.toMul.property).2.1)
  exact elementary_card p (Additive (Top.Z p g a))

/-- Record the outgoing homomorphism as its individual scalar characters. -/
def outgoingEquiv (g : MulAut G) (b : ι → (ZMod p)ˣ) :
    Outgoing g (action b) ≃ (∀ i, {χ // Top.IsChar p g (b i) χ}) where
  toFun v i := ⟨fun x => (v.val x).toAdd i,
    fun x y => congrFun (congrArg Multiplicative.toAdd (map_mul v.val x y)) i,
    fun x => congrFun (congrArg Multiplicative.toAdd (v.property x)) i⟩
  invFun χ :=
    ⟨{ toFun := fun x => .ofAdd fun i => (χ i).val x
       map_one' := congrArg Multiplicative.ofAdd (funext fun i => (χ i).property.one)
       map_mul' := fun x y => congrArg Multiplicative.ofAdd
         (funext fun i => (χ i).property.mul x y) },
      fun x => congrArg Multiplicative.ofAdd (funext fun i => (χ i).property.scalar x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def generator (p : ℕ) (i : ι) : Vector p ι := .ofAdd (Pi.single i 1)

private theorem action_generator (b : ι → (ZMod p)ˣ) (i : ι) :
    action b (generator p i) = generator p i ^ (b i : ZMod p).val := by
  change Multiplicative.ofAdd (diagonal b (Pi.single i 1)) =
    (Multiplicative.ofAdd (Pi.single i 1 : ι → ZMod p)) ^ _
  rw [← ofAdd_nsmul]
  apply congrArg Multiplicative.ofAdd
  funext j
  by_cases hj : j = i
  · subst j
    simp [nsmul_eq_mul]
  · simp [Pi.single_eq_of_ne hj]

private theorem generator_pow (p : ℕ) [Fact p.Prime] (i : ι) :
    generator p i ^ p = 1 := by
  rw [generator, ← ofAdd_nsmul]
  apply congrArg Multiplicative.ofAdd
  funext j
  simp [nsmul_eq_mul]

variable [Fintype ι]

private theorem generated (S : Subgroup (Vector p ι)) (hs : ∀ i, generator p i ∈ S)
    (v : Vector p ι) : v ∈ S := by
  have hv : v = ∏ i, generator p i ^ (v.toAdd i).val := by
    change Multiplicative.ofAdd (v.toAdd) = _
    conv_lhs => rw [pi_eq_sum_univ' v.toAdd, ofAdd_sum]
    apply prod_congr rfl
    intro i _
    rw [generator, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (R := ZMod p),
      ZMod.natCast_zmod_val]
  rw [hv]
  exact S.prod_mem fun i _ => S.pow_mem (hs i) _

private theorem eq_generators (f t : Vector p ι →* G)
    (he : ∀ i, f (generator p i) = t (generator p i)) : f = t :=
  MonoidHom.ext fun v => generated (f.eqLocus t) he v

variable {g : MulAut G} {b : ι → (ZMod p)ˣ}

private def column (c : Incoming g (action b)) (i : ι) : Top.Z p g (b i) :=
  ⟨c.val (generator p i), (Top.mem_Z p g (b i)).mpr ⟨c.property.2 _, by
    rw [← map_pow, generator_pow, map_one], by
    rw [← c.property.1, action_generator, map_pow]⟩⟩

private theorem pow_mod_p {x : G} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  by_cases he : x = 1
  · simp [he]
  rw [← pow_mod_orderOf x n, orderOf_eq_prime hx he]

local instance centerCommGroup : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }

private def intoCenter (u : ∀ i, Top.Z p g (b i)) : Vector p ι →* Subgroup.center G where
  toFun v := ∏ i, (⟨(u i).val, Top.Z_le_center p g (b i) (u i).property⟩ :
    Subgroup.center G) ^ (v.toAdd i).val
  map_one' := by simp
  map_mul' x y := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hp : (⟨(u i).val, Top.Z_le_center p g (b i) (u i).property⟩ :
        Subgroup.center G) ^ p = 1 :=
      Subtype.ext ((Top.mem_Z p g (b i)).mp (u i).property).2.1
    rw [toAdd_mul, Pi.add_apply, ZMod.val_add, pow_mod_p hp, pow_add]

private theorem intoCenter_generator (u : ∀ i, Top.Z p g (b i)) (i : ι) :
    (intoCenter u (generator p i)).val = (u i).val := by
  let _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  unfold intoCenter
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, generator, toAdd_ofAdd]
  rw [Fintype.prod_eq_single i]
  · simp [ZMod.val_one]
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private def ofColumns (u : ∀ i, Top.Z p g (b i)) : Incoming g (action b) := by
  let f := (Subgroup.center G).subtype.comp (intoCenter u)
  have hf (i : ι) : f (generator p i) = (u i).val := intoCenter_generator u i
  have he : f.comp (action b).toMonoidHom = g.toMonoidHom.comp f := by
    apply eq_generators
    intro i
    change f (action b (generator p i)) = g (f (generator p i))
    rw [action_generator, map_pow, hf, ((Top.mem_Z p g (b i)).mp (u i).property).2.2]
  exact ⟨f, fun v => DFunLike.congr_fun he v, fun v => (intoCenter u v).property⟩

/-- Images of the coordinate vectors in the corresponding central weight
subgroups are a complete and independent set of choices. -/
def incomingEquiv (g : MulAut G) (b : ι → (ZMod p)ˣ) :
    Incoming g (action b) ≃ (∀ i, Top.Z p g (b i)) where
  toFun := column
  invFun := ofColumns
  left_inv c := Subtype.ext (eq_generators _ _ fun i => intoCenter_generator (column c) i)
  right_inv u := funext fun i => Subtype.ext (intoCenter_generator u i)

theorem reduced_of_Z_le_K (hr : ∀ i, Top.Z p g (b i) ≤ Top.K p g (b i)) :
    Reduced g (action b) := by
  intro f c y
  apply generated (f.val.comp c.val).ker _ y
  intro i
  change f.val (c.val (generator p i)) = 1
  apply Multiplicative.toAdd.injective
  funext j
  have hk : (column c i).val ∈ Top.K p g (b j) := by
    by_cases h : b i = b j
    · rw [← h]
      exact hr i (column c i).property
    · exact Top.Z_le_K_of_ne h (column c i).property
  exact ((outgoingEquiv g b f j).property.zero_of_mem_K hk)

end Coordinates

#print axioms incomingEquiv
#print axioms outgoingEquiv
#print axioms reduced_of_Z_le_K

section Counts

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] {w : Ω → (ZMod p)ˣ}

def kernelMarkedIso {A : Type*} [AddCommGroup A] (a : AddAut A) :
    KernelAut a ≃ MarkedIso (AddEquiv.toMultiplicative a) (AddEquiv.toMultiplicative a) where
  toFun u := ⟨AddEquiv.toMultiplicative u.val.toAdd, fun v =>
    congrArg Multiplicative.ofAdd (comm_kernel u v.toAdd)⟩
  invFun v := ⟨.ofAdd (AddEquiv.toMultiplicative.symm v.val),
    Subgroup.mem_centralizer_singleton_iff.mpr (Multiplicative.toAdd.injective
      (AddEquiv.ext fun x => congrArg Multiplicative.toAdd (v.property (.ofAdd x))))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Model action on a reduced core together with the specified weight blocks. -/
abbrev product (g : MulAut G) (w : Ω → (ZMod p)ˣ) (m : Ω → ℕ) :=
  MulEquiv.prodCongr g (action (blockWeights w m))

private abbrev Chars (g : MulAut G) (w : Ω → (ZMod p)ˣ) (i : Ω) :=
  {χ // Top.IsChar p g (w i) χ}

def autEquiv (g : MulAut G) [Finite G] (hw : Function.Injective w) (m : Ω → ℕ)
    (hr : ∀ i, Top.Z p g (w i) ≤ Top.K p g (w i)) :
    QuotientAut (product g w m) ≃
      Endpoints (ZMod p) (QuotientAut g) m ×
      (Shears (Chars g w) m × Shears (fun i => ↥(Top.Z p g (w i))) m) :=
  (autEquivMarkedIso _).trans <|
    (blocksEquiv (reduced_of_Z_le_K (b := blockWeights w m) (fun i => hr i.1))).trans <|
      Equiv.prodCongr
        (Equiv.prodCongr (autEquivMarkedIso g).symm
          ((kernelMarkedIso _).symm.trans (kernelAutEquiv hw m).toEquiv))
        (Equiv.prodCongr
          ((outgoingEquiv _ _).trans (Equiv.piCurry fun i (_ : Fin (m i)) => Chars g w i))
          ((incomingEquiv _ _).trans
            (Equiv.piCurry fun i (_ : Fin (m i)) => ↥(Top.Z p g (w i)))))

theorem aut_card (g : MulAut G) [Finite G] (hw : Function.Injective w) (m : Ω → ℕ)
    (hr : ∀ i, Top.Z p g (w i) ≤ Top.K p g (w i)) :
    (Nat.card (QuotientAut (product g w m)) : ℚ) =
      (Nat.card (QuotientAut g) : ℚ) *
        ∏ i, Gaussian.G p (m i) * (p : ℚ) ^ (m i * (Top.e p g (w i) + z p g (w i))) := by
  have he (i : Ω) : Nat.card (Chars g w i) = Fintype.card (ZMod p) ^ Top.e p g (w i) := by
    rw [ZMod.card]
    exact Top.card_char _ _ _
  have hz (i : Ω) : Nat.card (Top.Z p g (w i)) = Fintype.card (ZMod p) ^ z p g (w i) := by
    rw [ZMod.card, card_Z]
  rw [Nat.card_congr (autEquiv g hw m hr), Nat.card_prod, Nat.cast_mul,
    endpoints_card, Nat.card_prod, Nat.cast_mul,
    shears_card (ZMod p) (Chars g w) m (fun i => Top.e p g (w i)) he,
    shears_card (ZMod p) (fun i => ↥(Top.Z p g (w i))) m (fun i => z p g (w i)) hz,
    ZMod.card, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [Nat.mul_add, pow_add]

/-- The split central line formula, valid simultaneously at all selected weights. -/
theorem weight (g : MulAut G) [Finite G] (hw : Function.Injective w) (m : Ω → ℕ)
    (hr : ∀ i, Top.Z p g (w i) ≤ Top.K p g (w i)) :
    (1 : ℚ) / Nat.card (QuotientAut (product g w m)) =
      ((1 : ℚ) / Nat.card (QuotientAut g)) *
      ∏ i, (p : ℚ) ^ (-((m i : ℤ) * ((Top.e p g (w i) : ℤ) + z p g (w i)))) /
        Gaussian.G p (m i) := by
  rw [aut_card g hw m hr, one_div, one_div, mul_inv, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [zpow_neg, ← Nat.cast_add, ← Nat.cast_mul, zpow_natCast, div_eq_mul_inv, mul_inv, mul_comm]

end Counts

#print axioms autEquiv
#print axioms aut_card
#print axioms weight

section Transport

variable {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]

theorem aut_card_congr {g : MulAut G} {h : MulAut H} (u : MarkedIso g h) :
    Nat.card (QuotientAut g) = Nat.card (QuotientAut h) :=
  Nat.card_congr ((autEquivMarkedIso g).trans (u.conj.trans (autEquivMarkedIso h).symm))

def prodIso {B C : Type*} [Group B] [Group C]
    {g : MulAut G} {h : MulAut H} {b : MulAut B} {c : MulAut C}
    (u : MarkedIso g h) (v : MarkedIso b c) :
    MarkedIso (MulEquiv.prodCongr g b) (MulEquiv.prodCongr h c) :=
  ⟨MulEquiv.prodCongr u.val v.val, fun x => Prod.ext (u.property x.1) (v.property x.2)⟩

def reindex {ι κ : Type*} {b : ι → (ZMod p)ˣ} {b' : κ → (ZMod p)ˣ}
    (d : ι ≃ κ) (hd : ∀ i, b' (d i) = b i) : MarkedIso (action b) (action b') :=
  ⟨{ toFun := fun v => .ofAdd (fun j => v.toAdd (d.symm j))
     invFun := fun w => .ofAdd (fun i => w.toAdd (d i))
     left_inv := fun v => congrArg Multiplicative.ofAdd (funext fun i => by
       change v.toAdd (d.symm (d i)) = v.toAdd i
       rw [d.symm_apply_apply])
     right_inv := fun w => congrArg Multiplicative.ofAdd (funext fun j => by
       change w.toAdd (d (d.symm j)) = w.toAdd j
       rw [d.apply_symm_apply])
     map_mul' := fun _ _ => rfl },
   fun v => by
    apply Multiplicative.toAdd.injective
    funext j
    change (b (d.symm j) : ZMod p) * v.toAdd (d.symm j) =
      (b' j : ZMod p) * v.toAdd (d.symm j)
    rw [← hd, d.apply_symm_apply]⟩

/-- The scalar case with coordinates indexed by Fin s. -/
theorem weight_single (g : MulAut G) [Finite G] (a : (ZMod p)ˣ) (s : ℕ)
    (hr : Top.Z p g a ≤ Top.K p g a) :
    (1 : ℚ) / Nat.card (QuotientAut (MulEquiv.prodCongr g (action (fun _ : Fin s => a)))) =
      ((1 : ℚ) / Nat.card (QuotientAut g)) *
        ((p : ℚ) ^ (-((s : ℤ) * ((Top.e p g a : ℤ) + z p g a))) / Gaussian.G p s) := by
  let w : Unit → (ZMod p)ˣ := fun _ => a
  let m : Unit → ℕ := fun _ => s
  have hw : Function.Injective w := fun _ _ _ => Subsingleton.elim _ _
  let d : Fin s ≃ (Σ i, Fin (m i)) :=
    ⟨fun j => ⟨(),j⟩, fun i => i.2, fun _ => rfl, fun _ => rfl⟩
  let u : MarkedIso (action (fun _ : Fin s => a)) (action (blockWeights w m)) :=
    reindex d fun _ => rfl
  let e : MarkedIso g g := ⟨MulEquiv.refl G, fun _ => rfl⟩
  rw [aut_card_congr (prodIso e u)]
  simpa only [w, m, Fintype.prod_unique] using weight g hw m (fun _ => hr)

theorem label_weight_single (g : MulAut G) [Finite G] (a : (ZMod p)ˣ) (s : ℕ)
    (hr : Top.Z p g a ≤ Top.K p g a) {n : ℕ} {o : GroupHistogram.Object n p}
    (e : OnLabel (MulEquiv.prodCongr g (action (fun _ : Fin s => a))) o.out) :
    GroupHistogram.weight n p o =
      ((1 : ℚ) / Nat.card (QuotientAut g)) *
        ((p : ℚ) ^ (-((s : ℤ) * ((Top.e p g a : ℤ) + z p g a))) / Gaussian.G p s) := by
  rw [GroupHistogram.weight, ← Nat.card_congr (markedAutEquiv e), weight_single g a s hr]

end Transport

#print axioms weight_single
#print axioms label_weight_single

section CentralSplitting

variable {p : ℕ} [Fact p.Prime]

private def linearCoordinates (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {n : ℕ} (h : Nat.card V = p ^ n) : V ≃+ (Fin n → ZMod p) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  have hdim : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt h
  exact (LinearEquiv.ofFinrankEq _ _ hdim).toAddEquiv

/-- Arbitrary coordinates on a single weight quotient. -/
def quotientCoordinates (g : MulAut G) [Finite G] (a : (ZMod p)ˣ) :
    (G ⧸ Top.K p g a) ≃* Vector p (Fin (Top.e p g a)) := by
  let _ := Top.quotientCommGroup p g a
  let _ : Module (ZMod p) (Additive (G ⧸ Top.K p g a)) :=
    AddCommGroup.zmodModule (fun x => Top.quotient_pow p g a x.toMul)
  exact AddEquiv.toMultiplicativeRight
    (linearCoordinates (p := p) (Additive (G ⧸ Top.K p g a)) (Top.card_quotient_K p g a))

variable {Ω : Type*} {w : Ω → (ZMod p)ˣ}

/-- A marked group separated by a family of split coordinates is itself
the standard diagonal model, with multiplicities given by its split top. -/
def coordinates (g : MulAut G) [Finite G] (hw : Function.Injective w)
    (hs : ∀ x : G, (∀ i, x ∈ Top.K p g (w i)) → x = 1) :
    MarkedIso g (action (blockWeights w (fun i => Top.e p g (w i)))) := by
  let m (i : Ω) := Top.e p g (w i)
  let q (i : Ω) := QuotientGroup.mk' (Top.K p g (w i))
  let f (i : Ω) := quotientCoordinates g (w i)
  let F : G →* Vector p (Σ i, Fin (m i)) :=
    { toFun := fun x => .ofAdd (fun j => (f j.1 (q j.1 x)).toAdd j.2)
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext j
        change (f j.1 (q j.1 1)).toAdd j.2 = 0
        rw [map_one, map_one]
        rfl
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext j
        change (f j.1 (q j.1 (x * y))).toAdd j.2 =
          (f j.1 (q j.1 x)).toAdd j.2 + (f j.1 (q j.1 y)).toAdd j.2
        rw [map_mul, map_mul]
        rfl }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    apply hs x
    intro i
    apply (QuotientGroup.eq_one_iff _).mp
    apply (map_eq_one_iff _ (f i).injective).mp
    apply Multiplicative.toAdd.injective
    exact funext fun t => congrFun (congrArg Multiplicative.toAdd hx) ⟨i,t⟩
  have hu : Function.Surjective F := by
    intro y
    let v (i : Ω) : Vector p (Fin (m i)) := .ofAdd fun t => y.toAdd ⟨i,t⟩
    choose r hr using fun i => QuotientGroup.mk'_surjective (Top.K p g (w i))
      ((f i).symm (v i))
    let t := Function.extend w r (fun _ => 1)
    obtain ⟨x, hx⟩ := Top.splitProjection_surjective (p := p) (g := g)
      (fun a => QuotientGroup.mk' (Top.K p g a) (t a))
    refine ⟨x, Multiplicative.toAdd.injective (funext ?_)⟩
    rintro ⟨i,j⟩
    have he : q i x = QuotientGroup.mk' (Top.K p g (w i)) (t (w i)) := congrFun hx (w i)
    rw [show t (w i) = r i from hw.extend_apply _ _ i, hr] at he
    change (f i (q i x)).toAdd j = _
    rw [he, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨MulEquiv.ofBijective F ⟨hi, hu⟩, fun x => ?_⟩
  apply Multiplicative.toAdd.injective
  funext j
  change (f j.1 (q j.1 (g x))).toAdd j.2 =
    (w j.1 : ZMod p) * (f j.1 (q j.1 x)).toAdd j.2
  have hq : q j.1 (g x) = q j.1 x ^ (w j.1 : ZMod p).val :=
    Top.quotient_scalar p g (w j.1) x
  rw [hq, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]

variable {g : MulAut G} {s : Finset (ZMod p)ˣ} [Finite G]

/-- Standard coordinates on the entire summand of a central splitting. -/
def summandIso (R : Top.CentralSplit p g s) (hw : Function.Injective w)
    (hs : ∀ a, a ∈ s ↔ a ∈ Set.range w) :
    MarkedIso R.summandAut
      (action (blockWeights w (fun i => Top.e p R.summandAut (w i)))) := by
  apply coordinates R.summandAut hw
  intro x hx
  have hk : x.val ∈ R.core := by
    apply R.le_core
    intro a ha
    obtain ⟨i,rfl⟩ := (hs a).mp ha
    exact Top.map_K_le p (w i) (g := R.summandAut) (g' := g) (f := R.summand.subtype)
      R.summandAut_apply ⟨x,hx i,rfl⟩
  exact Subtype.ext ((R.summand_mem.mp x.property).symm.trans (R.core_mem.mp hk))

/-- Equivariant decomposition of the original group into the selected core
and a diagonal module. -/
def splitIso (R : Top.CentralSplit p g s) (hw : Function.Injective w)
    (hs : ∀ a, a ∈ s ↔ a ∈ Set.range w) :
    MarkedIso (product R.coreAut w (fun i => Top.e p R.summandAut (w i))) g :=
  let r : MarkedIso R.coreAut R.coreAut := ⟨MulEquiv.refl _, fun _ => rfl⟩
  (prodIso r (summandIso R hw hs).symm).trans ⟨R.productEquiv, R.productEquiv_eqv⟩

/-- The weight identity on an arbitrary marked group and its actual core. -/
theorem split_weight [Fintype Ω] (R : Top.CentralSplit p g s) (hw : Function.Injective w)
    (hs : ∀ a, a ∈ s ↔ a ∈ Set.range w) :
    (1 : ℚ) / Nat.card (QuotientAut g) =
      ((1 : ℚ) / Nat.card (QuotientAut R.coreAut)) *
      ∏ i, (p : ℚ) ^ (-((Top.e p R.summandAut (w i) : ℤ) *
        ((Top.e p R.coreAut (w i) : ℤ) + z p R.coreAut (w i)))) /
        Gaussian.G p (Top.e p R.summandAut (w i)) := by
  rw [← aut_card_congr (splitIso R hw hs)]
  exact weight R.coreAut hw _ fun i => R.core_reduced (w i) ((hs _).mpr ⟨i,rfl⟩)

end CentralSplitting

#print axioms coordinates
#print axioms splitIso
#print axioms split_weight

end Porc.SplitWeight
