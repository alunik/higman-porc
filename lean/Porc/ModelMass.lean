import Porc.Surjections
import Porc.Measurement

/-!
Transfer the mass of the explicit marked models to the actual isomorphism
classes of finite groups with automorphism used in the measurement.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Surjections

open Filter GroupCount GroupHistogram Weights
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- An equivariant isomorphism from the explicit model to a labelled group
with distinguished automorphism. -/
abbrev Realization {X : Type*} (L : Labels (ZMod p)) (s : Tested (ZMod p)) (z : FixedPairs X) :=
  {e : @MulEquiv (Model (maps s)) X inferInstance z.val.2.toMul //
    ∀ a, e (marked L s a) = z.val.1 (e a)}

/-- Each item carries its full ordered label table. In particular the
condition is imposed on the given table, with its base slot normalized. -/
def realizes (z : Measurement.Item p) : Prop :=
  ∃ L : Labels (ZMod p), z.labels = L.val ∧
    ∃ s : Tested (ZMod p), Nonempty (Realization L s z.obj.out)

/-- The classification needed at the single order contributing to the
measurement. The quantifier ranges over all sufficiently large primes. -/
def Classification : Prop :=
  ∃ B : ℕ, ∀ p ≥ B, ∀ [Fact p.Prime], ∀ z : Measurement.Item p, z.r.val = 45 →
    ((Measurement.chooseTop z ∧ ExactTable z.labels ∧ Measurement.tests (Measurement.vector p z)) ↔
      realizes z)

def objectMass (p : ℕ) : ℚ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite (Measurement.Item p)
    ∑ z ∈ Finset.univ.filter (realizes (p := p)), Measurement.wt p z 45
  else 0

section Intertwining

variable {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
  {a : A → A} {b : B → B} {c : C → C} {d : D → D}

abbrev Intertwiner {A B : Type*} [Group A] [Group B] (a : A → A) (b : B → B) :=
  {e : A ≃* B // ∀ x, e (a x) = b (e x)}

def intertwinerTrans (e : Intertwiner a b) (f : Intertwiner b c) : Intertwiner a c :=
  ⟨e.val.trans f.val, fun x => by
    change f.val (e.val (a x)) = c (f.val (e.val x))
    rw [e.property, f.property]⟩

def intertwinerSymm (e : Intertwiner a b) : Intertwiner b a :=
  ⟨e.val.symm, fun y => e.val.injective (by
    rw [MulEquiv.apply_symm_apply, e.property, MulEquiv.apply_symm_apply])⟩

/-- Conjugate an equivariant map by independent changes of the two carriers. -/
def intertwinerCongr (e : Intertwiner a c) (f : Intertwiner b d) :
    Intertwiner a b ≃ Intertwiner c d where
  toFun g := intertwinerTrans (intertwinerTrans (intertwinerSymm e) g) f
  invFun h := intertwinerTrans (intertwinerTrans e h) (intertwinerSymm f)
  left_inv g := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    change f.val.symm (f.val (g.val (e.val.symm (e.val x)))) = _
    rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv h := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    change f.val (f.val.symm (h.val (e.val (e.val.symm x)))) = _
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Intertwining

section Pairs
variable {X : Type*}

abbrev OnPair (z z' : FixedPairs X) :=
  @Intertwiner X X z.val.2 z'.val.2 z.val.1 z'.val.1

def onPairEquiv (z z' : FixedPairs X) : OnPair z z' ≃ PairIso z z' :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun _ =>
    ⟨fun h => Equiv.ext h, fun h x => DFunLike.congr_fun h x⟩)

variable {L : Labels (ZMod p)} {s t : Tested (ZMod p)} {z z' : FixedPairs X}

/-- This identifies the stabilizer used in the model computation with
the actual equivariant automorphisms in the group count. -/
def pairEquiv (e : Realization L s z) (f : Realization L t z') :
    MarkedIso L s t ≃ PairIso z z' :=
  (@intertwinerCongr (Model (maps s)) (Model (maps t)) X X _ _ z.val.2 z'.val.2
    (marked L s) (marked L t) z.val.1 z'.val.1 e f).trans (onPairEquiv z z')

theorem realizes_out (e : Realization L s z) :
    Nonempty (Realization L s (Quotient.mk
      (MulAction.orbitRel (Equiv.Perm X) (FixedPairs X)) z).out) := by
  let o : PairClasses X := Quotient.mk _ z
  obtain ⟨f⟩ := (pair_orbit_iff o.out z).mp (Quotient.exact (Quotient.out_eq o))
  exact ⟨@intertwinerTrans (Model (maps s)) X X _ z.val.2 o.out.val.2
    (marked L s) z.val.1 o.out.val.1 e ((onPairEquiv z o.out).symm f)⟩

end Pairs

theorem exists_realization (L : Labels (ZMod p)) (s : Tested (ZMod p)) :
    ∃ o : Object 78 p, Nonempty (Realization L s o.out) := by
  let G : Group (Model (maps s)) := inferInstance
  let e : Model (maps s) ≃ Fin (p ^ 78) := Finite.equivFinOfCardEq (by
    rw [model_card, Nat.card_zmod])
  let H := transport e G
  let E := transportIso e G
  let σ := composeIso H G H (inverseIso G H E) (composeIso G G H (marked L s) E)
  let z : FixedPairs (Fin (p ^ 78)) := ⟨(underlying H H σ, H), relabel_of_iso H H σ⟩
  have r : Realization L s z := ⟨E, by
    intro x
    change e (marked L s x) = e (marked L s (e.symm (e x)))
    rw [Equiv.symm_apply_apply]⟩
  exact ⟨Quotient.mk _ z, realizes_out r⟩

def objectOf (L : Labels (ZMod p)) (s : Tested (ZMod p)) : Object 78 p :=
  (exists_realization L s).choose

def objectOfRealization (L : Labels (ZMod p)) (s : Tested (ZMod p)) :
    Realization L s (objectOf L s).out :=
  Classical.choice (exists_realization L s).choose_spec

theorem realization_ext {L : Labels (ZMod p)} {s t : Tested (ZMod p)}
    {o o' : Object 78 p} (e : Realization L s o.out) (f : Realization L t o'.out) :
    (Quotient.mk _ s : Classes (ZMod p)) = Quotient.mk _ t ↔ o = o' := by
  have h := (orbit_iff_iso L t s).trans
    ((pairEquiv f e).nonempty_congr.trans (pair_orbit_iff o.out o'.out).symm)
  rw [← Quotient.eq, ← Quotient.eq, Quotient.out_eq, Quotient.out_eq] at h
  exact h

/-- The group order alone forces the residual length in every realization. -/
theorem realizes_length {z : Measurement.Item p} (h : realizes z) : z.r.val = 45 := by
  obtain ⟨L, _, s, ⟨e⟩⟩ := h
  have he : Nat.card (Model (maps s)) = Nat.card (Fin (p ^ (z.r.val + 33))) :=
    Nat.card_congr (@MulEquiv.toEquiv _ _ _ z.obj.out.val.2.toMul e.val)
  rw [model_card, Nat.card_zmod, Nat.card_fin] at he
  have := Nat.pow_right_injective (Fact.out : p.Prime).one_lt he
  omega

abbrev ModelIndex (p : ℕ) [Fact p.Prime] := Labels (ZMod p) × Classes (ZMod p)

def itemOf (x : ModelIndex p) : Measurement.Item p :=
  ⟨45, objectOf x.1 x.2.out, x.1.val⟩

theorem itemOf_realizes (x : ModelIndex p) : realizes (itemOf x) :=
  ⟨x.1, rfl, x.2.out, ⟨objectOfRealization x.1 x.2.out⟩⟩

theorem itemOf_injective : Function.Injective (itemOf (p := p)) := by
  rintro ⟨L,c⟩ ⟨M,d⟩ h
  have hLM : L = M := Subtype.ext (congrArg Measurement.Item.labels h)
  subst M
  have he : objectOf L c.out = objectOf L d.out := by
    simpa [itemOf] using h
  have hcd := (realization_ext (objectOfRealization L c.out) (objectOfRealization L d.out)).mpr he
  rw [Quotient.out_eq, Quotient.out_eq] at hcd
  exact congrArg (Prod.mk L) hcd

theorem itemOf_surjective (z : Measurement.Item p) (h : realizes z) :
    ∃ x : ModelIndex p, itemOf x = z := by
  obtain ⟨r,o,l⟩ := z
  have hr : r = 45 := Fin.ext (realizes_length h)
  subst r
  obtain ⟨L,hl,s,⟨e⟩⟩ := h
  change l = L.val at hl
  subst l
  let c : Classes (ZMod p) := Quotient.mk _ s
  have ho : objectOf L c.out = o :=
    (realization_ext (objectOfRealization L c.out) e).mp (Quotient.out_eq c)
  exact ⟨(L,c), congrArg (fun o => Measurement.Item.mk 45 o L.val) ho⟩

theorem itemOf_weight (x : ModelIndex p) :
    Measurement.wt p (itemOf x) 45 =
      (1 : ℚ) / Nat.card (MarkedIso x.1 x.2.out x.2.out) := by
  let e := objectOfRealization x.1 x.2.out
  rw [Nat.card_congr (pairEquiv e e)]
  change (if (45 : Fin 46).val = 45 then weight 78 p (objectOf x.1 x.2.out) else 0) = _
  rw [ite_eq_left (show (45 : Fin 46).val = 45 from rfl)]
  rfl

theorem objectMass_eq (p : ℕ) : objectMass p = modelMass p := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    let _ := Fintype.ofFinite (Measurement.Item p)
    let _ := Fintype.ofFinite (Labels (ZMod p))
    let _ := Fintype.ofFinite (Classes (ZMod p))
    unfold objectMass modelMass
    rw [dite_eq_left hp, dite_eq_left hp]
    change (∑ z ∈ Finset.univ.filter (realizes (p := p)), Measurement.wt p z 45) =
      ∑ L : Labels (ZMod p), ∑ c : Classes (ZMod p),
        (1 : ℚ) / Nat.card (MarkedIso L c.out c.out)
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun x _ => itemOf x) ?_ ?_ ?_ ?_
    · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, itemOf_realizes x⟩
    · exact fun _ _ _ _ h => itemOf_injective h
    · intro z hz
      obtain ⟨x,hx⟩ := itemOf_surjective z (Finset.mem_filter.mp hz).2
      exact ⟨x, Finset.mem_univ _, hx⟩
    · exact fun x _ => (itemOf_weight x).symm
  · simp [objectMass, modelMass, hp]

theorem objectMass_obstruction : ¬ Admissible objectMass := by
  rw [show objectMass = modelMass from funext objectMass_eq]
  exact modelMass_obstruction

theorem mass_eq_of_classification (h : ∀ z : Measurement.Item p, z.r.val = 45 →
    ((Measurement.chooseTop z ∧ ExactTable z.labels ∧ Measurement.tests (Measurement.vector p z)) ↔
      realizes z)) : Measurement.mass p = objectMass p := by
  let _ := Fintype.ofFinite (Measurement.Item p)
  rw [Measurement.mass, Measurement.items, objectMass, dite_eq_left (Fact.out : p.Prime),
    dite_eq_left (Fact.out : p.Prime)]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro z _
  by_cases hz : z.r.val = 45
  · rw [← h z hz]
    by_cases ht : Measurement.chooseTop z <;> simp [ht]
  · simp [Measurement.wt, hz]

theorem mass_obstruction (h : Classification) : ¬ Admissible Measurement.mass := by
  intro ha
  obtain ⟨B,hB⟩ := h
  apply objectMass_obstruction
  apply ha.congr
  refine eventually_iff.mpr ⟨1,Nat.zero_lt_one,B,?_⟩
  intro p hp hprime _
  have : Fact p.Prime := ⟨hprime⟩
  exact mass_eq_of_classification (hB p hp)

#print axioms Porc.Surjections.realization_ext
#print axioms Porc.Surjections.itemOf_weight
#print axioms Porc.Surjections.objectMass_eq
#print axioms Porc.Surjections.objectMass_obstruction
#print axioms Porc.Surjections.mass_obstruction


section ModelTop

open Measurement (Item I chooseTop)

/-- Transport shifted multiplicity through the actual equivariant isomorphism. -/
theorem realization_multiplicity {z : Item p} {L : Labels (ZMod p)} {s : Tested (ZMod p)}
    (e : Realization L s z.obj.out) (a : (ZMod p)ˣ) :
    multiplicity _ p z.obj a = shifted p (marked L s) a :=
  (@shifted_of_equiv _ _ _ z.obj.out.val.2 p _ (marked L s) (automorphism z.obj.out)
    e.val e.property a).symm

theorem slot_card {i : I} (hx : i ≠ Measurement.x) (hy : ∀ j, i ≠ Measurement.y j) :
    i.val.card ≤ 1 ↔ i = base := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos i.val.card with h0 | h1
    · exact Subtype.ext (Multiset.card_eq_zero.mp h0)
    obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (le_antisymm h h1)
    cases a with
    | none => exact (hx (Subtype.ext ha)).elim
    | some j => exact (hy j (Subtype.ext ha)).elim
  · rintro rfl
    simp [base]

theorem model_shifted_slot (L : Labels (ZMod p)) (s : Tested (ZMod p)) (i : I) :
    shifted p (marked L s) (L.val i) = Measurement.mult i := by
  have h1 : L.val i = 1 ↔ i = base := by
    exact ⟨fun h => L.property.1.injective (h.trans L.property.2.symm),
      fun h => (congrArg L.val h).trans L.property.2⟩
  rw [shifted, Measurement.mult, marked]
  simp only [h1]
  by_cases hx : i = Measurement.x
  · subst i
    have he : Top.e p (Model.diag (maps s) (xWeight L) (yWeight L)) (L.val Measurement.x) =
        Module.finrank (ZMod p) (Incidence.V3 (ZMod p)) :=
      Model.e_x (maps s) (xWeight L) (yWeight L) (separated L) (maps_surjective s)
    rw [he, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simp [Measurement.x, letter, base, Subtype.ext_iff]
  rw [ite_eq_right hx]
  by_cases hy : ∃ j, i = Measurement.y j
  · obtain ⟨j,rfl⟩ := hy
    have he : Top.e p (Model.diag (maps s) (xWeight L) (yWeight L)) (L.val (Measurement.y j)) = 1 :=
      Model.e_y (maps s) (xWeight L) (yWeight L) (separated L) (maps_surjective s) j
    rw [he]
    simp [Measurement.y, letter, base, Subtype.ext_iff]
  have hy' : ∀ j, i ≠ Measurement.y j := not_exists.mp hy
  have he := Model.e_other (maps s) (xWeight L) (yWeight L) (maps_surjective s) (L.val i)
    (L.property.1.injective.ne hx) (fun j => L.property.1.injective.ne (hy' j))
  rw [he, zero_add]
  simp only [slot_card hx hy']

theorem model_shifted_outside (L : Labels (ZMod p)) (s : Tested (ZMod p)) (a : (ZMod p)ˣ)
    (ha : a ∉ Set.range L.val) : shifted p (marked L s) a = 0 := by
  have hx : a ≠ xWeight L := fun he => ha ⟨Measurement.x, he.symm⟩
  have hy : ∀ j, a ≠ yWeight L j := fun j he => ha ⟨Measurement.y j, he.symm⟩
  have h1 : a ≠ 1 := fun he => ha ⟨base, L.property.2.trans he.symm⟩
  rw [shifted, marked, Model.e_other _ _ _ (maps_surjective s) a hx hy, ite_eq_right h1, add_zero]

theorem realizes_chooseTop {z : Item p} (h : realizes z) : chooseTop z := by
  obtain ⟨L,hl,s,⟨e⟩⟩ := h
  unfold chooseTop
  rw [hl]
  refine ⟨L.property.1.injective, ?_, ?_⟩
  · intro i
    exact (realization_multiplicity (z := z) e _).trans (model_shifted_slot L s i)
  · intro a ha
    exact (realization_multiplicity (z := z) e a).trans (model_shifted_outside L s a ha)

theorem realizes_exact {z : Item p} (h : realizes z) : ExactTable z.labels := by
  obtain ⟨L,hl,_⟩ := h
  rw [hl]
  exact L.property.1

end ModelTop

#print axioms Porc.Surjections.realizes_chooseTop

end Porc.Surjections

