import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Embedding

/-!
The formal labels in Section 7. A multiset of letters is a commutative
monomial. Addition is multiplication of monomials, and cardinality is degree.
The group need only be commutative. In the incidence application it is the
multiplicative group of the residue field.
-/

set_option autoImplicit false

namespace Porc.Weights

variable {ι G : Type*} [CommGroup G]

/-- The finite list of slots for the ordered labels, including all dummies. -/
abbrev Slot (ι : Type*) := { w : Multiset ι // w.card ≤ 3 }

instance slotFinite [Finite ι] : Finite (Slot ι) := by
  classical
  let _ := Fintype.ofFinite ι
  let f : Slot ι → ι → Fin 4 := fun w i =>
    ⟨w.val.count i, Nat.lt_succ_of_le ((Multiset.count_le_card i w.val).trans w.property)⟩
  refine Finite.of_injective f ?_
  intro x y h
  exact Subtype.ext (Multiset.ext.mpr (fun i => congrArg Fin.val (congrFun h i)))

def base : Slot ι := ⟨0, by simp⟩

def letter (i : ι) : Slot ι := ⟨{i}, by simp⟩

def pair (i j : ι) : Slot ι := ⟨{i} + {j}, by simp⟩

/-- All product equalities and inequalities in the prescribed table. -/
def ExactTable (L : Slot ι → G) : Prop :=
  ∀ p q r s : Slot ι, L p * L q = L r * L s ↔ p.val + q.val = r.val + s.val

theorem ExactTable.injective {L : Slot ι → G} (h : ExactTable L) :
    Function.Injective L := by
  intro p q hpq
  exact Subtype.ext (add_right_cancel ((h p base q base).mp (by rw [hpq])))

/-- The value of an arbitrary monomial at a tuple of ratios. -/
def eval (v : ι → G) (w : Multiset ι) : G := (w.map v).prod

@[simp] theorem eval_zero (v : ι → G) : eval v 0 = 1 := by simp [eval]

@[simp] theorem eval_letter (v : ι → G) (i : ι) : eval v {i} = v i := by simp [eval]

@[simp] theorem eval_cons (v : ι → G) (i : ι) (w : Multiset ι) :
    eval v (i ::ₘ w) = v i * eval v w := by simp [eval]

@[simp] theorem eval_add (v : ι → G) (w w' : Multiset ι) :
    eval v (w + w') = eval v w * eval v w' := by
  simp only [eval, Multiset.map_add, Multiset.prod_add]

@[simp] theorem eval_replicate (v : ι → G) (k : ℕ) (i : ι) :
    eval v (Multiset.replicate k i) = v i ^ k := by
  simp only [eval, Multiset.map_replicate, Multiset.prod_replicate]

def ratio (L : Slot ι → G) (i : ι) := L (letter i) / L base

def label (a : G) (v : ι → G) (p : Slot ι) := a * eval v p.val

/-- Injectivity of monomial evaluation on the entire degree-six truncation. -/
def SeparatesSix (v : ι → G) : Prop :=
  ∀ w w' : Multiset ι, w.card ≤ 6 → w'.card ≤ 6 → eval v w = eval v w' → w = w'

/-- Every monomial of degree at most six occurs as a product of two slots. -/
theorem split_six (w : Multiset ι) (hw : w.card ≤ 6) :
    ∃ p q : Slot ι, p.val + q.val = w := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨base, base, by simp [base]⟩
  | cons i s ih =>
    rw [Multiset.card_cons] at hw
    obtain ⟨p, q, hpq⟩ := ih (by omega)
    have hcard : p.val.card + q.val.card = s.card := by
      rw [← Multiset.card_add, hpq]
    by_cases hp : p.val.card < 3
    · refine ⟨⟨i ::ₘ p.val, by rw [Multiset.card_cons]; omega⟩, q, ?_⟩
      exact (Multiset.cons_add i p.val q.val).trans (by rw [hpq])
    · refine ⟨p, ⟨i ::ₘ q.val, by rw [Multiset.card_cons]; omega⟩, ?_⟩
      exact (Multiset.add_cons i p.val q.val).trans (by rw [hpq])

variable {L : Slot ι → G}

/-- Multiplying a slot by the constant slot lets us remove one letter.
Consequently all the labels are determined by the constant and letter slots. -/
theorem ExactTable.reconstruct (h : ExactTable L) (p : Slot ι) :
    L p = L base * eval (ratio L) p.val := by
  rcases p with ⟨w, hw⟩
  induction w using Multiset.induction_on with
  | empty => simp [base]
  | cons i s ih =>
    have hs : s.card ≤ 3 := by rw [Multiset.card_cons] at hw; omega
    have e := (h ⟨i ::ₘ s, hw⟩ base (letter i) ⟨s, hs⟩).mpr
      (by simp [base, letter, Multiset.singleton_add])
    rw [ih hs] at e
    calc
      L ⟨i ::ₘ s, hw⟩ = L (letter i) * (L base * eval (ratio L) s) / L base :=
        eq_div_iff_mul_eq'.mpr e
      _ = L base * eval (ratio L) (i ::ₘ s) := by
        rw [eval_cons, ratio, div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl

theorem label_product (a : G) (v : ι → G) (p q : Slot ι) :
    label a v p * label a v q = a ^ 2 * eval v (p.val + q.val) := by
  unfold label
  rw [eval_add, pow_two]
  ac_rfl

theorem label_exact_iff (a : G) (v : ι → G) :
    ExactTable (label a v) ↔ SeparatesSix v := by
  constructor
  · intro h w w' hw hw' e
    obtain ⟨p, q, hpq⟩ := split_six w hw
    obtain ⟨r, s, hrs⟩ := split_six w' hw'
    rw [← hpq, ← hrs]
    apply (h p q r s).mp
    rw [label_product, label_product, hpq, hrs, e]
  · intro h p q r s
    rw [label_product, label_product, mul_right_inj]
    refine ⟨h _ _ ?_ ?_, fun e => congrArg (eval v) e⟩
    · rw [Multiset.card_add]
      exact Nat.add_le_add p.property q.property
    · rw [Multiset.card_add]
      exact Nat.add_le_add r.property s.property

theorem ExactTable.separatesSix (h : ExactTable L) : SeparatesSix (ratio L) := by
  apply (label_exact_iff (L base) (ratio L)).mp
  have hL : label (L base) (ratio L) = L := funext fun p => (h.reconstruct p).symm
  rw [hL]
  exact h

/-- Normalized label assignments and the allowed tuples of ratios agree
bijectively, without any choice of representatives. -/
def normalizedEquiv (ι G : Type*) [CommGroup G] :
    {L : Slot ι → G // ExactTable L ∧ L base = 1} ≃ {v : ι → G // SeparatesSix v} where
  toFun L := ⟨ratio L.val, L.property.1.separatesSix⟩
  invFun v := ⟨label 1 v.val, (label_exact_iff _ _).mpr v.property, by simp [label, base]⟩
  left_inv L := by
    apply Subtype.ext
    funext p
    change label 1 (ratio L.val) p = L.val p
    unfold label
    exact (L.property.2 ▸ L.property.1.reconstruct p).symm
  right_inv v := by
    apply Subtype.ext
    funext i
    change ratio (label 1 v.val) i = v.val i
    simp [ratio, label, base, letter]

/-- The measured weight γ is itself a product of slots. -/
def probe (L : Slot ι → G) (u i j : ι) := L (letter u) * L (pair i j)

theorem ExactTable.probe_eq (h : ExactTable L) (u i j : ι) :
    probe L u i j = L (letter u) * L (letter i) * L (letter j) / L base := by
  apply eq_div_iff_mul_eq'.mpr
  have e := (h (pair i j) base (letter i) (letter j)).mpr (by simp [pair, base, letter])
  rw [probe, mul_assoc, e, mul_assoc]

theorem ExactTable.product_value (h : ExactTable L) (p q : Slot ι) :
    L p * L q = L base ^ 2 * eval (ratio L) (p.val + q.val) := by
  exact (congrArg₂ (· * ·) (h.reconstruct p) (h.reconstruct q)).trans
    (label_product (L base) (ratio L) p q)

/-- A uniform degree argument. If a letter represents the identity, multiply
the two sides by powers of its ratio to compare monomials of degrees at
most k+2 and exactly k+3, where k ≤ 3. -/
theorem SeparatesSix.wrong_identity {v : ι → G} (h : SeparatesSix v)
    (a : G) (b : ι) (hb : a * v b = 1) (t w : Multiset ι)
    (ht : t.card = 3) (k : ℕ) (hk : k ≤ 3) (hw : w.card ≤ k + 1) :
    a ^ (k + 1) * eval v w ≠ a ^ 2 * eval v t := by
  intro he
  have hc : eval v (w + {b}) = eval v (t + Multiset.replicate k b) := by
    rw [eval_add, eval_add, eval_letter, eval_replicate]
    apply mul_left_cancel (a := a ^ (k + 2))
    calc
      a ^ (k + 2) * (eval v w * v b) =
          (a ^ (k + 1) * eval v w) * (a * v b) := by
            rw [pow_succ a (k + 1)]
            ac_rfl
      _ = a ^ 2 * eval v t := by rw [he, hb, mul_one]
      _ = (a ^ 2 * eval v t) * (a * v b) ^ k := by rw [hb, one_pow, mul_one]
      _ = a ^ (k + 2) * (eval v t * v b ^ k) := by
        rw [mul_pow, pow_add a k 2, mul_mul_mul_comm, mul_comm (a ^ 2) (a ^ k)]
  have hd := congrArg Multiset.card (h _ _
    (by rw [Multiset.card_add, Multiset.card_singleton]; omega)
    (by rw [Multiset.card_add, Multiset.card_replicate]; omega) hc)
  rw [Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_singleton] at hd
  omega

/-- A superset of the possible weights on A after the dimension argument.
The three alternatives are the constant, individual letters and pair products. -/
def AlgebraWeight (L : Slot ι → G) (z : G) : Prop :=
  z = L base ∨ (∃ i, z = L (letter i)) ∨ ∃ i j, z = L (letter i) * L (letter j)

/-- Possible weights in the cochains consisting of a linear and an alternating
bilinear form. This allows repeated factors, so is a sufficient upper bound. -/
def CochainWeight (L : Slot ι → G) (z : G) : Prop :=
  AlgebraWeight L z ∨ ∃ p q, AlgebraWeight L p ∧ AlgebraWeight L q ∧ z = p * q

theorem AlgebraWeight.shape {z : G} (hz : AlgebraWeight L z) (h : ExactTable L) :
    ∃ (k : ℕ) (w : Multiset ι), k ≤ 1 ∧ w.card ≤ k + 1 ∧
      z = L base ^ (k + 1) * eval (ratio L) w := by
  rcases hz with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · exact ⟨0, 0, by omega, by simp, by simp⟩
  · exact ⟨0, {i}, by omega, by simp, by simpa [letter] using h.reconstruct (letter i)⟩
  · exact ⟨1, {i} + {j}, by omega, by simp, h.product_value (letter i) (letter j)⟩

theorem CochainWeight.shape {z : G} (hz : CochainWeight L z) (h : ExactTable L) :
    ∃ (k : ℕ) (w : Multiset ι), k ≤ 3 ∧ w.card ≤ k + 1 ∧
      z = L base ^ (k + 1) * eval (ratio L) w := by
  rcases hz with hz | ⟨p, q, hp, hq, rfl⟩
  · obtain ⟨k, w, hk, hw, e⟩ := hz.shape h
    exact ⟨k, w, by omega, hw, e⟩
  · obtain ⟨k, w, hk, hw, e⟩ := hp.shape h
    obtain ⟨l, s, hl, hs, f⟩ := hq.shape h
    refine ⟨k + l + 1, w + s, by omega, by rw [Multiset.card_add]; omega, ?_⟩
    rw [e, f, eval_add, show k + l + 1 + 1 = (k + 1) + (l + 1) by omega,
      pow_add (L base) (k + 1) (l + 1), mul_mul_mul_comm]

/-- Identification of the identity slot from any one positive incidence.
The first hypothesis on weights says that the identity occurs in the
positive part of the shifted histogram. The second is the necessary
spectral support of the nonzero extension eigenspace at the queried weight. -/
theorem ExactTable.identify_identity (h : ExactTable L)
    (hId : L base = 1 ∨ ∃ b, L (letter b) = 1)
    (u i j : ι) (hγ : CochainWeight L (probe L u i j)) :
    L base = 1 := by
  rcases hId with hId | ⟨b, hb⟩
  · exact hId
  have hv : L base * ratio L b = 1 := by
    simpa [letter] using (h.reconstruct (letter b)).symm.trans hb
  obtain ⟨k, w, hk, hw, e⟩ := hγ.shape h
  have hc := h.separatesSix.wrong_identity (L base) b hv
    ((letter u).val + (pair i j).val) w (by simp [letter, pair]) k hk hw
  exact (hc (e.symm.trans (h.product_value (letter u) (pair i j)))).elim

/-! The products that remain after the constant label is identified. The
distinguished letter is `none`, and `some i` is the letter of vertex i.
A vertex can be either a point or a line. -/

section Incidence

variable {I : Type*} {A : Slot (Option I) → G}

private theorem pair_eq_iff (a b c d : ι) :
    ({a} : Multiset ι) + {b} = {c} + {d} ↔
      a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro e
    have ha : a ∈ ({c} : Multiset ι) + {d} := by rw [← e]; simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
    rcases ha with h | h
    · subst c
      exact .inl ⟨rfl, Multiset.singleton_inj.mp (add_left_cancel e)⟩
    · subst d
      rw [add_comm ({c} : Multiset ι)] at e
      exact .inr ⟨rfl, Multiset.singleton_inj.mp (add_left_cancel e)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- The three types of possible weight spaces after the elementary quotient
and dimension arguments. -/
inductive Kind (I : Type*) where
  | x
  | y (i : I)
  | z (i : I)

def Kind.slot : Kind I → Slot (Option I)
  | .x => letter none
  | .y i => letter (some i)
  | .z i => pair none (some i)

/-- The only ordered source pairs that can contribute to an actual bracket. -/
inductive BracketShape : Kind I → Kind I → Kind I → Prop where
  | xy (i : I) : BracketShape .x (.y i) (.z i)
  | yx (i : I) : BracketShape (.y i) .x (.z i)

/-- The only ordered source pairs for the degree-three Jacobi measurement. -/
inductive ProbeShape (i j : I) : Kind I → Kind I → Prop where
  | left : ProbeShape i j (.z i) (.y j)
  | right : ProbeShape i j (.z j) (.y i)
  | left' : ProbeShape i j (.y j) (.z i)
  | right' : ProbeShape i j (.y i) (.z j)

theorem ExactTable.central_label (h : ExactTable A) (h1 : A base = 1) (i : I) :
    A (Kind.z i).slot = A (Kind.x (I := I)).slot * A (Kind.y i).slot := by
  have e := (h (Kind.z i).slot base Kind.x.slot (Kind.y i).slot).mpr
    (by simp [Kind.slot, base, pair, letter])
  simpa only [h1, mul_one] using e

theorem ExactTable.kind_injective (h : ExactTable A) :
    Function.Injective (fun s : Kind I => A s.slot) := by
  intro s t e
  have he := congrArg Subtype.val (h.injective e)
  have hc := congrArg Multiset.card he
  cases s <;> cases t <;>
    simp [Kind.slot, pair, letter, Multiset.singleton_inj] at he hc ⊢ <;>
    assumption

theorem ExactTable.bracket_iff (h : ExactTable A) (h1 : A base = 1)
    (s t r : Kind I) :
    A s.slot * A t.slot = A r.slot ↔ BracketShape s t r := by
  constructor
  · intro he
    have hw := (h s.slot t.slot r.slot base).mp (by rw [h1, mul_one, he])
    have hc := congrArg Multiset.card hw
    cases s <;> cases t <;> cases r <;>
      simp [Kind.slot, base, letter, pair] at hc <;>
      simp [Kind.slot, base, letter, pair, -Multiset.singleton_add, pair_eq_iff] at hw
    · subst_vars
      exact .xy _
    · subst_vars
      exact .yx _
  · intro hs
    cases hs with
    | xy i => exact (h.central_label h1 i).symm
    | yx i => rw [mul_comm]; exact (h.central_label h1 i).symm

theorem ExactTable.no_unary_probe (h : ExactTable A) (h1 : A base = 1)
    (i j : I) (s : Kind I) :
    A s.slot ≠ probe A none (some i) (some j) := by
  intro e
  have hw := (h s.slot base (letter none) (pair (some i) (some j))).mp
    (by rw [h1, mul_one]; exact e)
  have hc := congrArg Multiset.card hw
  cases s <;> simp [Kind.slot, base, letter, pair] at hc

private theorem mixed_iff (h : ExactTable A) (i j k l : I) :
    A (Kind.z k).slot * A (Kind.y l).slot = probe A none (some i) (some j) ↔
      k = i ∧ l = j ∨ k = j ∧ l = i := by
  rw [probe, h _ _ _ _]
  change (({none} : Multiset (Option I)) + {some k}) + {some l} =
      {none} + ({some i} + {some j}) ↔ _
  rw [add_assoc, add_right_inj, pair_eq_iff]
  simp

theorem ExactTable.probe_iff (h : ExactTable A) (i j : I) (s t : Kind I) :
    A s.slot * A t.slot = probe A none (some i) (some j) ↔ ProbeShape i j s t := by
  constructor
  · intro he
    have hw := (h s.slot t.slot (letter none) (pair (some i) (some j))).mp he
    have hc := congrArg Multiset.card hw
    cases s <;> cases t <;> simp [Kind.slot, letter, pair] at hc
    · simp [Kind.slot, letter, pair, -Multiset.singleton_add, pair_eq_iff, add_right_inj] at hw
    · rw [mul_comm] at he
      rcases (mixed_iff h i j _ _).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .left'
      · exact .right'
    · simp [Kind.slot, letter, pair, -Multiset.singleton_add, add_assoc, pair_eq_iff, add_right_inj] at hw
    · rcases (mixed_iff h i j _ _).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .left
      · exact .right
  · intro hs
    cases hs with
    | left => exact (mixed_iff h i j i j).mpr (.inl ⟨rfl,rfl⟩)
    | right => exact (mixed_iff h i j j i).mpr (.inr ⟨rfl,rfl⟩)
    | left' => rw [mul_comm]; exact (mixed_iff h i j i j).mpr (.inl ⟨rfl,rfl⟩)
    | right' => rw [mul_comm]; exact (mixed_iff h i j j i).mpr (.inr ⟨rfl,rfl⟩)

end Incidence



/-! Positivity of the number of assignments for all sufficiently large primes.
The zero versus nonzero test only needs existence. Choose distinct ordinary
primes as the letter values and reduce the finitely many monomials. -/

private theorem prime_products_injective (f : ι → ℕ) (hf : Function.Injective f)
    (hp : ∀ i, (f i).Prime) :
    Function.Injective (fun w : Multiset ι => (w.map f).prod) := by
  have fac (w : Multiset ι) :
      w.map f = (Nat.primeFactorsList (w.map f).prod : Multiset ℕ) := by
    conv_lhs => rw [← Multiset.coe_toList (w.map f)]
    apply Multiset.coe_eq_coe.mpr
    apply Nat.primeFactorsList_unique (Multiset.prod_toList _)
    intro p h
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp h)
    exact hp i
  intro w t e
  change (w.map f).prod = (t.map f).prod at e
  apply Multiset.map_injective hf
  exact (fac w).trans ((congrArg (fun n => (Nat.primeFactorsList n : Multiset ℕ)) e).trans
    (fac t).symm)

/-- For a fixed finite alphabet, a normalized exact product table exists in
the units of every sufficiently large prime field. -/
theorem exists_normalized_large_prime (ι : Type*) [Finite ι] :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      ∃ L : Slot ι → (ZMod p)ˣ, ExactTable L ∧ L base = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let g : ι ↪ Nat.Primes :=
    ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding Nat.Primes)
  let f : ι → ℕ := fun i => (g i).val
  have hf : Function.Injective f := Nat.Primes.coe_nat_injective.comp g.injective
  have hprime : ∀ i, (f i).Prime := fun i => (g i).property
  let P : Slot ι × Slot ι → ℕ := fun s => ((s.1.val + s.2.val).map f).prod
  obtain ⟨B, hB⟩ := (Set.finite_range P).bddAbove
  refine ⟨B, ?_⟩
  intro p hbp hp
  let _ : Fact p.Prime := ⟨hp⟩
  have small (w : Multiset ι) (hw : w.card ≤ 6) : (w.map f).prod < p := by
    obtain ⟨s, t, hs⟩ := split_six w hw
    exact lt_of_le_of_lt (hB (show (w.map f).prod ∈ Set.range P from
      ⟨(s,t), by simp only [P, hs]⟩)) hbp
  have nz (i : ι) : (f i : ZMod p) ≠ 0 := by
    have hi : f i < p := by simpa using small {i} (by simp)
    intro e
    have he := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at he
    exact (hprime i).ne_zero he
  let v : ι → (ZMod p)ˣ := fun i => Units.mk0 (f i : ZMod p) (nz i)
  have cast (w : Multiset ι) : (eval v w).val = ((w.map f).prod : ℕ) := by
    induction w using Multiset.induction_on with
    | empty => simp
    | cons i s ih =>
      rw [eval_cons, Units.val_mul, ih, Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul]
      rfl
  have sep : SeparatesSix v := by
    intro w s hw hs e
    have he := congrArg (fun z : (ZMod p)ˣ => (z.val).val) e
    change (eval v w).val.val = (eval v s).val.val at he
    rw [cast, cast, ZMod.val_natCast_of_lt (small w hw), ZMod.val_natCast_of_lt (small s hs)] at he
    exact prime_products_injective f hf hprime he
  exact ⟨label 1 v, (label_exact_iff _ _).mpr sep, by simp [label, base]⟩

#print axioms Porc.Weights.exists_normalized_large_prime

#print axioms Porc.Weights.ExactTable.bracket_iff
#print axioms Porc.Weights.ExactTable.probe_iff

#print axioms Porc.Weights.ExactTable.separatesSix
#print axioms Porc.Weights.normalizedEquiv
#print axioms Porc.Weights.ExactTable.identify_identity

end Porc.Weights
