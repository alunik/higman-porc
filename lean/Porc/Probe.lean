import Mathlib
import Porc.Cocycle
import Porc.Model
import Porc.Weights

/-!
# The extension eigenspace at the cubic weight

At distinct slots i,j the possible commutator forms on the two central
summands pull back to a common linear form on X. Equation (G) of the
direct extension argument constructs the corresponding cocycle.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.Probe
open Cocycle Model Module
open scoped commutatorElement

section Construction

variable {ι K X : Type*} {D : ι → Type*} [Field K] [AddCommGroup X] [Module K X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    (β : ∀ i, X →ₗ[K] D i) (i j : ι)

/-- The pairs of linear forms satisfying (F). -/
def compatible : Submodule K ((D i →ₗ[K] K) × (D j →ₗ[K] K)) where
  carrier := {f | (β i).dualMap f.1 = (β j).dualMap f.2}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change (β i).dualMap f.1 = (β j).dualMap f.2 at hf
    change (β i).dualMap g.1 = (β j).dualMap g.2 at hg
    change (β i).dualMap (f.1 + g.1) = (β j).dualMap (f.2 + g.2)
    rw [map_add, map_add, hf, hg]
  smul_mem' := by
    intro c f hf
    change (β i).dualMap f.1 = (β j).dualMap f.2 at hf
    change (β i).dualMap (c • f.1) = (β j).dualMap (c • f.2)
    rw [map_smul, map_smul, hf]

def common : compatible β i j →ₗ[K]
    ↥(LinearMap.range (β i).dualMap ⊓ LinearMap.range (β j).dualMap :
        Submodule K (X →ₗ[K] K)) where
  toFun f := ⟨(β i).dualMap f.val.1, ⟨f.val.1, rfl⟩, ⟨f.val.2, Eq.symm f.property⟩⟩
  map_add' f g := Subtype.ext (map_add (β i).dualMap f.val.1 g.val.1)
  map_smul' c f := Subtype.ext (map_smul (β i).dualMap c f.val.1)

theorem common_bijective (hi : Function.Surjective (β i)) (hj : Function.Surjective (β j)) :
    Function.Bijective (common β i j) := by
  constructor
  · intro f g h
    have e : (β i).dualMap f.val.1 = (β i).dualMap g.val.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.dualMap_injective_of_surjective hi e
    · exact LinearMap.dualMap_injective_of_surjective hj
        ((Eq.symm f.property).trans (e.trans g.property))
  · rintro ⟨l, ⟨f,hf⟩, ⟨g,hg⟩⟩
    exact ⟨⟨(f,g), hf.trans hg.symm⟩, Subtype.ext hf⟩

theorem finrank_compatible (hi : Function.Surjective (β i)) (hj : Function.Surjective (β j)) :
    finrank K (compatible β i j) =
      finrank K ↥(LinearMap.range (β i).dualMap ⊓ LinearMap.range (β j).dualMap :
        Submodule K (X →ₗ[K] K)) :=
  (LinearEquiv.ofBijective _ (common_bijective β i j hi hj)).finrank_eq

/-- The explicit cubic cocycle of (G). -/
def formula (f : compatible β i j) (a b : Model β) : K :=
  f.val.1 (a.z i) * b.y j + f.val.2 (a.z j) * b.y i +
  f.val.1 (β i a.r) * b.y i * b.y j

theorem formula_cocycle (f : compatible β i j) (a b c : Model β) :
    formula β i j f a b + formula β i j f (a*b) c =
      formula β i j f b c + formula β i j f a (b*c) := by
  have he : f.val.1 (β i a.r) = f.val.2 (β j a.r) :=
    LinearMap.congr_fun (show (β i).dualMap f.val.1 = (β j).dualMap f.val.2 from f.property) a.r
  simp only [formula, mul_r, mul_z, mul_y, map_add, map_smul, smul_eq_mul, he]
  ring

variable (x : Kˣ) (y : ι → Kˣ)

theorem formula_weight (f : compatible β i j) (a b : Model β) :
    formula β i j f (diag β x y a) (diag β x y b) =
      ((x * y i * y j : Kˣ) : K) * formula β i j f a b := by
  simp only [formula, diag_r, diag_z, diag_y, map_smul, smul_eq_mul, Units.val_mul]
  ring

def ordinaryMap : compatible β i j →ₗ[K] Z K (Model β) where
  toFun f := ⟨formula β i j f, by
    refine ⟨fun a => ?_, fun a => ?_, formula_cocycle β i j f⟩ <;> simp [formula]⟩
  map_add' f g := by
    apply Subtype.ext
    funext a b
    change formula β i j (f+g) a b = formula β i j f a b + formula β i j g a b
    simp [formula]
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext a b
    change formula β i j (c • f) a b = c * formula β i j f a b
    simp [formula]
    ring

/-- Pass (G) to the eigenspace of ordinary extension classes. -/
def encode : compatible β i j →ₗ[K]
    LinearMap.ker (induced (diag β x y) (x * y i * y j)) :=
  ((LinearMap.range (boundary K (Model β))).mkQ.comp (ordinaryMap β i j)).codRestrict _ <| by
    intro f
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk
      (diffTwo (diag β x y) (x * y i * y j) (ordinaryMap β i j f)) = (0 : E K (Model β))
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    rw [map_zero]
    apply Subtype.ext
    funext a b
    exact (sub_eq_zero.mpr (formula_weight β i j x y f a b)).symm

variable [DecidableEq ι]

theorem Zcomm (k : ι) (z : D k) (a : Model β) :
    Zelem β k z * a = a * Zelem β k z := by
  apply Model.ext
  · simp [Zelem]
  · funext l
    simp [Zelem]
  · funext l
    simp [Zelem, add_comm]

theorem left_eval (hne : i ≠ j) (f : compatible β i j) (z : D i) :
    formula β i j f (Zelem β i z) (Yelem β j) -
      formula β i j f (Yelem β j) (Zelem β i z) = f.val.1 z := by
  simp [formula, Zelem, Yelem, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

theorem right_eval (hne : i ≠ j) (f : compatible β i j) (z : D j) :
    formula β i j f (Zelem β j z) (Yelem β i) -
      formula β i j f (Yelem β i) (Zelem β j z) = f.val.2 z := by
  simp [formula, Zelem, Yelem, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

theorem encode_injective (hne : i ≠ j) : Function.Injective (encode β i j x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hf' : Submodule.Quotient.mk (ordinaryMap β i j f) = (0 : E K (Model β)) :=
    congrArg Subtype.val hf
  rw [Submodule.Quotient.mk_eq_zero] at hf'
  obtain ⟨r,hr⟩ := hf'
  have he (a b : Model β) :
      r.val (a*b) - r.val a - r.val b = formula β i j f a b :=
    congrFun (congrFun (congrArg Subtype.val hr) a) b
  have hz (k l : ι) (z : D k) :
      formula β i j f (Zelem β k z) (Yelem β l) -
      formula β i j f (Yelem β l) (Zelem β k z) = 0 := by
    rw [← he, ← he, Zcomm]
    abel
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext fun z => (left_eval β i j hne f z).symm.trans (hz i j z)
  · exact LinearMap.ext fun z => (right_eval β i j hne f z).symm.trans (hz j i z)

end Construction

section Extension

variable {G K : Type*} [Group G] [Field K] {g : MulAut G} {γ : Kˣ}
    (c : ScalarPair g γ)

def skew (a b : G) : K := c.z a b - c.z b a

theorem commutator_base (u v : c.Total) : ⁅u,v⁆.base = ⁅u.base,v.base⁆ :=
  map_commutatorElement c.proj u v

theorem commute_of_base_one (u v : c.Total) (h : u.base = 1) : Commute u v := by
  change u * v = v * u
  apply Cocycle.Pair.Total.ext
  · simp [h]
  · simp [h, add_comm]

theorem commutator_lifts (u v : c.Total) (h : Commute u.base v.base) :
    ⁅u,v⁆ = c.incl (.ofAdd (skew c u.base v.base)) := by
  rw [commutatorElement_def, mul_assoc (u*v), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply Cocycle.Pair.Total.ext
  · simp [h.eq]
  · simp only [Cocycle.Pair.fiber_mul, Cocycle.Pair.base_incl, Cocycle.Pair.fiber_incl,
      Cocycle.Pair.z_one_left, add_zero]
    change u.fiber + v.fiber + c.z u.base v.base =
      skew c u.base v.base + (v.fiber + u.fiber + c.z v.base u.base)
    unfold skew
    abel

theorem commute_lifts (u v : c.Total) (h : Commute u.base v.base)
    (hz : skew c u.base v.base = 0) : Commute u v := by
  rw [← commutatorElement_eq_one_iff_commute, commutator_lifts c _ _ h, hz]
  exact map_one c.incl

theorem skew_mul (a b d : G) (ha : Commute a d) (hb : Commute b d) :
    skew c (a*b) d = skew c a d + skew c b d := by
  have h₁ := c.cocycle a b d
  have h₂ := c.cocycle a d b
  have h₃ := c.cocycle d a b
  rw [hb.eq] at h₁
  rw [ha.eq] at h₂
  unfold skew
  linear_combination h₁ - h₂ + h₃

theorem skew_weight (a b : G) (h : Commute a b) :
    skew c (g a) (g b) = (γ : K) * skew c a b := by
  have h₁ := c.lift_eq a b
  have h₂ := c.lift_eq b a
  rw [h.eq] at h₁
  simp only [scalar_apply] at h₁ h₂
  unfold skew
  linear_combination h₁ - h₂

theorem skew_pow (a b : G) (h : Commute a b) (n : ℕ) :
    skew c (a^n) b = (n : K) * skew c a b := by
  induction n with
  | zero => simp [skew]
  | succ n ih =>
    rw [pow_succ, skew_mul c _ _ _ (h.pow_left n) h, ih]
    push_cast
    ring

theorem skew_pow_right (a b : G) (h : Commute a b) (n : ℕ) :
    skew c a (b^n) = (n : K) * skew c a b := by
  have hh := skew_pow c b a h.symm n
  unfold skew at *
  linear_combination -hh

theorem skew_off (a b : G) (h : Commute a b) (u v : ℕ)
    (ha : g a = a^u) (hb : g b = b^v) (hne : (u : K) * (v : K) ≠ (γ : K)) :
    skew c a b = 0 := by
  have hw := skew_weight c a b h
  rw [ha, hb, skew_pow c _ _ (h.pow_right v), skew_pow_right c _ _ h, ← mul_assoc] at hw
  exact (mul_eq_zero.mp (show ((u : K) * (v : K) - (γ : K)) * skew c a b = 0 by
    rw [sub_mul, hw, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end Extension

section Triple
variable {G K : Type*} [Group G] [Field K] {g : MulAut G} {γ : Kˣ}
    (c : ScalarPair g γ)

private theorem comm_right (R B C : c.Total)
    (h : Commute B.base ⁅R,C⁆.base) :
    ⁅R,B*C⁆ = ⁅R,B⁆ * ⁅R,C⁆ * c.incl (.ofAdd (skew c B.base ⁅R,C⁆.base)) := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  calc
    _ = ⁅R,B⁆ * (⁅B,⁅R,C⁆⁆ * ⁅R,C⁆) := by simp only [commutatorElement_def]; group
    _ = _ := by rw [commutator_lifts c _ _ h, c.central, mul_assoc]

theorem skew_triple (R B C : c.Total)
    (hbc : Commute B C) (hde : Commute ⁅R,B⁆ ⁅R,C⁆)
    (hb : Commute B.base ⁅R,C⁆.base)
    (hc : Commute C.base ⁅R,B⁆.base) :
    skew c ⁅R,B⁆.base C.base = skew c ⁅R,C⁆.base B.base := by
  have he : ⁅R,B*C⁆ = ⁅R,C*B⁆ := by rw [hbc.eq]
  rw [comm_right c R B C hb, comm_right c R C B hc, hde.eq] at he
  have hk : skew c B.base ⁅R,C⁆.base = skew c C.base ⁅R,B⁆.base :=
    congrArg Cocycle.Pair.Total.fiber (mul_left_cancel he)
  unfold skew at hk ⊢
  linear_combination hk
end Triple

/-- Weight separation needed for the cubic computation. -/
structure Separated {ι K : Type*} [Field K] (x : Kˣ) (y : ι → Kˣ) (γ : Kˣ) (i j : ι) : Prop where
  noX : x ≠ γ
  noY : ∀ k, y k ≠ γ
  noZ : ∀ k, x * y k ≠ γ
  noXX : x * x ≠ γ
  noYY : ∀ k l, y k * y l ≠ γ
  noZX : ∀ k, x * y k * x ≠ γ
  noZZ : ∀ k l, x * y k * (x * y l) ≠ γ
  onlyZY : ∀ k l, x * y k * y l = γ → k = i ∧ l = j ∨ k = j ∧ l = i

section Weights
open Porc.Weights
variable {ι K : Type*} [Field K] {A : Slot (Option ι) → Kˣ}

theorem separated_of_table (h : ExactTable A) (h1 : A base = 1) (i j : ι) :
    Separated (A (letter none)) (fun k => A (letter (some k)))
      (A (letter none) * A (letter (some i)) * A (letter (some j))) i j := by
  have hprobe := h.probe_eq none (some i) (some j)
  rw [h1, div_one] at hprobe
  have hz (k : ι) : A (Kind.z k).slot = A (letter none) * A (letter (some k)) := h.central_label h1 k
  rw [← hprobe]
  constructor
  · exact h.no_unary_probe h1 i j .x
  · exact fun k => h.no_unary_probe h1 i j (.y k)
  · intro k
    rw [← hz k]
    exact h.no_unary_probe h1 i j (.z k)
  · intro e
    cases (h.probe_iff i j .x .x).mp e
  · intro k l e
    cases (h.probe_iff i j (.y k) (.y l)).mp e
  · intro k e
    rw [← hz k] at e
    cases (h.probe_iff i j (.z k) .x).mp e
  · intro k l e
    rw [← hz k, ← hz l] at e
    cases (h.probe_iff i j (.z k) (.z l)).mp e
  · intro k l e
    rw [← hz k] at e
    cases (h.probe_iff i j (.z k) (.y l)).mp e <;> simp

end Weights

section Homogeneous
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {g : MulAut G} {γ : (ZMod p)ˣ}
    (c : ScalarPair g γ)

abbrev exponent (u : (ZMod p)ˣ) : ℕ := (u : ZMod p).val

open scoped Classical
theorem exists_lift {u : (ZMod p)ˣ} {a : G} (ha : g a = a ^ exponent u) (hu : u ≠ γ) :
    ∃! v, c.lift ⟨a,v⟩ = (⟨a,v⟩ : c.Total) ^ exponent u :=
  c.scalar_lift_unique a (exponent u) ha (by
    rw [exponent, ZMod.natCast_zmod_val]
    exact fun e => hu (Units.ext e.symm))

/-- Off the kernel weight each eigenvector has a unique lift of its own weight. -/
def chosen (u : (ZMod p)ˣ) (a : G) : c.Total :=
  ⟨a, if h : g a = a ^ exponent u ∧ u ≠ γ then
      (exists_lift c h.1 h.2).exists.choose else 0⟩

@[simp] theorem chosen_base (u : (ZMod p)ˣ) (a : G) : (chosen c u a).base = a := rfl

theorem chosen_spec {u : (ZMod p)ˣ} {a : G} (ha : g a = a ^ exponent u) (hu : u ≠ γ) :
    c.lift (chosen c u a) = (chosen c u a)^exponent u := by
  unfold chosen
  rw [dite_eq_left ⟨ha,hu⟩]
  exact (exists_lift c ha hu).exists.choose_spec

theorem chosen_unique {u : (ZMod p)ˣ} {a : G} (ha : g a = a ^ exponent u) (hu : u ≠ γ)
    (b : c.Total) (hb : b.base = a) (h : c.lift b = b ^ exponent u) : chosen c u a = b := by
  obtain ⟨b,v⟩ := b
  change b = a at hb
  subst b
  unfold chosen
  rw [dite_eq_left ⟨ha,hu⟩]
  exact Cocycle.Pair.Total.ext rfl ((exists_lift c ha hu).unique
    (exists_lift c ha hu).exists.choose_spec h)

theorem skew_zero {u v : (ZMod p)ˣ} {a b : G} (ha : g a = a ^ exponent u)
    (hb : g b = b ^ exponent v) (hab : Commute a b) (huv : u * v ≠ γ) :
    skew c a b = 0 := by
  apply skew_off c _ _ hab _ _ ha hb
  simp only [exponent, ZMod.natCast_zmod_val]
  exact fun e => huv (Units.ext e)

theorem chosen_comm {u v : (ZMod p)ˣ} {a b : G} (ha : g a = a ^ exponent u)
    (hb : g b = b ^ exponent v) (hab : Commute a b) (huv : u * v ≠ γ) :
    Commute (chosen c u a) (chosen c v b) :=
  commute_lifts c _ _ hab (skew_zero c ha hb hab huv)

theorem chosen_mul {u : (ZMod p)ˣ} {a b : G} (ha : g a = a ^ exponent u)
    (hb : g b = b ^ exponent u) (hab : Commute a b) (hu : u ≠ γ) (huu : u * u ≠ γ) :
    chosen c u (a*b) = chosen c u a * chosen c u b := by
  refine chosen_unique c (a := a*b) (by rw [map_mul, ha, hb, hab.mul_pow]) hu _ rfl ?_
  rw [map_mul, chosen_spec c ha hu, chosen_spec c hb hu, (chosen_comm c ha hb hab huu).mul_pow]


theorem comm_power (R B : G) (n : ℕ) (h : Commute R ⁅R,B⁆)
    (h' : Commute B ⁅R,B⁆) (m : ℕ) :
    ⁅R^n, B^m⁆ = ⁅R,B⁆ ^ (n*m) := by
  have he : Commute B ⁅R^n,B⁆ := by
    rw [← h.commutatorElement_pow_left n]
    exact h'.pow_right n
  rw [← he.commutatorElement_pow_right, ← h.commutatorElement_pow_left, pow_mul]

theorem comm_chosen {u v : (ZMod p)ˣ} {a b : G} (ha : g a = a ^ exponent u)
    (hb : g b = b ^ exponent v) (hc : g ⁅a,b⁆ = ⁅a,b⁆ ^ exponent (u*v))
    (hu : u ≠ γ) (hv : v ≠ γ) (huv : u * v ≠ γ) (hp : a^p = 1)
    (hr : Commute (chosen c u a) ⁅chosen c u a,chosen c v b⁆)
    (hs : Commute (chosen c v b) ⁅chosen c u a,chosen c v b⁆) :
    ⁅chosen c u a, chosen c v b⁆ = chosen c (u*v) ⁅a,b⁆ := by
  let R := chosen c u a
  let B := chosen c v b
  have ht : ⁅R,B⁆^p = 1 := by
    rw [hr.commutatorElement_pow_left]
    apply Commute.commutator_eq
    apply commute_of_base_one c
    change c.proj (R^p) = 1
    rw [map_pow]
    exact hp
  symm
  refine chosen_unique c hc huv _ (commutator_base c _ _) ?_
  rw [map_commutatorElement, chosen_spec c ha hu, chosen_spec c hb hv,
    comm_power _ _ _ hr hs]
  change ⁅R,B⁆ ^ (exponent u * exponent v) = ⁅R,B⁆ ^ exponent (u*v)
  have hmod : exponent (u*v) = exponent u * exponent v % p := ZMod.val_mul _ _
  rw [hmod]
  generalize exponent u * exponent v = n
  calc
    _ = ⁅R,B⁆ ^ (n % p + p*(n / p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, ht, one_pow, mul_one]


end Homogeneous

section Blocks
variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i)
    (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)
    {γ : (ZMod p)ˣ} (c : ScalarPair (diag β x y) γ)

omit [DecidableEq ι] in
theorem eigenX (r : X) :
    diag β x y (Xelem β r) = Xelem β r ^ exponent x := by
  apply Model.ext
  · simp [pow_r, exponent]
  · funext l
    simp [pow_y, Xelem]
  · funext l
    simp [pow_z, Xelem]

theorem eigenY (k : ι) (b : ZMod p) :
    diag β x y (middle β (Pi.single k b)) =
      middle β (Pi.single k b) ^ exponent (y k) := by
  apply Model.ext
  · simp [pow_r, middle]
  · funext l
    by_cases he : l = k
    · subst l
      simp [pow_y, middle, exponent]
    · simp [pow_y, middle, Pi.single_eq_of_ne he]
  · funext l
    simp [pow_z, middle]

theorem eigenZ (k : ι) (z : D k) :
    diag β x y (Zelem β k z) = Zelem β k z ^ exponent (x*y k) := by
  apply Model.ext
  · simp [pow_r, Zelem]
  · funext l
    simp [pow_y, Zelem]
  · funext l
    by_cases he : l = k
    · subst l
      simp [pow_z, Zelem, exponent]
    · simp [pow_z, Zelem, Pi.single_eq_of_ne he]

omit [DecidableEq ι] in
theorem middle_comm (a b : ι → ZMod p) :
    Commute (middle β a) (middle β b) := by
  rw [Commute, SemiconjBy, ← middle_add, ← middle_add, add_comm]

theorem zpow_smul (k : ι) (z : D k) (n : ℕ) :
    Zelem β k z ^ n = Zelem β k ((n : ZMod p) • z) := by
  induction n with
  | zero => simp [Zelem, show (⟨0,0,0⟩ : Model β) = 1 from rfl]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, Zelem_add]

/-- The central-coordinate functional obtained directly from a cocycle. -/
def measure (k l : ι) : D k →ₗ[ZMod p] ZMod p where
  toFun z := skew c (Zelem β k z) (Yelem β l)
  map_add' u v := by
    rw [Zelem_add, skew_mul c _ _ _ (Zcomm β _ _ _) (Zcomm β _ _ _)]
  map_smul' a z := by
    have he := skew_pow c (Zelem β k z) (Yelem β l) (Zcomm β _ _ _) a.val
    rw [zpow_smul, ZMod.natCast_zmod_val] at he
    exact he

variable {i j : ι}

theorem compatibility (h : Separated x y γ i j) :
    (β i).dualMap (measure β x y c i j) = (β j).dualMap (measure β x y c j i) := by
  ext r
  let R := c.sec (Xelem β r)
  let B := c.sec (Yelem β i)
  let C := c.sec (Yelem β j)
  have hbc : Commute B C := by
    have h₀ : Commute (Yelem β i) (Yelem β j) := middle_comm β _ _
    exact commute_lifts c B C h₀ (skew_zero c
      (eigenY β x y i 1) (eigenY β x y j 1) h₀ (h.noYY i j))
  have hb : ⁅R,B⁆.base = Zelem β i (β i r) :=
    (commutator_base c R B).trans (commutator_XY β r i)
  have hc : ⁅R,C⁆.base = Zelem β j (β j r) :=
    (commutator_base c R C).trans (commutator_XY β r j)
  have hde : Commute ⁅R,B⁆ ⁅R,C⁆ := by
    apply commute_lifts c
    · rw [hb, hc]
      exact Zcomm β _ _ _
    · rw [hb,hc]
      exact skew_zero c (eigenZ β x y i _) (eigenZ β x y j _) (Zcomm β _ _ _) (h.noZZ i j)
  have he := skew_triple c R B C hbc hde
    (by rw [hc]; exact Commute.symm (Zcomm β _ _ _))
    (by rw [hb]; exact Commute.symm (Zcomm β _ _ _))
  rw [hb,hc] at he
  exact he

def decode (h : Separated x y γ i j) : compatible β i j :=
  ⟨(measure β x y c i j, measure β x y c j i), compatibility β x y c h⟩

/-- If the two measured functionals vanish, every lifted Z-coordinate
commutes with each lifted Y-coordinate. -/
theorem zy_vanish (h : Separated x y γ i j) (h₁ : ∀ z, measure β x y c i j z = 0)
    (h₂ : ∀ z, measure β x y c j i z = 0) (k l : ι) (z : D k) (t : ZMod p) :
    skew c (Zelem β k z) (middle β (Pi.single l t)) = 0 := by
  by_cases hw : x * y k * y l = γ
  · have hz : skew c (Zelem β k z) (Yelem β l) = 0 := by
      rcases h.onlyZY k l hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h₁ z
      · exact h₂ z
    have hpow : Yelem β l ^ t.val = middle β (Pi.single l t) := by
      rw [Yelem_pow, ZMod.natCast_zmod_val]
    rw [← hpow, skew_pow_right c _ _ (Zcomm β _ _ _), hz, mul_zero]
  · exact skew_zero c (eigenZ β x y _ _) (eigenY β x y _ _) (Zcomm β _ _ _) hw

theorem lift_XY (h : Separated x y γ i j) (h₁ : ∀ z, measure β x y c i j z = 0)
    (h₂ : ∀ z, measure β x y c j i z = 0) (r : X) (k : ι) (t : ZMod p) :
    ⁅chosen c x (Xelem β r), chosen c (y k) (middle β (Pi.single k t))⁆ =
      chosen c (x * y k) (Zelem β k (t • β k r)) := by
  have hb := commutator_X_single β r k t
  have hx : Xelem β r ^ p = 1 := by
    apply Model.ext
    · simp [pow_r]
    · funext l
      simp [pow_y]
    · funext l
      simp [pow_z, Xelem]
  rw [← hb]
  refine comm_chosen c (eigenX β x y r) (eigenY β x y k t)
    (by rw [hb]; exact eigenZ β x y _ _) h.noX (h.noY k) (h.noZ k) hx ?_ ?_
  · apply Commute.symm
    apply commute_lifts c
    · rw [commutator_base, chosen_base, chosen_base, hb]
      exact Zcomm β _ _ _
    · rw [commutator_base, chosen_base, chosen_base, hb]
      exact skew_zero c (eigenZ β x y _ _) (eigenX β x y r) (Zcomm β _ _ _) (h.noZX k)
  · apply Commute.symm
    apply commute_lifts c
    · rw [commutator_base, chosen_base, chosen_base, hb]
      exact Zcomm β _ _ _
    · rw [commutator_base, chosen_base, chosen_base, hb]
      exact zy_vanish β x y c h h₁ h₂ _ _ _ _

end Blocks

section Products

variable {ι : Type*} {U : ι → Type*} [DecidableEq ι] [∀ k, AddCommGroup (U k)]
    {G : Type*} [Group G]

theorem on_single [Fintype ι] {P : (∀ k, U k) → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (h : ∀ k t, P (Pi.single k t)) (a : ∀ k, U k) : P a := by
  have he : ∑ k, Pi.single k (a k) = a := by
    funext l
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single l a
  rw [← he]
  exact Finset.sum_induction _ _ hadd h0 (fun k _ => h k _)

theorem lift_zero {V : Type*} [AddCommGroup V] {F : V → G}
    (h : ∀ a b, F (a+b) = F a * F b) : F 0 = 1 := by
  apply mul_left_cancel (a := F 0)
  rw [← h, add_zero, mul_one]

/-- Combine commuting additive lifts from the individual coordinate spaces. -/
theorem combine [Fintype ι] (f : ∀ k, U k → G)
    (hadd : ∀ k a b, f k (a+b) = f k a * f k b)
    (hcomm : ∀ k l a b, Commute (f k a) (f l b)) :
    ∃ F : (∀ k, U k) → G,
      (∀ a b, F (a+b) = F a * F b) ∧ (∀ k t, F (Pi.single k t) = f k t) := by
  have hzero (k) : f k 0 = 1 := lift_zero (hadd k)
  have aux (s : Finset ι) :
      ∃ F : (∀ k, U k) → G,
        (∀ a b, F (a+b) = F a * F b) ∧
        (∀ k t, F (Pi.single k t) = if k ∈ s then f k t else 1) ∧
        (∀ a k t, Commute (F a) (f k t)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp, fun _ _ _ => Commute.one_left _⟩
    | @insert k s hk ih =>
      obtain ⟨F,ha,hb,hc⟩ := ih
      refine ⟨fun a => f k (a k) * F a, ?_, ?_, ?_⟩
      · intro a b
        simp only [Pi.add_apply, hadd, ha]
        rw [mul_assoc, ← mul_assoc (f k (b k)), ← (hc a k (b k)).eq, mul_assoc, mul_assoc]
      · intro l t
        by_cases h : k = l
        · subst l
          simp [hb, hk]
        · simp [hb, hzero, Ne.symm h]
      · intro a l t
        exact (hcomm _ _ _ _).mul_left (hc a l t)
  obtain ⟨F,hadd',hpoint,_⟩ := aux Finset.univ
  exact ⟨F,hadd', fun k t => by simp [hpoint]⟩

theorem same_lift [Fintype ι] {F F' : (∀ k, U k) → G}
    (ha : ∀ a b, F (a+b) = F a * F b) (hb : ∀ a b, F' (a+b) = F' a * F' b)
    (h : ∀ k t, F (Pi.single k t) = F' (Pi.single k t)) :
    ∀ a, F a = F' a := by
  apply on_single
  · rw [lift_zero ha, lift_zero hb]
  · intro a b h₁ h₂
    rw [ha, hb, h₁, h₂]
  · exact h

theorem commute_lift [Fintype ι] {F : (∀ k, U k) → G} {g : G}
    (ha : ∀ a b, F (a+b) = F a * F b)
    (h : ∀ k t, Commute (F (Pi.single k t)) g) :
    ∀ a, Commute (F a) g := by
  apply on_single
  · rw [lift_zero ha]; exact Commute.one_left _
  · intro a b h₁ h₂
    rw [ha]
    exact h₁.mul_left h₂
  · exact h

end Products

section Join

variable {ι K X : Type*} {D : ι → Type*} [Field K] [AddCommGroup X] [Module K X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    (β : ∀ i, X →ₗ[K] D i) {G : Type*} [Group G]
    (R : X → G) (B : (ι → K) → G) (L : (∀ i, D i) → G)

theorem join_mul (hR : ∀ a b, R (a+b) = R a * R b)
    (hB : ∀ a b, B (a+b) = B a * B b)
    (hL : ∀ a b, L (a+b) = L a * L b)
    (hLR : ∀ z r, Commute (L z) (R r))
    (hLB : ∀ z y, Commute (L z) (B y))
    (hRB : ∀ r b, ⁅R r, B b⁆ = L (fun k => b k • β k r))
    (a b : Model β) :
    B (a*b).y * R (a*b).r * L (a*b).z =
      B a.y * R a.r * L a.z * (B b.y * R b.r * L b.z) := by
  let u := fun k => b.y k • β k a.r
  have H : R a.r * B b.y = B b.y * (R a.r * L u) := by
    have h : ⁅R a.r,B b.y⁆ = L u := hRB _ _
    rw [commutatorElement_def, mul_assoc (R _ * B _), ← mul_inv_rev,
      mul_inv_eq_iff_eq_mul] at h
    rw [h, (hLB u _).left_comm, (hLR u _).eq]
  change B (a.y + b.y) * R (a.r + b.r) * L (a.z + b.z + u) = _
  rw [add_comm (a.z + b.z) u, hB, hR, hL, hL]
  simp only [mul_assoc]
  rw [(hLB a.z b.y).left_comm, (hLR a.z b.r).left_comm, ← mul_assoc (R a.r) (B b.y),
    H, mul_assoc (B b.y), mul_assoc (R a.r), (hLR u b.r).left_comm]

theorem join_comm [Fintype ι] [DecidableEq ι]
    (hB : ∀ a b, B (a+b) = B a * B b)
    (hL : ∀ a b, L (a+b) = L a * L b)
    (hLB : ∀ z y, Commute (L z) (B y))
    (h : ∀ r k t, ⁅R r, B (Pi.single k t)⁆ = L (Pi.single k (t • β k r))) (r : X) :
    ∀ b, ⁅R r, B b⁆ = L (fun k => b k • β k r) := by
  apply on_single
  · simp [lift_zero hB]
    exact (lift_zero hL).symm
  · intro a b ha hb
    rw [hB, commutatorElement_mul_right_eq_mul_conj, ha, hb,
      mul_assoc _ (B a), ← (hLB _ a).eq, ← mul_assoc, mul_inv_cancel_right]
    rw [← hL]
    congr 1
    funext k
    simp [add_smul]
  · intro k t
    rw [h]
    congr 1
    funext l
    by_cases hl : l = k
    · subst l; simp
    · simp [Pi.single_eq_of_ne hl]

end Join

section Splitting
variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι] [Fintype ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i)
    (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)
    {γ : (ZMod p)ˣ} (c : ScalarPair (diag β x y) γ)
    {i j : ι}

theorem splitting (h : Separated x y γ i j) (h₁ : ∀ z, measure β x y c i j z = 0)
    (h₂ : ∀ z, measure β x y c j i z = 0) :
    ∃ σ : Model β → c.Total, (∀ a, (σ a).base = a) ∧ (∀ a b, σ (a*b) = σ a * σ b) := by
  let R := fun r => chosen c x (Xelem β r)
  have hR : ∀ r s, R (r+s) = R r * R s := by
    intro r s
    unfold R
    rw [Xelem_add]
    exact chosen_mul c (eigenX β x y r) (eigenX β x y s)
      (by rw [Commute, SemiconjBy, ← Xelem_add, ← Xelem_add, add_comm]) h.noX h.noXX
  obtain ⟨B,hB,hBp⟩ := combine (U := fun _ : ι => ZMod p)
    (fun k t => chosen c (y k) (middle β (Pi.single k t)))
    (by
      intro k a b
      rw [Pi.single_add, middle_add]
      exact chosen_mul c (eigenY β x y k a) (eigenY β x y k b) (middle_comm β _ _)
        (h.noY k) (h.noYY k k))
    (fun k l a b => chosen_comm c (eigenY β x y k a) (eigenY β x y l b)
      (middle_comm β _ _) (h.noYY k l))
  obtain ⟨L,hL,hLp⟩ := combine (U := D)
    (fun k z => chosen c (x*y k) (Zelem β k z))
    (by
      intro k a b
      rw [Zelem_add]
      exact chosen_mul c (eigenZ β x y k a) (eigenZ β x y k b) (Zcomm β _ _ _)
        (h.noZ k) (h.noZZ k k))
    (fun k l a b => chosen_comm c (eigenZ β x y k a) (eigenZ β x y l b)
      (Zcomm β _ _ _) (h.noZZ k l))
  have hLR (z r) : Commute (L z) (R r) := by
    refine commute_lift hL ?_ z
    intro k a
    rw [hLp]
    exact chosen_comm c (eigenZ β x y k a) (eigenX β x y r) (Zcomm β _ _ _) (h.noZX k)
  have hLB (z b) : Commute (L z) (B b) := by
    refine commute_lift hL ?_ z
    intro k a
    rw [hLp]
    apply Commute.symm
    refine commute_lift hB ?_ b
    intro l t
    rw [hBp]
    exact Commute.symm (commute_lifts c _ _ (Zcomm β k a (middle β (Pi.single l t)))
      (zy_vanish β x y c h h₁ h₂ k l a t))
  have hRB : ∀ r b, ⁅R r, B b⁆ = L (fun k => b k • β k r) := by
    apply join_comm β R B L hB hL hLB
    intro r k t
    rw [hBp,hLp]
    exact lift_XY β x y c h h₁ h₂ r k t
  refine ⟨fun a => B a.y * R a.r * L a.z, ?_, join_mul β R B L hR hB hL hLR hLB hRB⟩
  have hBm : ∀ b, (B b).base = middle β b := by
    exact same_lift (F := fun b => (B b).base) (F' := middle β)
      (fun a b => by rw [hB, Cocycle.Pair.base_mul]) (middle_add β)
      (fun k t => by rw [hBp]; rfl)
  have hLm : ∀ z, (L z).base = Model.central β z := by
    exact same_lift (F := fun z => (L z).base) (F' := Model.central β)
      (fun a b => by rw [hL, Cocycle.Pair.base_mul]) (central_add β)
      (fun k z => by rw [hLp]; rfl)
  intro a
  rw [Cocycle.Pair.base_mul, Cocycle.Pair.base_mul, hBm, hLm]
  exact (Model.decompose β a).symm

end Splitting

section Reconstruction

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {g : MulAut G} {a : (ZMod p)ˣ}

/-- A representative of an eigenclass with its correction one-cochain. -/
theorem representative (u : LinearMap.ker (induced g a)) :
    ∃ c : ScalarPair g a, u.val = Submodule.Quotient.mk
      (⟨c.z,c.z_one_left,c.z_one_right,c.cocycle⟩ : Z (ZMod p) G) := by
  obtain ⟨z,hz⟩ := (LinearMap.range (boundary (ZMod p) G)).mkQ_surjective u.val
  have hu := LinearMap.mem_ker.mp u.property
  rw [← hz] at hu
  change (Submodule.Quotient.mk (diffTwo g a z) : E (ZMod p) G) = 0 at hu
  rw [Submodule.Quotient.mk_eq_zero] at hu
  obtain ⟨t,ht⟩ := hu
  let c : ScalarPair g a :=
    ⟨z.val,t.val,z.property.1,z.property.2.1,z.property.2.2,t.property,
      fun r s => congrFun (congrFun (congrArg Subtype.val ht.symm) r) s⟩
  exact ⟨c,hz.symm⟩

theorem boundary_of_section (c : ScalarPair g a) (σ : G → c.Total)
    (hp : ∀ b, (σ b).base = b) (hmul : ∀ b d, σ (b*d) = σ b * σ d) :
    ∃ r : N (ZMod p) G, (boundary (ZMod p) G r).val = c.z := by
  have h1 : σ 1 = 1 := by
    apply mul_left_cancel (a := σ 1)
    rw [← hmul, one_mul, mul_one]
  exact ⟨⟨fun b => (σ b).fiber, by change (σ 1).fiber = 0; rw [h1]; rfl⟩,
    funext fun b => funext fun d => by
      change (σ (b*d)).fiber - (σ b).fiber - (σ d).fiber = c.z b d
      rw [hmul, Cocycle.Pair.fiber_mul, hp, hp]; abel⟩

end Reconstruction

section Final

variable {p : ℕ} [Fact p.Prime]
    {ι X : Type*} {D : ι → Type*} [DecidableEq ι] [Fintype ι]
    [AddCommGroup X] [Module (ZMod p) X]
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (β : ∀ i, X →ₗ[ZMod p] D i)
    (i j : ι) (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)

def residual (c : ScalarPair (diag β x y) (x*y i*y j)) (f : compatible β i j) :
    ScalarPair (diag β x y) (x*y i*y j) where
  z a b := c.z a b - formula β i j f a b
  t := c.t
  z_one_left a := by simp [formula]
  z_one_right a := by simp [formula]
  t_one := c.t_one
  cocycle a b d := by
    linear_combination c.cocycle a b d - formula_cocycle β i j f a b d
  lift_eq a b := by
    have he := c.lift_eq a b
    simp only [scalar_apply, formula_weight, mul_sub] at he ⊢
    linear_combination he

theorem encode_surjective (hne : i ≠ j)
    (h : Separated x y (x*y i*y j) i j) : Function.Surjective (encode β i j x y) := by
  intro u
  obtain ⟨c,hc⟩ := representative u
  let f := decode β x y c h
  let d := residual β i j x y c f
  have hi (z) : measure β x y d i j z = 0 := by
    change skew d (Zelem β i z) (Yelem β j) = 0
    have hl : formula β i j f (Zelem β i z) (Yelem β j) -
        formula β i j f (Yelem β j) (Zelem β i z) =
        skew c (Zelem β i z) (Yelem β j) := left_eval β i j hne f z
    simp only [skew, d, residual] at hl ⊢
    linear_combination -hl
  have hj (z) : measure β x y d j i z = 0 := by
    change skew d (Zelem β j z) (Yelem β i) = 0
    have hl : formula β i j f (Zelem β j z) (Yelem β i) -
        formula β i j f (Yelem β i) (Zelem β j z) =
        skew c (Zelem β j z) (Yelem β i) := right_eval β i j hne f z
    simp only [skew, d, residual] at hl ⊢
    linear_combination -hl
  obtain ⟨σ,hp,hm⟩ := splitting β x y d h hi hj
  obtain ⟨r,hr⟩ := boundary_of_section d σ hp hm
  refine ⟨f, ?_⟩
  apply Subtype.ext
  symm
  rw [hc]
  change _ = (Submodule.Quotient.mk (ordinaryMap β i j f) : E (ZMod p) (Model β))
  rw [Submodule.Quotient.eq]
  exact ⟨r, Subtype.ext hr⟩

theorem dimension (hne : i ≠ j) (h : Separated x y (x*y i*y j) i j)
    (hi : Function.Surjective (β i)) (hj : Function.Surjective (β j)) :
    finrank (ZMod p) (LinearMap.ker (induced (diag β x y) (x*y i*y j))) =
      finrank (ZMod p) ↥(LinearMap.range (β i).dualMap ⊓ LinearMap.range (β j).dualMap :
        Submodule (ZMod p) (X →ₗ[ZMod p] ZMod p)) := by
  let e := LinearEquiv.ofBijective (encode β i j x y)
    ⟨encode_injective β i j x y hne, encode_surjective β i j x y hne h⟩
  exact e.finrank_eq.symm.trans (finrank_compatible β i j hi hj)


open Porc.Weights

/-- For an exact table and a fixed identity, the measured cubic weight in §7.4
has dimension equal to that of the intersection of the two dual images. -/
theorem dimension_of_table (A : Slot (Option ι) → (ZMod p)ˣ)
    (h : ExactTable A) (h1 : A base = 1) (hne : i ≠ j)
    (hi : Function.Surjective (β i)) (hj : Function.Surjective (β j)) :
    finrank (ZMod p) (LinearMap.ker
      (pull (ZMod p) (diag β (A (letter none)) (fun k => A (letter (some k)))) -
        ((A (letter none) * A (pair (some i) (some j)) : (ZMod p)ˣ) : ZMod p) •
          LinearMap.id)) =
      finrank (ZMod p) ↥(LinearMap.range (β i).dualMap ⊓ LinearMap.range (β j).dualMap :
        Submodule (ZMod p) (X →ₗ[ZMod p] ZMod p)) := by
  have he : A (letter none) * A (pair (some i) (some j)) =
      A (letter none) * A (letter (some i)) * A (letter (some j)) := by
    simpa only [Weights.probe, h1, div_one] using h.probe_eq none (some i) (some j)
  rw [he, ← induced_eq]
  exact dimension β i j _ _ hne (separated_of_table h h1 i j) hi hj

theorem corrected [Finite X] [∀ k, Finite (D k)] (hne : i ≠ j)
    (h : Separated x y (x*y i*y j) i j)
    (hi : Function.Surjective (β i)) (hj : Function.Surjective (β j)) :
    finrank (ZMod p) (H (diag β x y) (x*y i*y j)) - Top.e p (diag β x y) (x*y i*y j) =
      finrank (ZMod p) ↥(LinearMap.range (β i).dualMap ⊓ LinearMap.range (β j).dualMap :
        Submodule (ZMod p) (X →ₗ[ZMod p] ZMod p)) := by
  rw [corrected_eq, ← induced_eq]
  exact dimension β i j x y hne h hi hj

end Final

#print axioms compatibility
#print axioms encode_injective
#print axioms encode_surjective
#print axioms dimension
#print axioms dimension_of_table
#print axioms corrected


end Porc.Probe
