import Porc.Top
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
The class-two group in (E) of the direct extension argument.
No finiteness or surjectivity assumption is needed for the law itself.
-/

set_option autoImplicit false
namespace Porc

variable {ι K X : Type*} {D : ι → Type*} [Field K] [AddCommGroup X] [Module K X]
  [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]

/-- The parameter β is part of the type, so each family has its own group law. -/
@[ext] structure Model (β : ∀ i, X →ₗ[K] D i) where
  r : X
  y : ι → K
  z : ∀ i, D i

namespace Model

open scoped commutatorElement

variable (β : ∀ i, X →ₗ[K] D i)

instance : Group (Model β) where
  one := ⟨0, 0, 0⟩
  mul a b := ⟨a.r + b.r, a.y + b.y, fun i => a.z i + b.z i + b.y i • β i a.r⟩
  inv a := ⟨-a.r, -a.y, fun i => -a.z i + a.y i • β i a.r⟩
  one_mul a := by
    apply Model.ext
    · exact zero_add a.r
    · exact zero_add a.y
    · funext i
      change 0 + a.z i + a.y i • β i 0 = a.z i
      simp
  mul_one a := by
    apply Model.ext
    · exact add_zero a.r
    · exact add_zero a.y
    · funext i
      change a.z i + 0 + (0 : K) • β i a.r = a.z i
      simp
  inv_mul_cancel a := by
    apply Model.ext
    · exact neg_add_cancel a.r
    · exact neg_add_cancel a.y
    · funext i
      change -a.z i + a.y i • β i a.r + a.z i + a.y i • β i (-a.r) = 0
      rw [map_neg, smul_neg]
      abel
  mul_assoc a b c := by
    apply Model.ext
    · exact add_assoc a.r b.r c.r
    · exact add_assoc a.y b.y c.y
    · funext i
      change a.z i + b.z i + b.y i • β i a.r + c.z i + c.y i • β i (a.r + b.r) =
        a.z i + (b.z i + c.z i + c.y i • β i b.r) + (b.y i + c.y i) • β i a.r
      rw [map_add, smul_add, add_smul]
      abel

section
variable {β}
@[simp] theorem mul_r (a b : Model β) : (a * b).r = a.r + b.r := rfl
@[simp] theorem mul_y (a b : Model β) (i : ι) : (a * b).y i = a.y i + b.y i := rfl
@[simp] theorem mul_z (a b : Model β) (i : ι) :
    (a * b).z i = a.z i + b.z i + b.y i • β i a.r := rfl
@[simp] theorem one_r : (1 : Model β).r = 0 := rfl
@[simp] theorem one_y (i : ι) : (1 : Model β).y i = 0 := rfl
@[simp] theorem one_z (i : ι) : (1 : Model β).z i = 0 := rfl
@[simp] theorem inv_r (a : Model β) : a⁻¹.r = -a.r := rfl
@[simp] theorem inv_y (a : Model β) (i : ι) : a⁻¹.y i = -a.y i := rfl
@[simp] theorem inv_z (a : Model β) (i : ι) :
    a⁻¹.z i = -a.z i + a.y i • β i a.r := rfl
end

def Xelem (r : X) : Model β := ⟨r, 0, 0⟩
def Yelem [DecidableEq ι] (i : ι) : Model β := ⟨0, Pi.single i 1, 0⟩
def Zelem [DecidableEq ι] (i : ι) (z : D i) : Model β := ⟨0, 0, Pi.single i z⟩
def central (z : ∀ i, D i) : Model β := ⟨0, 0, z⟩

/-- Choice of coordinates at all three levels, respecting the commutator. -/
def mapEquiv (β' : ∀ i, X →ₗ[K] D i) (g : X ≃ₗ[K] X) (u : ι → Kˣ)
    (h : ∀ i, D i ≃ₗ[K] D i)
    (compat : ∀ i r, (u i : K) • β' i (g r) = h i (β i r)) :
    Model β ≃* Model β' where
  toFun a := ⟨g a.r, fun i => (u i : K) * a.y i, fun i => h i (a.z i)⟩
  invFun b := ⟨g.symm b.r, fun i => (↑(u i)⁻¹ : K) * b.y i, fun i => (h i).symm (b.z i)⟩
  left_inv a := by
    apply Model.ext
    · exact g.symm_apply_apply _
    · funext i
      change (↑(u i)⁻¹ : K) * ((u i : K) * a.y i) = a.y i
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · exact funext fun i => (h i).symm_apply_apply _
  right_inv a := by
    apply Model.ext
    · exact g.apply_symm_apply _
    · funext i
      change (u i : K) * ((↑(u i)⁻¹ : K) * a.y i) = a.y i
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · exact funext fun i => (h i).apply_symm_apply _
  map_mul' a b := by
    apply Model.ext
    · exact map_add g a.r b.r
    · exact funext fun i => mul_add (u i : K) (a.y i) (b.y i)
    · funext i
      change h i (a.z i + b.z i + b.y i • β i a.r) =
        h i (a.z i) + h i (b.z i) + ((u i : K) * b.y i) • β' i (g a.r)
      rw [map_add, map_add, map_smul, mul_comm (u i : K), mul_smul, compat]

/-- The marked automorphism in (E). -/
def diag (x : Kˣ) (y : ι → Kˣ) : MulAut (Model β) :=
  mapEquiv β β (LinearEquiv.smulOfUnit x) y
    (fun i => LinearEquiv.smulOfUnit (x * y i)) (by
      intro i r
      change (y i : K) • β i ((x : K) • r) = ((x : K) * (y i : K)) • β i r
      rw [map_smul, ← mul_smul, mul_comm])

@[simp] theorem diag_r (x : Kˣ) (y : ι → Kˣ) (a : Model β) :
    (diag β x y a).r = (x : K) • a.r := rfl
@[simp] theorem diag_y (x : Kˣ) (y : ι → Kˣ) (a : Model β) (i : ι) :
    (diag β x y a).y i = (y i : K) * a.y i := rfl
@[simp] theorem diag_z (x : Kˣ) (y : ι → Kˣ) (a : Model β) (i : ι) :
    (diag β x y a).z i = ((x : K) * (y i : K)) • a.z i := rfl

theorem commutator_eq (a b : Model β) :
    ⁅a, b⁆ = central β (fun i => b.y i • β i a.r - a.y i • β i b.r) := by
  rw [commutatorElement_def, mul_assoc (a * b), ← mul_inv_rev]
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Model.ext
  · simp [central, add_comm]
  · funext i
    simp [central, add_comm]
  · funext i
    simp [central]
    abel

theorem commutator_XY [DecidableEq ι] (r : X) (i : ι) :
    ⁅Xelem β r, Yelem β i⁆ = Zelem β i (β i r) := by
  rw [commutator_eq]
  apply Model.ext
  · rfl
  · rfl
  · funext j
    by_cases hj : j = i
    · subst j
      simp [central, Xelem, Yelem, Zelem]
    · simp [central, Xelem, Yelem, Zelem, Pi.single_eq_of_ne hj]

/-- The three independent coordinates, without the multiplication. -/
def coords : Model β ≃ X × (ι → K) × (∀ i, D i) where
  toFun a := (a.r, a.y, a.z)
  invFun b := ⟨b.1, b.2.1, b.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite ι] [Finite K] [Finite X] [∀ i, Finite (D i)] :
    Finite (Model β) := Finite.of_equiv _ (coords β).symm

theorem card [Fintype ι] :
    Nat.card (Model β) = Nat.card X * Nat.card K ^ Nat.card ι * ∏ i, Nat.card (D i) := by
  rw [Nat.card_congr (coords β), Nat.card_prod, Nat.card_prod,
    Nat.card_fun, Nat.card_pi, mul_assoc]

theorem card_eq_pow [Fintype ι] [Module.Finite K X] [∀ i, Module.Finite K (D i)] :
    Nat.card (Model β) = Nat.card K ^
      (Module.finrank K X + Nat.card ι + ∑ i, Module.finrank K (D i)) := by
  rw [card, Module.natCard_eq_pow_finrank (K := K) (V := X), pow_add, pow_add]
  congr 1
  simp_rw [Module.natCard_eq_pow_finrank (K := K) (V := D _)]
  rw [Finset.prod_pow_eq_pow_sum]

theorem central_add (z z' : ∀ i, D i) :
    central β (z + z') = central β z * central β z' := by
  apply Model.ext
  · simp [central]
  · funext i; simp [central]
  · funext i; simp [central]

@[simp] theorem central_zero : central β 0 = 1 := rfl

theorem central_mem_center (z : ∀ i, D i) : central β z ∈ Subgroup.center (Model β) := by
  apply Subgroup.mem_center_iff.mpr
  intro a
  apply Model.ext
  · simp [central]
  · funext i; simp [central]
  · funext i; simp [central, add_comm]

/-- The output subgroup of the model. It may be smaller than the center. -/
def output : Subgroup (Model β) where
  carrier := {a | a.r = 0 ∧ a.y = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by rw [mul_r, ha, hb, add_zero],
      by change a.y + b.y = 0; rw [ha', hb', add_zero]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by rw [inv_r, ha, neg_zero], by change -a.y = 0; rw [ha', neg_zero]⟩

theorem mem_output (a : Model β) : a ∈ output β ↔ a.r = 0 ∧ a.y = 0 := Iff.rfl

theorem eq_central_of_mem {a : Model β} (h : a ∈ output β) : a = central β a.z :=
  Model.ext h.1 h.2 rfl

theorem output_le_center : output β ≤ Subgroup.center (Model β) := by
  intro a ha
  exact (eq_central_of_mem β ha).symm ▸ central_mem_center β a.z

instance : (output β).Normal := Subgroup.normal_of_le_center (output_le_center β)

def outputEquiv : output β ≃ (∀ i, D i) where
  toFun a := a.val.z
  invFun z := ⟨central β z, rfl, rfl⟩
  left_inv a := Subtype.ext (eq_central_of_mem β a.property).symm
  right_inv _ := rfl

theorem card_output [Fintype ι] :
    Nat.card (output β) = ∏ i, Nat.card (D i) := by
  rw [Nat.card_congr (outputEquiv β), Nat.card_pi]

theorem commutator_le_output : commutator (Model β) ≤ output β := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [commutator_eq]
  exact ⟨rfl, rfl⟩

/-- All output coordinates occur as commutators if the maps are onto. -/
theorem commutator_eq_output [Finite ι] (hβ : ∀ i, Function.Surjective (β i)) :
    commutator (Model β) = output β := by
  classical
  let _ := Fintype.ofFinite ι
  refine le_antisymm (commutator_le_output β) ?_
  intro a ha
  have aux (s : Finset ι) :
      central β (∑ i ∈ s, Pi.single i (a.z i)) ∈ commutator (Model β) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, central_add]
      apply (commutator (Model β)).mul_mem _ ih
      obtain ⟨r, hr⟩ := hβ i (a.z i)
      rw [← hr]
      change Zelem β i (β i r) ∈ commutator (Model β)
      rw [← commutator_XY, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hsum : (∑ i, Pi.single i (a.z i)) = a.z := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i a.z
  have h := aux Finset.univ
  rw [hsum, ← eq_central_of_mem β ha] at h
  exact h

section
variable {β}

theorem pow_r (a : Model β) (n : ℕ) : (a ^ n).r = (n : K) • a.r := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_r, ih, Nat.cast_succ, add_smul, one_smul]

theorem pow_y (a : Model β) (n : ℕ) (i : ι) : (a ^ n).y i = (n : K) * a.y i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_y, ih, Nat.cast_succ, add_mul, one_mul]

theorem pow_z (a : Model β) (n : ℕ) (i : ι) :
    (a ^ n).z i = (n : K) • a.z i + (n.choose 2 : K) • (a.y i • β i a.r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_z, ih, pow_r, map_smul, smul_comm (a.y i), Nat.cast_succ,
      Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, add_smul, add_smul, one_smul]
    abel

theorem pow_prime (a : Model β) {p : ℕ} [CharP K p] (hp : p.Prime) (ho : 2 < p) :
    a ^ p = 1 := by
  have h2 : (p.choose 2 : K) = 0 :=
    (CharP.cast_eq_zero_iff K p (p.choose 2)).mpr (hp.dvd_choose_self (by decide) ho)
  apply Model.ext
  · rw [pow_r, CharP.cast_eq_zero, zero_smul, one_r]
  · funext i
    rw [pow_y, CharP.cast_eq_zero, zero_mul, one_y]
  · funext i
    rw [pow_z, CharP.cast_eq_zero, h2, zero_smul, zero_smul, zero_add, one_z]

end

/-- The middle factor, at arbitrary coordinates. -/
def middle (s : ι → K) : Model β := ⟨0, s, 0⟩

theorem Xelem_add (r r' : X) :
    Xelem β (r + r') = Xelem β r * Xelem β r' := by
  apply Model.ext
  · rfl
  · funext i; simp [Xelem]
  · funext i; simp [Xelem]

theorem middle_add (s s' : ι → K) :
    middle β (s + s') = middle β s * middle β s' := by
  apply Model.ext
  · simp [middle]
  · rfl
  · funext i; simp [middle]

theorem Zelem_add [DecidableEq ι] (i : ι) (z z' : D i) :
    Zelem β i (z + z') = Zelem β i z * Zelem β i z' := by
  change central β (Pi.single i (z + z')) =
    central β (Pi.single i z) * central β (Pi.single i z')
  rw [← central_add]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

theorem commutator_X_middle (r : X) (s : ι → K) :
    ⁅Xelem β r, middle β s⁆ = central β (fun i => s i • β i r) := by
  rw [commutator_eq]
  simp [Xelem, middle]

theorem commutator_X_single [DecidableEq ι] (r : X) (i : ι) (a : K) :
    ⁅Xelem β r, middle β (Pi.single i a)⁆ = Zelem β i (a • β i r) := by
  rw [commutator_X_middle]
  change central β _ = central β (Pi.single i _)
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

theorem decompose (a : Model β) :
    a = middle β a.y * Xelem β a.r * central β a.z := by
  apply Model.ext
  · simp [middle, Xelem, central]
  · funext i; simp [middle, Xelem, central]
  · funext i; simp [middle, Xelem, central]

private theorem sum_single [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    {F : Type*} [FunLike F (Model β) G] [MonoidHomClass F (Model β) G] (f f' : F)
    {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    (j : (∀ i, L i) → Model β)
    (hj : ∀ s t, j (s+t) = j s * j t) (h0 : j 0 = 1)
    (hj' : ∀ i t, f (j (Pi.single i t)) = f' (j (Pi.single i t)))
    (z : ∀ i, L i) : f (j z) = f' (j z) := by
  have aux (s : Finset ι) :
      f (j (∑ i ∈ s, Pi.single i (z i))) = f' (j (∑ i ∈ s, Pi.single i (z i))) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, hj, map_mul, map_mul, hj', ih]
  have hz : (∑ i, Pi.single i (z i)) = z := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i z
  simpa only [hz] using aux Finset.univ

theorem ext_generators [Finite ι] [DecidableEq ι] {G : Type*} [Group G]
    {F : Type*} [FunLike F (Model β) G] [MonoidHomClass F (Model β) G]
    (hβ : ∀ i, Function.Surjective (β i)) (f f' : F)
    (hX : ∀ r, f (Xelem β r) = f' (Xelem β r))
    (hY : ∀ i t, f (middle β (Pi.single i t)) = f' (middle β (Pi.single i t))) :
    f = f' := by
  let _ := Fintype.ofFinite ι
  have hZ : ∀ i z, f (Zelem β i z) = f' (Zelem β i z) := by
    intro i z
    obtain ⟨r, rfl⟩ := hβ i z
    rw [← commutator_XY, map_commutatorElement, map_commutatorElement, hX]
    exact congrArg (fun t => ⁅f' (Xelem β r), t⁆) (hY i 1)
  apply DFunLike.ext
  intro a
  rw [decompose β a, map_mul, map_mul, map_mul, map_mul, hX,
      sum_single β f f' (L := fun _ => K) (middle β) (middle_add β) rfl hY a.y,
      sum_single β f f' (L := D) (central β) (central_add β) rfl hZ a.z]

theorem mapEquiv_commutes (β' : ∀ i, X →ₗ[K] D i) (g : X ≃ₗ[K] X) (u : ι → Kˣ)
    (h : ∀ i, D i ≃ₗ[K] D i)
    (compat : ∀ i r, (u i : K) • β' i (g r) = h i (β i r))
    (x : Kˣ) (y : ι → Kˣ) (a : Model β) :
    mapEquiv β β' g u h compat (diag β x y a) =
      diag β' x y (mapEquiv β β' g u h compat a) := by
  apply Model.ext
  · exact map_smul g (x : K) a.r
  · funext i
    exact mul_left_comm (u i : K) (y i : K) (a.y i)
  · funext i
    exact map_smul (h i) ((x : K) * (y i : K)) (a.z i)


/-- The particular separations used to distinguish the generator axes.
The output weights are the products x * y i. -/
structure Separated (x : Kˣ) (y : ι → Kˣ) : Prop where
  x_ne_y : ∀ i, (x : K) ≠ (y i : K)
  y_ne_y : ∀ i j, i ≠ j → (y i : K) ≠ (y j : K)
  z_ne_x : ∀ i, (x : K) * (y i : K) ≠ (x : K)
  z_ne_y : ∀ i j, (x : K) * (y i : K) ≠ (y j : K)

theorem primeScalars (p : ℕ) [Fact p.Prime] :
    ∀ c : ZMod p, ∃ n : ℕ, (n : ZMod p) = c :=
  fun c => ⟨c.val, ZMod.natCast_zmod_val c⟩

private theorem eq_zero_of_scalars {T : Type*} [AddCommGroup T] [Module K T]
    {s t : K} (h : s ≠ t) {v : T} (hv : s • v = t • v) : v = 0 := by
  have he : (s - t) • v = 0 := by rw [sub_smul, hv, sub_self]
  calc
    v = (s - t)⁻¹ • ((s - t) • v) := by rw [inv_smul_smul₀ (sub_ne_zero.mpr h)]
    _ = 0 := by rw [he, smul_zero]

variable (β' : ∀ i, X →ₗ[K] D i) (x : Kˣ) (y : ι → Kˣ)

/-- Isomorphisms in the category with marked automorphism. -/
abbrev MarkedIso :=
  {e : Model β ≃* Model β' // ∀ a, e (diag β x y a) = diag β' x y (e a)}

/-- The admissible changes of coordinates, with both source and target fixed. -/
abbrev Changes :=
  {a : (X ≃ₗ[K] X) × (ι → Kˣ) × (∀ i, D i ≃ₗ[K] D i) //
     ∀ i r, (a.2.1 i : K) • β' i (a.1 r) = a.2.2 i (β i r)}

def toMarked (a : Changes β β') : MarkedIso β β' x y :=
  ⟨mapEquiv β β' a.1.1 a.1.2.1 a.1.2.2 a.2,
   mapEquiv_commutes β β' a.1.1 a.1.2.1 a.1.2.2 a.2 x y⟩

theorem toMarked_injective : Function.Injective (toMarked β β' x y) := by
  rintro ⟨⟨g,u,h⟩, c⟩ ⟨⟨g',u',h'⟩,c'⟩ he
  classical
  have hp (a : Model β) :
      mapEquiv β β' g u h c a = mapEquiv β β' g' u' h' c' a :=
    DFunLike.congr_fun (congrArg Subtype.val he) a
  have hg : g = g' := by
    apply LinearEquiv.ext
    intro r
    exact congrArg Model.r (hp (Xelem β r))
  have hu : u = u' := by
    funext i
    apply Units.ext
    have hh := congrArg (fun a => a.y i) (hp (Yelem β i))
    change (u i : K) * (Pi.single i 1 : ι → K) i = (u' i : K) * (Pi.single i 1 : ι → K) i at hh
    simpa using hh
  have hh : h = h' := by
    funext i
    apply LinearEquiv.ext
    intro z
    have hz := congrArg (fun a => a.z i) (hp (Zelem β i z))
    change h i (Pi.single i z i) = h' i (Pi.single i z i) at hz
    simpa using hz
  exact Subtype.ext (Prod.ext hg (Prod.ext hu hh))

theorem diag_Xelem_eq_pow (r : X) (n : ℕ) (hn : (n : K) = x) :
    diag β x y (Xelem β r) = Xelem β r ^ n := by
  apply Model.ext
  · rw [diag_r, pow_r, hn]
  · funext i; simp [pow_y, Xelem]
  · funext i; simp [pow_z, Xelem]

theorem diag_Yelem_eq_pow [DecidableEq ι] (i : ι) (n : ℕ) (hn : (n : K) = y i) :
    diag β x y (Yelem β i) = Yelem β i ^ n := by
  apply Model.ext
  · simp [pow_r, Yelem]
  · funext j
    by_cases hj : j = i
    · subst j; rw [diag_y, pow_y, hn]
    · simp [pow_y, Yelem, Pi.single_eq_of_ne hj]
  · funext j; simp [pow_z, Yelem]

theorem Yelem_pow [DecidableEq ι] (i : ι) (n : ℕ) :
    Yelem β i ^ n = middle β (Pi.single i (n : K)) := by
  apply Model.ext
  · simp [Yelem, middle, pow_r]
  · funext j
    by_cases hj : j = i
    · subst j; simp [pow_y, Yelem, middle]
    · simp [pow_y, Yelem, middle, Pi.single_eq_of_ne hj]
  · funext j; simp [pow_z, Yelem, middle]

theorem middle_single_pow [DecidableEq ι] (i : ι) (t : K) (n : ℕ) :
    middle β (Pi.single i t) ^ n = middle β (Pi.single i ((n : K) * t)) := by
  apply Model.ext
  · simp [middle, pow_r]
  · funext j
    by_cases hj : j = i
    · subst j; simp [pow_y, middle]
    · simp [pow_y, middle, Pi.single_eq_of_ne hj]
  · funext j; simp [pow_z, middle]

variable (hK : ∀ c : K, ∃ n : ℕ, (n : K) = c) (hs : Separated x y)
    (e : MarkedIso β β' x y)

include hK hs in
theorem map_Xelem (r : X) :
    e.val (Xelem β r) = Xelem β' (e.val (Xelem β r)).r := by
  obtain ⟨n, hn⟩ := hK (x : K)
  let a := e.val (Xelem β r)
  have hdiag : diag β' x y a = a ^ n := by
    unfold a
    rw [← e.property, diag_Xelem_eq_pow β x y r n hn, map_pow]
  have hy (i : ι) : a.y i = 0 := by
    have h := congrArg (fun v => v.y i) hdiag
    rw [diag_y, pow_y, hn] at h
    exact eq_zero_of_scalars (hs.x_ne_y i).symm h
  apply Model.ext
  · rfl
  · exact funext hy
  · funext i
    have h := congrArg (fun v => v.z i) hdiag
    rw [diag_z, pow_z, hn, hy i, zero_smul, smul_zero, add_zero] at h
    exact eq_zero_of_scalars (hs.z_ne_x i) h

include hK hs in
theorem map_Yelem [DecidableEq ι] (i : ι) :
    e.val (Yelem β i) = middle β' (Pi.single i ((e.val (Yelem β i)).y i)) := by
  obtain ⟨n, hn⟩ := hK (y i : K)
  let a := e.val (Yelem β i)
  have hdiag : diag β' x y a = a ^ n := by
    unfold a
    rw [← e.property, diag_Yelem_eq_pow β x y i n hn, map_pow]
  have hr : a.r = 0 := by
    have h := congrArg Model.r hdiag
    rw [diag_r, pow_r, hn] at h
    exact eq_zero_of_scalars (hs.x_ne_y i) h
  apply Model.ext
  · exact hr
  · funext j
    change a.y j = (Pi.single i (a.y i) : ι → K) j
    by_cases hj : j = i
    · subst j; simp
    · have h := congrArg (fun v => v.y j) hdiag
      rw [diag_y, pow_y, hn] at h
      rw [Pi.single_eq_of_ne hj]
      exact eq_zero_of_scalars (hs.y_ne_y j i hj) h
  · funext j
    have h := congrArg (fun v => v.z j) hdiag
    rw [diag_z, pow_z, hn, hr, map_zero, smul_zero, smul_zero, add_zero] at h
    exact eq_zero_of_scalars (hs.z_ne_y j i) h


private theorem axis_equiv {T : Type*} [AddCommGroup T] [Module K T] [Finite T]
    (hscalar : ∀ c : K, ∃ n : ℕ, (n : K) = c)
    (s : T → Model β) (t : T → Model β') (p : Model β' → T)
    (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    (hsa : ∀ u v, s (u+v) = s u * s v)
    (hta : ∀ u v, t (u+v) = t u * t v)
    (hsi : Function.Injective s) (hti : Function.Injective t)
    (he : ∀ u, e.val (s u) = t (p (e.val (s u)))) :
    ∃ g : T ≃ₗ[K] T, ∀ u, e.val (s u) = t (g u) := by
  let f : T →+ T := {
    toFun u := p (e.val (s u))
    map_zero' := by
      apply hti
      rw [← he, hs0, map_one, ht0]
    map_add' u v := by
      apply hti
      rw [← he, hta, ← he, ← he, hsa, map_mul] }
  let g : T →ₗ[K] T := {
    f with
    map_smul' := by
      intro c u
      obtain ⟨n,rfl⟩ := hscalar c
      exact map_natCast_smul f K K n u }
  have hi : Function.Injective g := by
    intro u v huv
    apply hsi
    apply e.val.injective
    rw [he u, he v]
    exact congrArg t huv
  exact ⟨LinearEquiv.ofBijective g ⟨hi, Finite.injective_iff_surjective.mp hi⟩, he⟩

theorem Zelem_injective [DecidableEq ι] (i : ι) :
    Function.Injective (Zelem β i) := by
  intro z w hw
  simpa [Zelem] using congrArg (fun a => a.z i) hw

section
variable [DecidableEq ι]

include hK hs in
theorem map_middle_single (i : ι) (t : K) :
    e.val (middle β (Pi.single i t)) =
      middle β' (Pi.single i ((e.val (Yelem β i)).y i * t)) := by
  obtain ⟨n,rfl⟩ := hK t
  conv_lhs =>
    rw [← Yelem_pow, map_pow, map_Yelem β β' x y hK hs e, middle_single_pow, mul_comm]

include hK hs in
theorem y_unit (i : ι) : (e.val (Yelem β i)).y i ≠ 0 := by
  intro h
  have h' := map_Yelem β β' x y hK hs e i
  rw [h, Pi.single_zero] at h'
  have hy : Yelem β i = 1 := by
    apply e.val.injective
    rw [map_one]; exact h'
  have h1 : (1 : K) = 0 := by
    simpa [Yelem] using congrArg (fun a => a.y i) hy
  exact one_ne_zero h1

include hK hs in
theorem map_Zelem_apply (i : ι) (r : X) :
    e.val (Zelem β i (β i r)) = Zelem β' i
      ((e.val (Yelem β i)).y i • β' i (e.val (Xelem β r)).r) := by
  rw [← commutator_XY, map_commutatorElement]
  conv_lhs =>
    rw [map_Xelem β β' x y hK hs e, map_Yelem β β' x y hK hs e, commutator_X_single]

include hK hs in
theorem map_Zelem (hβ : ∀ i, Function.Surjective (β i)) (i : ι) (z : D i) :
    e.val (Zelem β i z) = Zelem β' i ((e.val (Zelem β i z)).z i) := by
  obtain ⟨r,rfl⟩ := hβ i z
  rw [map_Zelem_apply β β' x y hK hs e]
  simp [Zelem]

end

include hK hs in
theorem toMarked_surjective [Finite ι] [Finite X] [∀ i, Finite (D i)]
    (hβ : ∀ i, Function.Surjective (β i)) :
    Function.Surjective (toMarked β β' x y) := by
  classical
  intro e
  obtain ⟨g,hg⟩ := axis_equiv β β' x y e hK
    (Xelem β) (Xelem β') Model.r rfl rfl (Xelem_add β) (Xelem_add β')
    (fun _ _ h => congrArg Model.r h) (fun _ _ h => congrArg Model.r h)
    (map_Xelem β β' x y hK hs e)
  let u : ι → Kˣ := fun i =>
    Units.mk0 ((e.val (Yelem β i)).y i) (y_unit β β' x y hK hs e i)
  have haxis (i : ι) : ∃ h : D i ≃ₗ[K] D i, ∀ z, e.val (Zelem β i z) = Zelem β' i (h z) :=
    axis_equiv β β' x y e hK (Zelem β i) (Zelem β' i) (fun a => a.z i)
      (by simp [Zelem]; rfl) (by simp [Zelem]; rfl) (Zelem_add β i) (Zelem_add β' i)
      (Zelem_injective β i) (Zelem_injective β' i) (map_Zelem β β' x y hK hs e hβ i)
  choose h hh using haxis
  have compat (i : ι) (r : X) : (u i : K) • β' i (g r) = h i (β i r) := by
    have hc := map_Zelem_apply β β' x y hK hs e i r
    rw [hh, hg] at hc
    exact (Zelem_injective β' i hc).symm
  refine ⟨⟨(g, u, h), compat⟩, Subtype.ext ?_⟩
  change mapEquiv β β' g u h compat = e.val
  apply ext_generators β hβ
  · intro r
    rw [hg]
    apply Model.ext
    · rfl
    · funext i
      change (u i : K) * 0 = 0
      rw [mul_zero]
    · funext i
      exact map_zero (h i)
  · intro i t
    rw [map_middle_single β β' x y hK hs e]
    apply Model.ext
    · exact map_zero g
    · funext j
      change (u j : K) * (Pi.single i t : ι → K) j =
        (Pi.single i ((u i : K) * t) : ι → K) j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    · funext j
      exact map_zero (h j)

/-- The action on the commutator maps has exactly the model isomorphisms,
including stabilizers. The prime-field condition is explicit. -/
noncomputable def isoEquiv [Finite ι] [Finite X] [∀ i, Finite (D i)]
    (hscalar : ∀ c : K, ∃ n : ℕ, (n : K) = c)
    (hsep : Separated x y) (hβ : ∀ i, Function.Surjective (β i)) :
    Changes β β' ≃ MarkedIso β β' x y :=
  Equiv.ofBijective (toMarked β β' x y)
    ⟨toMarked_injective β β' x y, toMarked_surjective β β' x y hscalar hsep hβ⟩

/-- Change the chosen lifts of the top coordinates by an additive map into the output. -/
def shear (f : (X × (ι → K)) →+ (∀ i, D i)) : MulAut (Model β) where
  toFun a := ⟨a.r, a.y, a.z + f (a.r, a.y)⟩
  invFun a := ⟨a.r, a.y, a.z - f (a.r, a.y)⟩
  left_inv a := Model.ext rfl rfl (add_sub_cancel_right _ _)
  right_inv a := Model.ext rfl rfl (sub_add_cancel _ _)
  map_mul' a b := by
    apply Model.ext
    · rfl
    · rfl
    · funext i
      change a.z i + b.z i + b.y i • β i a.r + f ((a.r, a.y) + (b.r, b.y)) i =
        a.z i + f (a.r, a.y) i + (b.z i + f (b.r, b.y) i) + b.y i • β i a.r
      rw [map_add, Pi.add_apply]
      abel

@[simp] theorem shear_r (f : (X × (ι → K)) →+ (∀ i, D i)) (a : Model β) :
    (shear β f a).r = a.r := rfl

@[simp] theorem shear_y (f : (X × (ι → K)) →+ (∀ i, D i)) (a : Model β) :
    (shear β f a).y = a.y := rfl

@[simp] theorem shear_z (f : (X × (ι → K)) →+ (∀ i, D i)) (a : Model β) (i : ι) :
    (shear β f a).z i = a.z i + f (a.r, a.y) i := rfl

@[simp] theorem shear_central (f : (X × (ι → K)) →+ (∀ i, D i)) (z : ∀ i, D i) :
    shear β f (central β z) = central β z := by
  refine Model.ext rfl rfl ?_
  change z + f 0 = z
  rw [map_zero, add_zero]

include hK in
/-- Lifts with the given actions on top and output differ from the diagonal
action by a linear map on the top. -/
theorem lift_residual (a : MulAut (Model β))
    (hr : ∀ v, (a v).r = (x : K) • v.r)
    (hy : ∀ v i, (a v).y i = (y i : K) * v.y i)
    (hz : ∀ z i, (a (central β z)).z i = ((x : K) * (y i : K)) • z i) :
    ∃ s : (X × (ι → K)) →ₗ[K] (∀ i, D i), ∀ v i,
      (a v).z i = s (v.r, v.y) i + ((x : K) * (y i : K)) • v.z i := by
  let b (v : X × (ι → K)) : Model β := ⟨v.1, v.2, 0⟩
  let t (v : X × (ι → K)) := (a (b v)).z
  have hform (v : Model β) (i : ι) :
      (a v).z i = t (v.r, v.y) i + ((x : K) * (y i : K)) • v.z i := by
    have hv : v = b (v.r, v.y) * central β v.z := by
      apply Model.ext
      · simp [b, central]
      · funext j; simp [b, central]
      · funext j; simp [b, central]
    conv_lhs => rw [hv, map_mul, mul_z, hz, hy]
    simp [central, t]
  have ht (v w : X × (ι → K)) : t (v+w) = t v + t w := by
    funext i
    have h := hform (b v * b w) i
    rw [map_mul, mul_z, hy, hr, mul_z, map_smul] at h
    change t v i + t w i + ((y i : K) * w.2 i) • (x : K) • β i v.1 =
      t (v+w) i + ((x : K) * (y i : K)) • (0 + 0 + w.2 i • β i v.1) at h
    rw [zero_add, zero_add, smul_comm, ← mul_smul, ← mul_smul, mul_assoc] at h
    exact (add_right_cancel h).symm
  let u : (X × (ι → K)) →+ (∀ i, D i) := {
    toFun := t
    map_zero' := by
      change (a 1).z = 0
      rw [map_one]; rfl
    map_add' := ht }
  let s : (X × (ι → K)) →ₗ[K] (∀ i, D i) := {
    u with
    map_smul' := by
      intro c v
      obtain ⟨n, rfl⟩ := hK c
      exact map_natCast_smul u K K n v }
  exact ⟨s, hform⟩

private theorem inverse_difference {T : Type*} [AddCommGroup T] [Module K T]
    {c m : K} (hne : m ≠ c) (v : T) :
    (c-m)⁻¹ • (c • v) = v + m • ((c-m)⁻¹ • v) := by
  rw [← sub_eq_iff_eq_add, smul_comm m, ← smul_sub, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.mpr hne.symm)]

include hs in
/-- On each output coordinate invert the difference of its weight and the
operator on the top. This produces the required change of lifts. -/
theorem solve_shear (s : (X × (ι → K)) →ₗ[K] (∀ i, D i)) :
    ∃ f : (X × (ι → K)) →+ (∀ i, D i), ∀ (v : X × (ι → K)) i,
      f ((x : K) • v.1, fun j => (y j : K) * v.2 j) i =
        s v i + ((x : K) * (y i : K)) • f v i := by
  let m (i : ι) := (x : K) * (y i : K)
  let T (i : ι) (v : X × (ι → K)) : X × (ι → K) :=
    (((x : K) - m i)⁻¹ • v.1, fun j => ((y j : K) - m i)⁻¹ * v.2 j)
  have hT (i : ι) (v w : X × (ι → K)) : T i (v+w) = T i v + T i w := by
    apply Prod.ext
    · exact smul_add _ _ _
    · exact funext fun j => mul_add _ _ _
  let f : (X × (ι → K)) →+ (∀ i, D i) := {
    toFun v i := s (T i v) i
    map_zero' := by
      funext i
      change s (T i 0) i = 0
      have h0 : T i 0 = 0 := by
        apply Prod.ext
        · exact smul_zero _
        · exact funext fun j => mul_zero _
      rw [h0, map_zero]; rfl
    map_add' := by
      intro v w
      funext i
      change s (T i (v+w)) i = s (T i v) i + s (T i w) i
      rw [hT, map_add, Pi.add_apply] }
  refine ⟨f, ?_⟩
  intro v i
  let w : X × (ι → K) := ((x : K) • v.1, fun j => (y j : K) * v.2 j)
  have he : T i w = v + m i • T i v := by
    apply Prod.ext
    · exact inverse_difference (hs.z_ne_x i) v.1
    · exact funext fun j => inverse_difference (hs.z_ne_y i j) (v.2 j)
  change s (T i w) i = s v i + m i • s (T i v) i
  rw [he, map_add, map_smul, Pi.add_apply, Pi.smul_apply]

include hK hs in
/-- Every automorphism inducing the specified diagonal actions on top and
output is conjugate to the marked automorphism by a shear. -/
theorem conjugate_lift (a : MulAut (Model β))
    (hr : ∀ v, (a v).r = (x : K) • v.r)
    (hy : ∀ v i, (a v).y i = (y i : K) * v.y i)
    (hz : ∀ z i, (a (central β z)).z i = ((x : K) * (y i : K)) • z i) :
    ∃ f : (X × (ι → K)) →+ (∀ i, D i), ∀ v,
      shear β f (diag β x y v) = a (shear β f v) := by
  obtain ⟨s, hs'⟩ := lift_residual β x y hK a hr hy hz
  obtain ⟨f, hf⟩ := solve_shear x y hs s
  refine ⟨f, fun v => ?_⟩
  apply Model.ext
  · rw [shear_r, diag_r, hr, shear_r]
  · funext i; rw [shear_y, diag_y, hy, shear_y]
  · funext i
    rw [shear_z, diag_z, hs', shear_r, shear_y, shear_z, smul_add]
    change ((x : K) * (y i : K)) • v.z i +
      f ((x : K) • v.r, fun j => (y j : K) * v.y j) i = _
    rw [hf (v.r, v.y) i]
    abel

include hK hs in
/-- There is no nonzero commuting shear, even without finiteness assumptions. -/
theorem commuting_shear_eq_zero (f : (X × (ι → K)) →+ (∀ i, D i))
    (he : ∀ v, shear β f (diag β x y v) = diag β x y (shear β f v)) : f = 0 := by
  apply AddMonoidHom.ext
  intro v
  funext i
  let m := (x : K) * (y i : K)
  let w : X × (ι → K) :=
    (((x : K) - m)⁻¹ • v.1, fun j => ((y j : K) - m)⁻¹ * v.2 j)
  have hw : ((x : K) • w.1, fun j => (y j : K) * w.2 j) = v + m • w := by
    apply Prod.ext
    · exact (smul_comm (x : K) ((x : K) - m)⁻¹ v.1).trans
        (inverse_difference (hs.z_ne_x i) v.1)
    · exact funext fun j => (mul_left_comm (y j : K) ((y j : K) - m)⁻¹ (v.2 j)).trans
        (inverse_difference (hs.z_ne_y i j) (v.2 j))
  have h := congrArg (fun a => a.z i) (he ⟨w.1, w.2, 0⟩)
  change m • (0 : D i) + f ((x : K) • w.1, fun j => (y j : K) * w.2 j) i =
    m • (0 + f w i) at h
  have hfm : f (m • w) = m • f w := by
    obtain ⟨n, hn⟩ := hK m
    rw [← hn]
    exact map_natCast_smul f K K n w
  rw [smul_zero, zero_add, zero_add, hw, map_add, hfm, Pi.add_apply, Pi.smul_apply] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

end Model
end Porc

namespace Porc.Model

variable {p : ℕ} [Fact p.Prime] {ι X : Type*} {D : ι → Type*}
  [AddCommGroup X] [Module (ZMod p) X]
  [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
  (β : ∀ i, X →ₗ[ZMod p] D i) (x : (ZMod p)ˣ) (y : ι → (ZMod p)ˣ)

theorem char_X (φ : X →ₗ[ZMod p] ZMod p) :
    Top.IsChar p (diag β x y) x (fun v => φ v.r) := by
  constructor
  · exact fun v w => map_add φ v.r w.r
  · exact fun v => map_smul φ (x : ZMod p) v.r

theorem char_Y (i : ι) :
    Top.IsChar p (diag β x y) (y i) (fun v => v.y i) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem mem_K_implies {a : (ZMod p)ˣ} {v : Model β}
    (hv : v ∈ Top.K p (diag β x y) a) :
    (a = x → v.r = 0) ∧ (∀ i, a = y i → v.y i = 0) := by
  constructor
  · rintro rfl
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod p) v.r).mp
    exact fun φ => (char_X β _ y φ).zero_of_mem_K hv
  · rintro i rfl
    exact (char_Y β x y i).zero_of_mem_K hv

variable [Finite ι] (hs : Separated x y) (hβ : ∀ i, Function.Surjective (β i))

include hβ in
theorem output_le_K (a : (ZMod p)ˣ) : output β ≤ Top.K p (diag β x y) a := by
  rw [← commutator_eq_output β hβ, commutator_def, Subgroup.commutator_le]
  intro u _ v _
  rw [commutatorElement_def, mul_assoc (u * v), ← mul_inv_rev]
  exact Top.comm_mem_K p (diag β x y) a u v

include hβ in
theorem D_eq_output : Top.D p (diag β x y) = output β := by
  refine le_antisymm ?_ (fun v hv => (Top.mem_D p _).mpr fun a => output_le_K β x y hβ a hv)
  intro v hv
  have h := (Top.mem_D p _).mp hv
  exact ⟨(mem_K_implies β x y (h x)).1 rfl,
    funext fun i => (mem_K_implies β x y (h (y i))).2 i rfl⟩

omit [Finite ι] in
private theorem char_vanish_of_ne {a b : (ZMod p)ˣ} {χ : Model β → ZMod p}
    (hχ : Top.IsChar p (diag β x y) a χ) (hab : a ≠ b) {v : Model β}
    (hv : diag β x y v = v ^ (b : ZMod p).val) : χ v = 0 := by
  have he := hχ.scalar v
  rw [hv, hχ.pow, ZMod.natCast_zmod_val] at he
  exact eq_zero_of_scalars (show (a : ZMod p) ≠ (b : ZMod p) from
    fun h => hab (Units.ext h)) he.symm

include hβ in
theorem mem_K_iff (a : (ZMod p)ˣ) (v : Model β) :
    v ∈ Top.K p (diag β x y) a ↔ (a = x → v.r = 0) ∧ (∀ i, a = y i → v.y i = 0) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨mem_K_implies β x y, ?_⟩
  rintro ⟨hr, hy⟩
  apply (Top.mem_K p _ _).mpr
  intro χ hχ
  have hX : χ (Xelem β v.r) = 0 := by
    by_cases h : a = x
    · rw [hr h]
      exact hχ.one
    · exact char_vanish_of_ne β x y hχ h
        (diag_Xelem_eq_pow β x y v.r _ (ZMod.natCast_zmod_val _))
  have hZ : χ (central β v.z) = 0 :=
    hχ.zero_of_mem_K (output_le_K β x y hβ a ⟨rfl, rfl⟩)
  have hY (i : ι) : χ (middle β (Pi.single i (v.y i))) = 0 := by
    by_cases h : a = y i
    · rw [hy i h, Pi.single_zero]
      exact hχ.one
    · have ht : χ (Yelem β i) = 0 := char_vanish_of_ne β x y hχ h
        (diag_Yelem_eq_pow β x y i _ (ZMod.natCast_zmod_val _))
      have hpow := hχ.pow (Yelem β i) (v.y i).val
      rwa [Yelem_pow, ZMod.natCast_zmod_val, ht, mul_zero] at hpow
  have aux (s : Finset ι) : χ (middle β (∑ i ∈ s, Pi.single i (v.y i))) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hχ.one
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, middle_add, hχ.mul, hY, ih, zero_add]
  have hsum : (∑ i, Pi.single i (v.y i)) = v.y := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i v.y
  have hm := aux Finset.univ
  rw [hsum] at hm
  rw [decompose β v, hχ.mul, hχ.mul, hm, hX, hZ, zero_add, zero_add]

omit [Finite ι] in
private theorem card_quotient_K_of_coord {T : Type*} [AddCommGroup T]
    (a : (ZMod p)ˣ) (f : Model β → T) (hm : ∀ v w, f (v*w) = f v + f w)
    (hf : Function.Surjective f) (hk : ∀ v, v ∈ Top.K p (diag β x y) a ↔ f v = 0) :
    Nat.card (Model β ⧸ Top.K p (diag β x y) a) = Nat.card T := by
  let q : Model β →* Multiplicative T :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (f v))
      (fun v w => congrArg Multiplicative.ofAdd (hm v w))
  have hq : Function.Surjective q := Multiplicative.ofAdd.surjective.comp hf
  have he : Top.K p (diag β x y) a = q.ker := Subgroup.ext hk
  exact Nat.card_congr (((QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq)).toEquiv.trans Multiplicative.toAdd)

include hs hβ in
theorem e_x [Finite X] :
    Top.e p (diag β x y) x = Module.finrank (ZMod p) X := by
  have h := card_quotient_K_of_coord β x y x Model.r (fun _ _ => rfl)
    (fun r => ⟨Xelem β r, rfl⟩) (by
      intro v
      rw [mem_K_iff β x y hβ]
      exact ⟨fun h => h.1 rfl, fun hv => ⟨fun _ => hv, fun i he =>
        (hs.x_ne_y i (congrArg Units.val he)).elim⟩⟩)
  rw [Top.e, h, Module.natCard_eq_pow_finrank (K := ZMod p) (V := X), Nat.card_zmod,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

include hs hβ in
theorem e_y (i : ι) : Top.e p (diag β x y) (y i) = 1 := by
  have h := card_quotient_K_of_coord β x y (y i) (fun v => v.y i) (fun _ _ => rfl)
    (fun t => ⟨middle β (fun _ => t), rfl⟩) (by
      intro v
      rw [mem_K_iff β x y hβ]
      refine ⟨fun h => h.2 i rfl, fun hv => ⟨?_, ?_⟩⟩
      · exact fun he => (hs.x_ne_y i (congrArg Units.val he.symm)).elim
      · intro j he
        have hij : i = j := by
          by_contra hne
          exact hs.y_ne_y i j hne (congrArg Units.val he)
        rwa [← hij])
  rw [Top.e, h, Nat.card_zmod]
  simpa using Nat.log_pow (Fact.out : p.Prime).one_lt 1

include hβ in
theorem e_other (a : (ZMod p)ˣ) (ha : a ≠ x) (hay : ∀ i, a ≠ y i) :
    Top.e p (diag β x y) a = 0 := by
  have he : Top.K p (diag β x y) a = ⊤ := by
    apply top_unique
    intro v _
    exact (mem_K_iff β x y hβ a v).mpr ⟨fun h => (ha h).elim, fun i h => (hay i h).elim⟩
  rw [Top.e, he, ← Subgroup.index_eq_card, Subgroup.index_top, Nat.log_one_right]

end Porc.Model

#print axioms Porc.Model.card_eq_pow
#print axioms Porc.Model.commutator_eq_output
#print axioms Porc.Model.pow_prime
#print axioms Porc.Model.isoEquiv
#print axioms Porc.Model.conjugate_lift
#print axioms Porc.Model.commuting_shear_eq_zero
#print axioms Porc.Model.D_eq_output
#print axioms Porc.Model.e_x
#print axioms Porc.Model.e_y
#print axioms Porc.Model.e_other
