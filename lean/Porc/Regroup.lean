import Porc.Measurement
import Porc.ExactMass

/-! Section 6, the change of variables from the marked extension summands
to the residual sum. Each output family is the actual image of the labels
of the object in question. The original row index b is retained while the
Möbius index y and Gaussian correction u are replaced by j = u + y. -/

set_option autoImplicit false
noncomputable section
namespace Porc.Regroup

open Finset Filter
open scoped Classical

section Arrays

variable {S C Ω : Type*} [Fintype C] [Fintype Ω]

/-- The three arrays (b,u,y) before grouping by j. -/
def preChoices (π : S → C) (σ : S → Ω) (v : C → ℕ) (R : ℕ) :
    Finset ((Ω → ℕ) × (Ω → ℕ) × (Ω → ℕ)) :=
  let r := R + ∑ c, v c
  ((Product.vectors Ω r) ×ˢ (Product.vectors Ω r) ×ˢ (Product.vectors Ω r)).filter fun t =>
    (∀ x, t.1 (σ x) = v (π x)) ∧
      (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) ≤ r

@[simp] theorem mem_preChoices {π : S → C} {σ : S → Ω} {v : C → ℕ} {R : ℕ}
    {t : (Ω → ℕ) × (Ω → ℕ) × (Ω → ℕ)} :
    t ∈ preChoices π σ v R ↔
      (∀ x, t.1 (σ x) = v (π x)) ∧
      (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) ≤ R + ∑ c, v c := by
  simp only [preChoices, mem_filter, mem_product, Product.mem_vectors]
  exact ⟨And.right, fun h => ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

/-- Splitting j into two nonnegative arrays is equivalent to the independent
choice of a number between 0 and j in each coordinate. The residual is
passed to the summand, so its conservation is part of this identity. -/
theorem sum_preChoices (π : S → C) (σ : S → Ω) (v : C → ℕ) (R : ℕ)
    {K : Type*} [AddCommMonoid K]
    (f : (Ω → ℕ) → (Ω → ℕ) → (Ω → ℕ) → ℕ → K) :
    (∑ t ∈ preChoices π σ v R,
      f t.1 t.2.1 t.2.2
        (R + (∑ c, v c) - (∑ a, t.1 a) - (∑ a, t.2.1 a) - (∑ a, t.2.2 a))) =
    ∑ z ∈ Product.choices π σ v R, ∑ y : ∀ a, Fin (z.2 a + 1),
      f z.1 (fun a => z.2 a - (y a).val) (fun a => (y a).val)
        (R + (∑ c, v c) - (∑ a, z.1 a) - (∑ a, z.2 a)) := by
  let I := fun z : (Ω → ℕ) × (Ω → ℕ) => (univ : Finset (∀ a, Fin (z.2 a + 1)))
  let idx := Σ z : (Ω → ℕ) × (Ω → ℕ), ∀ a, Fin (z.2 a + 1)
  let toTriple := fun l : idx =>
    (l.1.1, (fun a => l.1.2 a - (l.2 a).val), fun a => (l.2 a).val)
  let F := fun l : idx => f l.1.1 (fun a => l.1.2 a - (l.2 a).val) (fun a => (l.2 a).val)
    (R + (∑ c, v c) - (∑ a, l.1.1 a) - (∑ a, l.1.2 a))
  have hsplit (j : Ω → ℕ) (y : ∀ a, Fin (j a + 1)) :
      (∑ a, (j a - (y a).val)) + (∑ a, (y a).val) = ∑ a, j a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a _ => Nat.sub_add_cancel (Nat.le_of_lt_succ (y a).isLt))
  symm
  trans ∑ l ∈ (Product.choices π σ v R).sigma I, F l
  · rw [sum_sigma]
  refine sum_bij (fun l _ => toTriple l) ?_ ?_ ?_ ?_
  · rintro ⟨⟨b,j⟩,y⟩ hl
    obtain ⟨hP,hb⟩ := Product.mem_choices.mp (mem_sigma.mp hl).1
    refine mem_preChoices.mpr ⟨hP, ?_⟩
    dsimp only [toTriple] at *
    rw [add_assoc, hsplit j y]
    exact hb
  · rintro ⟨⟨b,j⟩,y⟩ _ ⟨⟨b',j'⟩,y'⟩ _ he
    simp only [toTriple, Prod.mk.injEq] at he
    obtain ⟨rfl, hu, hy⟩ := he
    have hj : j = j' := by
      funext a
      have h₁ := congrFun hu a
      have h₂ := congrFun hy a
      have h₃ : (y a).val < j a + 1 := (y a).isLt
      have h₄ : (y' a).val < j' a + 1 := (y' a).isLt
      omega
    subst j'
    have hyy : y = y' := funext fun a => Fin.ext (congrFun hy a)
    subst y'
    rfl
  · rintro ⟨b,u,y⟩ ht
    obtain ⟨hP,hb⟩ := mem_preChoices.mp ht
    let j := fun a => u a + y a
    let y' : ∀ a, Fin (j a + 1) := fun a => ⟨y a, by unfold j; omega⟩
    refine ⟨⟨⟨b,j⟩,y'⟩, mem_sigma.mpr ⟨Product.mem_choices.mpr ⟨hP, ?_⟩, mem_univ _⟩, ?_⟩
    · dsimp only [j] at *
      rw [sum_add_distrib, ← add_assoc]
      exact hb
    · simp [toTriple, j, y']
  · rintro ⟨⟨b,j⟩,y⟩ _
    dsimp only [F, toTriple]
    rw [Nat.sub_sub (R + (∑ c, v c) - ∑ a, b a) _ _, hsplit j y]

end Arrays

section Factors

variable {Ω : Type*} [Fintype Ω]

/-- For B=A/Y the marked mass in coordinate a is q^(-y e) times a
Gaussian coefficient in H = θ + e. Its Möbius weight and the scalar from
the expansion at the inflation dimension θ−y are included here. -/
def preFactor (q : ℕ) (θ : Ω → ℤ) (e b u y : Ω → ℕ) : ℚ :=
  ∏ a, Gaussian.mu q (y a) *
    ((q : ℚ)^(-((y a : ℤ)*(e a : ℤ))) * Gaussian.coeff q ((θ a).toNat + e a) (y a)) *
    Gaussian.expanded q (θ a - (y a : ℤ)) (e a) (b a) (u a)

theorem sum_preFactor {q : ℕ} (hq : 2 ≤ q) (θ : Ω → ℤ) (hθ : ∀ a, 0 ≤ θ a)
    (e b j : Ω → ℕ) :
    (∑ y : ∀ a, Fin (j a + 1), preFactor q θ e b (fun a => j a - (y a).val)
      (fun a => (y a).val)) =
    Product.factor (q : ℚ) (Gaussian.mu q) (Gaussian.G q) b j θ := by
  let H := fun a => (θ a).toNat + e a
  have hh (a) : (H a : ℤ) - e a = θ a := by simp [H, Int.toNat_of_nonneg (hθ a)]
  have h := Gaussian.regroup_product hq H e b j
  simp only [Gaussian.marked, hh] at h
  exact h

/-- Regrouping for a single marked quotient B. The statement already
contains the remaining dimension of B as the argument of its weight. -/
theorem regroup_one {S C : Type*} [Fintype C] (π : S → C) (σ : S → Ω)
    {q : ℕ} (hq : 2 ≤ q) (θ : Ω → ℤ) (hθ : ∀ a, 0 ≤ θ a)
    (e : Ω → ℕ) (w : ℕ → ℚ) (v : C → ℕ) (R : ℕ) :
    (∑ t ∈ preChoices π σ v R,
      w (R + (∑ c, v c) - (∑ a, t.1 a) - (∑ a, t.2.1 a) - (∑ a, t.2.2 a)) *
        preFactor q θ e t.1 t.2.1 t.2.2) =
    ∑ z ∈ Product.choices π σ v R,
      w (R + (∑ c, v c) - (∑ a, z.1 a) - (∑ a, z.2 a)) *
        Product.factor (q : ℚ) (Gaussian.mu q) (Gaussian.G q) z.1 z.2 θ := by
  rw [sum_preChoices π σ v R (fun b u y n => w n * preFactor q θ e b u y)]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, sum_preFactor hq θ hθ]

end Factors

open Measurement

/-- The top multiplicity at a visible product, before the identity shift. -/
def e (p : ℕ) (z : Item p) (a : Out z) : ℕ :=
  @Top.e _ z.obj.out.val.2 p (GroupHistogram.automorphism z.obj.out) a.val

theorem theta_nonneg (p : ℕ) (z : Item p) (a : Out z) : 0 ≤ θ p z a := by
  unfold θ
  split
  · unfold eigendim
    exact Int.natCast_nonneg _
  · exact le_rfl

/-- The full mass just before applying the scalar convolution, with
separate b,u,y arrays on the actual output set of every item. -/
def pre (r : ℕ) (v : Target → ℕ) (p : ℕ) : ℚ :=
  ∑ z ∈ items p, ∑ t ∈ preChoices π (σ p z) v r,
    wt p z (r + (∑ i, v i) - (∑ a, t.1 a) - (∑ a, t.2.1 a) - (∑ a, t.2.2 a)) *
      preFactor p (θ p z) (e p z) t.1 t.2.1 t.2.2

theorem pre_eq_raw_at (r : ℕ) (v : Target → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    pre r v p = raw r v p := by
  unfold pre raw Product.rawSum
  exact sum_congr rfl (fun z _ =>
    regroup_one π (σ p z) hp (θ p z) (theta_nonneg p z) (e p z) (wt p z) v r)

theorem pre_eq_raw (r : ℕ) (v : Target → ℕ) : pre r v =ᶠ[onePrimes] raw r v := by
  filter_upwards [onePrimes_le (eventually_ge_atTop 2)] with p hp
  exact pre_eq_raw_at r v hp

section Unrestricted
open Cocycle ExactMass Gaussian Module GroupHistogram

variable {ι G : Type*} [Fintype ι] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Without a maximality test we count all independent frames, dividing by
the orders of the two endpoint groups and the shears. -/
def unrestricted (Q : Type*) (g : MulAut G) (w : ι → (ZMod p)ˣ) (y : ι → ℕ) : ℚ :=
  ((Nat.card (Data g w y) : ℚ) / Nat.card (Endpoints (ZMod p) Q y)) /
      Nat.card (Shears (Shear g w) y)

/-- The unrestricted analogue of (1), for a marked kernel in D. -/
theorem unrestricted_eq (Q : Type*) (g : MulAut G) (w : ι → (ZMod p)ˣ) (y : ι → ℕ) :
    unrestricted Q g w y = ((1 : ℚ) / Nat.card Q) *
      ∏ i, (p : ℚ)^(-((y i : ℤ) * (Top.e p g (w i) : ℤ))) *
        coeff p (finrank (ZMod p) (H g (w i))) (y i) := by
  have hc : (Nat.card (Data g w y) : ℚ) =
      ∏ i, lists p (finrank (ZMod p) (H g (w i))) (y i) := by
    rw [Nat.card_pi, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    simpa only [ZMod.card] using card_independent (ZMod p) (H g (w i)) (y i)
  rw [unrestricted, hc, endpoints_card (ZMod p) Q, shears_card (ZMod p) (Shear g w) y
    (fun i => Top.e p g (w i)) (shear_order g w), ZMod.card]
  simp only [zpow_neg, ← Nat.cast_mul, zpow_natCast, coeff, prod_mul_distrib,
    prod_inv_distrib, prod_div_distrib]
  ring

/-- The actual marked extension count over the labelled representative
of the quotient item. -/
def frameMass (z : Item p) (y : Out z → ℕ) : ℚ :=
  let _ : Group (Fin (p ^ (z.r.val + 33))) := z.obj.out.val.2
  unrestricted (GroupCount.PairIso z.obj.out z.obj.out) (automorphism z.obj.out)
    (fun a : Out z => a.val) y

theorem frameMass_eq (z : Item p) (y : Out z → ℕ) :
    frameMass z y = weight _ p z.obj *
      ∏ a, (p : ℚ)^(-((y a : ℤ) * (e p z a : ℤ))) *
        coeff p ((θ p z a).toNat + e p z a) (y a) := by
  let _ : Group (Fin (p ^ (z.r.val + 33))) := z.obj.out.val.2
  unfold frameMass
  rw [unrestricted_eq]
  refine congrArg (_ * ·) (prod_congr rfl ?_)
  intro a _
  simp only [finrank_H_eq, finrank_ker_changes, θ, dite_eq_left (Fact.out : p.Prime),
    eigendim, Int.toNat_natCast, e]

def frameTerm (z : Item p) (b u y : Out z → ℕ) : ℚ :=
  frameMass z y * ∏ a, mu p (y a) *
    expanded p (θ p z a - (y a : ℤ)) (e p z a) (b a) (u a)

theorem frameTerm_eq (z : Item p) (b u y : Out z → ℕ) :
    frameTerm z b u y = weight _ p z.obj * preFactor p (θ p z) (e p z) b u y := by
  rw [frameTerm, frameMass_eq, preFactor]
  simp only [prod_mul_distrib]
  ring

/-- The pre-convolution sum is precisely an unrestricted frame count
with a prescribed total dimension, including the Möbius and expansion
factors of the previous stage. -/
theorem pre_eq_frames (r : ℕ) (v : Target → ℕ) :
    pre r v p =
      ∑ z ∈ items p, ∑ t ∈ (preChoices π (σ p z) v r).filter (fun t =>
        z.r.val + (∑ a, t.1 a) + (∑ a, t.2.1 a) + (∑ a, t.2.2 a) = r + ∑ i, v i),
          frameTerm z t.1 t.2.1 t.2.2 := by
  unfold pre
  apply sum_congr rfl
  intro z _
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  have ht' := (mem_preChoices.mp ht).2
  rw [wt, ite_mul, zero_mul, frameTerm_eq]
  split_ifs <;> first | rfl | omega

end Unrestricted

#print axioms unrestricted_eq
#print axioms frameMass_eq
#print axioms pre_eq_frames

#print axioms sum_preChoices
#print axioms sum_preFactor
#print axioms regroup_one
#print axioms pre_eq_raw_at
#print axioms pre_eq_raw

end Porc.Regroup
