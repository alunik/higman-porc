import Porc.CoreFormula

/-!
Reindex the contribution at a given product matrix. A summation variable
is a marked quotient with all central lines restored, a family of tests
on that quotient, and two arrays b and u of visible kernel dimensions.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.PaddedSum
open Finset CoreFormula Gaussian ExactMass
open scoped Classical

variable {κ : Type} [Fintype κ] {p r B : ℕ}

/-- All reduced marked groups that can be extended to the prescribed top. -/
def bases (p B : ℕ) [Fact p.Prime] (m : κ → ℕ) : Finset (Base κ p B) :=
  let _ := Fintype.ofFinite (Base κ p B)
  univ.filter fun A => A.Supported ∧ A.h ≤ m

/-- All kernel choices giving the required product matrix. -/
def choices (r : ℕ) (A : Base κ p B) (P : κ → κ → ℕ) :
    Finset ((A.Out → ℕ) × (A.Out → ℕ)) :=
  ((Product.vectors A.Out r) ×ˢ (Product.vectors A.Out r)).filter fun z =>
    (∀ i j, z.1 (A.prod i j) = P i j) ∧
      A.residual + (∑ a, z.1 a) + (∑ a, z.2 a) = r

@[simp] theorem mem_bases [Fact p.Prime] {A : Base κ p B} {m : κ → ℕ} :
    A ∈ bases p B m ↔ A.Supported ∧ A.h ≤ m := by
  simp [bases]

@[simp] theorem mem_choices {A : Base κ p B} {P : κ → κ → ℕ}
    {z : (A.Out → ℕ) × (A.Out → ℕ)} :
    z ∈ choices r A P ↔
      (∀ i j, z.1 (A.prod i j) = P i j) ∧
      A.residual + (∑ a, z.1 a) + (∑ a, z.2 a) = r := by
  simp only [choices, mem_filter, mem_product, Product.mem_vectors]
  exact ⟨And.right, fun h => ⟨⟨by omega, by omega⟩,h⟩⟩

variable [Fact p.Prime]

/-- The contribution on the padded group, before taking the quotient by Y. -/
def term (A : Base κ p B) (m : κ → ℕ) (Y : Blocks.Tests (A.padded m) A.outputs)
    (b u : A.Out → ℕ) : ℚ :=
  (1 : ℚ) / Nat.card (QuotientAut (A.padded m)) * ∏ a,
    mu p (Module.finrank (ZMod p) (Y a)) *
      expanded p ((Module.finrank (ZMod p) (simultaneous (A.padded m) A.outputs Y a) : ℤ) -
        (Top.e p (A.padded m) a.val : ℤ)) (Top.e p (A.padded m) a.val) (b a) (u a)

def total (r B : ℕ) (P : κ → κ → ℕ) (m : κ → ℕ) (p : ℕ) [Fact p.Prime] : ℚ :=
  ∑ A ∈ bases p B m, ∑ Y : Blocks.Tests (A.padded m) A.outputs,
    ∑ z ∈ choices r A P, term A m Y z.1 z.2

section Reindex

def kernels (r : ℕ) (A : Base κ p B) : Finset (A.Out → Fin (r+1)) :=
  univ.filter fun d => A.residual + (∑ a, (d a).val) = r

@[simp] theorem mem_kernels {A : Base κ p B} {d : A.Out → Fin (r+1)} :
    d ∈ kernels r A ↔ A.residual + (∑ a, (d a).val) = r := by
  simp [kernels]

theorem fitting_sigma (p r B : ℕ) [Fact p.Prime] (m : κ → ℕ) :
    fitting p r B m = (bases p B m).sigma (kernels r) := by
  ext x
  simp only [mem_fitting, mem_sigma, mem_bases, mem_kernels, c]
  tauto

/-- Replacing c and a choice b ≤ c by the two independent arrays b and
u = c - b preserves the matrix condition and the residual dimension. -/
theorem sum_choices (r : ℕ) (A : Base κ p B) (P : κ → κ → ℕ)
    (F : (A.Out → ℕ) → (A.Out → ℕ) → ℚ) :
    (∑ d ∈ kernels r A, ∑ b : ∀ a, Fin ((d a).val+1)
      with (fun i j => (b (A.prod i j)).val) = P,
      F (fun a => (b a).val) (fun a => (d a).val - (b a).val)) =
    ∑ z ∈ choices r A P, F z.1 z.2 := by
  let I := fun d : A.Out → Fin (r+1) =>
    (univ : Finset (∀ a, Fin ((d a).val+1))).filter fun b =>
      (fun i j => (b (A.prod i j)).val) = P
  let pair := fun x : Σ d : A.Out → Fin (r+1), ∀ a, Fin ((d a).val+1) =>
    ((fun a => (x.2 a).val), (fun a => (x.1 a).val - (x.2 a).val))
  trans ∑ x ∈ (kernels r A).sigma I, F (pair x).1 (pair x).2
  · rw [sum_sigma]
  refine sum_bij (fun x _ => pair x) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,b⟩ hx
    obtain ⟨hd,hb⟩ := mem_sigma.mp hx
    have he := (mem_filter.mp hb).2
    refine mem_choices.mpr ⟨fun i j => congrFun (congrFun he i) j, ?_⟩
    dsimp only [pair]
    rw [add_assoc, ← sum_add_distrib]
    convert mem_kernels.mp hd using 2
    exact sum_congr rfl fun a _ => Nat.add_sub_of_le (Nat.le_of_lt_succ (b a).isLt)
  · rintro ⟨d,b⟩ _ ⟨d',b'⟩ _ he
    simp only [pair, Prod.mk.injEq] at he
    have h : d = d' := by
      refine funext fun a => Fin.ext ?_
      have h₁ : (b a).val = (b' a).val := congrFun he.1 a
      have h₂ : (d a).val - (b a).val = (d' a).val - (b' a).val := congrFun he.2 a
      have := (b a).isLt
      have := (b' a).isLt
      omega
    subst d'
    have hb : b = b' := funext fun a => Fin.ext (congrFun he.1 a)
    subst b'
    rfl
  · rintro ⟨b,u⟩ hz
    obtain ⟨hP,hr⟩ := mem_choices.mp hz
    change A.residual + (∑ a, b a) + (∑ a, u a) = r at hr
    rw [add_assoc, ← sum_add_distrib] at hr
    have hle (a : A.Out) : b a + u a ≤ r :=
      (single_le_sum (f := fun a => b a + u a) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
        (by omega)
    let d : A.Out → Fin (r+1) := fun a => ⟨b a + u a, Nat.lt_succ_of_le (hle a)⟩
    let b' : ∀ a, Fin ((d a).val+1) := fun a =>
      ⟨b a, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    refine ⟨⟨d,b'⟩,mem_sigma.mpr ⟨mem_kernels.mpr hr,
      mem_filter.mpr ⟨mem_univ _,funext fun i => funext fun j => hP i j⟩⟩,?_⟩
    simp [pair,d,b']

end Reindex

variable [LinearOrder κ]

theorem split_zero (A : Base κ p B) (hs : A.Supported) {m : κ → ℕ} (hm : ¬ A.h ≤ m)
    (d : A.Out → ℕ) (Y : A.Tests) (b : (A.datum d Y).Choice) :
    (A.datum d Y).split m p b = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, A.h i ≤ m i from hm)
  rw [Datum.split, Datum.automorphismWeight, A.datum_height hs]
  have hz : (∏ j, MatrixSum.repeated p (m j) (A.h j)
      ((A.datum d Y).t j + (A.datum d Y).z j)) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [MatrixSum.repeated,hi])
  rw [hz,mul_zero,zero_mul]

theorem split_eq_term (hp : 2 < p) (A : Base κ p B) (hs : A.Supported)
    {m : κ → ℕ} (hm : A.h ≤ m) (d : A.Out → ℕ) (Y : A.Tests)
    (b : (A.datum d Y).Choice) :
    (A.datum d Y).split m p b =
      term A m (Blocks.testsEquiv A.g A.labels (A.added m) A.outputs Y)
        (fun a => (b a).val) (fun a => d a - (b a).val) := by
  rw [Datum.split, A.padded_weight hs d Y hm, term]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  rw [Datum.θ, A.datum_H hp hs d Y hm, A.datum_e hs d Y hm]
  exact congrArg₂ (· * ·)
    (congrArg (mu p) (Blocks.testsEquiv_rank A.g A.labels (A.added m) A.outputs Y a).symm) rfl

theorem selectedSum_eq (hp : 2 < p) (r B : ℕ) (P : κ → κ → ℕ) (m : κ → ℕ) :
    CoreFormula.selectedSum r B P m p = total r B P m p := by
  let F (z : Index κ p r B) :=
    ∑ b : (row z).Choice with (row z).matrix b = P, (row z).split m p b
  have hz (x : QuotientIndex κ p r B) (hx : x ∈ quotients κ p r B)
      (hm : ¬ x.1.h ≤ m) (Y : x.1.Tests) : F (mark x Y) = 0 :=
    sum_eq_zero fun b _ => split_zero x.1 (mem_quotients.mp hx).1 hm (c x) Y b
  change (∑ z ∈ indices κ p r B, F z) = _
  rw [sum_fitting m F hz, fitting_sigma, sum_sigma, total]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hs,hm⟩ := mem_bases.mp hA
  change (∑ d ∈ kernels r A, ∑ Y : A.Tests, F (mark ⟨A,d⟩ Y)) = _
  conv_lhs => rw [sum_comm]
  apply Fintype.sum_equiv (Blocks.testsEquiv A.g A.labels (A.added m) A.outputs)
  intro Y
  rw [← sum_choices]
  refine sum_congr rfl fun d _ => ?_
  unfold F
  refine sum_congr ?_ fun b _ => split_eq_term hp A hs hm (fun a => (d a).val) Y b
  ext b
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hb => mem_filter.mpr ⟨mem_univ _,hb⟩, fun hb => (mem_filter.mp hb).2⟩

#print axioms sum_choices
#print axioms split_eq_term
#print axioms selectedSum_eq

end Porc.PaddedSum
