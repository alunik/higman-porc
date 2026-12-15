import Mathlib

/-!
The scalar Gaussian identities of Section 6 over the rationals.
We use the product formula even when the lower index exceeds the upper one.
-/

open Finset

namespace Porc.Gaussian

/-- The number of ordered independent lists of length c in dimension h. -/
def lists (q h c : ℕ) : ℚ := ∏ i ∈ range c, ((q : ℚ)^h - (q : ℚ)^i)

/-- The order of the general linear group as an explicit product. -/
def G (q n : ℕ) : ℚ := ∏ i ∈ range n, ((q : ℚ)^n - (q : ℚ)^i)

/-- Gaussian coefficient. -/
def coeff (q h c : ℕ) : ℚ := lists q h c / G q c

/-- Möbius function of a vector space interval. -/
def mu (q n : ℕ) : ℚ := (-1 : ℚ)^n * (q : ℚ)^(n.choose 2)

variable {q : ℕ}

theorem one_lt_q (hq : 2 ≤ q) : 1 < (q : ℚ) := by
  exact_mod_cast (show 1 < q from hq)

theorem q_ne_zero (hq : 2 ≤ q) : (q : ℚ) ≠ 0 :=
  ne_of_gt (lt_trans zero_lt_one (one_lt_q hq))

theorem qpow_sub_one_ne_zero (hq : 2 ≤ q) (n : ℕ) :
    (q : ℚ)^(n+1)-1 ≠ 0 :=
  sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (one_lt_q hq) (Nat.succ_ne_zero n)))

@[simp] theorem lists_zero (q h : ℕ) : lists q h 0 = 1 := by simp [lists]

theorem lists_succ (q h c : ℕ) :
    lists q h (c+1) = lists q h c * ((q : ℚ)^h - (q : ℚ)^c) := by
  simp only [lists, prod_range_succ]

theorem lists_succ_succ (q h c : ℕ) :
    lists q (h+1) (c+1) =
      ((q : ℚ)^(h+1)-1) * (q : ℚ)^c * lists q h c := by
  unfold lists
  rw [prod_range_succ', pow_zero]
  have hprod : (∏ i ∈ range c, ((q : ℚ)^(h+1) - (q : ℚ)^(i+1))) =
      (∏ i ∈ range c, ((q : ℚ)^h - (q : ℚ)^i) * (q : ℚ)) := by
    apply prod_congr rfl
    intro i _
    rw [pow_succ, pow_succ, sub_mul]
  rw [hprod, prod_mul_distrib, prod_const, card_range]
  ring

@[simp] theorem G_zero (q : ℕ) : G q 0 = 1 := by simp [G]

theorem G_succ (q n : ℕ) : G q (n+1) =
    ((q : ℚ)^(n+1)-1) * (q : ℚ)^n * G q n :=
  lists_succ_succ q n n

theorem G_ne_zero (hq : 2 ≤ q) (n : ℕ) : G q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [G_succ]
    exact mul_ne_zero (mul_ne_zero (qpow_sub_one_ne_zero hq n)
      (pow_ne_zero n (q_ne_zero hq))) ih

@[simp] theorem mu_zero (q : ℕ) : mu q 0 = 1 := by simp [mu]

theorem mu_succ (q n : ℕ) : mu q (n+1) = -(q : ℚ)^n * mu q n := by
  unfold mu
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add, pow_succ]
  ring

@[simp] theorem coeff_zero (q h : ℕ) : coeff q h 0 = 1 := by simp [coeff]

theorem coeff_eq_zero_of_lt (q : ℕ) {h c : ℕ} (hlt : h < c) :
    coeff q h c = 0 := by
  have ht : lists q h c = 0 := by
    exact prod_eq_zero (mem_range.mpr hlt)
      (show (q : ℚ)^h - (q : ℚ)^h = 0 from sub_self _)
  simp [coeff, ht]

theorem coeff_succ_succ (hq : 2 ≤ q) (h c : ℕ) :
    coeff q (h+1) (c+1) = (q : ℚ)^(c+1) * coeff q h (c+1) + coeff q h c := by
  have h0 := q_ne_zero hq
  have h1 := qpow_sub_one_ne_zero hq c
  have h2 := G_ne_zero hq c
  unfold coeff
  rw [lists_succ_succ, lists_succ, G_succ]
  field_simp
  ring


private def V (q u : ℕ) : ℚ := mu q u / G q u

private theorem V_succ (hq : 2 ≤ q) (u : ℕ) :
    ((q : ℚ)^(u+1)-1) * V q (u+1) = - V q u := by
  have h0 := q_ne_zero hq
  have h1 := qpow_sub_one_ne_zero hq u
  have h2 := G_ne_zero hq u
  unfold V
  rw [mu_succ, G_succ]
  field_simp

private theorem shifted_sum (j : ℕ) (A B D : ℕ → ℚ)
    (left : A 0 = D 0) (right : B j = D j)
    (step : ∀ i < j, A (i+1) - D (i+1) = B i - D i) :
    ∑ i ∈ range (j+1), A i = ∑ i ∈ range (j+1), B i := by
  have heq : (∑ i ∈ range (j+1), (A i - D i)) =
      ∑ i ∈ range (j+1), (B i - D i) := by
    rw [sum_range_succ' (fun i => A i - D i), sum_range_succ (fun i => B i - D i),
        left, right, sub_self, sub_self, add_zero, add_zero]
    exact sum_congr rfl (fun i hi => step i (mem_range.mp hi))
  rw [sum_sub_distrib, sum_sub_distrib] at heq
  linarith only [heq]

/-- Equation (9). The complementary index in the sum is u = j - y. -/
theorem convolution (hq : 2 ≤ q) (h j : ℕ) :
    (∑ y ∈ range (j+1), mu q y * coeff q h y * (mu q (j-y) / G q (j-y))) =
      mu q j * (q : ℚ)^(j*h) / G q j := by
  change (∑ y ∈ range (j+1), mu q y * coeff q h y * V q (j-y)) = _
  induction h with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [V]
    · intro y _ hy
      rw [coeff_eq_zero_of_lt q (Nat.pos_of_ne_zero hy)]
      ring
  | succ h ih =>
    have hs :
        (∑ y ∈ range (j+1), mu q y * coeff q (h+1) y * V q (j-y)) =
          (q : ℚ)^j * ∑ y ∈ range (j+1), mu q y * coeff q h y * V q (j-y) := by
      rw [mul_sum]
      refine shifted_sum j _ _
        (fun i => (q : ℚ)^i * (mu q i * coeff q h i * V q (j-i))) ?_ ?_ ?_
      · simp
      · rfl
      · intro i hi
        let u := j-(i+1)
        have hsu : j-i = u+1 := by dsimp [u]; omega
        have hp : (q : ℚ)^j = (q : ℚ)^i * (q : ℚ)^(u+1) := by
          rw [← pow_add, show i + (u+1) = j by omega]
        rw [coeff_succ_succ hq, mu_succ, hsu, hp]
        linear_combination -((q : ℚ)^i * mu q i * coeff q h i) * V_succ hq u
    rw [hs, ih, Nat.mul_succ, pow_add]
    ring

private def term (q : ℕ) (x : ℚ) (b u : ℕ) : ℚ :=
  (x^b / G q b) * V q u / (q : ℚ)^(u*b)

private theorem term_left (hq : 2 ≤ q) (x : ℚ) (b u : ℕ) :
    (q : ℚ)^(b+u) * ((q : ℚ)^(b+1)-1) * term q x (b+1) u =
      x * term q x b u := by
  have h0 := q_ne_zero hq
  have h1 := qpow_sub_one_ne_zero hq b
  have h2 := G_ne_zero hq b
  unfold term
  rw [G_succ, Nat.mul_succ, pow_add, pow_add (q : ℚ) (u*b), pow_succ x]
  field_simp

private theorem term_right (hq : 2 ≤ q) (x : ℚ) (b u : ℕ) :
    (q : ℚ)^b * ((q : ℚ)^(u+1)-1) * term q x b (u+1) =
      -term q x b u := by
  have h0 := q_ne_zero hq
  unfold term
  rw [Nat.succ_mul, pow_add (q : ℚ) (u*b)]
  calc
    _ = (x^b / G q b) * (((q : ℚ)^(u+1)-1) * V q (u+1)) /
        (q : ℚ)^(u*b) := by field_simp
    _ = _ := by rw [V_succ hq]; ring

private theorem term_sum_succ (hq : 2 ≤ q) (x : ℚ) (c : ℕ) :
    ((q : ℚ)^c * ((q : ℚ)^(c+1)-1)) *
        (∑ b ∈ range (c+1+1), term q x b (c+1-b)) =
      (x - (q : ℚ)^c) * ∑ b ∈ range (c+1), term q x b (c-b) := by
  let A := fun b : ℕ => (q : ℚ)^c * ((q : ℚ)^b-1) * term q x b (c+1-b)
  let B := fun b : ℕ => (q : ℚ)^c * ((q : ℚ)^b * ((q : ℚ)^(c+1-b)-1) *
      term q x b (c+1-b))
  have ha : (∑ b ∈ range (c+1+1), A b) =
      x * ∑ b ∈ range (c+1), term q x b (c-b) := by
    rw [sum_range_succ' A, show A 0 = 0 by simp [A], add_zero, mul_sum]
    apply sum_congr rfl
    intro b hb
    have hb' : b ≤ c := Nat.le_of_lt_succ (mem_range.mp hb)
    dsimp only [A]
    rw [Nat.succ_sub_succ_eq_sub]
    have hs := term_left hq x b (c-b)
    rw [Nat.add_sub_of_le hb'] at hs
    exact hs
  have hb : (∑ b ∈ range (c+1+1), B b) =
      -(q : ℚ)^c * ∑ b ∈ range (c+1), term q x b (c-b) := by
    rw [sum_range_succ B, show B (c+1) = 0 by simp [B], add_zero, mul_sum]
    apply sum_congr rfl
    intro b hb
    have hb' : b ≤ c := Nat.le_of_lt_succ (mem_range.mp hb)
    dsimp only [B]
    rw [show c+1-b = c-b+1 by omega, term_right hq]
    ring
  rw [mul_sum]
  calc
    _ = ∑ b ∈ range (c+1+1), (A b + B b) := by
      apply sum_congr rfl
      intro b hbc
      have hp : (q : ℚ)^(c+1) = (q : ℚ)^b * (q : ℚ)^(c+1-b) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hbc))]
      dsimp only [A, B]
      rw [hp]
      ring
    _ = _ := by rw [sum_add_distrib, ha, hb]; ring

/-- Polynomial expansion before the factor q^(-ce) is inserted. -/
theorem coeff_expansion (hq : 2 ≤ q) (h c : ℕ) :
    coeff q h c = ∑ b ∈ range (c+1),
      (((q : ℚ)^h)^b / G q b) * (mu q (c-b) / G q (c-b)) / (q : ℚ)^((c-b)*b) := by
  change coeff q h c = ∑ b ∈ range (c+1), term q ((q : ℚ)^h) b (c-b)
  induction c with
  | zero => simp [term,V]
  | succ c ih =>
    have h0 := q_ne_zero hq
    have h1 := qpow_sub_one_ne_zero hq c
    have h2 := G_ne_zero hq c
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero c h0) h1)
    rw [term_sum_succ hq, ← ih]
    unfold coeff
    rw [lists_succ, G_succ]
    field_simp

/-- Equation (6), with b ranging from zero to c and u = c - b. -/
theorem expansion (hq : 2 ≤ q) (h c e : ℕ) :
    (q : ℚ)^(-((c : ℤ)*(e : ℤ))) * coeff q h c =
      ∑ b ∈ range (c+1), ((q : ℚ)^((b : ℤ)*((h : ℤ)-(e : ℤ))) / G q b) *
        (mu q (c-b) * (q : ℚ)^(-(((c-b : ℕ) : ℤ)*((e : ℤ)+(b : ℤ)))) / G q (c-b)) := by
  rw [coeff_expansion hq, mul_sum]
  apply sum_congr rfl
  intro b hb
  have hb' : b ≤ c := Nat.le_of_lt_succ (mem_range.mp hb)
  have h0 := q_ne_zero hq
  have he : (q : ℚ)^(-((c : ℤ)*(e : ℤ))) * ((q : ℚ)^h)^b / (q : ℚ)^((c-b)*b) =
      (q : ℚ)^((b : ℤ)*((h : ℤ)-(e : ℤ))) *
        (q : ℚ)^(-(((c-b : ℕ) : ℤ)*((e : ℤ)+(b : ℤ)))) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h0, ← zpow_sub₀ h0,
      ← zpow_add₀ h0]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb']
    ring
  calc
    _ = ((q : ℚ)^(-((c : ℤ)*(e : ℤ))) * ((q : ℚ)^h)^b / (q : ℚ)^((c-b)*b)) *
          (mu q (c-b) / G q b / G q (c-b)) := by ring
    _ = _ := by rw [he]; ring

/-- Möbius cancellation in a space of dimension h. -/
theorem sum_mu_coeff (hq : 2 ≤ q) (h : ℕ) :
    (∑ c ∈ range (h+1), mu q c * coeff q h c) = if h = 0 then 1 else 0 := by
  cases h with
  | zero => simp
  | succ h =>
    let F (c : ℕ) := (q : ℚ)^c * mu q c * coeff q h c
    have he : ∀ c : ℕ, mu q (c+1) * coeff q (h+1) (c+1) = F (c+1) - F c := by
      intro c
      unfold F
      rw [coeff_succ_succ hq, mu_succ]
      ring
    rw [sum_range_succ']
    simp_rw [he]
    rw [sum_range_sub]
    simp [F, coeff_eq_zero_of_lt q (Nat.lt_succ_self h)]

section Counting
open Module

variable (K W : Type*) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Finite W]

private theorem cast_independent_product (hq : 2 ≤ q) (h c : ℕ) (hc : c ≤ h) :
    ((∏ i : Fin c, (q^h - q^i.val) : ℕ) : ℚ) = lists q h c := by
  rw [Nat.cast_prod, lists, ← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega : 0 < q) (le_trans i.isLt.le hc))]
  simp only [Nat.cast_pow]

/-- The product G counts invertible matrices. -/
theorem card_GL (n : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) K) : ℚ) = G (Fintype.card K) n := by
  rw [Matrix.card_GL_field]
  exact cast_independent_product Fintype.one_lt_card n n le_rfl

/-- The independent-list formula includes the impossible case c > dim W. -/
theorem card_independent (c : ℕ) :
    (Nat.card {v : Fin c → W // LinearIndependent K v} : ℚ) =
      lists (Fintype.card K) (finrank K W) c := by
  by_cases hc : c ≤ finrank K W
  · rw [card_linearIndependent hc]
    exact cast_independent_product Fintype.one_lt_card _ c hc
  · have : IsEmpty {v : Fin c → W // LinearIndependent K v} :=
      ⟨fun v => hc (by simpa using v.property.fintype_card_le_finrank)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (prod_eq_zero (mem_range.mpr (lt_of_not_ge hc))
      (show (Fintype.card K : ℚ)^(finrank K W) - (Fintype.card K : ℚ)^(finrank K W) = 0
        from sub_self _)).symm

private noncomputable def spanOf (c : ℕ) (v : {v : Fin c → W // LinearIndependent K v}) :
    {U : Submodule K W // finrank K U = c} :=
  ⟨Submodule.span K (Set.range v.val), by
    rw [finrank_span_eq_card v.property, Fintype.card_fin]⟩

private noncomputable def forget (c : ℕ) (U : {U : Submodule K W // finrank K U = c})
    (v : {v : Fin c → U.val // LinearIndependent K v}) :
    {v : Fin c → W // LinearIndependent K v} :=
  ⟨U.val.subtype ∘ v.val, v.property.map' U.val.subtype
    (LinearMap.ker_eq_bot.mpr U.val.subtype_injective)⟩

omit [Fintype K] in
private theorem spanOf_forget (c : ℕ) (U : {U : Submodule K W // finrank K U = c})
    (v : {v : Fin c → U.val // LinearIndependent K v}) :
    spanOf K W c (forget K W c U v) = U := by
  apply Subtype.ext
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((spanOf K W c (forget K W c U v)).property.trans
    U.property.symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (v.val i).property

/-- Partition ordered independent lists by their span. -/
noncomputable def independentEquiv (c : ℕ) :
    (Σ U : {U : Submodule K W // finrank K U = c},
      {v : Fin c → U.val // LinearIndependent K v}) ≃
        {v : Fin c → W // LinearIndependent K v} := by
  refine Equiv.ofBijective (fun z => forget K W c z.1 z.2) ⟨?_, ?_⟩
  · rintro ⟨U,v⟩ ⟨U',v'⟩ he
    change forget K W c U v = forget K W c U' v' at he
    have hu := congrArg (spanOf K W c) he
    rw [spanOf_forget, spanOf_forget] at hu
    subst U'
    have hv : v = v' := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact congrFun (congrArg Subtype.val he) i
    rw [hv]
  · intro v
    let U := spanOf K W c v
    let w : Fin c → U.val := fun i =>
      ⟨v.val i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : LinearIndependent K w := LinearIndependent.of_comp U.val.subtype v.property
    exact ⟨⟨U,⟨w,hw⟩⟩,rfl⟩

/-- The Gaussian coefficient is the number of subspaces of rank c. -/
theorem card_subspaces (c : ℕ) :
    (Nat.card {U : Submodule K W // finrank K U = c} : ℚ) =
      coeff (Fintype.card K) (finrank K W) c := by
  classical
  let := Fintype.ofFinite {U : Submodule K W // finrank K U = c}
  rw [coeff, eq_div_iff (G_ne_zero Fintype.one_lt_card _), ← card_independent K W c,
    ← Nat.card_congr (independentEquiv K W c), Nat.card_sigma, Nat.cast_sum]
  have he (U : {U : Submodule K W // finrank K U = c}) :
      (Nat.card {v : Fin c → U.val // LinearIndependent K v} : ℚ) =
        G (Fintype.card K) c := by
    rw [card_independent, U.property]
    rfl
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem sum_subspaces [Fintype (Submodule K W)] (f : ℕ → ℚ) :
    (∑ U : Submodule K W, f (finrank K U)) =
      ∑ c ∈ range (finrank K W + 1), f c * coeff (Fintype.card K) (finrank K W) c := by
  classical
  have hs : ∀ U ∈ (univ : Finset (Submodule K W)),
      finrank K U ∈ range (finrank K W + 1) :=
    fun U _ => mem_range.mpr (Nat.lt_succ_of_le U.finrank_le)
  rw [← sum_fiberwise_of_maps_to' (g := fun U : Submodule K W => finrank K U) hs f]
  apply sum_congr rfl
  intro c _
  rw [← card_subspaces, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_const,
    nsmul_eq_mul, mul_comm]

/-- Summing the dimension Möbius weight kills all nonzero vector spaces. -/
theorem sum_mu_subspaces [Fintype (Submodule K W)] :
    (∑ U : Submodule K W, mu (Fintype.card K) (finrank K U)) =
      if finrank K W = 0 then 1 else 0 := by
  rw [sum_subspaces, sum_mu_coeff Fintype.one_lt_card]

open scoped Classical in
theorem sum_mu_le (A : Submodule K W) [Fintype {U : Submodule K W // U ≤ A}] :
    (∑ U : {U : Submodule K W // U ≤ A}, mu (Fintype.card K) (finrank K U.val)) =
      if A = ⊥ then 1 else 0 := by
  let := Fintype.ofFinite (Submodule K A)
  rw [← Equiv.sum_comp (Submodule.MapSubtype.orderIso A).toEquiv]
  change (∑ U : Submodule K A, mu (Fintype.card K) (finrank K (U.map A.subtype))) = _
  simp_rw [Submodule.finrank_map_subtype_eq]
  simp only [sum_mu_subspaces, Submodule.finrank_eq_zero]

/-- The independent extension coordinates with their basis-change denominator. -/
theorem independent_div_GL (c : ℕ) :
    (Nat.card {v : Fin c → W // LinearIndependent K v} : ℚ) /
        (Nat.card (Matrix.GeneralLinearGroup (Fin c) K) : ℚ) =
      coeff (Fintype.card K) (finrank K W) c := by
  rw [card_independent, card_GL]
  rfl

open scoped Classical in
/-- Exactness test for a family of liftable subspaces, one per eigenvalue. -/
theorem sum_mu_detection {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Submodule K W)
    [∀ i, Fintype {U : Submodule K W // U ≤ A i}] :
    (∑ Y : ∀ i, {U : Submodule K W // U ≤ A i},
      ∏ i, mu (Fintype.card K) (finrank K (Y i).val)) =
      if ∀ i, A i = ⊥ then 1 else 0 := by
  rw [← Fintype.prod_sum (fun (i : ι) (U : {U : Submodule K W // U ≤ A i}) =>
    mu (Fintype.card K) (finrank K U.val))]
  simp_rw [sum_mu_le]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

open scoped Classical in
theorem sum_mu_detection_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype (Submodule K W)] (A : ι → Submodule K W) :
    (∑ Y : ι → Submodule K W,
       if ∀ i, Y i ≤ A i then ∏ i, mu (Fintype.card K) (finrank K (Y i)) else 0) =
      if ∀ i, A i = ⊥ then 1 else 0 := by
  rw [← sum_filter, sum_subtype (p := fun Y : ι → Submodule K W => ∀ i, Y i ≤ A i)
    _ (fun _ => by simp)]
  rw [← sum_mu_detection K W A]
  exact Equiv.sum_comp
    (Equiv.subtypePiEquivPi (p := fun i (U : Submodule K W) => U ≤ A i))
    (fun Y => ∏ i, mu (Fintype.card K) (finrank K (Y i).val))

open scoped Classical in
/-- Subspace Möbius inversion for the weighted exact-kernel test in (1).
For each object x and eigenvalue i, A x i is the subspace with central lifts. -/
theorem exact_mass {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype (Submodule K W)] (A : α → ι → Submodule K W) (w : α → ℚ) :
    (∑ x, if ∀ i, A x i = ⊥ then w x else 0) =
      ∑ Y : ι → Submodule K W,
        (∏ i, mu (Fintype.card K) (finrank K (Y i))) *
          ∑ x, if ∀ i, Y i ≤ A x i then w x else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (ι → Submodule K W)))]
  apply sum_congr rfl
  intro x _
  calc
    _ = (if ∀ i, A x i = ⊥ then (1 : ℚ) else 0) * w x := by split_ifs <;> simp
    _ = _ := by
      rw [← sum_mu_detection_ite K W (A x), sum_mul]
      apply sum_congr rfl
      intro Y _
      split_ifs <;> simp

end Counting

/-- One coordinate of (6), allowing an arbitrary signed exponent θ. -/
def expanded (q : ℕ) (θ : ℤ) (e b u : ℕ) : ℚ :=
  ((q : ℚ)^((b : ℤ)*θ) / G q b) *
    (mu q u * (q : ℚ)^(-((u : ℤ)*((e : ℤ)+(b : ℤ)))) / G q u)

/-- Equation (6) simultaneously in the finite family of output weights. -/
theorem expansion_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hq : 2 ≤ q) (h c e : ι → ℕ) :
    (∏ i, (q : ℚ)^(-((c i : ℤ)*(e i : ℤ))) * coeff q (h i) (c i)) =
      ∑ b : ∀ i, Fin (c i+1),
        ∏ i, expanded q ((h i : ℤ)-(e i : ℤ)) (e i) (b i).val (c i - (b i).val) := by
  rw [← Fintype.prod_sum (fun (i : ι) (b : Fin (c i+1)) =>
    expanded q ((h i : ℤ)-(e i : ℤ)) (e i) b.val (c i-b.val))]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range
    (fun b => expanded q ((h i : ℤ)-(e i : ℤ)) (e i) b (c i-b))]
  exact expansion hq _ _ _

/-- Relative mass of the marked extension times the term of (6)
after inflation has replaced θ by h - e - y. Here j = y + u. -/
def marked (q h e b j y : ℕ) : ℚ :=
  mu q y * ((q : ℚ)^(-((y : ℤ)*(e : ℤ))) * coeff q h y) *
    expanded q ((h : ℤ)-(e : ℤ)-(y : ℤ)) e b (j-y)

/-- Regrouping (9) with all the scalar factors from (1), (2), (6). -/
theorem regroup (hq : 2 ≤ q) (h e b j : ℕ) :
    (∑ y ∈ range (j+1), marked q h e b j y) =
      mu q j * (q : ℚ)^(((b : ℤ)+(j : ℤ))*((h : ℤ)-(e : ℤ))-(b : ℤ)*(j : ℤ)) /
        (G q b * G q j) := by
  let k : ℤ := (b : ℤ)*((h : ℤ)-e) - (b : ℤ)*j - (j : ℤ)*e
  have h0 := q_ne_zero hq
  calc
    _ = ((q : ℚ)^k / G q b) * ∑ y ∈ range (j+1),
          mu q y * coeff q h y * (mu q (j-y) / G q (j-y)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      have hy' := Nat.le_of_lt_succ (mem_range.mp hy)
      have hp :
          (q : ℚ)^(-((y : ℤ)*(e : ℤ))) * (q : ℚ)^((b : ℤ)*((h : ℤ)-e-y)) *
            (q : ℚ)^(-(((j-y : ℕ) : ℤ)*((e : ℤ)+b))) = (q : ℚ)^k := by
        rw [← zpow_add₀ h0, ← zpow_add₀ h0, Nat.cast_sub hy']
        congr 1
        unfold k
        ring
      unfold marked expanded
      rw [← hp]
      ring
    _ = _ := by
      rw [convolution hq]
      have hp : (q : ℚ)^(((b : ℤ)+(j : ℤ))*((h : ℤ)-(e : ℤ))-(b : ℤ)*(j : ℤ)) =
          (q : ℚ)^k * (q : ℚ)^(j*h) := by
        rw [← zpow_natCast, ← zpow_add₀ h0, Nat.cast_mul]
        congr 1
        unfold k
        ring
      rw [hp]
      ring

/-- The full product in (10), with each correction split as j = y + u. -/
theorem regroup_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hq : 2 ≤ q) (h e b j : ι → ℕ) :
    (∑ y : ∀ i, Fin (j i+1), ∏ i, marked q (h i) (e i) (b i) (j i) (y i).val) =
      ∏ i, (mu q (j i) *
        (q : ℚ)^(((b i : ℤ)+(j i : ℤ))*((h i : ℤ)-(e i : ℤ))-(b i : ℤ)*(j i : ℤ))) /
          (G q (b i) * G q (j i)) := by
  rw [← Fintype.prod_sum (fun (i : ι) (y : Fin (j i+1)) =>
    marked q (h i) (e i) (b i) (j i) y.val)]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (marked q (h i) (e i) (b i) (j i))]
  exact regroup hq _ _ _ _

#print axioms card_GL
#print axioms card_independent
#print axioms card_subspaces
#print axioms sum_mu_coeff
#print axioms sum_mu_le
#print axioms sum_mu_detection
#print axioms exact_mass

#print axioms expansion
#print axioms convolution

#print axioms expansion_product
#print axioms regroup_product

end Porc.Gaussian
