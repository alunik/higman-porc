import Porc.MatrixRecovery
import Porc.Gaussian

/-!
Section 6, equation (8). Choose all rows of an evaluation matrix at once.
Distinct permutations have distinct exponent polynomials in the independent
row variables. A positive integral choice separates all those exponents.
The determinant then has a nonzero Laurent monomial for each permutation.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Exponential

open Finset Function Filter

section Grid

variable {κ ι : Type*} [Fintype ι]

/-- A nonzero rational polynomial is nonzero somewhere on the positive grid. -/
theorem positive_grid {P : MvPolynomial κ ℚ} (hP : P ≠ 0) :
    ∃ m : κ → ℕ, (∀ i, 0 < m i) ∧
      MvPolynomial.eval (fun i => (m i : ℚ)) P ≠ 0 := by
  classical
  let a : ℕ → ℚ := fun n => ((n + 1 : ℕ) : ℚ)
  have ha : Injective a := by
    intro n m h
    dsimp [a] at h
    exact Nat.add_right_cancel (by exact_mod_cast h : n + 1 = m + 1)
  by_contra! h
  apply hP
  refine MvPolynomial.funext_set (fun _ : κ => Set.range a)
    (fun _ => Set.infinite_range_of_injective ha) ?_
  intro x hx
  choose n hn using (fun i => Set.mem_pi.mp hx i (Set.mem_univ i))
  have ex : x = fun i => ((n i + 1 : ℕ) : ℚ) := funext (fun i => (hn i).symm)
  rw [ex, map_zero]
  exact h (fun i => n i + 1) (fun _ => Nat.succ_pos _)

/-- Separate finitely many polynomial functions simultaneously. -/
theorem positive_distinct (P : ι → MvPolynomial κ ℚ) (hP : Injective P) :
    ∃ m : κ → ℕ, (∀ i, 0 < m i) ∧
      Injective (fun j => MvPolynomial.eval (fun i => (m i : ℚ)) (P j)) := by
  classical
  let s := (univ : Finset (ι × ι)).filter fun u => u.1 ≠ u.2
  let D := ∏ u ∈ s, (P u.1 - P u.2)
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr (fun u hu =>
    sub_ne_zero.mpr (hP.ne (mem_filter.mp hu).2))
  obtain ⟨m, hm, h⟩ := positive_grid hd
  refine ⟨m, hm, ?_⟩
  intro i j hij
  by_contra hne
  have hmem : (i,j) ∈ s := mem_filter.mpr ⟨mem_univ _, hne⟩
  unfold D at h
  rw [map_prod] at h
  exact (prod_ne_zero_iff.mp h (i,j) hmem) (by rw [map_sub]; exact sub_eq_zero.mpr hij)

/-- Polynomial exponents with no constant term can be evaluated so that
all permutation sums in a determinant are different. -/
theorem separating_rows (e : ι → (κ → ℕ) → ℤ)
    (he : Injective e) (hz : ∀ i, e i 0 = 0)
    (P : ι → MvPolynomial κ ℚ)
    (hp : ∀ i m, MvPolynomial.eval (fun a => (m a : ℚ)) (P i) = (e i m : ℚ)) :
    ∃ v : ι → κ → ℕ, (∀ i a, 0 < v i a) ∧
      Injective (fun σ : Equiv.Perm ι => ∑ i, e (σ i) (v i)) := by
  classical
  let F : Equiv.Perm ι → MvPolynomial (ι × κ) ℚ := fun σ =>
    ∑ i, MvPolynomial.rename (fun a => (i,a)) (P (σ i))
  have hF (σ : Equiv.Perm ι) (v : ι → κ → ℕ) :
      MvPolynomial.eval (fun z => (v z.1 z.2 : ℚ)) (F σ) =
      (↑(∑ i, e (σ i) (v i)) : ℚ) := by
    simp only [F, map_sum, MvPolynomial.eval_rename, comp_def, hp, Int.cast_sum]
  have hi : Injective F := by
    intro σ τ h
    ext i
    apply he
    funext m
    let v : ι → κ → ℕ := fun j => if j = i then m else 0
    have hsingle (π : Equiv.Perm ι) :
        ∑ j, e (π j) (v j) = e (π i) m := by
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [v]
      · intro j _ hji
        simp [v, hji, hz]
    have heq := (hF σ v).symm.trans ((congrArg
      (MvPolynomial.eval (fun z : ι × κ => (v z.1 z.2 : ℚ))) h).trans (hF τ v))
    rw [hsingle, hsingle] at heq
    exact_mod_cast heq
  obtain ⟨w, hw, hsep⟩ := positive_distinct F hi
  let v : ι → κ → ℕ := fun i a => w (i,a)
  refine ⟨v, fun i a => hw (i,a), ?_⟩
  intro σ τ h
  apply hsep
  exact (hF σ v).trans ((congrArg (fun n : ℤ => (n : ℚ)) h).trans (hF τ v).symm)

end Grid

section Determinant

open Polynomial

variable {ι : Type*} [Fintype ι]

theorem laurent_ne_zero [Nonempty ι] (n : ι → ℤ) (hn : Injective n)
    (c : ι → ℚ) (hc : ∀ i, c i ≠ 0) :
    ∀ᶠ (p : ℕ) in onePrimes, ∑ i, c i * (p : ℚ) ^ n i ≠ 0 := by
  classical
  let r := univ.inf' (univ_nonempty : (univ : Finset ι).Nonempty) n
  let d : ι → ℕ := fun i => (n i - r).toNat
  have hd (i : ι) : (d i : ℤ) = n i - r :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (inf'_le n (mem_univ i)))
  have hi : Injective d := by
    intro i j h
    apply hn
    have := congrArg (fun t : ℕ => (t : ℤ)) h
    rw [hd, hd] at this
    omega
  let S : ℚ[X] := ∑ i, C (c i) * X ^ d i
  have hs : S ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty ι›
    intro h
    have h' := congrArg (fun f : ℚ[X] => f.coeff (d a)) h
    simp only [S, finsetSum_coeff, coeff_C_mul_X_pow, hi.eq_iff, sum_ite_eq,
      mem_univ, ite_true, coeff_zero] at h'
    exact hc a h'
  filter_upwards [ev_nonzero hs, (eventually_gt_atTop 0).filter_mono onePrimes_le]
    with p hp hpos
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hval : S.eval (p : ℚ) = (∑ i, c i * (p : ℚ) ^ n i) / (p : ℚ) ^ r := by
    simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_div]
    apply sum_congr rfl
    intro i _
    rw [← zpow_natCast, hd, zpow_sub₀ hp0, mul_div_assoc]
  intro h
  exact hp (by rw [hval, h, zero_div])

theorem prod_zpow (n : ι → ℤ) {p : ℚ} (hp : p ≠ 0) :
    ∏ i, p ^ n i = p ^ ∑ i, n i := by
  classical
  suffices ∀ s : Finset ι, ∏ i ∈ s, p ^ n i = p ^ ∑ i ∈ s, n i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hp]

theorem det_ne_zero [DecidableEq ι] (e : ι → ι → ℤ)
    (he : Injective (fun σ : Equiv.Perm ι => ∑ i, e i (σ i))) :
    ∀ᶠ (p : ℕ) in onePrimes, (Matrix.of fun i j => (p : ℚ) ^ e i j).det ≠ 0 := by
  have h := laurent_ne_zero _ he
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℚ))
    (fun σ => by exact_mod_cast (Equiv.Perm.sign σ).ne_zero)
  filter_upwards [h, (eventually_gt_atTop 0).filter_mono onePrimes_le] with p hsum hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.of_apply, prod_zpow _ hp0]
  exact hsum

/-- Coefficient recovery for any finite family of distinct integer-valued
polynomial exponents vanishing at the origin. -/
theorem recover_polynomial {κ : Type*}
    (e : ι → (κ → ℕ) → ℤ) (he : Injective e) (hz : ∀ i, e i 0 = 0)
    (P : ι → MvPolynomial κ ℚ)
    (hp : ∀ i m, MvPolynomial.eval (fun a => (m a : ℚ)) (P i) = (e i m : ℚ))
    (w : ℕ → ι → ℚ)
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
        Admissible (fun p => ∑ i, w p i * (p : ℚ) ^ e i m)) :
    ∀ i, Admissible (fun p => w p i) := by
  classical
  obtain ⟨v, hv, hi⟩ := separating_rows e he hz P hp
  let A : ℕ → Matrix ι ι ℚ := fun p => Matrix.of fun i j => (p : ℚ) ^ e j (v i)
  refine recover_matrix A w (fun _ _ => Admissible.arg.zpow _)
    (det_ne_zero (fun i j => e j (v i)) hi) ?_
  intro i
  simpa only [A, Matrix.of_apply, mul_comm] using (h (v i) (hv i))

end Determinant

section Quadratic

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The exponent of equation (8), with a symmetric matrix of product
multiplicities and the vector of signed linear exponents. -/
def exponent (P : κ → κ → ℕ) (l : κ → ℤ) (m : κ → ℕ) : ℤ :=
  ∑ i, ((∑ j, (if i < j then (P i j : ℤ) else 0) * (m j : ℤ)) * (m i : ℤ)
    + (P i i : ℤ) * ((m i).choose 2 : ℤ) + l i * (m i : ℤ))

theorem exponent_zero (P : κ → κ → ℕ) (l : κ → ℤ) : exponent P l 0 = 0 := by
  simp [exponent]

theorem exponent_single (P : κ → κ → ℕ) (l : κ → ℤ) (i : κ) (n : ℕ) :
    exponent P l (Pi.single i n) =
      (P i i : ℤ) * (n.choose 2 : ℤ) + l i * (n : ℤ) := by
  unfold exponent
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [Pi.single_apply, apply_ite Nat.cast, mul_ite]
  · intro j _ hji
    simp [Pi.single_apply, hji]

theorem exponent_pair (P : κ → κ → ℕ) (l : κ → ℤ) (i j : κ) (h : i < j) :
    exponent P l (Pi.single i 1 + Pi.single j 1) =
      (P i j : ℤ) + (l i + l j) := by
  let v : κ → ℕ := Pi.single i 1 + Pi.single j 1
  have hv (f : κ → ℤ) : (∑ a, f a * (v a : ℤ)) = f i + f j := by
    simp [v, Pi.single_apply, apply_ite Nat.cast, mul_add, mul_ite, sum_add_distrib]
  have hdiag (a : κ) : (v a).choose 2 = 0 := by
    apply Nat.choose_eq_zero_of_lt
    simp only [v, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp_all
  change exponent P l v = _
  simp only [exponent, hdiag, Nat.cast_zero, mul_zero, add_zero]
  rw [sum_add_distrib, hv, hv, hv, hv]
  simp [h, h.not_gt]

theorem exponent_injective {P Q : κ → κ → ℕ} {l k : κ → ℤ}
    (hP : ∀ i j, P i j = P j i) (hQ : ∀ i j, Q i j = Q j i)
    (h : exponent P l = exponent Q k) : P = Q ∧ l = k := by
  have hl (i : κ) : l i = k i := by
    have hi := congrFun h (Pi.single i 1)
    simpa [exponent_single] using hi
  have hij (i j : κ) (hij : i < j) : P i j = Q i j := by
    have h' := congrFun h (Pi.single i 1 + Pi.single j 1)
    rw [exponent_pair P l i j hij, exponent_pair Q k i j hij, hl i, hl j] at h'
    omega
  refine ⟨?_, funext hl⟩
  funext i j
  rcases lt_trichotomy i j with hj | rfl | hj
  · exact hij _ _ hj
  · have h' := congrFun h (Pi.single i 2)
    simp only [exponent_single, Nat.choose_self, Nat.cast_one, mul_one, hl] at h'
    omega
  · exact (hP i j).trans ((hij _ _ hj).trans (hQ j i))

open MvPolynomial in
def exponentPoly (P : κ → κ → ℕ) (l : κ → ℤ) : MvPolynomial κ ℚ :=
  ∑ i, ((∑ j, C (if i < j then (P i j : ℚ) else 0) * X j) * X i
    + C (P i i : ℚ) * (X i * (X i - 1) * C (1 / 2)) + C (l i : ℚ) * X i)

theorem eval_exponentPoly (P : κ → κ → ℕ) (l : κ → ℤ) (m : κ → ℕ) :
    MvPolynomial.eval (fun a => (m a : ℚ)) (exponentPoly P l) = (exponent P l m : ℚ) := by
  simp only [exponentPoly, exponent, map_sum, map_add, map_mul, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Int.cast_sum, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, apply_ite Int.cast, Int.cast_zero, Nat.cast_choose_two]
  apply sum_congr rfl
  intro i _
  ring

/-- Recovery of all the distinct columns of (8), using only strictly
positive values of the multiplicities. -/
theorem recover {ι : Type*} [Fintype ι] (P : ι → κ → κ → ℕ) (l : ι → κ → ℤ)
    (hs : ∀ t i j, P t i j = P t j i)
    (hi : Injective (fun t => (P t, l t))) (w : ℕ → ι → ℚ)
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
      Admissible (fun p => ∑ t, w p t * (p : ℚ) ^ exponent (P t) (l t) m)) :
    ∀ t, Admissible (fun p => w p t) := by
  apply recover_polynomial (fun t => exponent (P t) (l t)) _
    (fun t => exponent_zero _ _) (fun t => exponentPoly (P t) (l t))
    (fun t => eval_exponentPoly _ _) w h
  intro i j hij
  exact hi (Prod.ext (exponent_injective (hs i) (hs j) hij).1
    (exponent_injective (hs i) (hs j) hij).2)

end Quadratic

#print axioms recover_polynomial
#print axioms recover

section Specialization

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- A column of the exponential sum. -/
abbrev Column (κ : Type*) := (κ → κ → ℕ) × (κ → ℤ)

/-- Finset version of (8), with a common support independent of the prime. -/
theorem recover_finset (S : Finset (Column κ)) (hs : ∀ t ∈ S, ∀ i j, t.1 i j = t.1 j i)
    (w : Column κ → ℕ → ℚ)
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
      Admissible (fun p => ∑ t ∈ S, w t p * (p : ℚ) ^ exponent t.1 t.2 m)) :
    ∀ t ∈ S, Admissible (w t) := by
  intro t ht
  refine recover (fun u : S => u.val.1) (fun u => u.val.2)
    (fun u => hs u.val u.property) (fun _ _ h => Subtype.ext h)
    (fun p u => w u.val p) ?_ ⟨t, ht⟩
  intro m hm
  apply (h m hm).congr
  exact Eventually.of_forall fun p =>
    sum_subtype S (p := fun t => t ∈ S) (fun t => Iff.rfl)
      (fun t => w t p * (p : ℚ) ^ exponent t.1 t.2 m)

variable {T : ℕ → Type*} (A : ∀ p, Finset (T p))
  (tag : ∀ p, T p → Column κ) (w : ∀ p, T p → ℚ)

open scoped Classical in
/-- The coefficient after collecting terms of identical exponent. -/
def grouped (t : Column κ) (p : ℕ) : ℚ :=
  ∑ i ∈ A p with tag p i = t, w p i

omit [LinearOrder κ] in
/-- Collect the terms of the sum even if their indexing set varies with the prime.
The extra multiplier can be the indicator of a particular product matrix. -/
theorem collect (S : Finset (Column κ)) (p : ℕ) (h : ∀ i ∈ A p, tag p i ∈ S)
    (f : Column κ → ℚ) :
    (∑ i ∈ A p, w p i * f (tag p i)) = ∑ t ∈ S, grouped A tag w t p * f t := by
  classical
  rw [← sum_fiberwise_of_maps_to h (fun i => w p i * f (tag p i))]
  refine sum_congr rfl fun t _ => ?_
  unfold grouped
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- Extract the grouped coefficients of an uncollected expansion (8). -/
theorem recover_grouped (S : Finset (Column κ)) (hs : ∀ t ∈ S, ∀ i j, t.1 i j = t.1 j i)
    (hsupp : ∀ᶠ p in onePrimes, ∀ i ∈ A p, tag p i ∈ S)
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
      Admissible (fun p => ∑ i ∈ A p, w p i *
        (p : ℚ) ^ exponent (tag p i).1 (tag p i).2 m)) :
    ∀ t ∈ S, Admissible (grouped A tag w t) := by
  apply recover_finset S hs
  intro m hm
  apply (h m hm).congr
  filter_upwards [hsupp] with p hp
  exact collect A tag w S p hp (fun t => (p : ℚ) ^ exponent t.1 t.2 m)

open scoped Classical in
/-- Specialize the part belonging to P at *any* vector m, including vectors
with zeros, and undo the product of the general linear group orders. -/
theorem specialize_matrix (S : Finset (Column κ))
    (hs : ∀ t ∈ S, ∀ i j, t.1 i j = t.1 j i)
    (hsupp : ∀ᶠ p in onePrimes, ∀ i ∈ A p, tag p i ∈ S)
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
      Admissible (fun p => ∑ i ∈ A p, w p i *
        (p : ℚ) ^ exponent (tag p i).1 (tag p i).2 m))
    (G : ℕ → ℕ → ℚ) (hG : ∀ n, Admissible (fun p => G p n))
    (P : κ → κ → ℕ) (m : κ → ℕ) :
    Admissible (fun p =>
      (∑ i ∈ A p with (tag p i).1 = P,
        w p i * (p : ℚ) ^ exponent (tag p i).1 (tag p i).2 m) /
        ∏ j, G p (m j)) := by
  apply Admissible.div _ (Admissible.prod univ fun j _ => hG (m j))
  have hc := recover_grouped A tag w S hs hsupp h
  have ha : Admissible (fun p => ∑ t ∈ S with t.1 = P,
      grouped A tag w t p * (p : ℚ) ^ exponent t.1 t.2 m) :=
    Admissible.sum _ fun t ht => (hc t (mem_filter.mp ht).1).mul
      (Admissible.arg.zpow _)
  apply ha.congr
  filter_upwards [hsupp] with p hp
  have H := collect A tag w S p hp (fun t =>
    if t.1 = P then (p : ℚ) ^ exponent t.1 t.2 m else 0)
  simp only [sum_filter, mul_ite, mul_zero] at H ⊢
  exact H.symm

end Specialization

#print axioms recover_finset
#print axioms recover_grouped
#print axioms specialize_matrix


section Bounded

open scoped Classical

variable {κ : Type*} [Fintype κ] [LinearOrder κ]
variable {T : ℕ → Type*} (A : ∀ p, Finset (T p))
  (tag : ∀ p, T p → Column κ) (w : ∀ p, T p → ℚ)

/-- The unnormalized contribution K of a single matrix, evaluated also
at vectors outside the original positive domain of interpolation. -/
def matrixPart (P : κ → κ → ℕ) (m : κ → ℕ) (p : ℕ) : ℚ :=
  (∑ i ∈ A p with (tag p i).1 = P,
    w p i * (p : ℚ) ^ exponent (tag p i).1 (tag p i).2 m) /
      ∏ j, Gaussian.G p (m j)

/-- A common bound on the matrix entries and signed linear terms suffices
to take all product-matrix parts in §6. The original terms may be indexed
by a different type for each prime. -/
theorem matrixPart_admissible
    (hb : ∃ B : ℕ, ∀ᶠ p in onePrimes, ∀ t ∈ A p,
      (∀ i j, (tag p t).1 i j = (tag p t).1 j i) ∧
      (∀ i j, (tag p t).1 i j ≤ B) ∧ (∀ i, ((tag p t).2 i).natAbs ≤ B))
    (h : ∀ m : κ → ℕ, (∀ a, 0 < m a) →
      Admissible (fun p => ∑ i ∈ A p, w p i *
        (p : ℚ) ^ exponent (tag p i).1 (tag p i).2 m))
    (P : κ → κ → ℕ) (m : κ → ℕ) : Admissible (matrixPart A tag w P m) := by
  obtain ⟨B, hB⟩ := hb
  let matrices := Fintype.piFinset (fun _ : κ =>
    Fintype.piFinset (fun _ : κ => range (B + 1)))
  let shifts := Fintype.piFinset (fun _ : κ => Icc (-(B : ℤ)) (B : ℤ))
  let S := (matrices ×ˢ shifts).filter fun t => ∀ i j, t.1 i j = t.1 j i
  have hs : ∀ t ∈ S, ∀ i j, t.1 i j = t.1 j i := fun _ ht => (mem_filter.mp ht).2
  have hsupp : ∀ᶠ p in onePrimes, ∀ t ∈ A p, tag p t ∈ S := by
    filter_upwards [hB] with p hp
    intro t ht
    obtain ⟨hsym, hmat, hlin⟩ := hp t ht
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hsym⟩
    · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
        mem_range.mpr (Nat.lt_succ_of_le (hmat i j))
    · refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
      have := hlin i
      omega
  exact specialize_matrix A tag w S hs hsupp h Gaussian.G
    (fun n => Admissible.prod (range n) fun i _ =>
      (Admissible.arg.pow n).sub (Admissible.arg.pow i)) P m

#print axioms matrixPart_admissible
end Bounded
end Porc.Exponential
