import Porc.GroupHistogram
import Porc.Tail
import Mathlib.GroupTheory.Index

/-!
Discarding marked group pairs and correcting the multiplicity of marks.
The actual top multiplicities here are unshifted. The moment factors retain
the extra unit label used to define GroupHistogram.mixed.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Excluded
open Filter Finset GroupHistogram

/-- The dimension of the maximal quotient of scalar weight a. -/
def d (n p : ℕ) (o : Object n p) (a : (ZMod p)ˣ) : ℕ :=
  @Top.e (Fin (p^n)) o.out.val.2 p (automorphism o.out) a

/-- Dimension of the central scalar kernel at the square of the mark. -/
def centralDim (n p : ℕ) (o : Object n p) (a : (ZMod p)ˣ) : ℕ :=
  Nat.log p (Nat.card (@Top.C (Fin (p^n)) o.out.val.2 p (automorphism o.out) (a^2)))

def defect (n p : ℕ) (o : Object n p) (a : (ZMod p)ˣ) : ℕ :=
  n - d n p o a - centralDim n p o a

def retained (n p K : ℕ) (o : Object n p) : Finset (ZMod p)ˣ :=
  (labels p).filter fun a => defect n p o a ≤ K

/-- Isomorphism classes having no retained mark. -/
def missing (n p K : ℕ) : Finset (Object n p) :=
  (objects n p).filter fun o => ∀ a ∈ labels p, K < defect n p o a

def total (n p K : ℕ) (js : List ℕ) : ℚ :=
  ∑ o ∈ objects n p, ∑ _a ∈ retained n p K o, weight n p o * powerWeight n p o js

def small (n p K : ℕ) (js : List ℕ) : ℚ :=
  ∑ o ∈ objects n p, ∑ _a ∈ (retained n p K o).filter (fun a => 2*d n p o a ≤ n),
    weight n p o * powerWeight n p o js

def TailInput : Prop :=
  ∀ A : ℕ, ∃ L : ℕ, ∀ K ≥ L, ∀ᶠ n : ℕ in atTop, ∀ᶠ p in onePrimes,
    ((missing n p K).card : ℚ) ≤ (p : ℚ) ^ Tail.cap A n

variable {n p K : ℕ}

theorem mem_missing {o : Object n p} : o ∈ missing n p K ↔
    ∀ a ∈ labels p, K < defect n p o a := by
  simp only [missing, mem_filter, mem_objects, true_and]

theorem mem_missing_iff [Fact p.Prime] {o : Object n p} : o ∈ missing n p K ↔
    ∀ a, K < defect n p o a := by
  simp only [mem_missing, labels_eq_univ, mem_univ, forall_true_left]

theorem sum_d_le [Fact p.Prime] (o : Object n p) :
    ∑ a ∈ labels p, d n p o a ≤ n := by
  rw [labels_eq_univ]
  exact @Top.sum_e_le (Fin (p^n)) o.out.val.2 p _ (automorphism o.out) n (Nat.card_fin _)

theorem unique_large [Fact p.Prime] (o : Object n p) {a b : (ZMod p)ˣ}
    (ha : n < 2*d n p o a) (hb : n < 2*d n p o b) : a = b := by
  classical
  by_contra h
  have hs : ({a,b} : Finset (ZMod p)ˣ) ⊆ labels p := by
    rw [labels_eq_univ]
    exact subset_univ _
  have ht := (sum_le_sum_of_subset_of_nonneg (f := d n p o) hs
    (fun _ _ _ => Nat.zero_le _)).trans (sum_d_le o)
  rw [sum_pair h] at ht
  omega

theorem retained_card [Fact p.Prime] (o : Object n p) :
    (retained n p K o).card ≤
      ((retained n p K o).filter fun a => 2*d n p o a ≤ n).card + 1 := by
  have h : ((retained n p K o).filter fun a => ¬ 2*d n p o a ≤ n).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact unique_large o (lt_of_not_ge (mem_filter.mp ha).2) (lt_of_not_ge (mem_filter.mp hb).2)
  have h' := card_filter_add_card_filter_not (s := retained n p K o)
    (fun a => 2*d n p o a ≤ n)
  omega

/-- Each label contributes at most one unit to this additional exponent
besides its exponent j times the dimension bound. -/
def degree : List ℕ → ℕ
  | [] => 0
  | j :: js => (j+1) + degree js

theorem weight_le_one (o : Object n p) : weight n p o ≤ 1 := by
  apply div_le_self zero_le_one
  exact_mod_cast (show 1 ≤ Nat.card (GroupCount.PairIso o.out o.out) from
    GroupCount.pairAut_card_pos o.out)

theorem power_sum_bound [Fact p.Prime] (o : Object n p) (j : ℕ) :
    (∑ a ∈ labels p, (p : ℚ)^(j * multiplicity n p o a)) ≤
      (p : ℚ)^((j+1)*(n+1)) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have ha : ((labels p).card : ℚ) ≤ p := by
    exact_mod_cast (show (labels p).card ≤ p by have := labels_card p; omega)
  calc
    _ ≤ (labels p).card • ((p : ℚ) ^ (j * (n+1))) := by
      apply sum_le_card_nsmul
      intro a ha'
      have hb := (single_le_sum (f := multiplicity n p o) (fun _ _ => Nat.zero_le _) ha').trans
        (sum_multiplicity_le n p o)
      exact pow_le_pow_right₀ hp (Nat.mul_le_mul_left j hb)
    _ ≤ (p : ℚ) * (p : ℚ)^(j*(n+1)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (p : ℚ)^(j*(n+1)+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp (by rw [add_mul, one_mul]; omega)

theorem powerWeight_nonneg (o : Object n p) (js : List ℕ) : 0 ≤ powerWeight n p o js := by
  induction js with
  | nil => simp [powerWeight]
  | cons j js ih =>
    change 0 ≤ (∑ a ∈ labels p, (p : ℚ)^(j * multiplicity n p o a)) * powerWeight n p o js
    exact mul_nonneg (sum_nonneg fun _ _ => by positivity) ih

theorem powerWeight_bound [Fact p.Prime] (o : Object n p) (js : List ℕ) :
    powerWeight n p o js ≤ (p : ℚ)^(degree js * (n+1)) := by
  induction js with
  | nil => simp [degree, powerWeight]
  | cons j js ih =>
    change (∑ a ∈ labels p, (p : ℚ)^(j * multiplicity n p o a)) * powerWeight n p o js ≤ _
    rw [degree, add_mul, pow_add]
    exact mul_le_mul (power_sum_bound o j) ih (powerWeight_nonneg o js) (by positivity)

theorem summand_bound [Fact p.Prime] (o : Object n p) (js : List ℕ) :
    weight n p o * powerWeight n p o js ≤ (p : ℚ)^((degree js : ℤ)*((n : ℤ)+1)) := by
  have h := mul_le_mul_of_nonneg_right (weight_le_one o) (powerWeight_nonneg o js)
  rw [one_mul] at h
  rw [← Int.natCast_succ, ← Int.natCast_mul, zpow_natCast]
  exact h.trans (powerWeight_bound o js)

theorem per_object [Fact p.Prime] (o : Object n p) (m : ℚ) (hm : 0 ≤ m) :
    |m - ∑ _a ∈ retained n p K o, m| ≤
      (if ∀ a ∈ labels p, K < defect n p o a then m else 0) +
      ∑ _a ∈ (retained n p K o).filter (fun a => 2*d n p o a ≤ n), m := by
  by_cases ho : ∀ a ∈ labels p, K < defect n p o a
  · have he : retained n p K o = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (ho a (mem_filter.mp ha).1).not_ge (mem_filter.mp ha).2
    simp only [ite_eq_left ho,he,sum_empty,sub_zero,filter_empty,add_zero,abs_of_nonneg hm,le_refl]
  · rw [ite_eq_right ho, zero_add]
    obtain ⟨a,ha,hk⟩ : ∃ a ∈ labels p, defect n p o a ≤ K := by
      by_contra h
      exact ho fun a ha => lt_of_not_ge (fun hk => h ⟨a,ha,hk⟩)
    have hc : (1 : ℚ) ≤ (retained n p K o).card := by
      exact_mod_cast (show 1 ≤ (retained n p K o).card from
        card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hk⟩⟩)
    have ht : ((retained n p K o).card : ℚ) ≤
        ((retained n p K o).filter fun a => 2*d n p o a ≤ n).card + 1 := by
      exact_mod_cast retained_card (K := K) o
    simp only [sum_const, nsmul_eq_mul]
    rw [abs_of_nonpos (by linarith only [mul_le_mul_of_nonneg_right hc hm])]
    linarith only [mul_le_mul_of_nonneg_right ht hm]

set_option maxHeartbeats 500000 in
theorem discrepancy (n p K : ℕ) [Fact p.Prime] (js : List ℕ) :
    |mixed n js p - total n p K js| ≤
      ((missing n p K).card : ℚ) * (p : ℚ)^((degree js : ℤ)*((n : ℤ)+1)) +
        |small n p K js| := by
  rw [mixed_eq, total, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun o _ => per_object (K := K) o _
    (mul_nonneg (weight_pos n p o).le (powerWeight_nonneg o js))).trans ?_
  rw [sum_add_distrib]
  apply add_le_add _ (le_abs_self (small n p K js))
  refine le_trans ?_ (show (∑ o ∈ missing n p K, weight n p o * powerWeight n p o js) ≤
      ((missing n p K).card : ℚ) * (p : ℚ)^((degree js : ℤ)*((n : ℤ)+1)) by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (missing n p K)
      (fun o => weight n p o * powerWeight n p o js) _ (fun o _ => summand_bound o js))
  rw [missing,sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro o _
  by_cases ho : ∀ a ∈ labels p, K < defect n p o a
  · simp only [ite_eq_left ho]
  · simp only [ite_eq_right ho]

theorem bound (h : TailInput) (A : ℕ) (js : List ℕ) :
    ∃ L : ℕ, ∀ K ≥ L, ∃ c : ℤ, ∀ᶠ n : ℕ in atTop, ∀ᶠ p in onePrimes,
      |mixed n js p - total n p K js| ≤
        (p : ℚ)^(Tail.cap A n + c*((n : ℤ)+1)) + |small n p K js| := by
  obtain ⟨L,hL⟩ := h A
  refine ⟨L, fun K hK => ⟨degree js, ?_⟩⟩
  filter_upwards [hL K hK] with n hn
  have hp : ∀ᶠ p in onePrimes, Nat.Prime p :=
    eventually_iff.mpr ⟨1, one_pos, 0, fun _ _ hp _ => hp⟩
  filter_upwards [hn,hp] with p hcard hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp₀ : (0 : ℚ) < p := by exact_mod_cast hprime.pos
  refine (discrepancy n p K js).trans ?_
  rw [zpow_add₀ hp₀.ne']
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcard (by positivity)) _

/- Verification that the numerical parameters do not depend on the choice
of representative in the quotient of labelled pairs. -/
open GroupCount

theorem d_mk (n p : ℕ) [Fact p.Prime] (z : FixedPairs (Fin (p^n))) (a : (ZMod p)ˣ) :
    d n p (Quotient.mk _ z) a = @Top.e _ z.val.2 p (automorphism z) a := by
  have h := multiplicity_mk n p z a
  unfold GroupHistogram.multiplicity pairShifted shifted at h
  exact Nat.add_right_cancel h

private theorem card_C_transport {G H : Type*} [Group G] [Group H] (p : ℕ) [Fact p.Prime]
    (g : MulAut G) (g' : MulAut H) (a : (ZMod p)ˣ) (e : G ≃* H)
    (he : ∀ x, e (g x) = g' (e x)) : Nat.card (Top.C p g a) = Nat.card (Top.C p g' a) := by
  rw [← Top.map_C_equiv a e he, Subgroup.card_map_of_injective e.injective]

theorem centralDim_mk (n p : ℕ) [Fact p.Prime] (z : FixedPairs (Fin (p^n))) (a : (ZMod p)ˣ) :
    centralDim n p (Quotient.mk _ z) a =
      Nat.log p (Nat.card (@Top.C _ z.val.2 p (automorphism z) (a^2))) := by
  let o : Object n p := Quotient.mk _ z
  have h : MulAction.orbitRel (Equiv.Perm (Fin (p ^ n))) (FixedPairs (Fin (p ^ n)))
      z o.out := Quotient.exact (Quotient.out_eq o).symm
  obtain ⟨f⟩ := (pair_orbit_iff z o.out).mp h
  have hc := @card_C_transport _ _ o.out.val.2 z.val.2 p _ (automorphism o.out)
    (automorphism z) (a^2) f.val (fun x => DFunLike.congr_fun f.property x)
  exact congrArg (Nat.log p) hc

theorem defect_mk (n p : ℕ) [Fact p.Prime] (z : FixedPairs (Fin (p^n))) (a : (ZMod p)ˣ) :
    defect n p (Quotient.mk _ z) a =
      n - @Top.e _ z.val.2 p (automorphism z) a -
        Nat.log p (Nat.card (@Top.C _ z.val.2 p (automorphism z) (a^2))) := by
  rw [defect, d_mk, centralDim_mk]

theorem index_C_K {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (g : MulAut G)
    (a : (ZMod p)ˣ) (hG : Nat.card G = p^n) :
    (Top.C p g (a^2)).relIndex (Top.K p g a) =
      p^(n - Top.e p g a - Nat.log p (Nat.card (Top.C p g (a^2)))) ∧
    Top.e p g a + Nat.log p (Nat.card (Top.C p g (a^2))) ≤ n := by
  have hp := (Fact.out : p.Prime)
  have hc := (Top.C_le_D p g (a^2)).trans (Top.D_le_K p g a)
  have hd := Subgroup.card_dvd_of_le hc
  rw [Top.card_K p g a hG] at hd
  obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hi := Subgroup.relIndex_mul_card (Top.C p g (a^2)) (Top.K p g a)
  rw [inf_eq_left.mpr hc,hk',Top.card_K p g a hG] at hi
  rw [hk',Nat.log_pow hp.one_lt]
  constructor
  · apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k)
    rw [← pow_add,Nat.sub_add_cancel hk,hi]
  · have := Top.e_le p g a hG
    omega

theorem defect_index [Fact p.Prime] (o : Object n p) (a : (ZMod p)ˣ) :
    let _ : Group (Fin (p^n)) := o.out.val.2
    (Top.C p (automorphism o.out) (a^2)).relIndex (Top.K p (automorphism o.out) a) =
      p^defect n p o a :=
  (@index_C_K n _ o.out.val.2 p _ (automorphism o.out) a (Nat.card_fin _)).1

theorem defect_split [Fact p.Prime] (o : Object n p) (a : (ZMod p)ˣ) :
    d n p o a + centralDim n p o a + defect n p o a = n := by
  have h : d n p o a + centralDim n p o a ≤ n :=
    (@index_C_K n _ o.out.val.2 p _ (automorphism o.out) a (Nat.card_fin _)).2
  unfold defect
  omega

/-- It suffices to cover the missing classes at one explicit defect cutoff.
The word encoding may be chosen independently for each dimension profile. -/
def EncodingInput : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ p in onePrimes,
    ∃ (I : Finset (Fin (n^2) → Fin (n+1))) (family : (Fin (n^2) → Fin (n+1)) → Finset (Object n p)),
      (∀ o ∈ missing n p (Tail.bound A), ∃ i ∈ I, o ∈ family i) ∧
      ∀ i ∈ I, ∃ E : ℕ, Tail.Rejected A Tail.budget n E ∧
        Nonempty (↥(family i) ↪ (Fin E → Fin p))

theorem tailInput_of_encodings (h : EncodingInput) : TailInput := by
  intro A
  refine ⟨Tail.bound A, ?_⟩
  intro K hK
  filter_upwards [h A, eventually_ge_atTop (Tail.minSize A)] with n hn hn'
  filter_upwards [hn, (eventually_gt_atTop (n+1)).filter_mono onePrimes_le] with p hpp hp
  obtain ⟨I,family,hcover,henc⟩ := hpp
  apply Tail.card_of_encodings hp (Tail.range_of_minSize hn').large
    (missing n p K) I family le_rfl ⟨Subtype.val,Subtype.val_injective⟩ _ henc
  intro o ho
  apply hcover o
  exact mem_missing.mpr fun a ha => hK.trans_lt (mem_missing.mp ho a ha)

end Porc.Excluded

#print axioms Porc.Excluded.unique_large
#print axioms Porc.Excluded.bound
#print axioms Porc.Excluded.defect_mk
#print axioms Porc.Excluded.defect_index
#print axioms Porc.Excluded.defect_split
#print axioms Porc.Excluded.tailInput_of_encodings
