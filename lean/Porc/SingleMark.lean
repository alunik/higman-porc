import Porc.Gaussian
import Porc.RowExtraction
import Porc.Shift

/-!
# Factorization for one marked eigenvalue

The shifted multiplicity is stored as a natural number `m = D + 1`.
The value `m = 0` is included. Exponents in the two polynomial variables
and in the dimension kernel are integers.
-/

namespace Porc.SingleMark

open Finset

noncomputable section

/-- The integer triangular polynomial, including its value at minus one. -/
def B (v : ℤ) : ℤ := v * (v + 1) / 2

def Φ (q n : ℕ) : ℚ :=
  ∏ i ∈ range n, (1 - (q : ℚ) ^ (-((i : ℤ) + 1)))

/-- The polynomial P with parameter τ = a - 1. -/
def P (q a : ℕ) (V : ℚ) : ℚ :=
  ∏ i ∈ range a, (1 - (q : ℚ) ^ ((i : ℤ) - 1) * V)

theorem q_gt_one {q : ℕ} (hq : 2 ≤ q) : 1 < (q : ℚ) := by
  exact_mod_cast (show 1 < q by omega)

theorem q_ne {q : ℕ} (hq : 2 ≤ q) : (q : ℚ) ≠ 0 :=
  ne_of_gt (lt_trans zero_lt_one (q_gt_one hq))

theorem Φ_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < Φ q n := by
  apply prod_pos
  intro i _
  exact sub_pos.mpr (zpow_lt_one_of_neg₀ (q_gt_one hq) (by omega))

theorem P_eval {q : ℕ} (hq : 2 ≤ q) (s a : ℕ) :
    Φ q (s + a) = Φ q s * P q a ((q : ℚ) ^ (-(((s + a : ℕ) : ℤ) - 1))) := by
  unfold Φ P
  rw [prod_range_add]
  congr 1
  rw [← prod_range_reflect (fun j => 1 - (q : ℚ) ^ (-(((s + j : ℕ) : ℤ) + 1))) a]
  apply prod_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [← zpow_add₀ (q_ne hq)]
  congr 2
  omega

theorem P_vanish {q : ℕ} (hq : 2 ≤ q) {m a : ℕ} (h : m < a) :
    P q a ((q : ℚ) ^ (-((m : ℤ) - 1))) = 0 := by
  apply prod_eq_zero (mem_range.mpr h)
  rw [← zpow_add₀ (q_ne hq), add_neg_cancel, zpow_zero, sub_self]

theorem P_div {q : ℕ} (hq : 2 ≤ q) (s a : ℕ) :
    P q a ((q : ℚ) ^ (-(((s + a : ℕ) : ℤ) - 1))) / Φ q (s + a) = 1 / Φ q s := by
  rw [div_eq_div_iff (Φ_pos hq _).ne' (Φ_pos hq _).ne', one_mul, mul_comm]
  exact (P_eval hq s a).symm

/-- The order product of the general linear group with its leading power removed. -/
theorem gl_product {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (∏ i ∈ range n, ((q : ℚ)^n - (q : ℚ)^i)) =
      (q : ℚ)^((n : ℤ)^2) * Φ q n := by
  have hc : (q : ℚ)^((n : ℤ)^2) = ∏ _i ∈ range n, (q : ℚ)^n := by
    rw [prod_const, card_range, sq, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hc]
  unfold Φ
  rw [← prod_range_reflect (fun i => 1 - (q : ℚ)^(-((i : ℤ)+1))) n, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [mul_sub, mul_one, ← zpow_natCast _ n, ← zpow_natCast _ i, ← zpow_add₀ (q_ne hq)]
  simp only [mem_range] at hi
  congr 2
  omega

theorem B_step (v : ℤ) : B (v + 1) = B v + v + 1 := by
  unfold B
  rw [show (v + 1) * (v + 1 + 1) = v * (v + 1) + 2 * (v + 1) by ring]
  omega

theorem B_shift (v : ℤ) (s : ℕ) :
    B (s + v) = B v + (s : ℤ) * (v + 1) + (s.choose 2 : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.choose_succ_succ' s 1, Nat.choose_one_right]
    push_cast
    rw [show (s : ℤ) + 1 + v = (s + v) + 1 by ring, B_step, ih]
    ring


/-- The data of one marked core and one subspace in the Möbius sum.
Each entry in `marks` consists of an exponent and the sum of the
corresponding powers over the other eigenvalues. -/
structure Row where
  r : ℕ
  t : ℕ
  z : ℕ
  δ : ℕ
  δ_le : δ ≤ 1
  h₀ : ℕ
  e₀ : ℕ
  scalar : ℚ
  marks : List (ℕ × ℚ)

def D (m : ℕ) : ℤ := (m : ℤ) - 1

def weight (q m : ℕ) (js : List (ℕ × ℚ)) : ℚ :=
  (js.map fun j => (q : ℚ)^(j.1*m) + j.2).prod

def weightEval (q : ℕ) (V : ℚ) (js : List (ℕ × ℚ)) : ℚ :=
  (js.map fun j => (q : ℚ)^j.1 * V^(-(j.1 : ℤ)) + j.2).prod

theorem weight_eval {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (js : List (ℕ × ℚ)) :
    weightEval q ((q : ℚ)^(-D m)) js = weight q m js := by
  unfold weightEval weight
  congr 1
  apply List.map_congr_left
  intro j _
  rw [← zpow_mul, ← zpow_natCast _ j.1, ← zpow_add₀ (q_ne hq), ← zpow_natCast _ (j.1*m)]
  have h : (j.1 : ℤ) + -D m * -(j.1 : ℤ) = ((j.1 * m : ℕ) : ℤ) := by
    unfold D
    push_cast
    ring
  rw [h]

namespace Row

def a (p : Row) := p.t + p.δ
def τ (p : Row) := D p.a
def ρ (p : Row) := p.r + (1 - p.δ)
def h (p : Row) (s : ℕ) := p.h₀ + p.t*s + s.choose 2 + 2*p.δ*s
def e (p : Row) (s : ℕ) := p.e₀ + p.δ*s

theorem dim_shift (p : Row) (s b u : ℕ) :
    p.ρ + u + (s+p.a) + b = p.r + (p.t+s) + (b+u) + 1 := by
  unfold ρ a
  have := p.δ_le
  omega

theorem D_shift (p : Row) (s : ℕ) : D (s+p.a) = (s : ℤ) + p.τ := by
  unfold τ D
  omega

theorem he_shift (p : Row) (s : ℕ) :
    (p.h s : ℤ) - p.e s = B (D (s+p.a)) + ((p.h₀ : ℤ)-p.e₀) - B p.τ := by
  rw [D_shift, B_shift]
  unfold h e τ D a
  push_cast
  ring

def α (p : Row) (u : ℕ) : ℤ := (p.h₀ : ℤ) - p.e₀ - B p.τ - u
def γ (p : Row) (u : ℕ) : ℤ := (p.t : ℤ) + p.z - 2*p.τ + (u : ℤ)*p.δ
def offset (p : Row) (u : ℕ) : ℤ :=
  -B u - (u : ℤ)*p.e₀ + (u : ℤ)*p.δ*p.τ - p.τ^2 + p.τ*((p.t : ℤ) + p.z)

end Row

def kernelExp (m b : ℕ) : ℤ := (b : ℤ)*B (D m) - (b : ℤ)^2 - D m ^ 2

def eulerExp (h e b u : ℕ) : ℤ :=
  (b : ℤ)*((h : ℤ)-e) - (b : ℤ)^2 - (u : ℤ)*((b : ℤ)+e) - B u

def extraExp (p : Row) (s : ℕ) : ℤ := -(s : ℤ)^2 - (s : ℤ)*((p.t : ℤ)+p.z)

theorem exponent_shift (p : Row) (s b u : ℕ) :
    kernelExp (s+p.a) b + p.offset u + (b : ℤ)*p.α u +
      (-D (s+p.a)) * p.γ u =
      extraExp p s + eulerExp (p.h s) (p.e s) b u := by
  unfold kernelExp eulerExp extraExp Row.offset Row.α Row.γ
  rw [p.he_shift, p.D_shift]
  unfold Row.e
  push_cast
  ring


def kernel (q m b : ℕ) : ℚ :=
  (q : ℚ)^(kernelExp m b) / (Φ q b * Φ q m)

def coefficient (p : Row) (q u : ℕ) (X V : ℚ) : ℚ :=
  p.scalar * (-1 : ℚ)^u / Φ q u * (q : ℚ)^(p.offset u) *
    X^(p.α u) * V^(p.γ u) * P q p.a V * weightEval q V p.marks

def eulerTerm (q h e b u : ℕ) : ℚ :=
  (-1 : ℚ)^u * (q : ℚ)^(eulerExp h e b u) / (Φ q b * Φ q u)

def expanded (p : Row) (q s b u : ℕ) : ℚ :=
  p.scalar * weight q (s+p.a) p.marks * ((q : ℚ)^(extraExp p s) / Φ q s) *
    eulerTerm q (p.h s) (p.e s) b u

/-- The product in the coefficient kills the entire forbidden range. -/
theorem coefficient_vanish {q : ℕ} (hq : 2 ≤ q) (p : Row) {m : ℕ} (hm : m < p.a)
    (u : ℕ) (X : ℚ) :
    coefficient p q u X ((q : ℚ)^(-D m)) = 0 := by
  unfold coefficient D
  rw [P_vanish hq hm, mul_zero, zero_mul]

/-- The single-mark identity, including the admissible endpoint D = -1. -/
theorem factorization {q : ℕ} (hq : 2 ≤ q) (p : Row) (s b u : ℕ) :
    kernel q (s+p.a) b * coefficient p q u ((q : ℚ)^b) ((q : ℚ)^(-D (s+p.a))) =
      expanded p q s b u := by
  unfold kernel coefficient
  rw [weight_eval hq, ← zpow_natCast (q : ℚ) b, ← zpow_mul, ← zpow_mul]
  calc
    _ = p.scalar * weight q (s+p.a) p.marks * (-1 : ℚ)^u *
          ((q : ℚ)^(kernelExp (s+p.a) b) * (q : ℚ)^(p.offset u) *
            (q : ℚ)^((b : ℤ)*p.α u) * (q : ℚ)^((-D (s+p.a))*p.γ u)) /
          (Φ q b * Φ q u) * (P q p.a ((q : ℚ)^(-D (s+p.a))) / Φ q (s+p.a)) := by ring
    _ = _ := by
      rw [← zpow_add₀ (q_ne hq), ← zpow_add₀ (q_ne hq), ← zpow_add₀ (q_ne hq),
        exponent_shift, zpow_add₀ (q_ne hq)]
      unfold D
      rw [P_div hq]
      unfold expanded eulerTerm
      ring

theorem choose_exp (n : ℕ) : (n.choose 2 : ℤ) - (n : ℤ)^2 = -B n := by
  have h : B n = (n : ℤ) + (n.choose 2 : ℤ) := by
    simpa [show B 0 = 0 by rfl] using B_shift 0 n
  have h2 : 2 * B n = (n : ℤ)^2 + n := by
    clear h
    induction n with
    | zero => norm_num [B]
    | succ n ih =>
      push_cast
      rw [B_step]
      linear_combination ih
  omega

/-- The normal form of one Gaussian summand. -/
theorem gaussian_term {q : ℕ} (hq : 2 ≤ q) (h e b u : ℕ) :
    ((q : ℚ)^((b : ℤ)*((h : ℤ)-(e : ℤ))) / Gaussian.G q b) *
        (Gaussian.mu q u * (q : ℚ)^(-((u : ℤ)*((e : ℤ)+(b : ℤ)))) / Gaussian.G q u) =
      eulerTerm q h e b u := by
  unfold Gaussian.G Gaussian.mu
  rw [gl_product hq b, gl_product hq u, ← zpow_natCast (q : ℚ) (u.choose 2)]
  calc
    _ = (-1 : ℚ)^u *
          (((q : ℚ)^((b : ℤ)*((h : ℤ)-e)) / (q : ℚ)^((b : ℤ)^2)) *
           ((q : ℚ)^((u.choose 2 : ℤ)) / (q : ℚ)^((u : ℤ)^2)) *
           (q : ℚ)^(-((u : ℤ)*((e : ℤ)+b)))) /
           (Φ q b * Φ q u) := by ring
    _ = _ := by
      rw [← zpow_sub₀ (q_ne hq), ← zpow_sub₀ (q_ne hq), choose_exp,
          ← zpow_add₀ (q_ne hq), ← zpow_add₀ (q_ne hq)]
      unfold eulerTerm eulerExp
      congr 3
      ring

theorem automorphism_factor {q : ℕ} (hq : 2 ≤ q) (p : Row) (s : ℕ) :
    (q : ℚ)^(-((s : ℤ)*((p.t : ℤ)+p.z))) / Gaussian.G q s =
      (q : ℚ)^(extraExp p s) / Φ q s := by
  unfold Gaussian.G
  rw [gl_product hq, ← div_div, ← zpow_sub₀ (q_ne hq)]
  unfold extraExp
  congr 2
  ring


/-- The contribution prior to Gaussian expansion. The scalar is
the core mass times the Möbius value of the selected subspace. -/
def marked (p : Row) (q s c : ℕ) : ℚ :=
  p.scalar * weight q (s+p.a) p.marks *
    ((q : ℚ)^(-((s : ℤ)*((p.t : ℤ)+p.z))) / Gaussian.G q s) *
    ((q : ℚ)^(-((c : ℤ)*p.e s)) * Gaussian.coeff q (p.h s) c)

theorem marked_factor {q : ℕ} (hq : 2 ≤ q) (p : Row) (s c : ℕ) :
    marked p q s c =
      ∑ b ∈ range (c+1), kernel q (s+p.a) b *
        coefficient p q (c-b) ((q : ℚ)^b) ((q : ℚ)^(-D (s+p.a))) := by
  unfold marked
  rw [Gaussian.expansion hq, mul_sum, automorphism_factor hq]
  apply sum_congr rfl
  intro b _
  rw [gaussian_term hq, factorization hq]
  rfl

/-- A term of C_R, extended by zero when the Euler index would be negative. -/
def atIndex (p : Row) (q R : ℕ) (X V : ℚ) : ℚ :=
  if p.ρ ≤ R then coefficient p q (R-p.ρ) X V else 0

/-- The dimension constraint is m + N = n + 1, with N = R + b. -/
def direct (p : Row) (q m N : ℕ) : ℚ :=
  if p.a ≤ m ∧ p.ρ ≤ N then marked p q (m-p.a) (N-p.ρ) else 0

theorem direct_spec {q : ℕ} (hq : 2 ≤ q) (p : Row) (m N : ℕ) :
    direct p q m N =
      ∑ b ∈ range (N+1), kernel q m b *
        atIndex p q (N-b) ((q : ℚ)^b) ((q : ℚ)^(-D m)) := by
  unfold direct
  by_cases hm : p.a ≤ m
  · by_cases hN : p.ρ ≤ N
    · rw [ite_eq_left ⟨hm, hN⟩, marked_factor hq, Nat.sub_add_cancel hm]
      trans ∑ b ∈ range (N-p.ρ+1), kernel q m b *
        atIndex p q (N-b) ((q : ℚ)^b) ((q : ℚ)^(-D m))
      · apply sum_congr rfl
        intro b hb
        simp only [mem_range] at hb
        unfold atIndex
        rw [ite_eq_left (show p.ρ ≤ N-b by omega), Nat.sub_right_comm]
      · apply sum_subset (range_mono (by omega))
        intro b hb₀ hb
        simp only [mem_range] at hb₀ hb
        unfold atIndex
        rw [ite_eq_right (show ¬p.ρ ≤ N-b by omega), mul_zero]
    · rw [ite_eq_right (by simp [hN])]
      symm
      apply sum_eq_zero
      intro b _
      unfold atIndex
      rw [ite_eq_right (show ¬p.ρ ≤ N-b by omega), mul_zero]
  · rw [ite_eq_right (by simp [hm])]
    symm
    apply sum_eq_zero
    intro b _
    unfold atIndex
    split
    · rw [coefficient_vanish hq p (by omega), mul_zero]
    · rw [mul_zero]


variable {ι : Type*}

/-- A finite family of rows after choosing the core data and the Möbius subspaces. -/
def C (I : Finset ι) (rows : ι → Row) (q R : ℕ) (X V : ℚ) : ℚ :=
  ∑ i ∈ I, atIndex (rows i) q R X V

/-- Specialization for an arbitrary finite family of rows.
The mark is m = D + 1 and N = n - D. -/
theorem specialize {q : ℕ} (hq : 2 ≤ q) (I : Finset ι) (rows : ι → Row)
    (m N : ℕ) :
    ∑ i ∈ I, direct (rows i) q m N =
      ∑ R ∈ range (N+1), kernel q m (N-R) *
        C I rows q R ((q : ℚ)^(N-R)) ((q : ℚ)^(-D m)) := by
  simp_rw [direct_spec hq]
  rw [sum_comm, ← sum_range_reflect (fun R => kernel q m (N-R) *
    C I rows q R ((q : ℚ)^(N-R)) ((q : ℚ)^(-D m))) (N+1)]
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at hb
  simp only [Nat.add_sub_cancel, show N-(N-b) = b by omega, C, mul_sum]

/-- At fixed dimension n, the variables of a surviving direct summand satisfy
n = r + t + s + c, even at m = 0. -/
theorem direct_dimension (p : Row) {m n : ℕ} (hm : m ≤ n+1)
    (ha : p.a ≤ m) (hr : p.ρ ≤ n+1-m) :
    n = p.r + (p.t + (m-p.a)) + (n+1-m-p.ρ) := by
  have H := p.dim_shift (m-p.a) (n+1-m-p.ρ) 0
  omega


/-! ## Finite support in the two Laurent variables -/

def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(n : ℤ)) (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ)

/-- The sign on the second index agrees with the dimension kernel. -/
def Laurent (n : ℕ) (f : ℚ → ℚ → ℚ) : Prop :=
  ∃ c : ℤ × ℤ → ℚ, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
    f X V = ∑ k ∈ box n, c k * X^k.1 * V^(-k.2)

namespace Laurent

variable {n m : ℕ} {f g : ℚ → ℚ → ℚ}

theorem monomial (a b : ℤ) (r : ℚ) (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) :
    Laurent n (fun X V => r * X^a * V^b) := by
  refine ⟨fun k => if k = (a,-b) then r else 0, ?_⟩
  intro X V _ _
  have h : (a,-b) ∈ box n := by
    simp only [box, mem_product, mem_Icc]
    omega
  simp [ite_mul, h]

theorem const (n : ℕ) (r : ℚ) : Laurent n (fun _ _ => r) := by
  simpa using monomial (n:=n) 0 0 r (by simp) (by simp)

theorem add (hf : Laurent n f) (hg : Laurent n g) :
    Laurent n (fun X V => f X V + g X V) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun k => a k + b k, ?_⟩
  intro X V hx hv
  simp only [ha X V hx hv, hb X V hx hv, add_mul, sum_add_distrib]

theorem sum {ι : Type*} (I : Finset ι) (f : ι → ℚ → ℚ → ℚ)
    (hf : ∀ i ∈ I, Laurent n (f i)) :
    Laurent n (fun X V => ∑ i ∈ I, f i X V) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const n 0
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem mono (hf : Laurent n f) (hnm : n ≤ m) : Laurent m f := by
  obtain ⟨c,hc⟩ := hf
  have h : box n ⊆ box m := by
    intro k hk
    simp only [box, mem_product, mem_Icc] at hk ⊢
    omega
  refine ⟨fun k => if k ∈ box n then c k else 0, ?_⟩
  intro X V hx hv
  rw [hc X V hx hv]
  trans ∑ k ∈ box n, (if k ∈ box n then c k else 0) * X^k.1 * V^(-k.2)
  · exact sum_congr rfl (fun k hk => by rw [ite_eq_left hk])
  · apply sum_subset h
    intro k _ hk
    rw [ite_eq_right hk, zero_mul, zero_mul]

theorem congr (hf : Laurent n f) (heq : ∀ X V : ℚ, X ≠ 0 → V ≠ 0 → f X V = g X V) :
    Laurent n g := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c, fun X V hx hv => (heq X V hx hv).symm.trans (hc X V hx hv)⟩

theorem mul (hf : Laurent n f) (hg : Laurent m g) :
    Laurent (n + m) (fun X V => f X V * g X V) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let term := fun (k l : ℤ × ℤ) (X V : ℚ) =>
    (a k * b l) * X^(k.1+l.1) * V^(-(k.2+l.2))
  have hsum : Laurent (n+m) (fun X V => ∑ k ∈ box n, ∑ l ∈ box m, term k l X V) := by
    refine sum (box n) (fun k X V => ∑ l ∈ box m, term k l X V) ?_
    intro k hk
    refine sum (box m) (term k) ?_
    intro l hl
    simp only [box, mem_product, mem_Icc] at hk hl
    exact monomial (k.1+l.1) (-(k.2+l.2)) (a k*b l) (by omega) (by omega)
  apply hsum.congr
  intro X V hx hv
  rw [ha X V hx hv, hb X V hx hv, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  dsimp [term]
  rw [zpow_add₀ hx, neg_add, zpow_add₀ hv]
  ring

theorem P_laurent (q a : ℕ) : Laurent a (fun _ V => P q a V) := by
  induction a with
  | zero => simpa [P] using const 0 1
  | succ a ih =>
    have h : Laurent 1 (fun _ V => 1 - (q : ℚ)^((a : ℤ)-1)*V) := by
      simpa [sub_eq_add_neg] using ((const 1 1).add
        (monomial 0 1 (-((q : ℚ)^((a : ℤ)-1))) (by simp) (by simp)))
    simpa only [P, prod_range_succ] using ih.mul h

end Laurent


def markDegree (js : List (ℕ × ℚ)) := (js.map Prod.fst).sum

theorem weight_laurent (q : ℕ) (js : List (ℕ × ℚ)) :
    Laurent (markDegree js) (fun _ V => weightEval q V js) := by
  induction js with
  | nil => simpa [weightEval, markDegree] using Laurent.const 0 1
  | cons j js ih =>
    have hf : Laurent j.1 (fun _ V => (q : ℚ)^j.1 * V^(-(j.1 : ℤ)) + j.2) := by
      simpa using (Laurent.monomial (n:=j.1) 0 (-(j.1 : ℤ)) ((q : ℚ)^j.1)
        (by simp) (by simp)).add (Laurent.const j.1 j.2)
    simpa [weightEval, markDegree] using hf.mul ih

def width (p : Row) (u : ℕ) :=
  ((p.α u).natAbs + (p.γ u).natAbs) + p.a + markDegree p.marks

theorem coefficient_laurent (p : Row) (q u : ℕ) :
    Laurent (width p u) (coefficient p q u) := by
  let r := p.scalar * (-1 : ℚ)^u / Φ q u * (q : ℚ)^(p.offset u)
  have hm := Laurent.monomial (n := (p.α u).natAbs + (p.γ u).natAbs)
    (p.α u) (p.γ u) r (by omega) (by omega)
  exact (hm.mul (Laurent.P_laurent q p.a)).mul (weight_laurent q p.marks)

theorem C_laurent {I : Finset ι} {rows : ι → Row} {R W : ℕ}
    (hw : ∀ i ∈ I, (rows i).ρ ≤ R → width (rows i) (R-(rows i).ρ) ≤ W) (q : ℕ) :
    Laurent W (C I rows q R) := by
  apply Laurent.sum I (fun i => atIndex (rows i) q R)
  intro i hi
  unfold atIndex
  by_cases h : (rows i).ρ ≤ R
  · simpa [h] using (coefficient_laurent (rows i) q (R-(rows i).ρ)).mono (hw i hi h)
  · simpa [h] using Laurent.const W 0

/-- A dimension kernel, with `M = N + 1`, allowing the endpoint `N = -1`. -/
def T (q M : ℕ) (α β : ℤ) : ℚ :=
  ∑ b ∈ range (M+1),
    (q : ℚ)^(kernelExp (M-b) b + α*b + β*D (M-b)) /
      (Φ q b * Φ q (M-b))

theorem column_eval {q : ℕ} (hq : 2 ≤ q) (m b : ℕ) (α β : ℤ) (c : ℚ) :
    kernel q m b * (c * ((q : ℚ)^b)^α * ((q : ℚ)^(-D m))^(-β)) =
      c * ((q : ℚ)^(kernelExp m b + α*b + β*D m) / (Φ q b * Φ q m)) := by
  unfold kernel
  rw [← zpow_natCast (q : ℚ) b, ← zpow_mul, ← zpow_mul,
    zpow_add₀ (q_ne hq), zpow_add₀ (q_ne hq)]
  rw [show -D m * -β = β * D m by ring, mul_comm (b : ℤ) α]
  ring

/-- Any fixed coefficient table that represents C gives the same table of
dimension columns. This retains the coefficients for later specialization. -/
theorem kernel_with_table {q : ℕ} (hq : 2 ≤ q) {I : Finset ι} {rows : ι → Row} {R W : ℕ}
    {c : ℤ × ℤ → ℚ}
    (hc : ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      C I rows q R X V = ∑ l ∈ box W, c l * X^l.1 * V^(-l.2))
    (M : ℕ) :
    (∑ b ∈ range (M+1), kernel q (M-b) b *
      C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (M-b)))) =
    ∑ l ∈ box W, c l * T q M l.1 l.2 := by
  simp only [T, mul_sum]
  rw [sum_comm (s := box W)]
  apply sum_congr rfl
  intro b _
  rw [hc _ _ (pow_ne_zero b (q_ne hq)) (zpow_ne_zero _ (q_ne hq)), mul_sum]
  exact sum_congr rfl (fun l _ => column_eval hq (M-b) b l.1 l.2 (c l))

/-- The same finite rectangular set of columns works in every dimension.
The width bound only concerns the fixed core and the chosen powers. -/
theorem kernel_expansion {q : ℕ} (hq : 2 ≤ q) {I : Finset ι} {rows : ι → Row} {R W : ℕ}
    (hw : ∀ i ∈ I, (rows i).ρ ≤ R → width (rows i) (R-(rows i).ρ) ≤ W) :
    ∃ c : ℤ × ℤ → ℚ, ∀ M : ℕ,
      (∑ b ∈ range (M+1), kernel q (M-b) b *
        C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (M-b)))) =
      ∑ l ∈ box W, c l * T q M l.1 l.2 := by
  obtain ⟨c,hc⟩ := C_laurent hw q
  exact ⟨c, kernel_with_table hq hc⟩

/-- A common bound for the support for all field sizes when the core
dimensions, coefficient degree, Euler index and mark degrees are bounded. -/
theorem width_bound (p : Row) (u k : ℕ)
    (ht : p.t ≤ k) (hz : p.z ≤ k) (hh : p.h₀ ≤ k) (he : p.e₀ ≤ k)
    (hu : u ≤ k) (hm : markDegree p.marks ≤ k) :
    width p u ≤ k*(k+1) + 10*k + 4 := by
  have hd := p.δ_le
  have hτ : -1 ≤ p.τ ∧ p.τ ≤ k := by unfold Row.τ D Row.a; omega
  have hB : 0 ≤ B p.τ ∧ B p.τ ≤ (k : ℤ)*(k+1) := by
    have h₀ : 0 ≤ p.τ * (p.τ+1) := by
      rcases show p.τ = -1 ∨ 0 ≤ p.τ by omega with h | h
      · simp [h]
      · exact mul_nonneg h (by omega)
    have h₁ : p.τ * (p.τ+1) ≤ (k : ℤ)*(k+1) := by
      nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - p.τ by omega)
        (show 0 ≤ (k : ℤ) + p.τ + 1 by omega)]
    unfold B
    omega
  have hud : (u : ℤ)*p.δ ≤ k := by
    have h := Nat.mul_le_mul hu hd
    rw [mul_one] at h
    exact_mod_cast h
  have hud' : 0 ≤ (u : ℤ)*p.δ := by positivity
  have hk : ((k*(k+1) : ℕ) : ℤ) = (k : ℤ)*(k+1) := by
    push_cast
    rfl
  unfold width Row.α Row.γ Row.a
  omega

open Filter

theorem Φ_admissible (n : ℕ) : Admissible (fun q => Φ q n) :=
  Admissible.prod (range n) (F := fun i q => 1 - (q : ℚ) ^ (-((i : ℤ) + 1)))
    (fun _ _ => (Admissible.const 1).sub (Admissible.arg.zpow _))

theorem kernel_admissible (m b : ℕ) : Admissible (fun q => kernel q m b) :=
  (Admissible.arg.zpow _).div ((Φ_admissible b).mul (Φ_admissible m))

/-- Once the individual Laurent coefficients are admissible, so is the
mass with this mark. The finite number of rows may vary with the prime. -/
theorem specialize_admissible
    (I : ℕ → Finset ι) (rows : ℕ → ι → Row) (m N : ℕ)
    (h : ∀ R ≤ N, ∃ (W : ℕ) (c : ℤ × ℤ → ℕ → ℚ),
      (∀ l ∈ box W, Admissible (c l)) ∧
      ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2)) :
    Admissible (fun q => ∑ i ∈ I q, direct (rows q i) q m N) := by
  have hq : ∀ᶠ q in onePrimes, 2 ≤ q := (eventually_ge_atTop 2).filter_mono onePrimes_le
  have hC (R : ℕ) (hr : R ≤ N) :
      Admissible (fun q => C (I q) (rows q) q R ((q : ℚ)^(N-R)) ((q : ℚ)^(-D m))) := by
    obtain ⟨W,c,hc,hcv⟩ := h R hr
    apply (Admissible.sum (box W)
      (F := fun l q => c l q * ((q : ℚ)^(N-R))^l.1 * ((q : ℚ)^(-D m))^(-l.2))
      (fun l hl => ((hc l hl).mul ((Admissible.arg.pow _).zpow _)).mul
        ((Admissible.arg.zpow _).zpow _))).congr
    filter_upwards [hq, hcv] with q hq' hc'
    exact (hc' _ _ (pow_ne_zero _ (q_ne hq')) (zpow_ne_zero _ (q_ne hq'))).symm
  apply (Admissible.sum (range (N+1))
    (F := fun R q => kernel q m (N-R) *
      C (I q) (rows q) q R ((q : ℚ)^(N-R)) ((q : ℚ)^(-D m)))
    (fun R hR => (kernel_admissible _ _).mul (hC R (Nat.le_of_lt_succ (mem_range.mp hR))))).congr
  filter_upwards [hq] with q hq'
  exact (specialize hq' (I q) (rows q) m N).symm

/-! ## Regrouping the complete finite sum -/

private theorem triangle_pad (M i : ℕ) (hi : i ≤ M) (f : ℕ → ℚ) :
    ∑ j ∈ range (M-i+1), f j =
      ∑ j ∈ range (M+1), if i+j ≤ M then f j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

/-- Change coordinates from (m,R) to (R,b) on m + R + b = M. -/
theorem sum_triangle (M : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ m ∈ range (M+1), ∑ R ∈ range (M-m+1), f m R =
      ∑ R ∈ range (M+1), ∑ b ∈ range (M-R+1), f (M-R-b) R := by
  trans ∑ m ∈ range (M+1), ∑ R ∈ range (M+1),
      if m+R ≤ M then f m R else 0
  · apply sum_congr rfl
    intro m hm
    exact triangle_pad M m (Nat.le_of_lt_succ (mem_range.mp hm)) (f m)
  rw [sum_comm]
  apply sum_congr rfl
  intro R hR
  have h := sum_range_reflect (fun m => f m R) (M-R+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, triangle_pad M R (Nat.le_of_lt_succ (mem_range.mp hR)) (fun m => f m R)]
  apply sum_congr rfl
  intro m _
  rw [Nat.add_comm m R]

/-- Exact regrouping of a finite collection of marked rows. The argument
is independent of which rows were retained by the dimension estimate. -/
theorem regroup {q : ℕ} (hq : 2 ≤ q) (I : Finset ι) (rows : ι → Row) (n : ℕ) :
    ∑ m ∈ range (n+2), ∑ i ∈ I, direct (rows i) q m (n+1-m) =
      ∑ R ∈ range (n+2), ∑ b ∈ range (n+1-R+1), kernel q (n+1-R-b) b *
        C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (n+1-R-b))) := by
  simp_rw [specialize hq]
  rw [sum_triangle (n+1) (fun m R => kernel q m (n+1-m-R) *
    C I rows q R ((q : ℚ)^(n+1-m-R)) ((q : ℚ)^(-D m)))]
  apply sum_congr rfl
  intro R hR
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at hR hb
  rw [show n+1-(n+1-R-b)-R = b by omega]

/-- Simultaneous representation of the coefficient polynomials and the exact
dimension sums by the same finite coefficient tables. -/
theorem complete_expansion {q : ℕ} (hq : 2 ≤ q) (I : Finset ι) (rows : ι → Row)
    (W : ℕ → ℕ)
    (hw : ∀ R, ∀ i ∈ I, (rows i).ρ ≤ R → width (rows i) (R-(rows i).ρ) ≤ W R) :
    ∃ c : ℕ → ℤ × ℤ → ℚ,
      (∀ R, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C I rows q R X V = ∑ l ∈ box (W R), c R l * X^l.1 * V^(-l.2)) ∧
      ∀ n : ℕ, ∑ m ∈ range (n+2), ∑ i ∈ I, direct (rows i) q m (n+1-m) =
        ∑ R ∈ range (n+2), ∑ l ∈ box (W R), c R l * T q (n+1-R) l.1 l.2 := by
  have h : ∀ R, Laurent (W R) (C I rows q R) := fun R => C_laurent (hw R) q
  unfold Laurent at h
  choose c hc using h
  refine ⟨c, hc, fun n => ?_⟩
  rw [regroup hq]
  exact sum_congr rfl (fun R _ => kernel_with_table hq (hc R) _)

/-- Multiplying the mass at a fixed mark by the marked power and summing
over m is the next moment step. -/
theorem next_moment_admissible
    (I : ℕ → Finset ι) (rows : ℕ → ι → Row) (n j : ℕ)
    (h : ∀ R ≤ n+1, ∃ (W : ℕ) (c : ℤ × ℤ → ℕ → ℚ),
      (∀ l ∈ box W, Admissible (c l)) ∧
      ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2)) :
    Admissible (fun q => ∑ m ∈ range (n+2), (q : ℚ)^(j*m) *
      ∑ i ∈ I q, direct (rows q i) q m (n+1-m)) := by
  apply Admissible.sum (range (n+2))
    (F := fun m q => (q : ℚ)^(j*m) * ∑ i ∈ I q, direct (rows q i) q m (n+1-m))
  intro m _
  exact (Admissible.arg.pow _).mul
    (specialize_admissible I rows m (n+1-m) (fun R hR => h R (by omega)))


/-! ## Clearing denominators for families that vary with the field

A fixed rational sample of the Laurent polynomial is a sum of integer
multiples of finitely many admissible functions. Sampling along the curve
X = 2^d, V = 2^(-(2W+1)d) separates the coefficients in the box of width W.
-/

open RowExtraction

private theorem denom_congr {f g : ℕ → ℚ} (hf : HasDenominator f)
    (he : f =ᶠ[onePrimes] g) : HasDenominator g := by
  obtain ⟨D,hD,hf⟩ := hf
  refine ⟨D,hD,?_⟩
  filter_upwards [hf,he] with q hq heq
  rw [← heq]
  exact hq

private theorem denom_int (z : ℕ → ℤ) : HasDenominator (fun q => (z q : ℚ)) := by
  refine ⟨1,one_ne_zero,Eventually.of_forall fun q => ⟨z q,?_⟩⟩
  simp

private theorem denom_sub {f g : ℕ → ℚ} (hf : HasDenominator f)
    (hg : HasDenominator g) : HasDenominator (fun q => f q - g q) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (HasDenominator.of_admissible
    (Admissible.const (-1))))

variable {σ : Type*}

/-- A variable number of summands need only have a fixed finite catalogue
of rational factors. Integer multiplicities may vary freely. -/
private theorem denom_catalogue
    (s : Finset σ) (a : σ → ℕ → ℚ) (ha : ∀ k ∈ s, Admissible (a k))
    (I : ℕ → Finset ι) (f : ℕ → ι → ℚ)
    (hf : ∀ᶠ q in onePrimes, ∀ i ∈ I q, f q i = 0 ∨
      ∃ k ∈ s, ∃ z : ℤ, f q i = z * a k q) :
    HasDenominator (fun q => ∑ i ∈ I q, f q i) := by
  classical
  have h : ∀ᶠ q in onePrimes, ∃ z : σ → ℤ,
      ∑ i ∈ I q, f q i = ∑ k ∈ s, (z k : ℚ) * a k q := by
    filter_upwards [hf] with q hq
    have h' : ∀ i ∈ I q, ∃ z : σ → ℤ, f q i = ∑ k ∈ s, (z k : ℚ) * a k q := by
      intro i hi
      rcases hq i hi with hz | ⟨k,hk,z,hz⟩
      · exact ⟨fun _ => 0, by simp [hz]⟩
      · exact ⟨fun j => if j = k then z else 0, by simp [hz, ite_mul, hk]⟩
    choose! z hz using h'
    refine ⟨fun k => ∑ i ∈ I q, z i k, ?_⟩
    rw [sum_congr rfl hz, sum_comm]
    simp only [Int.cast_sum, sum_mul]
  let z : ℕ → σ → ℤ := fun q =>
    if hz : ∃ d : σ → ℤ, ∑ i ∈ I q, f q i = ∑ k ∈ s, (d k : ℚ) * a k q then
      Classical.choose hz
    else 0
  apply denom_congr (HasDenominator.linear_combination s
    (F := fun k q => (z q k : ℚ)) (R := a)
    (fun k _ => denom_int (fun q => z q k)) ha)
  filter_upwards [h] with q hq
  simp only [z,dite_eq_left hq]
  exact (Classical.choose_spec hq).symm

/-- Core dimension, Euler index, degree of P, and the three exponents. -/
abbrev Shape := ℕ × ℕ × ℕ × ℤ × ℤ × ℤ

def shape (p : Row) (u : ℕ) : Shape :=
  (p.r + p.t, u, p.a, p.offset u, p.α u, p.γ u)

def sample (X V : ℚ) (σ : Shape) (q : ℕ) : ℚ :=
  match σ with
  | (n,u,a,e,α,γ) =>
    1 / Gaussian.G q n * (-1 : ℚ)^u / Φ q u * (q : ℚ)^e *
      X^α * V^γ * P q a V

theorem G_admissible (n : ℕ) : Admissible (fun q => Gaussian.G q n) :=
  Admissible.prod (range n) (F := fun i q => (q : ℚ)^n - (q : ℚ)^i)
    (fun _ _ => (Admissible.arg.pow _).sub (Admissible.arg.pow _))

theorem P_admissible (a : ℕ) (V : ℚ) : Admissible (fun q => P q a V) :=
  Admissible.prod (range a) (F := fun i q => 1 - (q : ℚ)^((i : ℤ)-1) * V)
    (fun _ _ => (Admissible.const 1).sub ((Admissible.arg.zpow _).mul (Admissible.const V)))

theorem sample_admissible (X V : ℚ) (σ : Shape) :
    Admissible (sample X V σ) := by
  obtain ⟨n,u,a,e,α,γ⟩ := σ
  exact (((((((Admissible.const 1).div (G_admissible n)).mul
    (Admissible.const ((-1 : ℚ)^u))).div (Φ_admissible u)).mul
    (Admissible.arg.zpow e)).mul (Admissible.const (X^α))).mul
    (Admissible.const (V^γ))).mul (P_admissible a V)

/-- The off-mark entries in the moment list are integer sums. The scalar
is a Möbius value divided by an automorphism order dividing G. -/
def Row.Integral (p : Row) (q : ℕ) : Prop :=
  (∃ z : ℤ, p.scalar = z / Gaussian.G q (p.r+p.t)) ∧
  ∀ j ∈ p.marks, ∃ z : ℤ, j.2 = (z : ℚ)

theorem weightEval_int (q d : ℕ) (js : List (ℕ × ℚ))
    (hj : ∀ j ∈ js, ∃ z : ℤ, j.2 = (z : ℚ)) :
    ∃ z : ℤ, weightEval q ((2 : ℚ)^(-(d : ℤ))) js = (z : ℚ) := by
  induction js with
  | nil => exact ⟨1,by simp [weightEval]⟩
  | cons j js ih =>
    obtain ⟨z,hz⟩ := hj j (by simp)
    obtain ⟨y,hy⟩ := ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))
    refine ⟨((q : ℤ)^j.1 * 2^(d*j.1) + z)*y, ?_⟩
    change ((q : ℚ)^j.1 * ((2 : ℚ)^(-(d : ℤ)))^(-(j.1 : ℤ)) + j.2) *
      weightEval q ((2 : ℚ)^(-(d : ℤ))) js = _
    rw [hy,hz,← zpow_mul,neg_mul_neg,← Nat.cast_mul,zpow_natCast]
    push_cast
    rfl

theorem sample_denominator (I : ℕ → Finset ι) (rows : ℕ → ι → Row)
    (R : ℕ) (s : Finset Shape)
    (h : ∀ᶠ q in onePrimes, ∀ i ∈ I q, (rows q i).ρ ≤ R →
      (rows q i).Integral q ∧ shape (rows q i) (R-(rows q i).ρ) ∈ s)
    (X : ℚ) (d : ℕ) :
    HasDenominator (fun q => C (I q) (rows q) q R X ((2 : ℚ)^(-(d : ℤ)))) := by
  apply denom_catalogue s (sample X ((2 : ℚ)^(-(d : ℤ))))
    (fun σ _ => sample_admissible _ _ σ) I
    (fun q i => atIndex (rows q i) q R X ((2 : ℚ)^(-(d : ℤ))))
  filter_upwards [h] with q hq
  intro i hi
  by_cases hr : (rows q i).ρ ≤ R
  · obtain ⟨⟨⟨z,hz⟩,hm⟩,hs⟩ := hq i hi hr
    obtain ⟨y,hy⟩ := weightEval_int q d _ hm
    refine Or.inr ⟨_,hs,z*y,?_⟩
    unfold atIndex
    rw [ite_eq_left hr]
    unfold coefficient
    rw [hy,hz,Int.cast_mul]
    simp only [shape, sample]
    ring
  · exact Or.inl (by simp [atIndex, hr])


private theorem property_nodes (F : (ℕ → ℚ) → Prop)
    (hcongr : ∀ {f g}, F f → f =ᶠ[onePrimes] g → F g)
    (hsub : ∀ {f g}, F f → F g → F (fun q => f q - g q))
    (hmul : ∀ {f g}, F f → F g → F (fun q => f q * g q))
    (hconst : ∀ a : ℚ, F (fun _ => a))
    (s : Finset σ) (x : σ → ℚ)
    (w : σ → ℕ → ℚ) (hx : Set.InjOn x s)
    (h : ∀ d : ℕ, F (fun q => ∑ j ∈ s, w j q * x j ^ d)) :
    ∀ i ∈ s, F (w i) := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    intro i hi
    by_cases hs : s = {i}
    · subst s
      simpa using h 0
    obtain ⟨j,hj,hij⟩ : ∃ j ∈ s, i ≠ j := by
      by_contra! hn
      apply hs
      ext j
      exact ⟨fun hj => mem_singleton.mpr (hn _ hj).symm,
        fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
    let a : σ → ℕ → ℚ := fun k q => w k q * (x k - x j)
    have hsmall : ∀ d : ℕ, F
        (fun q => ∑ k ∈ s.erase j, a k q * x k ^ d) := by
      intro d
      apply hcongr (hsub (h (d+1)) (hmul (hconst (x j)) (h d)))
      apply Eventually.of_forall
      intro q
      dsimp only
      rw [mul_sum, ← sum_sub_distrib]
      trans ∑ k ∈ s, a k q * x k ^ d
      · apply sum_congr rfl
        intro k _
        dsimp [a]
        ring
      · simpa [a] using (sum_erase_add s (fun k => a k q * x k ^ d) hj).symm
    have ha := ih (s.erase j) (erase_ssubset hj) a
      (fun _ hk _ hl => hx (mem_of_mem_erase hk) (mem_of_mem_erase hl)) hsmall
      i (mem_erase.mpr ⟨hij,hi⟩)
    apply hcongr (hmul ha (hconst ((x i - x j)⁻¹)))
    apply Eventually.of_forall
    intro q
    exact mul_inv_cancel_right₀ (sub_ne_zero.mpr (hx.ne hi hj hij)) _

def encode (W : ℕ) (l : ℤ × ℤ) : ℤ :=
  l.1 + (2*(W : ℤ)+1)*l.2

def node (W : ℕ) (l : ℤ × ℤ) : ℚ := 2 ^ encode W l

theorem node_injective (W : ℕ) : Set.InjOn (node W) (box W) := by
  intro k hk l hl he
  have he' : encode W k = encode W l :=
    (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective he
  unfold encode at he'
  simp only [Finset.mem_coe, box, mem_product, mem_Icc] at hk hl
  have he₂ : k.2 = l.2 := by
    rcases lt_trichotomy k.2 l.2 with h | h | h
    · have hu := mul_le_mul_of_nonneg_left (show 1 ≤ l.2-k.2 by omega)
        (show 0 ≤ 2*(W : ℤ)+1 by omega)
      linarith
    · exact h
    · have hu := mul_le_mul_of_nonneg_left (show 1 ≤ k.2-l.2 by omega)
        (show 0 ≤ 2*(W : ℤ)+1 by omega)
      linarith
  rw [he₂] at he'
  exact Prod.ext (add_right_cancel he') he₂

theorem node_eval (W d : ℕ) (l : ℤ × ℤ) :
    node W l ^ d =
      ((2 : ℚ)^d)^l.1 * ((2 : ℚ)^(-(((2*W+1)*d : ℕ) : ℤ)))^(-l.2) := by
  unfold node encode
  rw [← zpow_natCast _ d, ← zpow_mul, ← zpow_natCast _ d,
    ← zpow_mul, ← zpow_mul, ← zpow_add₀ (show (2 : ℚ) ≠ 0 by norm_num)]
  congr 1
  push_cast
  ring

/-- A polynomial denominator for each coefficient, using sampling at a fixed
rational curve. Only the set of numerical shapes needs to be fixed. -/
theorem coefficient_denominator (I : ℕ → Finset ι) (rows : ℕ → ι → Row)
    (R : ℕ) (s : Finset Shape)
    (h : ∀ᶠ q in onePrimes, ∀ i ∈ I q, (rows q i).ρ ≤ R →
      (rows q i).Integral q ∧ shape (rows q i) (R-(rows q i).ρ) ∈ s)
    (W : ℕ) (c : ℤ × ℤ → ℕ → ℚ)
    (hc : ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2)) :
    ∀ l ∈ box W, HasDenominator (c l) := by
  apply property_nodes HasDenominator denom_congr denom_sub HasDenominator.mul
    (fun a => HasDenominator.of_admissible (Admissible.const a)) _ (node W) c (node_injective W)
  intro d
  apply denom_congr (sample_denominator I rows R s h ((2 : ℚ)^d) ((2*W+1)*d))
  filter_upwards [hc] with q hq
  rw [hq _ _ (by positivity) (by positivity)]
  apply sum_congr rfl
  intro l _
  rw [node_eval, mul_assoc]


/-! ## The moment product and the scalar from the orbit mass -/

section MarkList

variable {L : Type*} [DecidableEq L]

def markedPowers (q : ℕ) (labels : Finset L) (a : L) (m : L → ℕ) (js : List ℕ) :
    List (ℕ × ℚ) :=
  js.map fun j => (j, ∑ x ∈ labels.erase a, (q : ℚ)^(j*m x))

theorem markedPowers_eq (q : ℕ) (labels : Finset L) (a : L)
    (m : L → ℕ) (js : List ℕ) (ha : a ∈ labels) :
    weight q (m a) (markedPowers q labels a m js) =
      (js.map fun j => ∑ x ∈ labels, (q : ℚ)^(j*m x)).prod := by
  unfold weight markedPowers
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact add_sum_erase _ (fun x => (q : ℚ)^(j*m x)) ha

theorem markedPowers_degree (q : ℕ) (labels : Finset L) (a : L)
    (m : L → ℕ) (js : List ℕ) :
    markDegree (markedPowers q labels a m js) = js.sum := by
  simp [markDegree, markedPowers, Function.comp_def]

theorem markedPowers_congr (q : ℕ) (labels : Finset L) (a : L)
    (m m' : L → ℕ) (js : List ℕ)
    (h : ∀ x ∈ labels, x ≠ a → m x = m' x) :
    markedPowers q labels a m js = markedPowers q labels a m' js := by
  apply List.map_congr_left
  intro j _
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [h _ (mem_of_mem_erase hx) (ne_of_mem_erase hx)]

theorem Row.integral_of_aut {q : ℕ} (hq : 2 ≤ q) (p : Row)
    (labels : Finset L) (a : L) (m : L → ℕ) (js : List ℕ) (y aut : ℕ)
    (hdiv : ∃ b : ℕ, Gaussian.G q (p.r+p.t) = (aut : ℚ) * b)
    (hs : p.scalar = Gaussian.mu q y / aut)
    (hm : p.marks = markedPowers q labels a m js) :
    p.Integral q := by
  constructor
  · obtain ⟨b,hb⟩ := hdiv
    have hn := Gaussian.G_ne_zero hq (p.r+p.t)
    rw [hb] at hn
    obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hn
    refine ⟨(-1 : ℤ)^y * (q : ℤ)^(y.choose 2) * b, ?_⟩
    rw [hs,hb]
    unfold Gaussian.mu
    push_cast
    field_simp
  · rw [hm]
    intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    refine ⟨∑ x ∈ labels.erase a, (q : ℤ)^(j*m x), ?_⟩
    push_cast
    rfl

end MarkList

/-- The finite set needed for a common denominator can be chosen independently
of the field and of the number of summands. -/
def shapeBox (K : ℕ) : Finset Shape :=
  (Finset.univ : Finset (Fin (K+1) × Fin (K+1) × Fin (K+1) × Fin 2 ×
      Fin (K+1) × Fin (K+1) × Fin (K+1))).image fun ⟨r,t,z,δ,h,e,u⟩ =>
    shape ⟨r.val, t.val, z.val, δ.val, Nat.le_of_lt_succ δ.isLt,
      h.val, e.val, 0, []⟩ u.val

theorem shape_mem {p : Row} {u K : ℕ}
    (hr : p.r ≤ K) (ht : p.t ≤ K) (hz : p.z ≤ K)
    (hh : p.h₀ ≤ K) (he : p.e₀ ≤ K) (hu : u ≤ K) :
    shape p u ∈ shapeBox K := by
  unfold shapeBox
  exact mem_image.mpr ⟨(⟨p.r,Nat.lt_succ_of_le hr⟩, ⟨p.t,Nat.lt_succ_of_le ht⟩,
      ⟨p.z,Nat.lt_succ_of_le hz⟩, ⟨p.δ,Nat.lt_succ_of_le p.δ_le⟩,
      ⟨p.h₀,Nat.lt_succ_of_le hh⟩, ⟨p.e₀,Nat.lt_succ_of_le he⟩,
      ⟨u,Nat.lt_succ_of_le hu⟩), mem_univ _, rfl⟩


/-! ## Polynomial growth of the coefficients -/

private def Controlled (f : ℕ → ℚ) : Prop :=
  ∃ g : ℕ → ℚ, Admissible g ∧ ∀ᶠ q in onePrimes, |f q| ≤ g q

namespace Controlled

variable {f g : ℕ → ℚ}

private theorem congr (hf : Controlled f) (heq : f =ᶠ[onePrimes] g) : Controlled g := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a,ha,?_⟩
  filter_upwards [hf,heq] with q hq he
  exact he ▸ hq

private theorem sub (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun q => f q - g q) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨_,ha.add hb,?_⟩
  filter_upwards [hf,hg] with q hq hq'
  exact (abs_sub _ _).trans (add_le_add hq hq')

private theorem mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun q => f q * g q) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨_,ha.mul hb,?_⟩
  filter_upwards [hf,hg] with q hq hq'
  rw [abs_mul]
  exact mul_le_mul hq hq' (abs_nonneg _) ((abs_nonneg _).trans hq)

private theorem const (a : ℚ) : Controlled (fun _ => a) :=
  ⟨_,Admissible.const |a|,Eventually.of_forall fun _ => le_rfl⟩

private theorem bound (hf : Controlled f) :
    ∃ B : ℕ, ∀ᶠ q in onePrimes, |(f q : ℝ)| ≤ (q : ℝ)^B := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨B,hB⟩ := growth_of_admissible ha
  refine ⟨B,?_⟩
  filter_upwards [hf,hB] with q hq hq'
  have h : |(f q : ℝ)| ≤ (a q : ℝ) := by exact_mod_cast hq
  exact h.trans ((le_abs_self _).trans hq')

end Controlled

/-- A bound on the sums over the other labels, with a fixed list of powers. -/
def MarksBound (l : List (ℕ × ℚ)) (js : List ℕ) (q K : ℕ) : Prop :=
  l.map Prod.fst = js ∧ ∀ k ∈ l, |k.2| ≤ (q : ℚ) * (q : ℚ)^(k.1*K)

theorem markedPowers_bound {L : Type*} [DecidableEq L] {q K : ℕ} (hq : 2 ≤ q)
    (labels : Finset L) (a : L) (m : L → ℕ) (js : List ℕ)
    (hc : labels.card ≤ q) (hm : ∀ x ∈ labels, m x ≤ K) :
    MarksBound (markedPowers q labels a m js) js q K := by
  constructor
  · simp [markedPowers, Function.comp_def]
  intro k hk
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
  change |∑ x ∈ labels.erase a, (q : ℚ)^(j*m x)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ _x ∈ labels.erase a, (q : ℚ)^(j*K) := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_right₀ (q_gt_one hq).le
        (Nat.mul_le_mul_left _ (hm x (mem_of_mem_erase hx)))
    _ = ((labels.erase a).card : ℚ) * (q : ℚ)^(j*K) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_erase_le.trans hc)) (by positivity)

def markBound (js : List ℕ) (K d q : ℕ) : ℚ :=
  (js.map fun j => (q : ℚ)^j * 2^(d*j) + (q : ℚ) * (q : ℚ)^(j*K)).prod

theorem markBound_admissible (js : List ℕ) (K d : ℕ) : Admissible (markBound js K d) := by
  induction js with
  | nil => exact Admissible.const 1
  | cons j js ih =>
    exact (((Admissible.arg.pow j).mul (Admissible.const (2^(d*j)))).add
      (Admissible.arg.mul (Admissible.arg.pow (j*K)))).mul ih

theorem markBound_nonneg (js : List ℕ) (K d q : ℕ) : 0 ≤ markBound js K d q := by
  induction js with
  | nil => simp [markBound]
  | cons j js ih => exact mul_nonneg (by positivity) ih

theorem weightEval_bound {l : List (ℕ × ℚ)} {js : List ℕ} {q K : ℕ}
    (h : MarksBound l js q K) (d : ℕ) :
    |weightEval q ((2 : ℚ)^(-(d : ℤ))) l| ≤ markBound js K d q := by
  obtain ⟨rfl,h⟩ := h
  induction l with
  | nil => simp [weightEval,markBound]
  | cons j l ih =>
    change |((q : ℚ)^j.1 * ((2 : ℚ)^(-(d : ℤ)))^(-(j.1 : ℤ)) + j.2) *
        weightEval q ((2 : ℚ)^(-(d : ℤ))) l| ≤
      ((q : ℚ)^j.1 * 2^(d*j.1) + (q : ℚ) * (q : ℚ)^(j.1*K)) * _
    rw [abs_mul, ← zpow_mul, neg_mul_neg, ← Nat.cast_mul, zpow_natCast]
    apply mul_le_mul _ (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))
      (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ (h j (by simp)))
    exact le_of_eq (abs_of_nonneg (by positivity))

/-- The core scalar is bounded even without dividing out automorphisms. -/
theorem scalar_bound {q K y aut : ℕ} (hq : 2 ≤ q) (hy : y.choose 2 ≤ K)
    (ha : 1 ≤ aut) :
    |Gaussian.mu q y / (aut : ℚ)| ≤ (q : ℚ)^K := by
  have ha' : (1 : ℚ) ≤ aut := by exact_mod_cast ha
  unfold Gaussian.mu
  rw [abs_div, abs_of_nonneg (show 0 ≤ (aut : ℚ) by positivity),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) ha').trans (pow_le_pow_right₀ (q_gt_one hq).le hy)


private def shapeFactor (X V : ℚ) (σ : Shape) (q : ℕ) : ℚ :=
  Gaussian.G q σ.1 * sample X V σ q

private theorem coefficient_at {q : ℕ} (hq : 2 ≤ q) (p : Row) (u : ℕ) (X V : ℚ) :
    coefficient p q u X V =
      p.scalar * weightEval q V p.marks * shapeFactor X V (shape p u) q := by
  simp only [coefficient,shapeFactor,shape,sample]
  have hG := Gaussian.G_ne_zero hq (p.r+p.t)
  field_simp

private def majorant (X V : ℚ) (s : Finset Shape) (q : ℕ) : ℚ :=
  ∑ σ ∈ s, (1 + (shapeFactor X V σ q)^2)

private theorem majorant_admissible (X V : ℚ) (s : Finset Shape) :
    Admissible (majorant X V s) :=
  Admissible.sum s (F := fun σ q => 1 + (shapeFactor X V σ q)^2)
    (fun σ _ => (Admissible.const 1).add
      (((G_admissible σ.1).mul (sample_admissible X V σ)).pow 2))

private theorem majorant_nonneg (X V : ℚ) (s : Finset Shape) (q : ℕ) :
    0 ≤ majorant X V s q := by
  unfold majorant
  positivity

private theorem majorant_bound (X V : ℚ) {s : Finset Shape} {σ : Shape} (h : σ ∈ s)
    (q : ℕ) : |shapeFactor X V σ q| ≤ majorant X V s q := by
  refine le_trans ?_ (single_le_sum (f := fun z => 1 + (shapeFactor X V z q)^2)
    (fun _ _ => by positivity) h)
  nlinarith [sq_nonneg (|shapeFactor X V σ q| - 1),sq_abs (shapeFactor X V σ q)]

/-- The three elementary bounds required on the numerics of a fixed core.
The shape condition records only a finite set of integer parameters. -/
structure Row.Bounded (p : Row) (u q K : ℕ) (s : Finset Shape) (js : List ℕ) : Prop where
  scalar_le : |p.scalar| ≤ (q : ℚ)^K
  marks_le : MarksBound p.marks js q K
  shape_mem : shape p u ∈ s

private theorem sample_controlled
    (I : ℕ → Finset ι) (rows : ℕ → ι → Row) (R K : ℕ) (s : Finset Shape) (js : List ℕ)
    (h : ∀ᶠ q in onePrimes, (I q).card ≤ q^K ∧ ∀ i ∈ I q, (rows q i).ρ ≤ R →
      (rows q i).Bounded (R-(rows q i).ρ) q K s js)
    (X : ℚ) (d : ℕ) :
    Controlled (fun q => C (I q) (rows q) q R X ((2 : ℚ)^(-(d : ℤ)))) := by
  let V := (2 : ℚ)^(-(d : ℤ))
  refine ⟨_,(Admissible.arg.pow K).mul (((Admissible.arg.pow K).mul
    (markBound_admissible js K d)).mul (majorant_admissible X V s)),?_⟩
  filter_upwards [h, (eventually_ge_atTop 2).filter_mono onePrimes_le] with q hq h2
  let M := (q : ℚ)^K * markBound js K d q * majorant X V s q
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity)
    (markBound_nonneg ..)) (majorant_nonneg ..)
  change |∑ i ∈ I q, atIndex (rows q i) q R X V| ≤ (q : ℚ)^K * M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I q, M := by
      apply sum_le_sum
      intro i hi
      unfold atIndex
      split
      next hr =>
        have hh := hq.2 i hi hr
        rw [coefficient_at h2, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul hh.scalar_le (weightEval_bound hh.marks_le d)
            (abs_nonneg _) (by positivity))
          (majorant_bound X V hh.shape_mem q) (abs_nonneg _)
          (mul_nonneg (by positivity) (markBound_nonneg ..))
      next => simpa using hM
    _ = ((I q).card : ℚ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.1) hM

/-- Growth follows from the bounds for the number of parameter choices,
the core scalar and the unmarked label contributions. -/
theorem coefficient_growth
    (I : ℕ → Finset ι) (rows : ℕ → ι → Row) (R K : ℕ) (s : Finset Shape) (js : List ℕ)
    (h : ∀ᶠ q in onePrimes, (I q).card ≤ q^K ∧ ∀ i ∈ I q, (rows q i).ρ ≤ R →
      (rows q i).Bounded (R-(rows q i).ρ) q K s js)
    (W : ℕ) (c : ℤ × ℤ → ℕ → ℚ)
    (hc : ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2)) :
    ∀ l ∈ box W, ∃ B : ℕ, ∀ᶠ q in onePrimes, |(c l q : ℝ)| ≤ (q : ℝ)^B := by
  suffices h' : ∀ l ∈ box W, Controlled (c l) from
    fun l hl => (h' l hl).bound
  apply property_nodes Controlled Controlled.congr Controlled.sub Controlled.mul
    Controlled.const _ (node W) c (node_injective W)
  intro d
  apply Controlled.congr (sample_controlled I rows R K s js h ((2 : ℚ)^d) ((2*W+1)*d))
  filter_upwards [hc] with q hq
  rw [hq _ _ (by positivity) (by positivity)]
  apply sum_congr rfl
  intro l _
  rw [node_eval, mul_assoc]


/-- Conditions on the original finite rows before any interpolation.
No condition on the number or location of nonzero Laurent coefficients
is required. -/
structure Row.Parameters (p : Row) (q K : ℕ) (js : List ℕ) : Prop where
  integral : p.Integral q
  scalar_le : |p.scalar| ≤ (q : ℚ)^K
  marks_le : MarksBound p.marks js q K
  t_le : p.t ≤ K
  z_le : p.z ≤ K
  h_le : p.h₀ ≤ K
  e_le : p.e₀ ≤ K

/-- A single finite table with polynomial growth and a clearing denominator
for each entry. Both the interpolation and the growth estimates allow the
sets of rows and the rows themselves to depend on the prime. -/
theorem coefficient_table
    (I : ℕ → Finset ι) (rows : ℕ → ι → Row) (R K : ℕ) (js : List ℕ)
    (h : ∀ᶠ q in onePrimes, (I q).card ≤ q^K ∧ ∀ i ∈ I q, (rows q i).ρ ≤ R →
      (rows q i).Parameters q K js) :
    ∃ (W : ℕ) (c : ℤ × ℤ → ℕ → ℚ),
      (∀ l ∈ box W, HasDenominator (c l) ∧
        ∃ B : ℕ, ∀ᶠ q in onePrimes, |(c l q : ℝ)| ≤ (q : ℝ)^B) ∧
      ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
        C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2) := by
  classical
  let k := K + R + js.sum
  let W := k*(k+1) + 10*k + 4
  have hk : K ≤ k := by unfold k; omega
  have hr : R ≤ k := by unfold k; omega
  have hs (p : Row) (q : ℕ) (hp : p.Parameters q K js) (hρ : p.ρ ≤ R) :
      shape p (R-p.ρ) ∈ shapeBox k := by
    exact shape_mem ((Nat.le_add_right p.r (1-p.δ)).trans (hρ.trans hr))
      (hp.t_le.trans hk) (hp.z_le.trans hk) (hp.h_le.trans hk) (hp.e_le.trans hk)
      ((Nat.sub_le _ _).trans hr)
  have hL : ∀ᶠ q in onePrimes, Laurent W (C (I q) (rows q) q R) := by
    filter_upwards [h] with q hq
    apply C_laurent
    intro i hi hρ
    have hp := hq.2 i hi hρ
    apply width_bound _ _ _ (hp.t_le.trans hk) (hp.z_le.trans hk) (hp.h_le.trans hk)
      (hp.e_le.trans hk) ((Nat.sub_le _ _).trans hr)
    rw [markDegree,hp.marks_le.1]
    exact Nat.le_add_left ..
  let c := fun l q =>
    if hl : Laurent W (C (I q) (rows q) q R) then Classical.choose hl l else (0 : ℚ)
  have hc : ∀ᶠ q in onePrimes, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      C (I q) (rows q) q R X V = ∑ l ∈ box W, c l q * X^l.1 * V^(-l.2) := by
    filter_upwards [hL] with q hq
    simp only [c,dite_eq_left hq]
    exact Classical.choose_spec hq
  refine ⟨W,c,?_,hc⟩
  intro l hl
  constructor
  · refine coefficient_denominator I rows R (shapeBox k) ?_ W c hc l hl
    filter_upwards [h] with q hq
    intro i hi hρ
    have hp := hq.2 i hi hρ
    exact ⟨hp.integral,hs _ _ hp hρ⟩
  · refine coefficient_growth I rows R K (shapeBox k) js ?_ W c hc l hl
    filter_upwards [h] with q hq
    refine ⟨hq.1,?_⟩
    intro i hi hρ
    have hp := hq.2 i hi hρ
    exact ⟨hp.scalar_le,hp.marks_le,hs _ _ hp hρ⟩

/-! ## Compatibility of the finite cutoffs -/

/-- Only rows with r ≤ R enter the coefficient indexed by R. -/
theorem C_filter (I : Finset ι) (rows : ι → Row) (q R K : ℕ) (h : R ≤ K) (X V : ℚ) :
    C (I.filter (fun i => (rows i).r ≤ K)) rows q R X V = C I rows q R X V := by
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have hn' : ¬(rows i).r ≤ K := fun he => hn (mem_filter.mpr ⟨hi,he⟩)
  have hn'' : ¬(rows i).ρ ≤ R := by unfold Row.ρ; omega
  simp [atIndex,hn'']

/-- Cutting the dimension sum at R = J retains all the corresponding
Laurent polynomials, even when the available core data stop at r = K.
The second sum is the exact expression to which the tail estimate applies. -/
theorem cutoff_expansion {q : ℕ} (hq : 2 ≤ q)
    (I : ℕ → Finset ι) (rows : ι → Row) (n J K : ℕ)
    (hn : J ≤ n+1) (hK : J ≤ K)
    (hI : ∀ R ≤ K, I R = (I K).filter (fun i => (rows i).r ≤ R))
    (W : ℕ → ℕ) (c : ℕ → ℤ × ℤ → ℚ)
    (hc : ∀ R ≤ J, ∀ X V : ℚ, X ≠ 0 → V ≠ 0 →
      C (I R) rows q R X V = ∑ l ∈ box (W R), c R l * X^l.1 * V^(-l.2)) :
    ∑ m ∈ range (n+2), ∑ i ∈ I K, direct (rows i) q m (n+1-m) =
      (∑ R ∈ range (J+1), ∑ l ∈ box (W R), c R l * T q (n+1-R) l.1 l.2) +
      ∑ R ∈ Ico (J+1) (n+2), ∑ b ∈ range (n+1-R+1), kernel q (n+1-R-b) b *
        C (I K) rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (n+1-R-b))) := by
  rw [regroup hq, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hn)]
  congr 1
  apply sum_congr rfl
  intro R hR
  have hr := Nat.le_of_lt_succ (mem_range.mp hR)
  have hp := hc R hr
  rw [hI R (hr.trans hK)] at hp
  simp_rw [C_filter (I K) rows q R R (le_refl R)] at hp
  exact kernel_with_table hq hp _


/-! ## Uniform estimates when the Euler index is unbounded

The Euler index u is allowed to grow with the ambient dimension, even
after fixing a cutoff on r. Expand only the Gaussian coefficient and
keep the factor P unevaluated until after specialization. The negative
contribution of u to the exponent is then available in full.
-/

theorem Φ_inv_bound {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (Φ q n)⁻¹ ≤ (q : ℚ)^n := by
  rw [inv_le_iff_one_le_mul₀ (Φ_pos hq n)]
  have h : 1 < (q : ℚ) := q_gt_one hq
  induction n with
  | zero => simp [Φ]
  | succ n ih =>
    have hs : 1 ≤ (1 - (q : ℚ)^(-((n : ℤ)+1))) * q := by
      have h₁ : (q : ℚ)^(-((n : ℤ)+1)) ≤ (q : ℚ)^(-1 : ℤ) :=
        zpow_le_zpow_right₀ h.le (by omega)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℚ) ≤ q by positivity)
      rw [zpow_neg_one, inv_mul_cancel₀ (q_ne hq)] at h₂
      linarith [show (2 : ℚ) ≤ q by exact_mod_cast hq]
    rw [show Φ q (n+1) = Φ q n * (1-(q : ℚ)^(-((n : ℤ)+1))) by
          simp only [Φ,prod_range_succ], pow_succ]
    exact (one_le_mul_of_one_le_of_one_le ih hs).trans_eq (by ring)

/-- The cost of the fixed list of powers is at most linear in the dimension. -/
theorem weight_bound {q K : ℕ} (hq : 2 ≤ q)
    {l : List (ℕ × ℚ)} {js : List ℕ} (h : MarksBound l js q K) (m : ℕ) :
    |weight q m l| ≤ (q : ℚ)^((m+K)*js.sum + 2*js.length) := by
  obtain ⟨rfl,h⟩ := h
  induction l with
  | nil => simp [weight]
  | cons j l ih =>
    let r := (m+K)*j.1 + 1
    have hp := (q_gt_one hq).le
    have h₁ : (q : ℚ)^(j.1*m) ≤ (q : ℚ)^r := by
      apply pow_le_pow_right₀ hp
      unfold r
      nlinarith
    have h₂ : |j.2| ≤ (q : ℚ)^r := by
      apply le_trans (h j (by simp))
      rw [← pow_succ']
      apply pow_le_pow_right₀ hp
      unfold r
      nlinarith
    have h₃ : |(q : ℚ)^(j.1*m) + j.2| ≤ (q : ℚ)^(r+1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show (0 : ℚ) ≤ (q : ℚ)^(j.1*m) by positivity),pow_succ]
      have := mul_le_mul_of_nonneg_left (show (2 : ℚ) ≤ q by exact_mod_cast hq)
        (show (0 : ℚ) ≤ (q : ℚ)^r by positivity)
      linarith
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change |((q : ℚ)^(j.1*m) + j.2) * weight q m l| ≤ _
    rw [abs_mul]
    refine (mul_le_mul h₃ (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add]
    congr 1
    unfold r
    ring

theorem B_nonneg (v : ℤ) : 0 ≤ B v := by
  have h : 0 ≤ v*(v+1) := by
    rcases le_or_gt 0 v with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  unfold B
  omega

theorem expansion_exponent_bound (p : Row) {s b : ℕ} (u : ℕ) {K N : ℕ}
    (ht : p.t ≤ K) (hh : p.h₀ ≤ K) (hs : s ≤ N) (hb : b ≤ N) :
    extraExp p s + eulerExp (p.h s) (p.e s) b u ≤
      kernelExp (s+p.a) b + ((K : ℤ)+1)*((K : ℤ)+1+3*N) := by
  have hτ : -1 ≤ p.τ ∧ p.τ ≤ K := by
    have := p.δ_le
    unfold Row.τ D Row.a
    omega
  have h₁ : (b : ℤ) * ((p.h₀ : ℤ) - p.e₀ - B p.τ) ≤ (N : ℤ) * (K+1) := by
    have := B_nonneg p.τ
    refine (mul_le_mul_of_nonneg_left (show (p.h₀ : ℤ) - p.e₀ - B p.τ ≤ K+1 by omega)
      (Int.natCast_nonneg b)).trans ?_
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h₂ : (s : ℤ)*p.τ ≤ (N : ℤ)*(K+1) :=
    (mul_le_mul_of_nonneg_left (by omega : p.τ ≤ (K : ℤ)+1) (Int.natCast_nonneg s)).trans
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  have h₃ : p.τ^2 ≤ ((K : ℤ)+1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (K : ℤ)+1-p.τ by omega)
      (show 0 ≤ (K : ℤ)+1+p.τ by omega)]
  have h₄ : 0 ≤ (u : ℤ)*((b : ℤ)+p.e s) := by positivity
  have h₅ : 0 ≤ (s : ℤ)*((p.t : ℤ)+p.z) := by positivity
  unfold extraExp eulerExp kernelExp
  rw [p.he_shift,p.D_shift]
  linarith only [h₁,h₂,h₃,h₄,h₅,B_nonneg u]


/-- The loss beyond the kernel exponent for a single expanded term.
It is linear in N for a fixed cutoff and list of powers. -/
def cost (K N : ℕ) (js : List ℕ) : ℤ :=
  ((K : ℤ)+1)*((K : ℤ)+1+3*N) + K + (((N+K)*js.sum+2*js.length : ℕ) : ℤ) + 3*N

theorem expanded_bound {q K N : ℕ} (hq : 2 ≤ q)
    (p : Row) {js : List ℕ} (hp : p.Parameters q K js)
    {s b u : ℕ} (hm : s+p.a ≤ N) (hb : b ≤ N) (hu : u ≤ N) :
    |expanded p q s b u| ≤ (q : ℚ)^(kernelExp (s+p.a) b + cost K N js) := by
  have hq' : 0 < (q : ℚ) := zero_lt_one.trans (q_gt_one hq)
  have he := expansion_exponent_bound p u hp.t_le hp.h_le
    (show s ≤ N by omega) hb
  have hw : |weight q (s+p.a) p.marks| ≤ (q : ℚ)^((N+K)*js.sum+2*js.length) := by
    refine (weight_bound hq hp.marks_le _).trans (pow_le_pow_right₀ (q_gt_one hq).le ?_)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm _)) _
  calc
    _ = |p.scalar| * |weight q (s+p.a) p.marks| * (Φ q s)⁻¹ * (Φ q b)⁻¹ *
        (Φ q u)⁻¹ * (q : ℚ)^(extraExp p s + eulerExp (p.h s) (p.e s) b u) := by
      simp only [expanded, eulerTerm, abs_mul, abs_inv, abs_pow, abs_neg, abs_one,
        one_pow, abs_of_pos (Φ_pos hq _), abs_of_pos (zpow_pos hq' _),
        div_eq_mul_inv, mul_inv, zpow_add₀ (q_ne hq)]
      ring
    _ ≤ (q : ℚ)^K * (q : ℚ)^((N+K)*js.sum+2*js.length) * (q : ℚ)^s * (q : ℚ)^b *
        (q : ℚ)^u * (q : ℚ)^(extraExp p s + eulerExp (p.h s) (p.e s) b u) := by
      have hs' := Φ_pos hq s
      have hb' := Φ_pos hq b
      have hu' := Φ_pos hq u
      gcongr
      · exact hp.scalar_le
      · exact Φ_inv_bound hq s
      · exact Φ_inv_bound hq b
      · exact Φ_inv_bound hq u
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← zpow_natCast (q : ℚ),
        ← zpow_add₀ (q_ne hq)]
      apply zpow_le_zpow_right₀ (q_gt_one hq).le
      unfold cost
      push_cast
      omega

theorem kernel_at_bound {q K N : ℕ} (hq : 2 ≤ q)
    (p : Row) {js : List ℕ} (hp : p.Parameters q K js)
    {m b R : ℕ} (hm : m ≤ N) (hb : b ≤ N) (hr : R ≤ N) :
    |kernel q m b * atIndex p q R ((q : ℚ)^b) ((q : ℚ)^(-D m))| ≤
      (q : ℚ)^(kernelExp m b + cost K N js) := by
  have hq' : 0 < (q : ℚ) := zero_lt_one.trans (q_gt_one hq)
  unfold atIndex
  split
  next hρ =>
    rcases lt_or_ge m p.a with hl | hl
    · rw [coefficient_vanish hq p hl, mul_zero, abs_zero]
      positivity
    · obtain ⟨s,rfl⟩ : ∃ s, m = s+p.a := ⟨m-p.a,(Nat.sub_add_cancel hl).symm⟩
      rw [factorization hq]
      exact expanded_bound hq p hp hm hb (by omega)
  next =>
    rw [mul_zero, abs_zero]
    positivity

/-- Summing over every Euler index and the bounded core choices costs
a fixed power of q and a factor polynomial in the dimension. -/
theorem kernel_C_bound {q K N : ℕ} (hq : 2 ≤ q)
    (I : Finset ι) (rows : ι → Row) {js : List ℕ}
    (hI : I.card ≤ q^K) (hp : ∀ i ∈ I, (rows i).Parameters q K js)
    {m b R : ℕ} (hm : m ≤ N) (hb : b ≤ N) (hr : R ≤ N) :
    |kernel q m b * C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D m))| ≤
      (q : ℚ)^(kernelExp m b + cost K N js + K) := by
  have hq' : 0 < (q : ℚ) := zero_lt_one.trans (q_gt_one hq)
  unfold C
  rw [mul_sum, zpow_add₀ (q_ne hq), zpow_natCast]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, (q : ℚ)^(kernelExp m b + cost K N js) :=
      sum_le_sum (fun i hi => kernel_at_bound hq _ (hp i hi) hm hb hr)
    _ = (q : ℚ)^(kernelExp m b + cost K N js) * I.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by positivity)

private theorem interval_bound {I : Finset ℕ} {N : ℕ} (h : I.card ≤ N)
    (f : ℕ → ℚ) {M : ℚ} (hm : 0 ≤ M) (hf : ∀ i ∈ I, |f i| ≤ M) :
    |∑ i ∈ I, f i| ≤ (N : ℚ) * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, M := sum_le_sum hf
    _ = (I.card : ℚ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hm

/-- With N equal to n+1, a bound for the scalar kernel exponent gives a
bound for the entire tail of the finite sum, including the terms with u
arbitrarily large up to N. -/
theorem omitted_bound {q K N J : ℕ} (hq : 2 ≤ q)
    (I : Finset ι) (rows : ι → Row) {js : List ℕ}
    (hI : I.card ≤ q^K) (hp : ∀ i ∈ I, (rows i).Parameters q K js)
    (H : ℤ) (hH : ∀ R ∈ Ico (J+1) (N+1), ∀ b ≤ N-R, kernelExp (N-R-b) b ≤ H) :
    |∑ R ∈ Ico (J+1) (N+1), ∑ b ∈ range (N-R+1), kernel q (N-R-b) b *
        C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (N-R-b)))| ≤
      ((N+1 : ℕ) : ℚ) * (((N+1 : ℕ) : ℚ) * (q : ℚ)^(H + cost K N js + K)) := by
  have hq' : 0 < (q : ℚ) := zero_lt_one.trans (q_gt_one hq)
  apply interval_bound (by simp only [Nat.card_Ico]; omega) _ (by positivity)
  intro R hR
  apply interval_bound (by rw [card_range]; omega) _ (by positivity)
  intro b hb
  have hm := Nat.le_of_lt_succ (mem_range.mp hb)
  have hR' := Nat.le_of_lt_succ (mem_Ico.mp hR).2
  refine (kernel_C_bound hq I rows hI hp (show N-R-b ≤ N by omega)
    (show b ≤ N by omega) hR').trans ?_
  have hh := hH R hR b hm
  exact zpow_le_zpow_right₀ (q_gt_one hq).le (by omega)

private theorem eventual_cost (K J a : ℕ) (js : List ℕ) (t : ℤ) :
    ∀ᶠ M : ℕ in atTop,
      2*(M : ℤ)^3 + (2*(a : ℤ)-6)*(M : ℤ)^2 + 7*M + 2 +
      cost K (J+3*M+a+1) js + K ≤ Shift.H a M - t*M := by
  let c₀ := 2 + cost K (J+a+1) js + K + (a : ℤ)^2
  let c₁ : ℤ := 7 + 9*((K : ℤ)+1) + 3*js.sum + 9 + t - (Shift.B a - 4*a)
  filter_upwards [eventually_ge_atTop c₀.toNat, eventually_ge_atTop c₁.toNat,
    eventually_ge_atTop 1] with M h₀ h₁ hm
  have h₂ : c₁ * M ≤ (M : ℤ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have h₃ : c₀ ≤ (M : ℤ)^2 := by
    rw [sq]
    refine (show c₀ ≤ (M : ℤ) by omega).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℤ) ≤ M by omega) (Int.natCast_nonneg M)
  dsimp only [c₁,c₀,cost,Shift.H] at h₂ h₃ ⊢
  push_cast at h₂ h₃ ⊢
  linarith only [h₂,h₃]

/-- In the dimensions used for inversion the whole contribution from
R > J is negligible to any prescribed linear precision. The threshold
for M is uniform in q and in all families satisfying the displayed bounds. -/
theorem eventual_truncation (K J a : ℕ) (ha : a ≤ 2) (js : List ℕ) (t : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
    ∀ (I : Finset ι) (rows : ι → Row), I.card ≤ q^K →
    (∀ i ∈ I, (rows i).Parameters q K js) →
    let n := J+3*M+a
    |(∑ m ∈ range (n+2), ∑ i ∈ I, direct (rows i) q m (n+1-m)) -
      ∑ R ∈ range (J+1), ∑ b ∈ range (n+1-R+1), kernel q (n+1-R-b) b *
        C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (n+1-R-b)))| ≤
      (((n+2 : ℕ) : ℚ))^2 * (q : ℚ)^(Shift.H a M - t*M) := by
  filter_upwards [eventual_cost K J a js t] with M hM
  intro q hq I rows hI hp n
  have hn : J+1 ≤ n+2 := by unfold n; omega
  rw [regroup hq, ← sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
  let H := Shift.H a M - t*M - K - cost K (n+1) js
  have hH : ∀ R ∈ Ico (J+1) (n+1+1), ∀ b ≤ n+1-R,
      kernelExp (n+1-R-b) b ≤ H := by
    intro R hR b hb
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hR
    have hh : D (n+1-R-b) + b ≤ 3*(M : ℤ)+a-1 := by
      dsimp only [D,n] at *
      omega
    have hB := Shift.omitted_kernel_bound (Int.natCast_nonneg a) (by omega)
      (Int.natCast_nonneg M) (show -1 ≤ D (n+1-R-b) by unfold D; omega)
      (Int.natCast_nonneg b) hh
    simp only [Shift.kernelExponent, zero_mul, add_zero] at hB
    change kernelExp (n+1-R-b) b ≤ _ at hB
    unfold H
    dsimp only [n] at hB ⊢
    omega
  have hb := omitted_bound hq I rows hI hp H hH
  rw [show H + cost K (n+1) js + K = Shift.H a M - t*M by unfold H; ring,
    ← mul_assoc, ← sq] at hb
  exact hb

/-- A shifted mark of multiplicity m can occur with unshifted multiplicity
at most n/2 only if 2m ≤ n+2. In that region the cubic term is at most
n³/16, with a quadratic correction from the shift. -/
theorem small_kernel {m n b : ℕ} (hm : 2*m ≤ n+2) (hb : b ≤ n+1-m) :
    (kernelExp m b : ℚ) ≤ (n : ℚ)^3/16 + (n : ℚ)^2 := by
  have hb' : 0 ≤ (b : ℚ) := by positivity
  have hn' : 0 ≤ (n : ℚ) := by positivity
  rcases m with _ | d
  · have h : kernelExp 0 b = -(b : ℤ)^2 - 1 := by
      norm_num [kernelExp, D, B]
    rw [h]
    push_cast
    linarith [sq_nonneg (b : ℚ),sq_nonneg (n : ℚ),pow_nonneg hn' 3]
  have hd : 0 ≤ (d : ℚ) := by positivity
  have hd' : 2*(d : ℚ) ≤ n := by exact_mod_cast (show 2*d ≤ n by omega)
  have hw : (b : ℚ) ≤ n - (d : ℚ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show b+d ≤ n by omega)
  have hprod : 0 ≤ ((n : ℚ)-2*d)*((n : ℚ)^2+2*d*(n-2*d)) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) (by linarith)))
  have hcross : (b : ℚ)*d ≤ (n : ℚ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hd hn'
  have hB : 2*(B d : ℚ) = (d : ℚ)*(d+1) := by
    have h := congrArg (Int.cast : ℤ → ℚ) (Shift.twice_B (d : ℤ))
    push_cast at h
    exact h
  unfold kernelExp
  rw [show D (d+1) = (d : ℤ) by unfold D; omega]
  push_cast
  linarith only [hprod, mul_le_mul_of_nonneg_right hw (sq_nonneg (d : ℚ)),
    hcross, congrArg ((b : ℚ) * ·) hB, sq_nonneg (b : ℚ), sq_nonneg (d : ℚ),
    sq_nonneg (n : ℚ)]

/-- The small-mark contribution. For each shifted multiplicity the set in
the inner sum keeps precisely the rows with t+s ≤ n/2 when s exists. -/
theorem small_mark_bound {q K n : ℕ} (hq : 2 ≤ q)
    (I : Finset ι) (rows : ι → Row) {js : List ℕ}
    (hI : I.card ≤ q^K) (hp : ∀ i ∈ I, (rows i).Parameters q K js)
    (H : ℤ)
    (hH : (n : ℚ)^3/16 + (n : ℚ)^2 + (cost K (n+1) js : ℚ) + K ≤ (H : ℚ)) :
    |∑ m ∈ range (n+2),
      ∑ i ∈ I.filter (fun i => 2*(m-(rows i).δ) ≤ n), direct (rows i) q m (n+1-m)| ≤
      ((n+2 : ℕ) : ℚ) * (((n+2 : ℕ) : ℚ) * (q : ℚ)^H) := by
  have hq' : 0 < (q : ℚ) := zero_lt_one.trans (q_gt_one hq)
  apply interval_bound (by rw [card_range]) _ (by positivity)
  intro m hmr
  let A := I.filter (fun i => 2*(m-(rows i).δ) ≤ n)
  change |∑ i ∈ A, direct (rows i) q m (n+1-m)| ≤ _
  by_cases hm : 2*m ≤ n+2
  · rw [specialize hq]
    apply interval_bound (by rw [card_range]; omega) _ (by positivity)
    intro R hR
    have hR' := Nat.le_of_lt_succ (mem_range.mp hR)
    have hm' := Nat.le_of_lt_succ (mem_range.mp hmr)
    have hs : A ⊆ I := filter_subset _ _
    refine (kernel_C_bound hq A rows ((card_le_card hs).trans hI)
      (fun i hi => hp i (hs hi)) hm' (by omega) (by omega)).trans ?_
    apply zpow_le_zpow_right₀ (q_gt_one hq).le
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    linarith only [hH,small_kernel hm (show n+1-m-R ≤ n+1-m by omega)]
  · have he : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (mem_filter.mp hi).2
      have := (rows i).δ_le
      omega
    rw [he, sum_empty, abs_zero]
    positivity

private theorem small_cost (K J a : ℕ) (js : List ℕ) (t : ℤ) :
    ∀ᶠ M : ℕ in atTop,
      let n := J+3*M+a
      (n : ℚ)^3/16 + (n : ℚ)^2 + (cost K (n+1) js : ℚ) + K ≤
        ((Shift.H a M - t*M : ℤ) : ℚ) := by
  filter_upwards [eventual_cost K J a js t,eventually_ge_atTop (10*(J+a)),
    eventually_ge_atTop 120] with M hM h₁ h₂
  intro n
  have h₃ : 10*(n : ℚ) ≤ 31*M := by
    exact_mod_cast (show 10*n ≤ 31*M by unfold n; omega)
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 3
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  have h₆ := mul_le_mul_of_nonneg_right
    (show (120 : ℚ) ≤ M by exact_mod_cast h₂) (sq_nonneg (M : ℚ))
  have h₇ : 0 ≤ (a : ℚ)*(M : ℚ)^2 := by positivity
  have h₈ : 0 ≤ (M : ℚ) := by positivity
  have h₉ := (Int.cast_le (R := ℚ)).mpr hM
  dsimp only [n] at h₄ h₅ ⊢
  push_cast at h₄ h₅ h₉ ⊢
  linarith only [h₄,h₅,h₆,h₇,h₈,h₉,sq_nonneg (M : ℚ)]

/-- Keeping only marks whose unshifted multiplicity exceeds half the
dimension gives the same truncated sum to the precision needed for
inversion. This avoids multiplicities from an object with several marks. -/
theorem eventual_large_mark (K J a : ℕ) (ha : a ≤ 2) (js : List ℕ) (t : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
    ∀ (I : Finset ι) (rows : ι → Row), I.card ≤ q^K →
    (∀ i ∈ I, (rows i).Parameters q K js) →
    let n := J+3*M+a
    |(∑ m ∈ range (n+2),
        ∑ i ∈ I.filter (fun i => n < 2*(m-(rows i).δ)), direct (rows i) q m (n+1-m)) -
      ∑ R ∈ range (J+1), ∑ b ∈ range (n+1-R+1), kernel q (n+1-R-b) b *
        C I rows q R ((q : ℚ)^b) ((q : ℚ)^(-D (n+1-R-b)))| ≤
      2 * ((n+2 : ℕ) : ℚ)^2 * (q : ℚ)^(Shift.H a M - t*M) := by
  filter_upwards [eventual_truncation (ι := ι) K J a ha js t,
    small_cost K J a js t] with M hM hc
  intro q hq I rows hI hp n
  have hs := small_mark_bound (n := n) hq I rows hI hp (Shift.H a M - t*M) hc
  have ht := hM q hq I rows hI hp
  have he :
      (∑ m ∈ range (n+2), ∑ i ∈ I, direct (rows i) q m (n+1-m)) =
      (∑ m ∈ range (n+2),
        ∑ i ∈ I.filter (fun i => n < 2*(m-(rows i).δ)), direct (rows i) q m (n+1-m)) +
      (∑ m ∈ range (n+2),
        ∑ i ∈ I.filter (fun i => 2*(m-(rows i).δ) ≤ n), direct (rows i) q m (n+1-m)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    simpa only [not_lt] using
      (sum_filter_add_sum_filter_not I (fun i => n < 2*(m-(rows i).δ))
        (fun i => direct (rows i) q m (n+1-m))).symm
  dsimp only at ht
  rw [he, add_sub_right_comm] at ht
  have hh := (abs_sub _ _).trans (add_le_add ht hs)
  rw [add_sub_cancel_right] at hh
  exact hh.trans_eq (by ring)

#print axioms gl_product
#print axioms factorization
#print axioms marked_factor
#print axioms specialize
#print axioms width_bound
#print axioms kernel_expansion
#print axioms complete_expansion
#print axioms specialize_admissible
#print axioms next_moment_admissible
#print axioms sample_denominator
#print axioms coefficient_denominator
#print axioms Row.integral_of_aut
#print axioms shape_mem
#print axioms markedPowers_bound
#print axioms weightEval_bound
#print axioms coefficient_growth
#print axioms coefficient_table
#print axioms cutoff_expansion
#print axioms Φ_inv_bound
#print axioms weight_bound
#print axioms expansion_exponent_bound
#print axioms expanded_bound
#print axioms kernel_C_bound
#print axioms omitted_bound
#print axioms eventual_truncation
#print axioms small_kernel
#print axioms small_mark_bound
#print axioms eventual_large_mark

end
end Porc.SingleMark
