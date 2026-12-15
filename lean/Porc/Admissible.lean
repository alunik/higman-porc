import Porc.Statement
import Paper.Degree

/-! Rational functions of the prime on some progression of the form p = 1 mod M.
The filter encodes a finite common modulus at each operation. -/
set_option autoImplicit false
noncomputable section
namespace Porc
open Filter Polynomial OMA.S_higman_porc_conjecture

def onePrimes : Filter ℕ where
  sets := {s | ∃ M : ℕ, 0 < M ∧ ∃ B : ℕ, ∀ p ≥ B, p.Prime → p ≡ 1 [MOD M] → p ∈ s}
  univ_sets := ⟨1, by decide, 0, fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨M,hM,B,h⟩ hst
    exact ⟨M,hM,B,fun p hp pp hmod => hst (h p hp pp hmod)⟩
  inter_sets := by
    rintro s t ⟨M,hM,B,h⟩ ⟨N,hN,C,g⟩
    refine ⟨M*N, Nat.mul_pos hM hN, max B C, ?_⟩
    intro p hp pp hmod
    exact ⟨h p (le_trans (le_max_left _ _) hp) pp (hmod.of_dvd (dvd_mul_right _ _)),
      g p (le_trans (le_max_right _ _) hp) pp (hmod.of_dvd (dvd_mul_left _ _))⟩

theorem eventually_iff {F : ℕ → Prop} : (∀ᶠ p in onePrimes, F p) ↔
    ∃ M : ℕ, 0 < M ∧ ∃ B : ℕ, ∀ p ≥ B, p.Prime → p ≡ 1 [MOD M] → F p := Iff.rfl

theorem onePrimes_le : onePrimes ≤ atTop := by
  intro s hs
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
  exact ⟨1, by decide, b, fun p h _ _ => hb p h⟩

theorem ev_nonzero {Q : ℚ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ (p : ℕ) in onePrimes, Q.eval (p : ℚ) ≠ 0 :=
  (tendsto_natCast_atTop_atTop.mono_left onePrimes_le).eventually
    (Q.eventually_atTop_not_isRoot hQ)

def Admissible (f : ℕ → ℚ) : Prop :=
  ∃ P Q : ℚ[X], Q ≠ 0 ∧ f =ᶠ[onePrimes] fun p => P.eval (p : ℚ) / Q.eval (p : ℚ)

abbrev counts (n p : ℕ) : ℚ := groupCount (p ^ n)

namespace Admissible
variable {f g : ℕ → ℚ}

theorem congr (hf : Admissible f) (h : f =ᶠ[onePrimes] g) : Admissible g := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  exact ⟨P,Q,hQ,h.symm.trans hf⟩

theorem poly (P : ℚ[X]) : Admissible (fun p => P.eval (p : ℚ)) :=
  ⟨P,1,one_ne_zero, Eventually.of_forall fun _ => by simp⟩

theorem const (c : ℚ) : Admissible (fun _ => c) := by simpa using poly (C c)
theorem arg : Admissible (fun p => (p : ℚ)) := by simpa using poly X

theorem add (hf : Admissible f) (hg : Admissible g) : Admissible (fun p => f p + g p) := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  obtain ⟨R,S,hS,hg⟩ := hg
  refine ⟨P*S+R*Q,Q*S,mul_ne_zero hQ hS,?_⟩
  filter_upwards [hf,hg,ev_nonzero hQ,ev_nonzero hS] with p ha hb hq hs
  simp only [ha,hb,eval_add,eval_mul]
  field_simp

theorem mul (hf : Admissible f) (hg : Admissible g) : Admissible (fun p => f p * g p) := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  obtain ⟨R,S,hS,hg⟩ := hg
  refine ⟨P*R,Q*S,mul_ne_zero hQ hS,?_⟩
  filter_upwards [hf,hg] with p ha hb
  simp only [ha,hb,eval_mul,div_mul_div_comm]

theorem neg (hf : Admissible f) : Admissible (fun p => -f p) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Admissible f) (hg : Admissible g) : Admissible (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem inv (hf : Admissible f) : Admissible (fun p => (f p)⁻¹) := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  by_cases hP : P = 0
  · apply (const 0).congr
    filter_upwards [hf] with p hp
    simp [hp,hP]
  refine ⟨Q,P,hP,?_⟩
  filter_upwards [hf] with p hp
  simp [hp]

theorem div (hf : Admissible f) (hg : Admissible g) : Admissible (fun p => f p / g p) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem pow (hf : Admissible f) (n : ℕ) : Admissible (fun p => (f p)^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem zpow (hf : Admissible f) (n : ℤ) : Admissible (fun p => (f p)^n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℚ}
    (h : ∀ i ∈ s, Admissible (F i)) : Admissible (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert ha] using h.1.add (ih h.2)

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℚ}
    (h : ∀ i ∈ s, Admissible (F i)) : Admissible (fun p => ∏ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert ha] using h.1.mul (ih h.2)

end Admissible
end Porc

