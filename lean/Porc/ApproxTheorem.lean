import Porc.ApproxZero
import Porc.ApproxFirst
import Porc.ApproxRow
import Porc.ApproxFit
import Porc.ApproxScale
import Porc.ApproxPeriod

/-! Polynomial approximation to the number of groups of order p^n. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Approx
open Filter Finset Peeling

theorem all_classes {J : ℕ} {P : ℕ → Prop}
    (h : ∀ a : ℕ, a ≤ 2 → ∀ᶠ m : ℕ in atTop, P (J+3*m+a)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((eventually_all_finset (range 3)).mpr
    (fun a ha => h a (by simp only [mem_range] at ha; omega)))
  filter_upwards [eventually_ge_atTop (J+3*m)] with n hn
  have e : n = J+3*((n-J)/3)+(n-J)%3 := by omega
  exact e.symm ▸ hm ((n-J)/3) (by omega) ((n-J)%3) (mem_range.mpr (by omega))

private theorem initial_admissible (X V : ℚ) (hx : X ≠ 0) (hv : V ≠ 0) :
    Admissible (fun p => ((RowCatalogue.family []).tables []).value 0 p X V) := by
  apply ((Admissible.const 1).sub (Admissible.arg.inv.mul (Admissible.const V))).congr
  refine eventually_iff.mpr ⟨1, one_pos, 3, ?_⟩
  intro p hp hpr _
  let _ : Fact p.Prime := ⟨hpr⟩
  exact (zero_value p hp X V hx hv).symm

/-- The first nonrational row controls the real infimum. Neither the error
constant nor the chosen progression is required to be uniform in the precision. -/
theorem error_profile :
    ∃ J : ℕ, 0 < J ∧ FirstLayer J ∧ Profile J E ∧
      ∀ᶠ n : ℕ in atTop, (Errors n).Nonempty ∧ IsGLB (Errors n) (E n) := by
  obtain ⟨S,W,J,hJ,hFirst,hd,hg,ht,prev,bad⟩ := first_layer initial_admissible
  obtain ⟨b,hb⟩ := (failure_iff_finite.mp eventual_failure).bddAbove
  have branches (a : ℕ) (ha : a ≤ 2) :
      ∃ s : ℤ, ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop,
        let n := J+3*m+a
        E n = (Shift.H a m : ℝ) - (s : ℝ)*m + γ ∧
        (Errors n).Nonempty ∧ IsGLB (Errors n) (E n) := by
    obtain ⟨s,A,C,hD,hbad,hG,hrow⟩ := find_row ha (hd J) hg ht bad
    obtain ⟨γ,hγ⟩ := threshold_exists hD hbad hG
    obtain ⟨B,hB⟩ := exists_nat_gt ((C:ℝ)-γ)
    refine ⟨s,γ,?_⟩
    filter_upwards [hrow,eventually_ge_atTop B,eventually_gt_atTop b] with m hm hmB hmb
    obtain ⟨N,K,R,hR,he⟩ := hm
    have hsmall : ((C - (m:ℤ) : ℤ) : ℝ) < γ := by
      push_cast
      linarith [show (B:ℝ) ≤ m by exact_mod_cast hmB]
    have h := threshold_transfer (prefixTerms_admissible S W (J+3*m+a) J prev)
      hR hγ hsmall he
    have hnot : ¬ Admissible (counts (J+3*m+a)) := by
      intro had
      exact (not_le_of_gt (by omega : b < J+3*m+a)) (hb had)
    obtain ⟨hne,glb⟩ := errors_glb h hnot
    have hval : E (J+3*m+a) = _ := glb.csInf_eq hne
    dsimp only
    rw [hval]
    refine ⟨?_,hne,glb⟩
    push_cast
    ring
  refine ⟨J,hJ,hFirst,?_,all_classes (J := J) ?_⟩
  · intro a ha
    obtain ⟨s,γ,h⟩ := branches a ha
    exact ⟨s,γ,h.mono fun _ hm => hm.1⟩
  · intro a ha
    obtain ⟨s,γ,h⟩ := branches a ha
    exact h.mono fun _ hm => hm.2

/-- Theorem 25. The exponents have finite infima from some point on. Their
three cubic branches have a common quadratic coefficient and least period three. -/
theorem approximation :
    (∀ᶠ n : ℕ in atTop, (Errors n).Nonempty ∧ IsGLB (Errors n) (E n)) ∧
    (∃ J : ℕ, 0 < J ∧ Cubics J E) ∧ IsLeast {k | Period E k} 3 := by
  obtain ⟨J,hJ,_,hp,hg⟩ := error_profile
  obtain ⟨hc,hl⟩ := profile_cubics hp
  exact ⟨hg,⟨J,hJ,hc⟩,hl⟩

#print axioms error_profile
#print axioms approximation
end Porc.Approx
