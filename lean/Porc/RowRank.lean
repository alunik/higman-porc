import Porc.Shift
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Section 5. A nonsingular finite minor of the actual rational row matrix.
The row family is indexed by integers and the columns by the finite support
of pairs of exponents. Multilinearity of the determinant selects a square
minor from the finite coordinate inverses of the dominance argument. -/

set_option autoImplicit false
noncomputable section
namespace Porc.RowRank

open Shift

/-- Any family of rows from whose span we can recover every coordinate
admits a nonsingular square subfamily. The finite supports can be different
for different coordinates. -/
theorem minor_of_finite_inverse {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (V : κ → ι → K)
    (inv : ∀ i : ι, ∃ (T : Finset κ) (g : κ → K),
      ∀ j : ι, ∑ s ∈ T, g s * V s j = if j = i then 1 else 0) :
    ∃ rows : ι → κ, (Matrix.of (fun i j => V (rows i) j)).det ≠ 0 := by
  classical
  choose T g hg using inv
  let F := (Matrix.detRowAlternating (n := ι) (R := K)).toMultilinearMap
  have hI : (fun i => ∑ s ∈ T i, g i s • V s) = (1 : Matrix ι ι K) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg i j, Matrix.one_apply]
    simp [eq_comm]
  have hF : F (fun i => ∑ s ∈ T i, g i s • V s) = 1 := by
    rw [hI]
    exact Matrix.det_one
  rw [F.map_sum_finset (fun i s => g i s • V s) T] at hF
  by_contra! h
  have hzero : ∑ rows ∈ Fintype.piFinset T, F (fun i => g i (rows i) • V (rows i)) = 0 := by
    apply Finset.sum_eq_zero
    intro rows _
    rw [F.map_smul_univ (fun i => g i (rows i)) (fun i => V (rows i))]
    have hz : F (fun i => V (rows i)) = 0 := h rows
    rw [hz, smul_zero]
  exact zero_ne_one (hzero.symm.trans hF)

/-- The matrix in the dimension inversion, on finitely many rows. -/
def minor (a : ℤ) (S : Finset (ℤ × ℤ)) (rows : S → ℤ) : Matrix S S (RatFunc ℚ) :=
  Matrix.of (fun i j => entry a (rows i) j.val)

theorem exists_minor {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2) (S : Finset (ℤ × ℤ)) :
    ∃ rows : S → ℤ, (minor a S rows).det ≠ 0 := by
  apply minor_of_finite_inverse (fun s : ℤ => fun j : S => entry a s j.val)
  intro i
  obtain ⟨T, g, hg⟩ := finite_inverse ha ha' S i.val i.property
  refine ⟨T, g, ?_⟩
  intro j
  simpa only [Subtype.val_inj] using hg j.val j.property

/-- The summation triples are empty before a uniform lower endpoint. -/
theorem terms_eq_empty {a s : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (p : ℤ × ℤ) (hs : s < -w p.1 p.2 - 5) :
    terms a p.1 p.2 s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨k,u,v⟩ hz
  obtain ⟨hu,hv,hr⟩ := (mem_terms ha ha').mp hz
  have h := row_growth (k := k) (u := u) (v := v) p.1 p.2 ha ha'
  rw [hr] at h
  have := sq_nonneg k
  omega

/-- There is a common lower bound for every row that could occur. -/
theorem exists_lower_bound (S : Finset (ℤ × ℤ)) :
    ∃ l : ℤ, ∀ p ∈ S, l ≤ -w p.1 p.2 - 5 := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨p, _, hp⟩ := S.exists_max_image (fun p => w p.1 p.2) h
    refine ⟨-w p.1 p.2 - 5, ?_⟩
    intro t ht
    exact sub_le_sub (neg_le_neg (hp t ht)) le_rfl

/-- Rows indexed by natural numbers, measured from the lower endpoint.
This is the same indexing as in the successive extraction of coefficients. -/
theorem exists_minor_nat {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (S : Finset (ℤ × ℤ)) {l : ℤ} (hl : ∀ p ∈ S, l ≤ -w p.1 p.2 - 5) :
    ∃ rows : S → ℕ, Function.Injective rows ∧
      (minor a S (fun i => l + (rows i : ℤ))).det ≠ 0 := by
  obtain ⟨r, hn⟩ := exists_minor ha ha' S
  have hb (i : S) : l ≤ r i := by
    by_contra! hi
    apply hn
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change entry a (r i) j.val = 0
    rw [entry, terms_eq_empty ha ha' _ (lt_of_lt_of_le hi (hl j.val j.property)),
      Finset.sum_empty]
  let rows : S → ℕ := fun i => (r i - l).toNat
  have hr (i : S) : l + (rows i : ℤ) = r i := by
    have := hb i
    unfold rows
    omega
  refine ⟨rows, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have he : r i = r j := by rw [← hr i, ← hr j, hij]
    exact hn (Matrix.det_zero_of_row_eq hne (by
      funext c
      change entry a (r i) c.val = entry a (r j) c.val
      rw [he]))
  · rw [show (fun i => l + (rows i : ℤ)) = r from funext hr]
    exact hn

#print axioms minor_of_finite_inverse
#print axioms exists_minor
#print axioms terms_eq_empty
#print axioms exists_lower_bound
#print axioms exists_minor_nat
end Porc.RowRank
