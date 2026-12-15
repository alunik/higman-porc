import Porc.SimsCompress
import Porc.SimsActions
import Porc.Tail

/-!
Section 3 of DirectTail. Away from the balanced range the choice of Sims
dimension costs a single letter. The remaining costs come from actual
sparse group records, including the images of all marked generators.
-/

set_option autoImplicit false
namespace Porc.SimsEncode
open Finset Reconstruct Tail
open scoped commutatorElement

variable {n A d w b s p : ℕ} {δ : ℚ}

/-- Select the largest stratum before estimating the number of records. -/
private theorem largest {ι : Type*} [Finite ι] (f : ι → Fin (d+1)) (hp : d+1 ≤ p) :
    ∃ s, Nat.card ι ≤ p * Nat.card {i // f i = s} := by
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (fun s => Nat.card {i // f i = s}) univ_nonempty
  refine ⟨s,?_⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  apply (sum_le_sum (fun t ht => hs t ht)).trans
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hp

private def fewCost (n d w b s : ℕ) : ℕ :=
  1 + (d + (n*d + w*w + w*d.choose 2 + (w.choose 2 - b.choose 2)*s + n*d))

private def matrixCost (d w b s : ℕ) : ℕ :=
  (w-(s-4))*d.choose 2 + b*(s-4) + 2*(2*sampleRank)*d*(s-4)

private def actionCost (w b s : ℕ) : ℕ :=
  ∑ j ∈ Ico b w, (s * (j-b) + (s * (b-(s-4)) + CyclicRank.pZero (s-4)))

private def manyCost (n d w b s : ℕ) : ℕ :=
  1 + (d + (n*d + w*w + n*d) + matrixCost d w b s + actionCost w b s)

private theorem overhead (h : Size n d w δ) (hn : 1 ≤ (n : ℚ)) :
    1 + ((d : ℚ) + (n*d + w*w + n*d)) ≤ 5*(n : ℚ)^2 := by
  linarith only [h.d_le, hn, mul_le_mul_of_nonneg_left hn h.nonneg,
    mul_le_mul_of_nonneg_left h.d_le h.nonneg, pow_le_pow_left₀ h.w0 h.w_le 2]

private theorem few_rejected (h : Size n d w δ) (hn : 1 ≤ (n : ℚ))
    (ho : ¬ Balanced n d w δ) (hs : 100000000000000000*(s-1) < n) :
    Rejected A budget n (fewCost n d w b s) := by
  have hs' : (s : ℚ) ≤ (n : ℚ)/100000000000000000 + 1 := by
    have he : 100000000000000000*(s : ℚ) ≤ (n : ℚ) + 100000000000000000 := by
      exact_mod_cast (show 100000000000000000*s ≤ n + 100000000000000000 by omega)
    linarith only [he]
  apply Rejected.few h ho (Nat.cast_nonneg s) hs'
  have ha : (((w.choose 2 - b.choose 2)*s : ℕ) : ℚ) ≤ (s : ℚ)*(w : ℚ)^2 := by
    rw [Nat.cast_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans (Nat.cast_le.mpr (Nat.sub_le _ _))
    rw [Nat.cast_choose_two]
    linarith only [h.w0,sq_nonneg (w : ℚ)]
  unfold fewCost
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_choose_two] at ha ⊢
  unfold pairs budget
  push_cast
  linarith only [ha,overhead h hn,sq_nonneg (n : ℚ)]

private theorem action_cost (hb : b ≤ w) (hs : 4 ≤ s) (hh : s-4 ≤ b) :
    (actionCost w b s : ℚ) = (s : ℚ)*(pairs w-pairs b) -
      ((w : ℚ)-b)*((s : ℚ)*(s-4)-pZero (s-4)) := by
  rw [← sum_sims hb,actionCost,Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [CyclicRank.cast_line_cost s (mem_Ico.mp hj).1 hh, Nat.cast_sub hs, Nat.cast_ofNat]
  rfl

private theorem many_rejected (h : Size n d w δ) (hn : 1 ≤ (n : ℚ))
    (ho : ¬ Balanced n d w δ) (hsd : s ≤ d) (hb : b ≤ w) (hs : 4 ≤ s)
    (hh : s-4 ≤ b) : Rejected A budget n (manyCost n d w b s) := by
  have hs' : 4 ≤ (s : ℚ) := by exact_mod_cast hs
  have hsd' : (s : ℚ) ≤ d := by exact_mod_cast hsd
  have hb' : (b : ℚ) ≤ w := by exact_mod_cast hb
  have hsb : (s : ℚ) ≤ b+4 := by exact_mod_cast (show s ≤ b+4 by omega)
  apply Rejected.sims h ho hs' hsd' (Nat.cast_nonneg b) hb' hsb
  have h₁ := mul_le_mul (hb'.trans h.w_le)
    (show (s : ℚ)-4 ≤ n by linarith only [hsd',h.d_le]) (by linarith only [hs']) h.nonneg
  have h₂ := mul_le_mul h.d_le
    (show (s : ℚ)-4 ≤ n by linarith only [hsd',h.d_le]) (by linarith only [hs']) h.nonneg
  unfold manyCost
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, action_cost hb hs hh]
  unfold matrixCost simsSlots pZero pairs budget sampleRank
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hh.trans hb),Nat.cast_sub hs,
    Nat.cast_choose_two]
  push_cast [Nat.cast_sub hs]
  linarith only [h₁,h₂,overhead h hn,sq_nonneg (n : ℚ)]


section Records
variable [Fact p.Prime] {ι : Type*} [Finite ι]

private def Fits (p n d w b : ℕ) (S : ℕ → Set (PairSlots d → Fin w → Fin p))
    (G : Type*) [Group G] (s : ℕ) (hs : s ≤ d) : Prop :=
  ∃ (x : Fin d → G) (u : Fin w → G) (t : SparseRecord p n d w w s b),
    Subgroup.closure (Set.range x) = ⊤ ∧
    CentralCoordinates p (commutator G) u ∧
    tail u b = relativeFrattini p (commutator G) ∧
    commutator G ≤ ⁅Subgroup.closure (x '' Set.range (Fin.castLE hs)),
        Subgroup.closure (x '' Set.range (Fin.castLE hs))⁆ ⊔
          relativeFrattini p (commutator G) ∧
    SparseRealizes le_rfl (Fin.castLE hs) t x u ∧
    (100000000000000000*(s-1)<n ∨ (4 ≤ s ∧ s-4 ≤ b ∧ t.2.2.1 ∈ S s))

private theorem fixed (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hlarge : threshold A budget ≤ (n : ℚ))
    (h : Size n d w δ) (ho : ¬ Balanced n d w δ) (hb : b ≤ w)
    (hn : ∀ i, Nat.card (G i) = p^n) (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hB : ∀ i, Nat.card (relativeFrattini p (commutator (G i))) = p^(w-b))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j)
    (S : ℕ → Set (PairSlots d → Fin w → Fin p))
    (hS : ∀ s, Nat.card (S s) ≤ p ^ matrixCost d w b s)
    (hs : s ≤ d) (rec : ∀ i, Fits p n d w b S (G i) s hs) :
    ∃ E : ℕ, Rejected A budget n E ∧ p * Nat.card ι ≤ p^E := by
  classical
  have hr : Tail.Range A budget n := ⟨by positivity,by positivity,hlarge⟩
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    exact ⟨0,Rejected.abelian (by simp; positivity),by simp⟩
  | inr hi =>
    unfold Fits at rec
    choose x u t hx hu htail hspan ht hcases using rec
    by_cases hsmall : 100000000000000000*(s-1) < n
    · have hc := marked_group_bound G g (Fin.castLE hs) hb hn hw hB
        (fun i => ⟨x i,hx i,hspan i⟩) hsep
      refine ⟨fewCost n d w b s,few_rejected h hr.one ho hsmall,?_⟩
      rw [fewCost,pow_add,pow_one,pow_add]
      exact Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le d)))
    have hrec (i) := (hcases i).resolve_left hsmall
    obtain ⟨hs₄,hh,_⟩ := hrec (Classical.choice hi)
    obtain ⟨T,hT,hTbound⟩ :=
      SimsActions.exists_T G x u hs t hn hw hx hu hspan ht htail hh hb
    have hc := marked_conditional_bound G x u g (Fin.castLE hs) t hn hw hx hu hspan ht
      hsep (S s) T (fun i => (hrec i).2.2) hT (hS s) (fun o v c _ => hTbound o v c)
    refine ⟨manyCost n d w b s,many_rejected h hr.one ho hs hb hs₄ hh,?_⟩
    rw [manyCost,pow_add,pow_one,pow_add,pow_add,pow_add]
    exact Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le d)))))

/-- Unbalanced families need only the fixed parameters d, w and b.
The dimension of the minimal subgroup generating the derived group
is allowed to vary among the representatives. -/
theorem rejected (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hlarge : threshold A budget ≤ (n : ℚ))
    (h : Size n d w δ) (ho : ¬ Balanced n d w δ) (hb : b ≤ w)
    (hn : ∀ i, Nat.card (G i) = p^n) (hd : ∀ i, Nat.card (G i ⧸ frattini (G i)) = p^d)
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hB : ∀ i, Nat.card (relativeFrattini p (commutator (G i))) = p^(w-b))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ E : ℕ, Rejected A budget n E ∧ Nat.card ι ≤ p^E := by
  classical
  let S := fun s => SimsCompress.low p d w b s
  have hS := fun s => SimsCompress.card_low p d w b s hb
  have hwn : w ≤ n := by exact_mod_cast h.w_le
  have records (i : ι) : ∃ (s : ℕ) (hs : s ≤ d), Fits p n d w b S (G i) s hs :=
    SimsCompress.records (hn i) (hd i) (hw i) (hB i) hb hwn hlarge
  choose f hf hrec using records
  let j (i : ι) : Fin (d+1) := ⟨f i, Nat.lt_succ_of_le (hf i)⟩
  have hdn : d ≤ n := by exact_mod_cast h.d_le
  obtain ⟨s,hs⟩ := largest j (show d+1 ≤ p by omega)
  let P := fun i => j i = s
  have hsub (i : Subtype P) : Fits p n d w b S (G i.val) s.val (Nat.le_of_lt_succ s.isLt) := by
    have hh : j i.val = s := i.property
    rw [← hh]
    exact hrec i.val
  obtain ⟨E,he,hc⟩ := fixed (fun i : Subtype P => G i.val) (fun i => g i.val)
    hp hlarge h ho hb (fun i => hn i.val) (fun i => hw i.val) (fun i => hB i.val)
    (fun _ _ heq => Subtype.ext (hsep _ _ heq)) (s := s.val) S hS
    (Nat.le_of_lt_succ s.isLt) hsub
  exact ⟨E,he,hs.trans hc⟩

#print axioms rejected
end Records
end Porc.SimsEncode
