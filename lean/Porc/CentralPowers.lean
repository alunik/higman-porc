import Porc.Reconstruct
import Mathlib

/-!
Outer powers and marked reconstruction for both ranges of DirectTail §5.
All the derived groups are identified with a common group W. Relative powers
are stored with error terms in W, independently of the central flags chosen
in the ambient groups. The shorter p-th powers are a second record.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical commutatorElement
namespace Porc.CentralPowers
open Reconstruct
variable {p n w d d₀ : ℕ} [Fact p.Prime]
    {W G H : Type*} [Group W] [Group G] [Group H]

def Powers (D : (Fin w → Fin p) ≃ W) (f : W →* G) (x : Fin d → G)
    (t : OuterRecords p n d w) : Prop :=
  (∀ i j, j ≤ i → (t.2.1 i j).val = 0) ∧
    ∀ i, x i ^ (p ^ (t.1.val i).val) = word x (t.2.1 i) * f (D (t.2.2 i))

theorem exists_powers [Finite G] (hn : Nat.card G = p ^ n)
    (hw : Nat.card (commutator G) = p ^ w) (D : (Fin w → Fin p) ≃ W)
    {f : W →* G} (hf : f.range = commutator G)
    {x : Fin d → G} (hx : Subgroup.closure (Set.range x) = ⊤) :
    ∃ t : OuterRecords p n d w, Powers D f x t := by
  obtain ⟨y,hy⟩ := exists_central_coordinates (IsPGroup.of_card hn) hw
  obtain ⟨t,ht⟩ := exists_outer_record (IsPGroup.of_card hn) hn le_rfl hw hx hy
  obtain ⟨E,hE⟩ := hy.word_equiv (Fact.out : p.Prime).pos hw
  have hv (i : Fin d) : ∃ v, f v = word (m := fun _ => p) y (t.2.2 i) := by
    change word (m := fun _ => p) y (t.2.2 i) ∈ f.range
    rw [hf, ← hE]
    exact (E _).property
  choose v hv using hv
  refine ⟨⟨t.1, t.2.1, fun i => D.symm (v i)⟩, ht.support, fun i => ?_⟩
  change x i ^ _ = word x (t.2.1 i) * f (D (D.symm (v i)))
  rw [Equiv.apply_symm_apply,hv]
  exact ht.power i

variable [Finite G] [Finite H] [Finite W]

theorem reconstruct (hn : Nat.card G = p ^ n) (hn' : Nat.card H = p ^ n)
    (hw : Nat.card W = p ^ w)
    {D : (Fin w → Fin p) ≃ W} {t : OuterRecords p n d w}
    {x : Fin d → G} {y : Fin d → H} {f : W →* G} {f' : W →* H}
    {A : Fin d → MulAut W} {c : Fin d → Fin d → W}
    (hx : Subgroup.closure (Set.range x) = ⊤) (hy : Subgroup.closure (Set.range y) = ⊤)
    (h : ActionData f x A c) (h' : ActionData f' y A c)
    (ht : Powers D f x t) (ht' : Powers D f' y t) :
    ∃ e : G ≃* H, ∀ i, e (x i) = y i := by
  let K := (f.prod f').range
  let z := fun i => (x i,y i)
  let m := fun i => p ^ (t.1.val i).val
  have htK : Triangular K z m := by
    refine ⟨fun _ => pow_pos (Fact.out : p.Prime).pos _, ?_, ?_, ?_⟩
    · intro i
      have he : z i ^ m i = word z (t.2.1 i) * (f.prod f') (D (t.2.2 i)) := by
        unfold z
        rw [pair_word]
        exact Prod.ext (ht.2 i) (ht'.2 i)
      rw [he]
      exact (later _ _ _).mul_mem (word_mem_later _ _ (ht.1 i))
        (le_later _ _ _ ⟨_,rfl⟩)
    · rintro i _ ⟨v,rfl⟩
      apply le_later
      apply K.mul_mem
      · exact ⟨A i v,Prod.ext (h.act i v) (h'.act i v)⟩
      · exact K.inv_mem ⟨v,rfl⟩
    · intro i j _
      exact le_later _ _ _ ⟨c i j,Prod.ext (h.comm i j) (h'.comm i j)⟩
  have hs : (∏ i, m i) * Nat.card K ≤ p ^ n := by
    refine (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _
      (f.prod f').rangeRestrict_surjective)).trans_eq ?_
    unfold m
    rw [Finset.prod_pow_eq_pow_sum, hw, ← pow_add, t.1.property]
  obtain ⟨e,he,_⟩ := paired_reconstruction hx hy htK (hs.trans_eq hn.symm)
    (hs.trans_eq hn'.symm)
  exact ⟨e,he⟩

variable {ι : Type*} [Finite ι] {B : ℕ}

abbrev Short (G : ι → Type*) [∀ i, Group (G i)]
    (f : ∀ i, W →* G i) (x : ∀ i, Fin d → G i) (p d₀ : ℕ) (v : Fin d → W) :=
  {i : ι // ∀ k : Fin d, k.val < d₀ → f i (v k) = x i k ^ p}

/-- A uniform bound on joint action and commutator arrays for each choice
of the short powers suffices. The full relative powers and the marking are
charged separately. -/
theorem marked (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hW : Nat.card W = p^w)
    (hn : ∀ i, Nat.card (G i) = p ^ n)
    (hw : ∀ i, Nat.card (commutator (G i)) = p ^ w)
    (f : ∀ i, W →* G i) (hf : ∀ i, (f i).range = commutator (G i))
    (x : ∀ i, Fin d → G i) (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hs : ∀ i, ∀ k : Fin d, k.val < d₀ → x i k ^ p ∈ commutator (G i))
    (A : ι → Fin d → MulAut W) (c : ι → Fin d → Fin d → W)
    (ha : ∀ i, ActionData (f i) (x i) (A i) (c i))
    (harr : ∀ v : Fin d → W, Nat.card (Set.range
      (fun i : Short G f x p d₀ v => (A i.val,c i.val))) ≤ p^B)
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ p^(d+n*d+w*d+B+n*d) := by
  let D : (Fin w → Fin p) ≃ W :=
    (Finite.equivFinOfCardEq (show Nat.card (Fin w → Fin p) = p^w by simp)).trans
      (Finite.equivFinOfCardEq hW).symm
  choose t ht using fun i => exists_powers (hn i) (hw i) D (hf i) (hx i)
  have hpow (i : ι) (k : Fin d) : ∃ z, k.val < d₀ → f i z = x i k ^ p := by
    by_cases hk : k.val < d₀
    · have hm : x i k ^ p ∈ (f i).range := by rw [hf]; exact hs i k hk
      obtain ⟨z,hz⟩ := hm
      exact ⟨z,fun _ => hz⟩
    · exact ⟨1,fun h => (hk h).elim⟩
  choose v hv using hpow
  let Y := fun b : Fin d → W => Set.range (fun i : Short G f x p d₀ b => (A i.val,c i.val))
  let code : ι → OuterRecords p n d w × (Σ b : Fin d → W, ↥(Y b)) := fun i =>
    (t i, ⟨v i, ⟨(A i,c i), ⟨i,hv i⟩, rfl⟩⟩)
  have hsame : ∀ i j, code i = code j → ∃ e : G i ≃* G j, ∀ k, e (x i k) = x j k := by
    intro i j hij
    have htij : t i = t j := congrArg Prod.fst hij
    have hac : (A i,c i) = (A j,c j) := congrArg (fun z => z.2.2.val) hij
    have ha' := ha i
    rw [(Prod.mk.inj hac).1, (Prod.mk.inj hac).2] at ha'
    exact reconstruct (hn i) (hn j) hW (hx i) (hx j) ha' (ha j) (htij ▸ ht i) (ht j)
  have hY : Nat.card (Σ b : Fin d → W, ↥(Y b)) ≤ p^(w*d) * p^B := by
    let _ : Fintype W := Fintype.ofFinite _
    rw [Nat.card_sigma]
    refine (Finset.sum_le_sum (fun b _ => harr b)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      Nat.card_fun, hW, Nat.card_fin,pow_mul]
  refine (marked_count_of_codes G x g code hn hx hsame hsep).trans ?_
  rw [Nat.card_prod, pow_add, pow_add, pow_add, pow_add, mul_assoc (p^d * p^(n*d))]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul ((card_outerRecords_le p n d w).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le _))) hY

#print axioms marked

end Porc.CentralPowers
