import Porc.Reconstruct
import Porc.CyclicRank

/-!
DirectTail §3.1. At one central output, earlier actions and the later
input columns are fixed. The omitted-output comparison identifies the
truncated inner groups, so the varying entries satisfy the cyclic equations.
-/
set_option autoImplicit false
noncomputable section
namespace Porc.SimsLayer
open Reconstruct
open scoped commutatorElement

variable {p b s m w n d : ℕ} [Fact p.Prime]

section Tail
variable {G : Type*} [Group G] [Finite G] (v : Fin (m+1) → G)
abbrev W := tail v 0

private def letter (j : Fin (m+1)) : W v := ⟨v j, mem_tail (Nat.zero_le _)⟩

private def cut (r : ℕ) := (tail v r).subgroupOf (W v)

private def named (r : ℕ) : Set (W v) := {z | ∃ j, r ≤ j.val ∧ letter v j = z}

omit [Finite G] in
private theorem generate (r : ℕ) : Subgroup.closure (named v r) = cut v r := by
  apply Subgroup.map_injective (W v).subtype_injective
  rw [MonoidHom.map_closure, cut, Subgroup.map_subgroupOf_eq_of_le (tail_anti (Nat.zero_le _))]
  apply congrArg Subgroup.closure
  ext z
  constructor
  · rintro ⟨_, ⟨j,hj,rfl⟩,rfl⟩
    exact ⟨j,hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_, ⟨j,hj,rfl⟩, rfl⟩

private theorem cut_card (hv : CentralCoordinates p (W v) v)
    (hcard : Nat.card (W v) = p^(m+1)) (r : ℕ) : Nat.card (cut v r) = p^(m+1-r) := by
  rw [cut, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show tail v r ≤ W v from tail_anti (Nat.zero_le _))).toEquiv]
  exact hv.tail_card (Fact.out : p.Prime).pos hcard r

omit [Fact p.Prime] in
private theorem last_central (hv : CentralCoordinates p (W v) v) :
    tail v m ≤ Subgroup.center G := by
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have h := hv.tail_central m (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) hz)
  have he : tail v (m+1) = ⊥ := by
    rw [tail, show {z | ∃ i, m+1 ≤ i.val ∧ v i = z} = ∅ from by
      ext z
      exact iff_false_intro fun ⟨i, hi, _⟩ => (not_le.mpr i.isLt) hi,
      Subgroup.closure_empty]
  rwa [he, Subgroup.mem_bot] at h

omit [Fact p.Prime] in
private theorem cut_span (x : Fin s → G) (c : Fin s → Fin s → W v)
    (hc : ∀ i j, (c i j).val = ⁅x i,x j⁆)
    (hspan : W v ≤ ⁅Subgroup.closure (Set.range x),Subgroup.closure (Set.range x)⁆)
    (hb : tail v b = relativeFrattini p (W v)) :
    Subgroup.closure (Set.range (Function.uncurry c)) ⊔ cut v b = ⊤ := by
  let U := Subgroup.closure (Set.range (Function.uncurry c)) ⊔ cut v b
  let P := U.map (W v).subtype
  have hP : tail v b ≤ P := by
    intro y hy
    exact ⟨⟨y, tail_anti (Nat.zero_le _) hy⟩, le_sup_right (a := Subgroup.closure
      (Set.range (Function.uncurry c))) (show _ ∈ cut v b from hy), rfl⟩
  have hQ : W v ≤ P := by
    apply hspan.trans
    apply derived_le_of_generators
    · intro a _ z hz
      have hz' : z ∈ W v := by
        obtain ⟨t, _, rfl⟩ := hz
        exact t.property
      have hcomm : ⁅a,z⁆ ∈ tail v b := by
        rw [hb]
        exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hz')
      simpa only [commutatorElement_def, inv_mul_cancel_right] using P.mul_mem (hP hcomm) hz
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨c i j, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(i,j),rfl⟩), hc i j⟩
  apply top_unique
  intro z _
  obtain ⟨a,ha,he⟩ := hQ z.property
  exact (show a = z from Subtype.ext he) ▸ ha

omit [Fact p.Prime] [Finite G] in
private theorem word_diff (a a' : Fin (m+1) → Fin p) (hv : CentralCoordinates p (W v) v)
    (ha : ∀ j, a j = a' j ∨ m ≤ j.val) :
    (word (m := fun _ => p) v a)⁻¹ * word (m := fun _ => p) v a' ∈ tail v m := by
  let _ := hv.tail_normal m
  let q := QuotientGroup.mk' (tail v m)
  have he : word (m := fun _ => p) (fun i => q (v i)) a =
      word (m := fun _ => p) (fun i => q (v i)) a' := by
    unfold word
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rcases ha i with hi | hi
    · rw [hi]
    · have hi' : q (v i) = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_tail hi)
      simp only [hi', one_pow]
  rw [← QuotientGroup.ker_mk' (tail v m), MonoidHom.mem_ker,
    map_mul, map_inv, map_word, map_word, he, inv_mul_cancel]

end Tail

omit [Fact p.Prime] in
/-- Variant of Reconstruct.omitted_output_comparison with paired tail
membership in place of a common ordered commutator word, so either
orientation of a pair can be used. -/
private theorem comparison {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    {x : Fin d → G} {y : Fin d → H} {u : Fin w → G} {v : Fin w → H}
    (hp : 0 < p)
    (hU : Nat.card (tail u 0) = p ^ w) (hV : Nat.card (tail v 0) = p ^ w)
    (hspan : tail u 0 ≤ ⁅Subgroup.closure (Set.range x), Subgroup.closure (Set.range x)⁆)
    (hpow : ∀ i, ∃ a : Digits (fun _ : Fin w => p),
      u i ^ p = word u a ∧ v i ^ p = word v a ∧ (∀ j, j ≤ i → (a j).val = 0))
    (hc : ∀ i j, (⁅x i,x j⁆, ⁅y i,y j⁆) ∈ tail (fun j => (u j,v j)) 0)
    (ha : ∀ i, MatchAction b p u v (x i) (y i)) :
    ∃ e : tail u 0 ≃* tail v 0, ∀ a : tail u 0, ∀ a' : tail v 0,
      (a.val, a'.val) ∈ tail (fun j => (u j, v j)) 0 → e a = a' := by
  let z := fun i => (u i, v i)
  let X := fun i => (x i, y i)
  have hf : (tail z 0).map (MonoidHom.fst G H) = tail u 0 := by
    rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp, tail_zero]
    rfl
  have hg : (tail z 0).map (MonoidHom.snd G H) = tail v 0 := by
    rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp, tail_zero]
    rfl
  have hcard : Nat.card (tail z 0) = p ^ w := by
    refine card_of_partial_commutators (MonoidHom.fst G H) hp ?_
      (partialCommutators_of_match ha) ?_ ?_ ?_
    · intro i
      obtain ⟨a, hau, hav, hs⟩ := hpow i
      have he : z i ^ p = word z a := by
        rw [show z = (fun j => (u j, v j)) from rfl, pair_word]
        exact Prod.ext hau hav
      rw [he, ← later_bot]
      exact word_mem_later _ _ hs
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hc i j
    · rw [hf, Subgroup.map_commutator, MonoidHom.map_closure, ← Set.range_comp]
      exact hspan
    · rw [hf, hU]
  exact graph_on_subgroups hf hg (hcard.trans hU.symm).le (hcard.trans hV.symm).le

private theorem fiber_bound {G : Type*} [Group G] [Finite G] (v : Fin (m+1) → G)
    (hv : CentralCoordinates p (W v) v) (hcard : Nat.card (W v) = p^(m+1))
    (hb : tail v b = relativeFrattini p (W v)) (hbm : b ≤ m)
    {T : Type*} (A : T → Fin s → MulAut (W v)) (c : Fin s → Fin s → W v)
    (hf : CyclicRank.ActionFiber (cut v b) (cut v m) c A (named v 0) (named v b))
    {h : ℕ} (hh : h ≤ b) : Nat.card T ≤ p^(s*(b-h) + CyclicRank.pZero h) := by
  let _ : (cut v b).Normal := (hv.tail_normal b).subgroupOf _
  have hN (x y : W v) : x^p ∈ cut v b ∧ x*y*(y*x)⁻¹ ∈ cut v b := by
    change x.val^p ∈ tail v b ∧ x.val*y.val*(y.val*x.val)⁻¹ ∈ tail v b
    rw [hb]
    refine ⟨Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x.val,x.property,rfl⟩),?_⟩
    apply Subgroup.mem_sup_left
    simpa only [commutatorElement_def,mul_inv_rev,mul_assoc] using
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x.val) y.property)
  have hY : cut v m ≤ Subgroup.center (W v) := by
    intro x hx
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_center_iff.mp (last_central v hv hx) y.val)
  have hy : Nat.card (cut v m) = p := by
    rw [cut_card v hv hcard, Nat.add_sub_cancel_left, pow_one]
  have hq : Nat.card (↥(W v) ⧸ cut v b) = p^b := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos (m+1-b))
    rw [← pow_add, Nat.add_sub_of_le (hbm.trans (Nat.le_succ _)),
      ← cut_card v hv hcard b, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, hcard]
  simpa only [Nat.card_fin] using hf.card_line hY hy hN hq hh

section Line
variable {T : Type*} (B : T → Type*) [∀ t, Group (B t)] [∀ t, Finite (B t)]
  [∀ t, Group.IsNilpotent (B t)] (X : ∀ t, Fin s → B t) (v : ∀ t, Fin (m+1) → B t)
  (a : T → Fin s → Fin (m+1) → Fin (m+1) → Fin p)

set_option maxHeartbeats 1000000 in
theorem line (hv : ∀ t, CentralCoordinates p (W (v t)) (v t))
    (hc : ∀ t, Nat.card (W (v t)) = p^(m+1))
    (hb : ∀ t, tail (v t) b = relativeFrattini p (W (v t))) (hbm : b ≤ m)
    (hspan : ∀ t, W (v t) ≤ ⁅Subgroup.closure (Set.range (X t)),
      Subgroup.closure (Set.range (X t))⁆)
    (hpows : ∀ t t' i, ∃ z : Digits (fun _ : Fin (m+1) => p),
      v t i ^ p = word (v t) z ∧ v t' i ^ p = word (v t') z ∧ (∀ j, j ≤ i → (z j).val = 0))
    (hcomm : ∀ t t' i j, (⁅X t i, X t j⁆, ⁅X t' i, X t' j⁆) ∈
      tail (fun k => (v t k, v t' k)) 0)
    (ha : ∀ t i j, ⁅X t i, v t j⁆ = word (m := fun _ => p) (v t) (a t i j))
    (hz : ∀ t i j k, k.val < max b j.val → (a t i j k).val = 0)
    (he : ∀ t t' i j k, a t i j k = a t' i j k ∨ (j.val < b ∧ m ≤ k.val))
    (hi : Function.Injective a) {h : ℕ} (hh : h ≤ b) :
    Nat.card T ≤ p^(s*(b-h) + CyclicRank.pZero h) := by
  classical
  cases isEmpty_or_nonempty T with
  | inl hT => simp
  | inr hT =>
  let o := Classical.choice hT
  have hp := (Fact.out : p.Prime).pos
  have hm (t : T) (i : Fin s) : MatchAction b p (v o) (v t) (X o i) (X t i) := by
    intro j
    exact ⟨a o i j, a t i j, ha o i j, ha t i j, hz o i j, fun k =>
      (he o t i j k).imp_right fun h' =>
        ⟨h'.1, last_central (v t) (hv t) (mem_tail h'.2)⟩⟩
  choose e hee using fun t => comparison hp (hc o) (hc t) (hspan o)
    (hpows o t) (hcomm o t) (hm t)
  let F (t : T) := (W (v t)).subtype.comp (e t).toMonoidHom
  have hF (t : T) : Function.Injective (F t) := Subtype.val_injective.comp (e t).injective
  have hletter (t : T) (j : Fin (m+1)) : F t (letter (v o) j) = v t j :=
    congrArg Subtype.val (hee t (letter (v o) j) (letter (v t) j) (mem_tail (Nat.zero_le _)))
  let _ : ∀ t, (W (v t)).Normal := fun t => (hv t).tail_normal 0
  let A (t : T) (i : Fin s) : MulAut (W (v o)) :=
    ((e t).trans (MulAut.conjNormal (H := W (v t)) (X t i))).trans (e t).symm
  have hA (t : T) (i : Fin s) (z : W (v o)) :
      F t (A t i z) = X t i * F t z * (X t i)⁻¹ := by
    change (e t ((e t).symm (MulAut.conjNormal (H := W (v t)) (X t i) (e t z))) : B t) =
      X t i * (e t z : B t) * (X t i)⁻¹
    rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply]
  have hmem (t : T) (i j : Fin s) : ⁅X t i,X t j⁆ ∈ W (v t) := by
    let q := MonoidHom.fst (B t) (B t)
    have heq : (tail (fun k => (v t k,v t k)) 0).map q = W (v t) := by
      rw [tail_zero, MonoidHom.map_closure, ← Set.range_comp, W, tail_zero]
      rfl
    rw [← heq]
    exact ⟨_,hcomm t t i j,rfl⟩
  let c (i j : Fin s) : W (v o) := ⟨_, hmem o i j⟩
  have hC (t : T) (i j : Fin s) : F t (c i j) = ⁅X t i,X t j⁆ :=
    congrArg Subtype.val (hee t (c i j) ⟨_,hmem t i j⟩ (hcomm o t i j))
  have hact (t : T) (i : Fin s) (j : Fin (m+1)) :
      A t i (letter (v o) j) =
        word (m := fun _ => p) (letter (v o)) (a t i j) * letter (v o) j := by
    apply hF t
    rw [hA,map_mul,map_word,hletter, show (fun k => F t (letter (v o) k)) = v t from
      funext (hletter t), ← ha, commutatorElement_def, inv_mul_cancel_right]
  have hinj : Function.Injective A := by
    intro t t' htt
    apply hi
    funext i j
    obtain ⟨E,hE⟩ := (hv o).word_equiv hp (hc o)
    apply E.injective
    have e' := (hact t i j).symm
    rw [htt,hact] at e'
    apply Subtype.ext
    rw [hE,hE]
    have e'' := congrArg ((W (v o)).subtype) (mul_right_cancel e')
    rw [map_word,map_word] at e''
    exact e''
  refine fiber_bound (v o) (hv o) (hc o) (hb o) hbm A c ?_ hh
  refine CyclicRank.ActionFiber.of_realizations X F hF hC hA hinj ?_ ?_ ?_ ?_ ?_
  · rw [generate]
    exact top_unique fun y _ => y.property
  · rw [generate]
    exact le_sup_left
  · rintro t t' i _ ⟨j,_,rfl⟩
    rw [hact,hact]
    change (W (v o)).subtype _ ∈ tail (v o) m
    rw [map_mul,map_inv,map_mul,map_mul,map_word,map_word,mul_inv_rev, mul_assoc,
      ← mul_assoc ((word _ _)⁻¹)]
    have hm' := ((hv o).tail_normal m).conj_mem _
      (word_diff (v o) (a t i j) (a t' i j) (hv o) (fun k => (he t t' i j k).imp_right And.right))
      (v o j)⁻¹
    rw [inv_inv,mul_assoc] at hm'
    exact hm'
  · rintro t t' i _ ⟨j,hj,rfl⟩
    have hsame : a t' i j = a t i j :=
      funext fun k => (he t' t i j k).resolve_right fun z => (not_lt.mpr hj) z.1
    rw [hact,hact,hsame]
  · exact cut_span (v o) (X o) c (fun _ _ => rfl) (hspan o) (hb o)

end Line
#print axioms line
end Porc.SimsLayer
