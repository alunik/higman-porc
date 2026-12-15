import Porc.CentralLaws

/-! DirectTail §5.2. Once the multiplication on W is known, an action
fixing C pointwise is determined modulo Y by its first u images, each
stored only up to the second cut. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SmallLaws
open Reconstruct Defect CentralLaws
open scoped commutatorElement

variable {p d w u v : ℕ}

abbrev Images (p d u v : ℕ) := Fin d → Fin u → Fin v → Fin p
abbrev Code (p d w u v : ℕ) := InnerLaw p w × Images p d u v

theorem images_card : Nat.card (Images p d u v) = p^(d*u*v) := by
  simp only [Images,Nat.card_fun,Nat.card_fin,← pow_mul]
  congr 1
  ac_rfl

section Words
variable {G : Type*} [Group G] {Y W : Subgroup G} {b : Fin w → G}

/-- The initial digits determine the word modulo the tail. -/
private theorem truncated [Y.Normal] (ht : tail b v = Y) (hvw : v ≤ w)
    (a a' : Digs p w) (ha : ∀ i : Fin v, a (i.castLE hvw) = a' (i.castLE hvw)) :
    QuotientGroup.mk' Y (word b a) = QuotientGroup.mk' Y (word b a') := by
  rw [map_word,map_word]
  unfold word
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  by_cases h : i.val < v
  · rw [show a i = a' i from ha ⟨i.val,h⟩]
  · have hh : QuotientGroup.mk' Y (b i) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (ht ▸ mem_tail (le_of_not_gt h))
    simp only [hh,one_pow]

private theorem generates (hb : CentralCoordinates p W b)
    (z : Fin w → W) (hz : ∀ k, (z k).val = b k) :
    Subgroup.closure (Set.range z) = ⊤ := by
  have hmap : (Subgroup.closure (Set.range z)).map W.subtype = W := by
    rw [MonoidHom.map_closure, ← Set.range_comp,
      show W.subtype ∘ z = b from funext hz,← tail_zero,hb.generate]
  refine top_unique fun v _ => ?_
  obtain ⟨t,ht,he⟩ := (show v.val ∈ (Subgroup.closure (Set.range z)).map
    W.subtype by rw [hmap]; exact v.property)
  exact (show t = v from Subtype.ext he) ▸ ht

variable [Fact p.Prime] [Finite G]

private theorem in_tail (hb : CentralCoordinates p W b) (ht : tail b v = Y)
    (e : Digs p w ≃ W) (he : ∀ a, (e a).val = word b a) (a : Digs p w) :
    (e a).val ∈ Y ↔ ∀ i, i.val < v → (a i).val = 0 := by
  rw [← ht]
  constructor
  · intro h
    obtain ⟨t,ht',hz⟩ := (hb.triangular (Fact.out : p.Prime).pos).exists_word_tail h
    have : t = a := e.injective (Subtype.ext ((he t).trans ht'))
    exact this ▸ hz
  · rw [he]
    exact word_mem_tail

end Words
variable [Fact p.Prime]

private def record {G : Type*} [Group G] {W : Subgroup G}
    (e : Digs p w ≃ W) (a : Fin d → MulAut W) (huv : u ≤ v) (hvw : v ≤ w) :
    Images p d u v :=
  fun k i j => e.symm (a k (e (letter (i.castLE (huv.trans hvw))))) (j.castLE hvw)

omit [Fact p.Prime] in
private theorem record_card {I : Type*} (M : I → InnerLaw p w) (F : I → Images p d u v)
    (hm : Nat.card (Set.range M) ≤ p^(w*w+w*u.choose 2)) :
    Nat.card (Set.range (fun i => (M i,F i))) ≤ p^(w*w+w*u.choose 2+d*u*v) := by
  let f : Set.range (fun i => (M i,F i)) → Set.range M × Images p d u v := fun z =>
    (⟨z.val.1,by obtain ⟨i,hi⟩ := z.property; exact ⟨i,congrArg Prod.fst hi⟩⟩,z.val.2)
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : Set.range M × Images p d u v => z.2) h))
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_prod,images_card,pow_add]
  exact Nat.mul_le_mul_right _ hm

set_option maxHeartbeats 800000 in
/-- An abstract version for any chosen flags. The actions need only fix
the upper cut pointwise, and the lower cut must be normal. -/
theorem laws_of_coordinates {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (W C Y : ∀ i, Subgroup (G i)) [∀ i, (Y i).Normal]
    (a : ∀ i, Fin d → MulAut (W i)) (b : ∀ i, Fin w → G i)
    (hb : ∀ i, CentralCoordinates p (W i) (b i)) (hW : ∀ i, Nat.card (W i) = p^w)
    (hC : ∀ i, tail (b i) u = C i) (hY : ∀ i, tail (b i) v = Y i)
    (hZ : ∀ i j k, j < k → u ≤ k.val → ⁅b i j,b i k⁆ = 1)
    (hfix : ∀ i k (z : W i), z.val ∈ C i → a i k z = z)
    (huv : u ≤ v) (hvw : v ≤ w) :
    ∃ M : I → Code p d w u v, Nat.card (Set.range M) ≤ p^(w*w+w*u.choose 2+d*u*v) ∧
      ∀ j i, M i = M j → ∃ e : W j ≃* W i,
        (∀ z, (e z).val ∈ C i ↔ z.val ∈ C j) ∧
        (∀ z, (e z).val ∈ Y i ↔ z.val ∈ Y j) ∧
        ∀ k z, ((e (a j k z))⁻¹ * a i k (e z)).val ∈ Y i := by
  have hp := (Fact.out : p.Prime).pos
  choose e he using fun i => (hb i).word_equiv hp (hW i)
  let M : I → InnerLaw p w := fun i x y => (e i).symm (e i x * e i y)
  have hM (i : I) (x y : Digs p w) :
      e i (M i x y) = e i x * e i y := (e i).apply_symm_apply _
  have hcard : Nat.card (Set.range M) ≤ p^(w*w+w*u.choose 2) := by
    apply inner_laws_bound G W b M (huv.trans hvw) hp hb hW hZ
    intro i x y
    rw [← he i,← he i,← he i,hM]
    rfl
  let F := fun i => record (e i) (a i) huv hvw
  refine ⟨fun i => (M i,F i),record_card M F hcard,?_⟩
  intro j i heq
  have hmul : M i = M j := congrArg Prod.fst heq
  have him : F i = F j := congrArg Prod.snd heq
  let f := (e j).symm.trans (e i)
  have hf (x : Digs p w) : f (e j x) = e i x := by simp [f]
  have hm : ∀ x y, f (x*y) = f x * f y := by
    intro x y
    obtain ⟨x,rfl⟩ := (e j).surjective x
    obtain ⟨y,rfl⟩ := (e j).surjective y
    rw [← hM j,hf,hf,hf,← hmul,hM]
  let E : W j ≃* W i := ⟨f,hm⟩
  have hE (x : Digs p w) : E (e j x) = e i x := hf x
  refine ⟨E,?_,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (e j).surjective z
    rw [hE,in_tail (hb i) (hC i) (e i) (he i),in_tail (hb j) (hC j) (e j) (he j)]
  · intro z
    obtain ⟨x,rfl⟩ := (e j).surjective z
    rw [hE,in_tail (hb i) (hY i) (e i) (he i),in_tail (hb j) (hY j) (e j) (he j)]
  intro k z
  let t := fun (s : I) (l : Fin w) => e s (letter l)
  have ht (s : I) (l : Fin w) : (t s l).val = b s l :=
    (he s (letter l)).trans (word_letter _ _ _ (fun _ => rfl))
  have hEt (l : Fin w) : E (t j l) = t i l := hE _
  let P := (QuotientGroup.mk' (Y i)).comp (W i).subtype
  have hh : P.comp (E.toMonoidHom.comp (a j k).toMonoidHom) =
      P.comp ((a i k).toMonoidHom.comp E.toMonoidHom) := by
    apply MonoidHom.eq_of_eqOn_dense (generates (hb j) (t j) (ht j))
    rintro _ ⟨l,rfl⟩
    change P (E (a j k (t j l))) = P (a i k (E (t j l)))
    rw [hEt]
    by_cases hl : l.val < u
    · let R := fun s => (e s).symm (a s k (t s l))
      have hR (s : I) : e s (R s) = a s k (t s l) := (e s).apply_symm_apply _
      rw [← hR, ← hR, hE]
      change QuotientGroup.mk' (Y i) (e i (R j)).val = QuotientGroup.mk' (Y i) (e i (R i)).val
      rw [he,he]
      apply truncated (hY i) hvw
      intro r
      exact congrArg (fun h : Images p d u v => h k ⟨l.val,hl⟩ r) him.symm
    · have htc (s : I) : (t s l).val ∈ C s := by
        rw [ht, ← hC]
        exact mem_tail (le_of_not_gt hl)
      rw [hfix j k _ (htc j),hEt,hfix i k _ (htc i)]
  have hz : P (E (a j k z)) = P (a i k (E z)) := DFunLike.congr_fun hh z
  apply (QuotientGroup.eq_one_iff _).mp
  change P ((E (a j k z))⁻¹ * a i k (E z)) = 1
  rw [map_mul,map_inv,hz,inv_mul_cancel]

/-- Specialization to the two central cuts in the derived group. -/
theorem laws {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (a : ∀ i, Fin d → G i) (Y : ∀ i, Subgroup (G i)) (hG : ∀ i, IsPGroup p (G i))
    (hW : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (hY : ∀ i, Nat.card (Y i) = p^(w-v))
    (hle : ∀ i, Y i ≤ centralDerived p (G i)) (huv : u ≤ v) (hvw : v ≤ w) :
    ∃ M : I → Code p d w u v, Nat.card (Set.range M) ≤ p^(w*w+w*u.choose 2+d*u*v) ∧
      ∀ j i, M i = M j → ∃ e : commutator (G j) ≃* commutator (G i),
        (∀ z, (e z).val ∈ centralDerived p (G i) ↔ z.val ∈ centralDerived p (G j)) ∧
        (∀ z, (e z).val ∈ Y i ↔ z.val ∈ Y j) ∧
        ∀ k z, ((e (action (a j k) z))⁻¹ * action (a i k) (e z)).val ∈ Y i := by
  let _ : ∀ i, (Y i).Normal := fun i => Subgroup.normal_of_le_center
    (fun _ hx => (mem_centralDerived.mp (hle i hx)).2.1)
  choose b hb hc hy hz _ using fun i => coordinates_central (hG i) (hle i) huv hvw
    (hW i) (hC i) (hY i)
  apply laws_of_coordinates G (fun i => commutator (G i)) (fun i => centralDerived p (G i)) Y
    (fun i k => action (a i k)) b hb hW hc hy hz _ huv hvw
  intro i k z h
  have hcomm : ⁅a i k,z.val⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (mem_centralDerived.mp h).2.1 _)
  rw [action_formula _ 1 _ (by rw [hcomm]; rfl),one_mul]

#print axioms laws_of_coordinates
#print axioms laws
end Porc.SmallLaws
