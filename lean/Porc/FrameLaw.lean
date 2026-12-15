import Porc.Reconstruct
import Porc.Defect

/-! DirectTail §6. The Frattini subgroup is recorded by a multiplication
table on normal words. The distinguished subgroup is recovered from the
last c digits, so comparing two tables also compares the central cuts. -/
set_option autoImplicit false
noncomputable section
namespace Porc.FrameLaw
open Reconstruct Defect
open scoped commutatorElement

variable {p t c : ℕ} [Fact p.Prime]

section Coordinates
variable {G : Type*} [Group G] [Finite G]

theorem coordinates (hG : IsPGroup p G) (ht : Nat.card (frattini G) = p^t)
    (hc : Nat.card (centralDerived p G) = p^c) (hct : c ≤ t) :
    ∃ x : Fin t → G, CentralCoordinates p (frattini G) x ∧
      tail x (t-c) = centralDerived p G := by
  apply coordinates_at_cut hG (centralDerived_le_frattini hG) (Nat.sub_le t c) ht
  rwa [Nat.sub_sub_self hct]

theorem letters (hG : IsPGroup p G) (ht : Nat.card (frattini G) = p^t)
    (hc : Nat.card (centralDerived p G) = p^c) (hct : c ≤ t) :
    ∃ x : Fin t → frattini G, Subgroup.closure (Set.range x) = ⊤ ∧
      ∀ i, t-c ≤ i.val → (x i).val ∈ centralDerived p G := by
  obtain ⟨x,hx,htail⟩ := coordinates hG ht hc hct
  let y : Fin t → frattini G := fun i => ⟨x i, hx.generate ▸ mem_tail (Nat.zero_le i.val)⟩
  refine ⟨y,?_,fun i hi => ?_⟩
  · have hmap : (Subgroup.closure (Set.range y)).map (frattini G).subtype = frattini G := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact (tail_zero x).symm.trans hx.generate
    refine top_unique fun z _ => ?_
    obtain ⟨w,hw,he⟩ := (show z.val ∈ (Subgroup.closure (Set.range y)).map
      (frattini G).subtype by rw [hmap]; exact z.property)
    exact (show w = z from Subtype.ext he) ▸ hw
  · rw [← htail]
    exact mem_tail hi

theorem mem_cut_iff {x : Fin t → G} (hx : CentralCoordinates p (frattini G) x)
    (hcut : tail x (t-c) = centralDerived p G)
    (e : Digits (fun _ : Fin t => p) ≃ frattini G)
    (he : ∀ a, (e a).val = word x a) (a : Digits (fun _ : Fin t => p)) :
    (e a).val ∈ centralDerived p G ↔ ∀ i, i.val < t-c → (a i).val = 0 := by
  rw [← hcut]
  constructor
  · intro ha
    obtain ⟨b,hb,hb'⟩ := (hx.triangular (Fact.out : p.Prime).pos).exists_word_tail ha
    have : b = a := e.injective (Subtype.ext ((he b).trans hb))
    exact this ▸ hb'
  · rw [he]
    exact word_mem_tail

end Coordinates

/-- The law bound applies to an arbitrary indexed family, with no prior
choice of a common carrier or a fixed multiplication on the Frattini subgroup. -/
theorem laws {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hG : ∀ i, IsPGroup p (G i)) (ht : ∀ i, Nat.card (frattini (G i)) = p^t)
    (hc : ∀ i, Nat.card (centralDerived p (G i)) = p^c) (hct : c ≤ t) :
    ∃ M : I → InnerLaw p t, Nat.card (Set.range M) ≤ p^(t*t+t*(t-c).choose 2) ∧
      ∀ j i, M i = M j → ∃ e : frattini (G j) ≃* frattini (G i),
        ∀ z, (e z).val ∈ centralDerived p (G i) ↔ z.val ∈ centralDerived p (G j) := by
  have hp := (Fact.out : p.Prime).pos
  choose x hx hcut using fun i => coordinates (hG i) (ht i) (hc i) hct
  choose e he using fun i => (hx i).word_equiv hp (ht i)
  let M : I → InnerLaw p t := fun i a b => (e i).symm (e i a * e i b)
  have hM (i : I) (a b : Digits (fun _ : Fin t => p)) :
      e i (M i a b) = e i a * e i b := (e i).apply_symm_apply _
  refine ⟨M,?_,?_⟩
  · apply inner_laws_bound G (fun i => frattini (G i)) x M (Nat.sub_le t c) hp hx ht
    · intro i j k _ hk
      have hz : x i k ∈ centralDerived p (G i) := by rw [← hcut]; exact mem_tail hk
      exact commutatorElement_eq_one_iff_commute.mpr
        (Subgroup.mem_center_iff.mp (mem_centralDerived.mp hz).2.1 _)
    · intro i a b
      rw [← he i, ← he i, ← he i, hM]
      rfl
  · intro j i hij
    let f := (e j).symm.trans (e i)
    have hf (a) : f (e j a) = e i a := by simp [f]
    have hmul : ∀ a b, f (a*b) = f a * f b := by
      intro a b
      obtain ⟨u,rfl⟩ := (e j).surjective a
      obtain ⟨v,rfl⟩ := (e j).surjective b
      rw [← hM j, hf, hf, hf, ← hij, hM]
    refine ⟨⟨f,hmul⟩,?_⟩
    intro z
    obtain ⟨a,rfl⟩ := (e j).surjective z
    change (f (e j a)).val ∈ _ ↔ _
    rw [hf, mem_cut_iff (hx i) (hcut i) (e i) (he i),
      mem_cut_iff (hx j) (hcut j) (e j) (he j)]

#print axioms coordinates
#print axioms letters
#print axioms laws

end Porc.FrameLaw
