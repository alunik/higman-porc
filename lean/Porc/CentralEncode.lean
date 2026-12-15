import Porc.CentralPowers
import Porc.CentralLaws
import Porc.CentralCost
import Porc.ShortLifts

/-!
The large central defect range in DirectTail §5.1. First fix the index of
the center in the derived group, then its law and the actions. After the
short powers have been fixed, equation (8) counts the commutator arrays.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Porc.CentralEncode
open Reconstruct PivotSelection Defect

variable {p n d w u d₀ a : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {W : Type*} [Group W] [Finite W]

theorem max_fiber [Nonempty ι] {Y : Type*} [Finite Y] (f : ι → Y) {b : ℕ}
    (hb : Nat.card Y ≤ b) :
    ∃ i : ι, Nat.card ι ≤ b * Nat.card {j // f j = f i} := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite Y
  let N (y : Y) := Nat.card {j // f j = y}
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => N (f j))
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  have hm (y : Y) : N y ≤ N (f i) := by
    by_cases hy : ∃ j, f j = y
    · obtain ⟨j,rfl⟩ := hy
      exact hi j (Finset.mem_univ _)
    · have : IsEmpty {j // f j = y} := ⟨fun j => hy ⟨j.val,j.property⟩⟩
      exact (show N y = 0 from Nat.card_of_isEmpty).le.trans (Nat.zero_le _)
  refine ⟨i,?_⟩
  calc
    _ = ∑ y, N y := by rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
    _ ≤ ∑ _ : Y, N (f i) := Finset.sum_le_sum fun y _ => hm y
    _ = Nat.card Y * N (f i) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem fixed_actions (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hW : Nat.card W = p^w)
    (hn : ∀ i, Nat.card (G i) = p ^ n)
    (hw : ∀ i, Nat.card (commutator (G i)) = p ^ w)
    (f : ∀ i, W →* G i) (hf : ∀ i, (f i).range = commutator (G i))
    (x : ∀ i, Fin d → G i) (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (h₀ : d₀ ≤ d)
    (hs : ∀ i, ∀ k : Fin d, k.val < d₀ → x i k ^ p ∈ commutator (G i))
    (A : Fin d → MulAut W) (c : ι → Fin d → Fin d → W)
    (ha : ∀ i, ActionData (f i) (x i) A (c i))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ p^(d+n*d+w*d+slots p d₀ A+n*d) := by
  refine CentralPowers.marked G g hp hW hn hw f hf x hx hs (fun _ => A) c ha ?_ hsep
  intro v
  let Y := Set.range (fun i : CentralPowers.Short G f x p d₀ v => (A,c i.val))
  let r (z : Y) := z.property.choose
  have hr (z : Y) : (A,c (r z).val) = z.val := z.property.choose_spec
  have hi : Function.Injective (fun z : Y => c (r z).val) := by
    intro z z' h
    exact Subtype.ext ((hr z).symm.trans ((congrArg (Prod.mk A) h).trans (hr z')))
  exact card_commutators (A := A) hW h₀ (by omega : n ≤ p-1)
    (B := fun z : Y => G (r z).val) (fun z => hn _) (fun z => f (r z).val)
    (fun z => x (r z).val) (fun z => c (r z).val) hi (fun z => ha _)
    (fun k hk => ⟨v k,fun z => (r z).property k hk⟩)

theorem center_card (hW : Nat.card W = p^w) :
    Nat.card (Subgroup.center W) = p ^ (w - xSize p W) := by
  have h := sizes hW
  have hx : xSize p W ≤ w := by omega
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos (xSize p W))
  rw [← pow_add, Nat.add_sub_of_le hx, ← h.1, ← Subgroup.card_eq_card_quotient_mul_card_subgroup,
    hW]

#print axioms fixed_actions

open CentralLaws

theorem index {G : Type*} [Group G] [Finite G]
    (hw : Nat.card (commutator G) = p^w) (hu : u ≤ w)
    (hC : Nat.card (centralDerived p G) = p^(w-u))
    {x : Fin d → G} (hx : Subgroup.closure (Set.range x) = ⊤) :
    xSize p (commutator G) + tSize p (commutator G) +
      kSize p (fun i => action (x i)) = u :=
  CentralCost.index hw hu hC (data x) (Subgroup.range_subtype _) hx

theorem law_fiber (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hW : Nat.card W = p^w)
    (hn : ∀ i, Nat.card (G i) = p ^ n)
    (hw : ∀ i, Nat.card (commutator (G i)) = p ^ w)
    (x : ∀ i, Fin d → G i) (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (h₀ : d₀ ≤ d)
    (hs : ∀ i, ∀ k : Fin d, k.val < d₀ → x i k ^ p ∈ commutator (G i))
    (A : Fin d → MulAut W)
    (he : ∀ i, ∃ e : W ≃* commutator (G i), ∀ k z, e (A k z) = action (x i k) (e z))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    Nat.card ι ≤ p^(d+n*d+w*d+slots p d₀ A+n*d) := by
  choose e he using he
  let f := fun i => (commutator (G i)).subtype.comp (e i).toMonoidHom
  let c := fun i k l => (e i).symm (arr (x i k) (x i l))
  have hf (i : ι) : (f i).range = commutator (G i) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e i z).property
    · intro hy
      exact ⟨(e i).symm ⟨y,hy⟩, congrArg Subtype.val ((e i).apply_symm_apply _)⟩
  refine fixed_actions G g hp hW hn hw f hf x hx h₀ hs A c ?_ hsep
  intro i
  refine ⟨Subtype.val_injective.comp (e i).injective, ?_, ?_⟩
  · intro k z
    exact congrArg Subtype.val (he i k z)
  · intro k l
    exact congrArg Subtype.val ((e i).apply_symm_apply (arr (x i k) (x i l)))

#print axioms law_fiber

private theorem large_at_x [Nonempty ι] {b : ℕ}
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hn : Tail.minSize a ≤ n)
    (h : Tail.Size n d w (↑(n-d-w : ℕ))) (hb : Tail.Balanced n d w (↑(n-d-w : ℕ)))
    (hu : u ≤ w) (hbig : d ≤ 100*u)
    (hG : ∀ i, Nat.card (G i) = p^n)
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (x : ∀ i, Fin d → G i) (hx : ∀ i, Subgroup.closure (Set.range (x i)) = ⊤)
    (hs : ∀ i, ∀ k : Fin d, k.val < d-(n-d-w) → x i k ^ p ∈ commutator (G i))
    (hb' : ∀ i, xSize p (commutator (G i)) = b)
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ E : ℕ, Tail.Rejected a Tail.budget n E ∧ p * Nat.card ι ≤ p^E := by
  have hbu : b ≤ u := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hi := index (hw i) hu (hC i) (hx i)
    rw [hb'] at hi
    omega
  have hz (i : ι) : Nat.card (Subgroup.center (commutator (G i))) = p^(w-b) := by
    rw [center_card (hw i),hb']
  obtain ⟨Y,hY,code,hcode,he⟩ := CentralLaws.bound G x
    (fun i => IsPGroup.of_card (hG i)) hw hz hC hbu hu
  obtain ⟨j,hj⟩ := max_fiber code hcode
  let J := {i // code i = code j}
  let A := fun k => action (x j k)
  have hf := law_fiber (fun i : J => G i.val) (fun i => g i.val) hp (hw j)
    (fun i => hG i.val) (fun i => hw i.val) (fun i => x i.val) (fun i => hx i.val)
    (Nat.sub_le d (n-d-w)) (fun i => hs i.val) A (fun i => he j i.val i.property.symm)
    (fun i l e => Subtype.ext (hsep i.val l.val e))
  have hshort : (d : ℚ) - ↑(n-d-w : ℕ) ≤ ↑(d-(n-d-w) : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show d ≤ d-(n-d-w) + (n-d-w) by omega)
  have hc := CentralCost.large hn h hb (hw j) hu (index (hw j) hu (hC j) (hx j))
    hbig (Nat.sub_le d (n-d-w)) hshort
  refine ⟨_,hc,?_⟩
  rw [hb' j, pow_add, pow_add p 1, pow_one, mul_assoc]
  exact Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_left _ hf))

/-- The balanced branch with large central defect. The only hypotheses
on the marking are that it is an automorphism and that the marked groups
are pairwise inequivalent. -/
theorem large (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hn : Tail.minSize a ≤ n)
    (h : Tail.Size n d w (↑(n-d-w : ℕ))) (hb : Tail.Balanced n d w (↑(n-d-w : ℕ)))
    (hu : u ≤ w) (hbig : d ≤ 100*u)
    (hG : ∀ i, Nat.card (G i) = p^n)
    (hd : ∀ i, Nat.card (G i ⧸ frattini (G i)) = p^d)
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ E : ℕ, Tail.Rejected a Tail.budget n E ∧ Nat.card ι ≤ p^E := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · refine ⟨0,Tail.Rejected.abelian ?_,by simp⟩
    rw [Nat.cast_zero]
    positivity
  choose x hx hs using fun i => ShortLifts.exists_short (hG i) (hw i) (hd i)
  have hwn : w ≤ n := by exact_mod_cast h.w_le
  let t : ι → Fin (n+1) := fun i =>
    ⟨xSize p (commutator (G i)), by have := sizes (hw i); omega⟩
  obtain ⟨j,hj⟩ := max_fiber t (show Nat.card (Fin (n+1)) ≤ p by rw [Nat.card_fin]; omega)
  let I := {i // t i = t j}
  let _ : Nonempty I := ⟨⟨j,rfl⟩⟩
  obtain ⟨E,hr,he⟩ := large_at_x (b := (t j).val) (fun i : I => G i.val)
    (fun i => g i.val) hp hn h hb hu hbig (fun i => hG i.val) (fun i => hw i.val)
    (fun i => hC i.val) (fun i => x i.val) (fun i => hx i.val) (fun i => hs i.val)
    (fun i => congrArg Fin.val i.property) (fun i k e => Subtype.ext (hsep i.val k.val e))
  exact ⟨E,hr,hj.trans he⟩

#print axioms large
end Porc.CentralEncode
