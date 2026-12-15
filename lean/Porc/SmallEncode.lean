import Porc.SmallLaws
import Porc.SmallFixed
import Porc.CentralEncode
import Porc.KeepCenter
import Porc.SpanLifts
import Porc.SmallCost

/-!
DirectTail §5.2. In the small central defect range the length of the
retained derived group may vary. First take a largest fiber of that
length. Then fix the inner law and the actions modulo the central cut.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.SmallEncode
open Defect PivotSelection
open scoped Classical commutatorElement

variable {p n d w u v a : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

private def Cut (p w v : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (Y : Subgroup G) (_ : Y.Normal), Nat.card Y = p^(w-v) ∧ Y ≤ centralDerived p G ∧
    centralDerived p (G ⧸ Y) = (centralDerived p G).map (QuotientGroup.mk' Y)

private theorem choose_cut {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hw : Nat.card (commutator G) = p^w)
    (hC : Nat.card (centralDerived p G) = p^(w-u)) (hu : u ≤ w) (hwn : w ≤ n) :
    ∃ j : Fin (n+1), u ≤ j.val ∧ j.val ≤ w ∧ j.val ≤ 2*u ∧ Cut p w j.val G := by
  have hc : Nat.card (commutator G) = p^u * Nat.card (centralDerived p G) := by
    rw [hw,hC,← pow_add,Nat.add_sub_of_le hu]
  obtain ⟨Y,hN,y,t,hy,_,he,hy',ht,hpres,hsum,ht',_,_⟩ := KeepCenter.keep_sizes hG hw hc
  have hut : u ≤ t := by
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← ht,hpres]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  refine ⟨⟨t,by omega⟩,hut,show t ≤ w by omega,ht',Y,hN,?_,hy,he⟩
  change Nat.card Y = p^(w-t)
  rwa [show w-t = y by omega]

private theorem enough_letters (hn : Tail.minSize a ≤ n)
    (hb : Tail.Balanced n d w (↑(n-d-w : ℕ))) : w < d-1 := by
  have hn₀ : 20 ≤ n := by
    apply le_trans _ hn
    unfold Tail.minSize
    omega
  have hn' : (20 : ℚ) ≤ n := by exact_mod_cast hn₀
  have h' : (w : ℚ) + 1 < d := by
    linarith only [hn',hb.1,(le_abs_self _).trans hb.2.1]
  have : w+1 < d := by exact_mod_cast h'
  omega

private theorem short_count (n d w : ℕ) :
    (d : ℚ) - ↑(n-d-w : ℕ) ≤ ↑(d-(n-d-w) : ℕ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show d ≤ d-(n-d-w) + (n-d-w) by omega)


set_option maxHeartbeats 900000 in
private theorem at_length [Nonempty ι] (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hn : Tail.minSize a ≤ n)
    (h : Tail.Size n d w (↑(n-d-w : ℕ))) (hb : Tail.Balanced n d w (↑(n-d-w : ℕ)))
    (huv : u ≤ v) (hvw : v ≤ w) (hvu : v ≤ 2*u)
    (hsmall : 100*u ≤ d) (hrad : Tail.radius a Tail.budget ≤ (u : ℚ) + ↑(n-d-w : ℕ))
    (hG : ∀ i, Nat.card (G i) = p^n)
    (hd : ∀ i, Nat.card (G i ⧸ frattini (G i)) = p^d)
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (hcut : ∀ i, Cut p w v (G i))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ E : ℕ, Tail.Rejected a Tail.budget n E ∧ p * Nat.card ι ≤ p^E := by
  unfold Cut at hcut
  choose Y hYN hY hle hQ using hcut
  let _ : ∀ i, (Y i).Normal := hYN
  choose x hx hs hspan using fun i =>
    SpanLifts.exists_short_span (hG i) (hw i) (hd i) (enough_letters hn hb)
  obtain ⟨M,hM,he⟩ := SmallLaws.laws G x Y (fun i => IsPGroup.of_card (hG i))
    hw hC hY hle huv hvw
  let f := Set.rangeFactorization M
  obtain ⟨j,hj⟩ := CentralEncode.max_fiber f hM
  let I := {i // f i = f j}
  let _ : Nonempty I := ⟨⟨j,rfl⟩⟩
  have equal (r s : I) : M s.val = M r.val :=
    congrArg Subtype.val (s.property.trans r.property.symm)
  let _ : ∀ i : I, (Y i.val).Normal := fun i => hYN i.val
  obtain ⟨Q,hq,hfin,A,hA,hi,hcount⟩ :=
    SmallFixed.bound (fun i : I => G i.val) (fun i => g i.val)
      (fun i => x i.val) (fun i => Y i.val) hp (Nat.sub_le d (n-d-w))
      (fun i => hG i.val) (fun i => hw i.val) (fun i => hC i.val) (fun i => hY i.val)
      (fun i => hle i.val) huv hvw (fun i => hQ i.val) (fun i => hx i.val)
      (fun i => hs i.val) (fun i => hspan i.val) (fun r s => he r.val s.val (equal r s))
      (fun r s e => Subtype.ext (hsep r.val s.val e))
  have hc := CentralCost.small hn h hb hA huv hvw hvu hi hsmall hrad
    (Nat.sub_le d (n-d-w)) (short_count n d w)
  refine ⟨_,hc,?_⟩
  rw [pow_add,pow_add p 1,pow_one,mul_assoc]
  exact Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_left _ hcount))

/-- Balanced, small central defect, but too much remaining length for
the final marked-group estimate. The kernel length and subgroup law are
both selected separately for each group. -/
theorem small (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (hp : n+1 < p) (hn : Tail.minSize a ≤ n)
    (h : Tail.Size n d w (↑(n-d-w : ℕ))) (hb : Tail.Balanced n d w (↑(n-d-w : ℕ)))
    (hu : u ≤ w) (hsmall : 100*u ≤ d)
    (hrad : Tail.radius a Tail.budget ≤ (u:ℚ)+↑(n-d-w : ℕ))
    (hG : ∀ i, Nat.card (G i) = p^n)
    (hd : ∀ i, Nat.card (G i ⧸ frattini (G i)) = p^d)
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ E : ℕ, Tail.Rejected a Tail.budget n E ∧ Nat.card ι ≤ p^E := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨0,Tail.Rejected.abelian (by rw [Nat.cast_zero]; positivity), by simp⟩
  have hwn : w ≤ n := by exact_mod_cast h.w_le
  choose t hlo hhi htu hcut using fun i => choose_cut (IsPGroup.of_card (hG i))
    (hw i) (hC i) hu hwn
  obtain ⟨j,hj⟩ := CentralEncode.max_fiber t (show Nat.card (Fin (n+1)) ≤ p by
    rw [Nat.card_fin]; exact hp.le)
  let I := {i // t i = t j}
  let _ : Nonempty I := ⟨⟨j,rfl⟩⟩
  have hs (i : I) : Cut p w (t j).val (G i.val) := by
    exact (congrArg (fun z : Fin (n+1) => Cut p w z.val (G i.val)) i.property).mp (hcut i.val)
  obtain ⟨E,hr,he⟩ := at_length (fun i : I => G i.val) (fun i => g i.val)
    hp hn h hb (hlo j) (hhi j) (htu j) hsmall hrad (fun i => hG i.val)
    (fun i => hd i.val) (fun i => hw i.val) (fun i => hC i.val) hs
    (fun r s e => Subtype.ext (hsep r.val s.val e))
  exact ⟨E,hr,hj.trans he⟩

end Porc.SmallEncode
#print axioms Porc.SmallEncode.small
