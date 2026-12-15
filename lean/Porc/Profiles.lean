import Porc.SimsEncode
import Porc.FrameEncode

/-! Four exponents suffice for the partition underlying the tail estimate.
The parameters are attached to actual representatives of marked groups. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Profiles
open Finset GroupHistogram Reconstruct Filter
open scoped Classical

variable {p n a K d w b u : ℕ}
def Carrier (_o : Object n p) := Fin (p^n)
instance (o : Object n p) : Group (Carrier o) := o.out.val.2
instance (o : Object n p) : Finite (Carrier o) := inferInstanceAs (Finite (Fin (p^n)))
def mark (o : Object n p) : MulAut (Carrier o) := automorphism o.out

def Fits (p d w b u : ℕ) (G : Type) [Group G] : Prop :=
  Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (commutator G) = p^w ∧
  Nat.card (relativeFrattini p (commutator G)) = p^(w-b) ∧
  Nat.card (Defect.centralDerived p G) = p^(w-u)

theorem separate (S : Finset (Object n p)) (i j : S)
    (he : ∃ e : Carrier i.val ≃* Carrier j.val, ∀ t, e (mark i.val t) = mark j.val (e t)) : i = j := by
  obtain ⟨e,h⟩ := he
  exact Subtype.ext (Endpoint.obj_eq_of_label (G := Carrier i.val) (g := mark i.val)
    ⟨MulEquiv.refl _, fun _ => rfl⟩ ⟨e,h⟩)

variable [Fact p.Prime]
theorem profile (G : Type) [Group G] [Finite G] (hn : Nat.card G = p^n) :
    ∃ d w b u : ℕ, d+w ≤ n ∧ b ≤ w ∧ u ≤ w ∧ Fits p d w b u G := by
  have hp := (Fact.out : p.Prime)
  have sub (H : Subgroup G) : ∃ t ≤ n, Nat.card H = p^t :=
    (Nat.dvd_prime_pow hp).mp (hn ▸ H.card_subgroup_dvd_card)
  obtain ⟨j,hj,hf⟩ := sub (frattini G)
  obtain ⟨w,_,hw⟩ := sub (commutator G)
  obtain ⟨c,_,hc⟩ := sub (Defect.centralDerived p G)
  obtain ⟨l,_,hl⟩ := sub (relativeFrattini p (commutator G))
  have le {H K : Subgroup G} {r s : ℕ} (hr : Nat.card H = p^r)
      (hs : Nat.card K = p^s) (h : H ≤ K) : r ≤ s := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    rw [← hr, ← hs]
    exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)
  have h₁ := le hw hf (Defect.derived_le_frattini (IsPGroup.of_card hn))
  have h₂ := le hl hw (relativeFrattini_le _ _)
  have h₃ := le hc hw (fun _ h => (Defect.mem_centralDerived.mp h).1)
  have hq : Nat.card (G ⧸ frattini G) = p^(n-j) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(frattini G)))
    rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, hn, hf, ← pow_add,
      Nat.sub_add_cancel hj]
  exact ⟨n-j,w,w-l,w-c,by omega,by omega,by omega,hq,hw,by rwa [Nat.sub_sub_self h₂],
    by rwa [Nat.sub_sub_self h₃]⟩

abbrev Outcome (a n p : ℕ) (S : Finset (Object n p)) :=
  ∃ E : ℕ, Tail.Rejected a Tail.budget n E ∧ Nat.card S ≤ p^E

theorem far (hn : Tail.minSize a ≤ n) (hp : n+1 < p) (h : Tail.Size n d w (↑(n-d-w : ℕ)))
    (ho : ¬ Tail.Balanced n d w (↑(n-d-w : ℕ))) (hb : b ≤ w)
    (S : Finset (Object n p)) (hf : ∀ o ∈ S, Fits p d w b u (Carrier o)) :
    Outcome a n p S :=
  SimsEncode.rejected (fun i : S => Carrier i.val) (fun i => mark i.val) hp
    (Tail.range_of_minSize hn).large h ho hb (fun _ => Nat.card_fin _)
    (fun i => (hf i.val i.property).1) (fun i => (hf i.val i.property).2.1)
    (fun i => (hf i.val i.property).2.2.1) (separate S)

theorem near (hn : Tail.minSize a ≤ n) (hK : Tail.bound a ≤ K)
    (h : Tail.Size n d w (↑(n-d-w : ℕ))) (hb : Tail.Balanced n d w (↑(n-d-w : ℕ)))
    (hu : u ≤ w) (hr : (u:ℚ) + ↑(n-d-w : ℕ) ≤ Tail.radius a Tail.budget)
    (S : Finset (Object n p)) (hS : S ⊆ Excluded.missing n p K)
    (hf : ∀ o ∈ S, Fits p d w b u (Carrier o)) : Outcome a n p S := by
  have hc : (n:ℚ) - d - Tail.radius a Tail.budget ≤ (↑(w-u : ℕ) : ℚ) := by
    rw [Nat.cast_sub hu]
    linarith only [h.total,hr]
  obtain ⟨E,he,⟨e⟩⟩ := FrameEncode.encode hn hK h hb hc S hS
    (fun o ho => ⟨(hf o ho).1,(hf o ho).2.2.2⟩)
  refine ⟨E,he,?_⟩
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective e e.injective

#print axioms profile
#print axioms far
#print axioms near
end Porc.Profiles
