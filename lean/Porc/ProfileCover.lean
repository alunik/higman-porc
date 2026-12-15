import Porc.Profiles
import Porc.CentralEncode

/-! Count profiles before taking the two eventual limits. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Profiles
open Finset GroupHistogram Reconstruct Filter
open scoped Classical
variable {p n a K d w b u : ℕ}

abbrev Key := ℕ × ℕ × ℕ × ℕ
def valid (n : ℕ) (i : Key) :=
  i.1+i.2.1 ≤ n ∧ i.2.2.1 ≤ i.2.1 ∧ i.2.2.2 ≤ i.2.1

def keys (n : ℕ) : Finset Key :=
  let F := range (n+1)
  (F ×ˢ F ×ˢ F ×ˢ F).filter (valid n)

theorem keys_card (hp : n+1 < p) (hn : 2 ≤ n) : (keys n).card ≤ p^(n^2) := by
  refine (card_filter_le _ _).trans ?_
  simp only [card_product, card_range]
  rw [show (n+1)*((n+1)*((n+1)*(n+1))) = (n+1)^4 by ring]
  exact (Nat.pow_le_pow_left hp.le 4).trans (Nat.pow_le_pow_right (by omega)
    (show 4 ≤ n^2 from Nat.pow_le_pow_left hn 2))

def family (n p K : ℕ) (i : Key) : Finset (Object n p) :=
  (Excluded.missing n p K).filter fun o => Fits p i.1 i.2.1 i.2.2.1 i.2.2.2 (Carrier o)

variable [Fact p.Prime]
theorem covered (o : Object n p) (ho : o ∈ Excluded.missing n p K) :
    ∃ i ∈ keys n, o ∈ family n p K i := by
  obtain ⟨d,w,b,u,hd,hb,hu,h⟩ := profile (p := p) (n := n) (Carrier o) (Nat.card_fin _)
  refine ⟨(d,w,b,u), ?_, mem_filter.mpr ⟨ho,h⟩⟩
  simp only [keys,mem_filter,mem_product,mem_range,valid]
  omega

def SmallRange : Prop :=
  ∀ {p n a d w b u : ℕ} [Fact p.Prime], n+1 < p → Tail.minSize a ≤ n →
  Tail.Size n d w (↑(n-d-w : ℕ)) → Tail.Balanced n d w (↑(n-d-w : ℕ)) →
  u ≤ w → 100*u ≤ d → Tail.radius a Tail.budget ≤ (u:ℚ)+↑(n-d-w : ℕ) →
  ∀ S : Finset (Object n p), (∀ o ∈ S, Fits p d w b u (Carrier o)) → Outcome a n p S

theorem per_key (small : SmallRange) (hp : n+1 < p) (hn : Tail.minSize a ≤ n)
    (hK : Tail.bound a ≤ K) (i : Key) (hi : i ∈ keys n) : Outcome a n p (family n p K i) := by
  rcases i with ⟨d,w,b,u⟩
  obtain ⟨hd,hb,hu⟩ : d+w ≤ n ∧ b ≤ w ∧ u ≤ w := (mem_filter.mp hi).2
  let S := family n p K (d,w,b,u)
  have hf : ∀ o ∈ S, Fits p d w b u (Carrier o) := fun _ ho => (mem_filter.mp ho).2
  have h : Tail.Size n d w (↑(n-d-w : ℕ)) := by
    refine ⟨by positivity,by positivity,by positivity,?_⟩
    exact_mod_cast (show d + w + (n-d-w) = n by omega)
  by_cases ho : Tail.Balanced n d w (↑(n-d-w : ℕ))
  · by_cases hr : (u:ℚ)+↑(n-d-w : ℕ) ≤ Tail.radius a Tail.budget
    · exact near hn hK h ho hu hr S (filter_subset _ _) hf
    by_cases hg : d ≤ 100*u
    · exact CentralEncode.large (fun i : S => Carrier i.val) (fun i => mark i.val)
        hp hn h ho hu hg (fun _ => Nat.card_fin _)
        (fun i => (hf i.val i.property).1) (fun i => (hf i.val i.property).2.1)
        (fun i => (hf i.val i.property).2.2.2) (separate S)
    · exact small hp hn h ho hu (by omega) (le_of_not_ge hr) S hf
  · exact far hn hp h ho hb S hf

theorem tail_of_small (small : SmallRange) : Excluded.TailInput := by
  intro a
  refine ⟨Tail.bound a, ?_⟩
  intro K hK
  filter_upwards [eventually_ge_atTop (Tail.minSize a), eventually_ge_atTop 2] with n hn hn'
  have prime : ∀ᶠ p in onePrimes, Nat.Prime p :=
    eventually_iff.mpr ⟨1,one_pos,0,fun _ _ hp _ => hp⟩
  filter_upwards [prime, (eventually_gt_atTop (n+1)).filter_mono onePrimes_le] with p hp hnp
  let _ : Fact p.Prime := ⟨hp⟩
  apply Tail.card_of_cover hp.two_le (Tail.range_of_minSize hn).large
    (Excluded.missing n p K) (keys n) (family n p K) (keys_card hnp hn') covered
  intro i hi
  obtain ⟨E,he,hc⟩ := per_key small hnp hn hK i hi
  exact ⟨E,he,by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc⟩

#print axioms covered
#print axioms per_key
#print axioms tail_of_small
end Porc.Profiles
