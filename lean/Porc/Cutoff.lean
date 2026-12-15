import Porc.Extraction
import Porc.Truncation

/-! Pass from counts split by the defect of the marked eigenvalue to
coefficient tables. Only finite lists below a fixed cutoff are required. -/
noncomputable section
namespace Porc.Cutoff
open Filter SingleMark Finset

structure Family where
  ids : ℕ → ℕ → Finset ℕ
  rows : ℕ → ℕ → Row
  bound : ℕ → ℕ

namespace Family
variable (f : Family)

def Valid (js : List ℕ) : Prop :=
  ∀ K, ∀ᶠ p in onePrimes, (f.ids K p).card ≤ p^(f.bound K) ∧
    (∀ i ∈ f.ids K p, (f.rows p i).Parameters p (f.bound K) js) ∧
    (∀ R ≤ K, f.ids R p = (f.ids K p).filter (fun i => (f.rows p i).r ≤ R))

def tables (js : List ℕ) : Extraction.Tables where
  ids := f.ids
  row := fun _ => f.rows
  radius := fun R => let k := f.bound R + R + js.sum
                     k*(k+1) + 10*k + 4

def atMark (n p K m : ℕ) : ℚ :=
  ∑ i ∈ f.ids K p, direct (f.rows p i) p m (n+1-m)

def total (n p K : ℕ) : ℚ :=
  ∑ m ∈ range (n+2), f.atMark n p K m

def small (n p K : ℕ) : ℚ :=
  ∑ m ∈ range (n+2), ∑ i ∈ (f.ids K p).filter (fun i => 2*(m-(f.rows p i).δ) ≤ n),
    direct (f.rows p i) p m (n+1-m)

def mainPart (js : List ℕ) (n p J : ℕ) : ℚ :=
  ∑ i ∈ range (J+1), (f.tables js).contribute i (n+1-i) p

variable {f} {js : List ℕ}

theorem bounded (h : f.Valid js) : (f.tables js).Bounded js := by
  intro R
  let k := f.bound R + R + js.sum
  have hk : f.bound R ≤ k := by unfold k; omega
  have hr : R ≤ k := by unfold k; omega
  refine ⟨f.bound R,shapeBox k,?_⟩
  filter_upwards [h R] with p hp
  refine ⟨hp.1, ?_⟩
  intro i hi hρ
  change (f.rows p i).ρ ≤ R at hρ
  have ha := hp.2.1 i hi
  have h₁ := ha.t_le.trans hk
  have h₂ := ha.z_le.trans hk
  have h₃ := ha.h_le.trans hk
  have h₄ := ha.e_le.trans hk
  have h₅ := (Nat.sub_le R (f.rows p i).ρ).trans hr
  have h₆ := shape_mem (p := f.rows p i)
    ((Nat.le_add_right _ _).trans (hρ.trans hr)) h₁ h₂ h₃ h₄ h₅
  refine ⟨ha.integral, ⟨ha.scalar_le, ha.marks_le, h₆⟩, ?_⟩
  apply width_bound _ _ k h₁ h₂ h₃ h₄ h₅
  rw [markDegree,ha.marks_le.1]
  unfold k
  omega


theorem mark_identity (h : f.Valid js)
    (hmarked : ∀ n r, r < n+2 → ∀ᶠ p in onePrimes,
      GroupHistogram.marked n js r p = f.atMark n p (n+1) r) :
    (f.tables js).MarkIdentity js := by
  intro n r hr
  filter_upwards [hmarked n r hr, h (n+1), (eventually_ge_atTop 2).filter_mono onePrimes_le]
    with p hp hv hp2
  rw [hp, atMark, specialize hp2]
  apply sum_congr rfl
  intro R hR
  have h' : R ≤ n+1 := by simp only [mem_range] at hR; omega
  unfold Extraction.Tables.value
  simp only [tables, hv.2.2 R h', C_filter _ _ _ R R le_rfl]

theorem main_eq (h : f.Valid js) {J K : ℕ} (hK : J ≤ K) (n : ℕ) :
    ∀ᶠ p in onePrimes,
    f.mainPart js n p J =
      ∑ R ∈ range (J+1), ∑ b ∈ range (n+1-R+1), kernel p (n+1-R-b) b *
        C (f.ids K p) (f.rows p) p R ((p : ℚ)^b) ((p : ℚ)^(-D (n+1-R-b))) := by
  filter_upwards [h K] with p hp
  apply sum_congr rfl
  intro R hR
  have h' : R ≤ K := by simp only [mem_range] at hR; omega
  simp only [Extraction.Tables.contribute, Extraction.Tables.value, tables, hp.2.2 R h',
    C_filter _ _ _ R R le_rfl]

theorem approximation (h : f.Valid js) {J K a : ℕ} (ha : a ≤ 2) (hK : J ≤ K) (t : ℤ) :
    ∀ᶠ m : ℕ in atTop, ∃ L : ℚ, ∀ᶠ p in onePrimes,
      let n := J+3*m+a
      |f.total n p K - f.mainPart js n p J| + |f.small n p K| ≤
        L * (p : ℚ)^(Shift.H a m - t*m) := by
  filter_upwards [eventual_truncation (ι := ℕ) (f.bound K) J a ha js t,
    eventual_large_mark (ι := ℕ) (f.bound K) J a ha js t] with m ht hl
  let n := J+3*m+a
  let B : ℚ := ((n+2 : ℕ) : ℚ)^2
  refine ⟨4*B, ?_⟩
  filter_upwards [h K, main_eq h hK n, (eventually_ge_atTop 2).filter_mono onePrimes_le]
    with p hp he hp2
  let large := ∑ r ∈ range (n+2), ∑ i ∈ (f.ids K p).filter
    (fun i => n < 2*(r-(f.rows p i).δ)), direct (f.rows p i) p r (n+1-r)
  have ht' : |f.total n p K - f.mainPart js n p J| ≤ B * (p : ℚ)^(Shift.H a m - t*m) := by
    rw [he]
    exact ht p hp2 (f.ids K p) (f.rows p) hp.1 hp.2.1
  have hl' : |large - f.mainPart js n p J| ≤ 2*B * (p : ℚ)^(Shift.H a m - t*m) := by
    rw [he]
    exact hl p hp2 (f.ids K p) (f.rows p) hp.1 hp.2.1
  have hsum : f.total n p K = large + f.small n p K := by
    unfold total atMark large small
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    simpa only [not_lt] using
      (sum_filter_add_sum_filter_not (f.ids K p) (fun i => n < 2*(r-(f.rows p i).δ))
        (fun i => direct (f.rows p i) p r (n+1-r))).symm
  have hh := abs_sub_le (f.total n p K) (f.mainPart js n p J) large
  rw [abs_sub_comm (f.mainPart js n p J) large,
    show f.total n p K - large = f.small n p K by rw [hsum, add_sub_cancel_left]] at hh
  change |f.total n p K - f.mainPart js n p J| + |f.small n p K| ≤ _
  linarith only [ht', hl', hh]

/-- The part outside a fixed defect cutoff can be estimated before
expanding the Gaussian coefficients. -/
def Error (f : Family) (js : List ℕ) : Prop :=
  ∀ A : ℕ, ∃ L : ℕ, ∀ K ≥ L, ∃ c : ℤ, ∀ᶠ n : ℕ in atTop, ∀ᶠ p in onePrimes,
    |GroupHistogram.mixed n js p - f.total n p K| ≤
      (p : ℚ)^(Tail.cap A n + c*((n:ℤ)+1)) + |f.small n p K|

theorem estimate (h : f.Valid js) (ht : f.Error js) :
    (f.tables js).Estimate js := by
  intro J a ha t
  obtain ⟨L,hL⟩ := ht (J+1)
  let K := max L J
  obtain ⟨c,hc⟩ := hL K (le_max_left _ _)
  have hn : Tendsto (fun m : ℕ => J+3*m+a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have he := Truncation.eventual_cap (R := J) (A := J+1) (by omega) a c t
  filter_upwards [hn.eventually hc, he, approximation h ha (le_max_right L J) t]
    with m hem hcap happ
  obtain ⟨D,hD⟩ := happ
  refine ⟨1+D, ?_⟩
  filter_upwards [hem,hD,(eventually_ge_atTop 2).filter_mono onePrimes_le] with p hp hdp hp2
  let n := J+3*m+a
  have hq : (1 : ℚ) ≤ (p : ℚ) := (q_gt_one hp2).le
  have hc' : Tail.cap (J+1) n + c*((n:ℤ)+1) ≤ Shift.H a m - t*m := by
    simpa only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hcap
  have aux := zpow_le_zpow_right₀ hq hc'
  have tri := abs_sub_le (GroupHistogram.mixed n js p) (f.total n p K) (f.mainPart js n p J)
  change |GroupHistogram.mixed n js p - f.mainPart js n p J| ≤ _
  dsimp only at hdp
  linarith only [hp,hdp,tri,aux]

#print axioms bounded
#print axioms mark_identity
#print axioms approximation
#print axioms estimate
end Family
end Porc.Cutoff
