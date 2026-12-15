import Porc.PivotSelection
import Porc.Defect

/-! The index of the fixed central p-torsion is precisely the sum of
the three savings parameters in the conditional commutator count. -/
set_option autoImplicit false
namespace Porc.CentralCost
open PivotSelection Reconstruct
variable {p n a d w u d₀ : ℕ} [Fact p.Prime] {W G : Type*} [Group W] [Group G]
    [Finite W] {A : Fin d → MulAut W}
    {f : W →* G} {x : Fin d → G} {c : Fin d → Fin d → W}

theorem index (hw : Nat.card W = p^w) (hu : u ≤ w)
    (hC : Nat.card (Defect.centralDerived p G) = p^(w-u))
    (h : ActionData f x A c) (hf : f.range = commutator G)
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    xSize p W + tSize p W + kSize p A = u := by
  let F : {v : W // v ^ p = 1 ∧ f v ∈ Subgroup.center G} → Defect.centralDerived p G :=
    fun v => ⟨f v.val, Defect.mem_centralDerived.mpr
      ⟨hf ▸ (show f v.val ∈ f.range from ⟨v.val,rfl⟩), v.property.2,
        by rw [← map_pow, v.property.1, map_one]⟩⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ he => Subtype.ext (h.inj (congrArg Subtype.val he)), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨hw',hz',hp⟩ := Defect.mem_centralDerived.mp hz
    rw [← hf] at hw'
    obtain ⟨v,rfl⟩ := hw'
    exact ⟨⟨v, h.inj (by rw [map_pow,hp,map_one]), hz'⟩, rfl⟩
  have he := index_exponent hw h hx
  rw [Nat.card_congr (Equiv.ofBijective F hb), hw, hC, ← pow_add] at he
  have := Nat.pow_right_injective (Fact.out : p.Prime).one_lt he
  omega

variable {δ : ℚ}

theorem large (hn : Tail.minSize a ≤ n) (h : Tail.Size n d w δ)
    (hb : Tail.Balanced n d w δ) (hw : Nat.card W = p^w) (hu : u ≤ w)
    (hi : xSize p W + tSize p W + kSize p A = u)
    (hbig : d ≤ 100*u) (h₀ : d₀ ≤ d) (hs : (d:ℚ)-δ ≤ d₀) :
    Tail.Rejected a Tail.budget n
      (↑(1 + (w*w+w*(xSize p W).choose 2 + d*(w.choose 2 - (w-u).choose 2)) +
        (d+n*d+w*d+slots p d₀ A+n*d) : ℕ)) := by
  have hnq := (Tail.range_of_minSize hn).one
  have hc : Tail.Central n d w δ u d₀ (xSize p W) (tSize p W) (kSize p A) :=
    ⟨h,hb,hs,by exact_mod_cast h₀, by positivity, by positivity, by positivity,
      by exact_mod_cast hi,by exact_mod_cast hu⟩
  have hw' : w ≤ d := by
    have : (w:ℚ) ≤ d := by linarith only [h.d0, (le_abs_self _).trans hb.2.1]
    exact_mod_cast this
  have hk : kSize p A ≤ d := by omega
  have hd : (d:ℚ) + 1 ≤ n := by
    have : 1 ≤ w := by
      by_contra! he
      have hd' : d = 0 := by omega
      rw [hd', Nat.cast_zero] at hb
      linarith only [hb.1,hnq]
    have : (1:ℚ) ≤ w := by exact_mod_cast this
    linarith only [this,h.total,h.δ0]
  apply Tail.Rejected.of_large hc hnq (by exact_mod_cast hbig)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (Nat.choose_le_choose 2 (Nat.sub_le w u))]
  simp only [Nat.cast_add, Nat.cast_mul, slots_cast hw h₀ hk, Nat.cast_choose_two,
    Nat.cast_sub hu,Tail.wordSlots,Tail.pairs]
  linarith only [hd, mul_le_mul_of_nonneg_right h.d_le (show (0:ℚ) ≤ n by positivity)]

#print axioms index
#print axioms large
end Porc.CentralCost
