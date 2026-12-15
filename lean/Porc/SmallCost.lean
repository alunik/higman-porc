import Porc.CentralCost
import Porc.CyclicRank

set_option autoImplicit false
namespace Porc.CentralCost
open PivotSelection Reconstruct
variable {p n a d w w' u d₀ : ℕ} [Fact p.Prime] {W G : Type*} [Group W] [Group G]
    [Finite W] {A : Fin d → MulAut W}
    {f : W →* G} {x : Fin d → G} {c : Fin d → Fin d → W}

variable {δ : ℚ}

theorem small (hn : Tail.minSize a ≤ n) (h : Tail.Size n d w δ)
    (hb : Tail.Balanced n d w δ) (hw : Nat.card W = p^w') (hu : u ≤ w')
    (hw' : w' ≤ w) (huw : w' ≤ 2*u)
    (hi : xSize p W + tSize p W + kSize p A = u)
    (hsmall : 100*u ≤ d) (hrad : Tail.radius a Tail.budget ≤ (u:ℚ)+δ) (h₀ : d₀ ≤ d) (hs : (d:ℚ)-δ ≤ d₀) :
    Tail.Rejected a Tail.budget n
      (↑(1 + (w*w+w*u.choose 2 + d*u*w') +
        (d+n*d+w*d+(slots p d₀ A + (w-w') * d.choose 2 + (w-w')*CyclicRank.pZero u)+n*d) : ℕ)) := by
  have hnq := (Tail.range_of_minSize hn).one
  have hc : Tail.Central n d w δ u d₀ (xSize p W) (tSize p W) (kSize p A) :=
    ⟨h,hb,hs,by exact_mod_cast h₀, by positivity, by positivity, by positivity,
      by exact_mod_cast hi,by exact_mod_cast (hu.trans hw')⟩
  have hk : kSize p A ≤ d := by omega
  have hd : (d:ℚ) + 1 ≤ n := by
    have : 1 ≤ w := by
      by_contra! he
      have hw0 : w = 0 := by omega
      have hh := hb.2.1
      rw [hw0,Nat.cast_zero] at hh
      linarith only [hb.1,hnq,(neg_le_abs _).trans hh]
    have : (1:ℚ) ≤ w := by exact_mod_cast this
    linarith only [this,h.total,h.δ0]
  apply Tail.Rejected.of_small (w' := w') (l := u) hc hnq (by exact_mod_cast hsmall)
    hrad (by positivity) (by exact_mod_cast hw') (by exact_mod_cast huw) (by positivity) le_rfl
  simp only [CyclicRank.pZero, Nat.cast_add, Nat.cast_mul, slots_cast hw h₀ hk,
    Nat.cast_choose_two, Nat.cast_sub hw', Nat.cast_one, Tail.wordSlots, Tail.pairs, Tail.pZero]
  linarith only [hd, mul_le_mul_of_nonneg_right h.d_le (show (0:ℚ) ≤ n by positivity)]

#print axioms small
end Porc.CentralCost
