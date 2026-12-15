import Porc.Admissible

/-! The final implication uses only the distinction between zero and a
positive number of roots. No common modulus for all sizes is required. -/
set_option autoImplicit false
noncomputable section
namespace Porc
open Filter Polynomial OMA.S_higman_porc_conjecture

def rootCount (p : ℕ) : ℚ := Nat.card {z : ZMod p // z ^ 3 = 2}

theorem rootCount_ne_zero {p : ℕ} (hp : p.Prime) :
    rootCount p ≠ 0 ↔ ∃ z : ZMod p, z ^ 3 = 2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  unfold rootCount
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
  simp [nonempty_subtype]
  exact fun _ _ => inferInstance

theorem oscillation {f : ℕ → ℚ}
    (zeros : ∀ M : ℕ, 0 < M → ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ p ≡ 1 [MOD M] ∧ f p = 0)
    (others : ∀ M : ℕ, 0 < M → ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ p ≡ 1 [MOD M] ∧ f p ≠ 0) :
    ¬ Admissible f := by
  rintro ⟨P,Q,hQ,hf⟩
  obtain ⟨M,hM,B,he⟩ := eventually_iff.mp (hf.and (ev_nonzero hQ))
  have hP : P = 0 := by
    apply Higman.eq_of_unbounded_eval
    intro N
    obtain ⟨p,hp,pp,hmod,hz⟩ := zeros M hM (max B N)
    obtain ⟨hb,hn⟩ := max_le_iff.mp hp
    obtain ⟨hval,hq⟩ := he p hb pp hmod
    refine ⟨p,hn,?_⟩
    rw [eval_zero]
    exact (div_eq_zero_iff.mp (hval.symm.trans hz)).resolve_right hq
  obtain ⟨p,hp,pp,hmod,hz⟩ := others M hM B
  apply hz
  simpa [hP] using (he p hp pp hmod).1

theorem PolynomialOnResidues.admissible {n : ℕ} (h : PolynomialOnResidues n) :
    Admissible (counts n) := by
  obtain ⟨M,hM,F,hF⟩ := h
  apply (Admissible.poly (F ⟨1 % M, Nat.mod_lt _ hM⟩)).congr
  apply eventually_iff.mpr
  refine ⟨M,hM,0,?_⟩
  intro p _ pp hp
  have he : (⟨p % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨1 % M, Nat.mod_lt _ hM⟩ := Fin.ext hp
  simpa only [he] using (hF p pp).symm

theorem failure_iff_finite :
    EventualFailure ↔ {n | Admissible (counts n)}.Finite := by
  constructor
  · rintro ⟨n₀,h⟩
    refine (Set.finite_Iio n₀).subset ?_
    intro n hn
    change n < n₀
    by_contra! hge
    obtain ⟨P,Q,hQ,he⟩ := hn
    obtain ⟨M,hM,B,hval⟩ := eventually_iff.mp he
    obtain ⟨p,hp,pp,hm,_,hne⟩ := h n hge M hM P Q hQ B
    exact hne (hval p hp pp hm)
  · intro h
    obtain ⟨b,hb⟩ := h.bddAbove
    refine ⟨b+1,?_⟩
    intro n hn M hM P Q hQ B
    by_contra! hf
    apply (Nat.not_le_of_gt hn) (hb (show Admissible (counts n) from ?_))
    refine ⟨P,Q,hQ,?_⟩
    filter_upwards [ev_nonzero hQ, show ∀ᶠ (p : ℕ) in onePrimes,
        B ≤ p ∧ Nat.Prime p ∧ p ≡ 1 [MOD M] from
        eventually_iff.mpr ⟨M,hM,B,fun _ h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩⟩] with p hq hp
    exact hf p hp.1 hp.2.1 hp.2.2 hq

theorem EventualFailure.finite (h : EventualFailure) :
    {n | PolynomialOnResidues n}.Finite :=
  (failure_iff_finite.mp h).subset (fun _ hn => PolynomialOnResidues.admissible hn)

theorem EventualFailure.disproof (h : EventualFailure) : ¬ Conjecture := by
  intro hall
  exact Set.infinite_univ (h.finite.subset (show Set.univ ⊆ {n | PolynomialOnResidues n}
    from fun n _ => hall n))

theorem recover_rootCount {a f : ℕ → ℚ} (ha : Admissible a) (hf : Admissible f)
    (h : ∀ᶠ p in onePrimes, a p ≠ 0 ∧ f p = a p * rootCount p) : Admissible rootCount := by
  apply (hf.div ha).congr
  filter_upwards [h] with p hp
  exact (div_eq_iff hp.1).mpr (hp.2.trans (mul_comm _ _))

#print axioms oscillation
#print axioms failure_iff_finite
#print axioms EventualFailure.disproof
end Porc
