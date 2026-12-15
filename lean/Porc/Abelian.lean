import Porc.Admissible

/-!
Counting homomorphisms from a fixed finitely generated abelian group into
the units of a prime field. A free generator has `p - 1` possible images.
A cyclic summand of order `d` has exactly `d` choices when `p ≡ 1 [MOD d]`.
-/

set_option autoImplicit false

namespace Porc

open scoped DirectSum
open Filter

namespace Abelian

private def prodHomEquiv (A B H : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] : (A × B →+ H) ≃ (A →+ H) × (B →+ H) where
  toFun f := (f.comp (AddMonoidHom.inl A B), f.comp (AddMonoidHom.inr A B))
  invFun g := g.1.coprod g.2
  left_inv f := AddMonoidHom.coprod_unique f
  right_inv := by rintro ⟨f, g⟩; simp

private theorem cyclic_card (H : Type) [AddCommGroup H] [IsAddCyclic H] [Finite H] (d : ℕ) :
    Nat.card (ZMod d →+ H) = (Nat.card H).gcd d := by
  let e : (nsmulAddMonoidHom d : H →+ H).ker ≃ {f : ℤ →+ H // f d = 0} :=
    (zmultiplesHom H).subtypeEquiv (by
      intro x
      change d • x = 0 ↔ (d : ℤ) • x = 0
      rw [natCast_zsmul])
  rw [← Nat.card_congr (e.trans (ZMod.lift d)), IsAddCyclic.card_nsmulAddMonoidHom_ker]

private theorem hom_card {G : Type} [AddCommGroup G] {n : ℕ} {ι : Type} [Fintype ι]
    (d : ι → ℕ) (e : G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (d i))
    (H : Type) [AddCommGroup H] [IsAddCyclic H] [Finite H] :
    Nat.card (G →+ H) = Nat.card H ^ n * ∏ i, (Nat.card H).gcd (d i) := by
  classical
  let eg : (G →+ H) ≃ (((Fin n →₀ ℤ) × ⨁ i, ZMod (d i)) →+ H) :=
    e.addMonoidHomCongrLeftEquiv
  let ef : ((Fin n →₀ ℤ) →+ H) ≃ (Fin n → (ℤ →+ H)) := Finsupp.liftAddHom.symm.toEquiv
  let ed : ((⨁ i, ZMod (d i)) →+ H) ≃ (∀ i, ZMod (d i) →+ H) :=
    DFinsupp.liftAddHom.symm.toEquiv
  rw [Nat.card_congr eg, Nat.card_congr (prodHomEquiv _ _ H), Nat.card_prod,
    Nat.card_congr ef, Nat.card_congr ed, Nat.card_fun, Nat.card_fin,
    ← Nat.card_congr (zmultiplesHom H), Nat.card_pi]
  simp_rw [cyclic_card]

end Abelian

/-- The number of homomorphisms into the multiplicative group of the prime field
agrees with a polynomial on a progression through one. -/
theorem hom_admissible (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    Admissible (fun p => (Nat.card (G →+ Additive (ZMod p)ˣ) : ℚ)) := by
  classical
  have : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, hι, q, hq, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let d : ι → ℕ := fun i => q i ^ k i
  let M := ∏ i, d i
  have hM : 0 < M := Finset.prod_pos fun i _ => pow_pos (hq i).pos _
  apply (((Admissible.arg.sub (Admissible.const 1)).pow n).mul (Admissible.const M)).congr
  apply eventually_iff.mpr
  refine ⟨M, hM, 0, ?_⟩
  intro p _ hp hm
  have : Fact p.Prime := ⟨hp⟩
  have hu : Nat.card (Additive (ZMod p)ˣ) = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_additive, ZMod.card_units]
  have hg : (∏ i, (p - 1).gcd (d i)) = M := by
    apply Finset.prod_congr rfl
    intro i hi
    exact Nat.gcd_eq_right ((Finset.dvd_prod_of_mem d hi).trans hm.symm.dvd')
  change ((p : ℚ) - 1) ^ n * (M : ℚ) = (Nat.card (G →+ Additive (ZMod p)ˣ) : ℚ)
  rw [Abelian.hom_card d e (Additive (ZMod p)ˣ), hu, hg, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hp.one_le, Nat.cast_one]

#print axioms hom_admissible

end Porc
