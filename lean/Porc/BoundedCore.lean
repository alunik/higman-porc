import Porc.TopBound

/-!
The common bounded-core estimate for exact central kernels.
-/

set_option autoImplicit false

namespace Porc.Top.CoreBound

open Subgroup
open scoped commutatorElement

variable {G L : Type*} [Group G] [Group L] [Finite G] {p : ℕ} [Fact p.Prime]
variable (g : MulAut G) {π : L →* G} {n r : ℕ}

/-- Central p-torsion in the ambient group. -/
def pCenter (p : ℕ) (L : Type*) [Group L] : Subgroup L where
  carrier := {x | x ∈ center L ∧ x ^ p = 1}
  one_mem' := ⟨(center L).one_mem, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx, hp⟩ ⟨hy,hq⟩
    have hc : Commute x y := mem_center_iff.mp hy _
    exact ⟨(center L).mul_mem hx hy, by rw [hc.mul_pow, hp, hq, one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx,hp⟩
    exact ⟨(center L).inv_mem hx, by rw [inv_pow, hp, inv_one]⟩

private theorem stable_fixed (hp : 2 < p) (N : Subgroup G) (hn : N.map g.toMonoidHom = N)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ N) (hw : ∀ x : G, x ^ p ∈ N) :
    (fixedPart g hp N hc hw).map g.toMonoidHom = fixedPart g hp N hc hw := by
  apply eq_of_le_of_card_ge _ (card_map_of_injective (f := g.toMonoidHom) g.injective).ge
  rintro _ ⟨x, hx, rfl⟩
  change g x ∈ fixedPart g hp N hc hw
  refine ⟨mem_centralizer_iff.mpr ?_, by rw [← map_pow, hx.2.1, map_one], ?_⟩
  · intro y hy
    change y ∈ N at hy
    rw [← hn] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    change g z * g x = g x * g z
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hx.1 z hz]
  · have h : (g ^ (p - 1)) (g x) = g ((g ^ (p - 1)) x) :=
      congrArg (fun b : MulAut G => b x) ((Commute.refl g).pow_left (p - 1)).eq
    rw [h, hx.2.2]

omit [Finite G] in
theorem derived_le_D (p : ℕ) (u : MulAut L) (T : Subgroup L) : ⁅T,T⁆ ≤ D p u := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply (mem_D p u).mpr
  intro a
  simpa only [mul_inv_rev, mul_assoc, commutatorElement_def] using comm_mem_K p u a x y

/-- For an exact central kernel containing all product weights, the index
bound is independent of the size of the kernel and of the number of weights. -/
theorem bounded_fixed_center (hG : Nat.card G = p ^ n) (hp : 2 < p)
    (u : MulAut L) (hπ : Function.Surjective π) (he : ∀ x, π (u x) = g (π x))
    (s Ω : Finset (ZMod p)ˣ) (hom : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ Ω)
    (hk : π.ker = ⨆ a ∈ Ω, C p u a) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p ^ r) (hn : N.map g.toMonoidHom = N)
    (hcover : ∀ x, (∀ a ∈ s, x ∈ K p g a) → x ∈ N) :
    ∃ V : Subgroup G, V.index ≤ p ^ (2*r*(r+1)^2) ∧
      ∀ x ∈ V, x ∈ center G ∧ x ^ p = 1 ∧ (g ^ (p-1)) x = x := by
  have hD : D p g ≤ N := fun x hx => hcover x fun a _ => D_le_K p g a hx
  have hw (x : G) : x ^ p ∈ N := hcover _ fun a _ => pow_mem_K p g a x
  have hc (x y : G) : ⁅x,y⁆ ∈ N := hD
    (derived_le_D p g ⊤ (Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)))
  have hf (x : G) : (g ^ (p-1)) x * x⁻¹ ∈ N := by
    apply hD
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (D p g) ((g ^ (p-1)) x * x⁻¹) = 1
    rw [map_mul, map_inv, pow_sub_one_mod_D, mul_inv_cancel]
  have hpc : π.ker ≤ pCenter p L := by
    rw [hk]
    refine iSup_le fun a => iSup_le fun _ => ?_
    intro x hx
    have hz := (mem_Z p u a).mp (C_le_Z p u a hx)
    exact ⟨hz.1, hz.2.1⟩
  have hker : π.ker ≤ center L := fun _ hx => (hpc hx).1
  apply exists_large_fixed_center g hG hp N hN hc hw hf hπ hker
  let S := fixedPart g hp N hc hw
  let T := S.comap π
  let v : MulAut S := (g.subgroupMap S).trans (MulEquiv.subgroupCongr (stable_fixed g hp N hn hc hw))
  let M := N.comap S.subtype

  have hM (x : S) (hx : ∀ a ∈ s, x ∈ K p v a) : x ∈ M := by
    apply hcover x.val
    intro a ha
    exact map_K_le p a (g := v) (g' := g) (f := S.subtype) (fun _ => rfl) ⟨x, hx a ha, rfl⟩
  have hMz : M ≤ center S := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_centralizer_iff.mp y.property.1 x.val hx).symm
  have hMc (x y : S) : ⁅x,y⁆ ∈ M := by
    rw [show M = N.comap S.subtype from rfl, mem_comap, map_commutatorElement]
    exact hc _ _
  have hMp (x : S) : x ^ p = 1 := Subtype.ext x.property.2.1
  let W := ⨆ a ∈ Ω, Z p v a
  have hB : ⁅T,T⁆ ≤ (W.map S.subtype).comap π := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    let X : S := ⟨π x, hx⟩
    let Y : S := ⟨π y, hy⟩
    rw [mem_comap, map_commutatorElement]
    exact ⟨⁅X,Y⁆, comm_weights v s Ω M hM hMz hMc hMp hom X Y, map_commutatorElement S.subtype X Y⟩

  have he' (m : ℕ) (x : L) : π ((u ^ m) x) = (g ^ m) (π x) := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' g]
      change π (u ((u ^ m) x)) = g ((g ^ m) (π x))
      rw [he, ih]
  have ht (x : L) (hx : x ∈ T) : π ((u ^ (p-1)) x) = π x :=
    (he' _ _).trans ((show π x ∈ S from hx).2.2)
  have hk' (a : (ZMod p)ˣ) (ha : a ∈ Ω) : C p u a ≤ π.ker := by
    rw [hk]
    exact le_iSup₂_of_le a ha le_rfl
  change ∀ z ∈ ⁅T,T⁆, z ∈ center L → π z = 1
  intro z hz hz'
  exact kill_span g u he S v (fun _ => rfl) Ω hk' hz'
    (lifted_derived_pow hp hker (fun _ h => (hpc h).2) S N hc
      (fun _ h => h.1) (fun _ h => h.2.1) z hz)
    (lifted_derived_fixed hker _ T ht z hz) (derived_le_D p u T hz) (hB hz)

/-- The codimension bound (A) and the resulting bound on the whole reduced group. -/
theorem bounded_core (hG : Nat.card G = p ^ n) (hp : 2 < p)
    (u : MulAut L) (hπ : Function.Surjective π) (he : ∀ x, π (u x) = g (π x))
    (s Ω : Finset (ZMod p)ˣ) (hom : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ Ω)
    (hk : π.ker = ⨆ a ∈ Ω, C p u a) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p ^ r) (hn : N.map g.toMonoidHom = N)
    (hcover : ∀ x, (∀ a ∈ s, x ∈ K p g a) → x ∈ N)
    (R : CentralSplit p g s) :
    (N ⊔ ⨆ a ∈ s, Z p g a).index ≤ p ^ (2*r*(r+1)^2) ∧
    (⨅ a ∈ s, K p R.coreAut a).index ≤ p ^ (2*r*(r+1)^2) ∧
    Nat.card R.core ≤ p ^ (r + 2*r*(r+1)^2) := by
  obtain ⟨V, hi, hv⟩ := bounded_fixed_center g hG hp u hπ he s Ω hom hk N hN hn hcover
  let M := ⨅ a ∈ s, K p R.coreAut a
  have hm : V ≤ M.comap R.toCore := by
    intro x hx
    obtain ⟨hz, hp', hf⟩ := hv x hx
    rw [mem_comap, show M = ⨅ a ∈ s, K p R.coreAut a from rfl]
    simp only [mem_iInf]
    exact fun a ha => R.fixed_top_killed a ha hz hp' hf
  have hN' : M.map R.core.subtype ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    apply hcover
    intro a ha
    change x ∈ ⨅ a ∈ s, K p R.coreAut a at hx
    simp only [mem_iInf] at hx
    exact map_K_le p a (g := R.coreAut) (g' := g) (f := R.core.subtype)
      (fun _ => rfl) ⟨x, hx a ha, rfl⟩

  have hm' : M.index ≤ p ^ (2*r*(r+1)^2) := by
    rw [← index_comap_of_surjective M R.toCore_surjective]
    exact (index_antitone hm).trans hi
  refine ⟨?_, hm', ?_⟩
  · apply le_trans _ hi
    apply index_antitone
    intro x hx
    have h1 : (R.toCore x).val ∈ N := hN' ⟨R.toCore x, hm hx, rfl⟩
    have h2 : R.projection x ∈ ⨆ a ∈ s, Z p g a := R.image _
    simpa only [R.toCore_apply, inv_mul_cancel_right] using Subgroup.mul_mem_sup h1 h2
  · have hc : Nat.card M ≤ p ^ r := by
      rw [← hN, ← card_map_of_injective (K := M) R.core.subtype_injective]
      exact card_le_of_le hN'
    rw [← M.card_mul_index, pow_add]
    exact Nat.mul_le_mul hc hm'

/-- The single-mark case splits off the central lines of weight a and
uses the exact kernel of weight a squared. -/
theorem single (hG : Nat.card G = p ^ n) (hp : 2 < p)
    (u : MulAut L) (hπ : Function.Surjective π) (he : ∀ x, π (u x) = g (π x))
    (a : (ZMod p)ˣ) (hk : π.ker = C p u (a*a)) (hN : Nat.card (K p g a) = p ^ r)
    (R : CentralSplit p g {a}) :
    (K p g a ⊔ Z p g a).index ≤ p ^ (2*r*(r+1)^2) ∧
    e p R.coreAut a ≤ 2*r*(r+1)^2 ∧ Nat.card R.core ≤ p ^ (r + 2*r*(r+1)^2) := by
  have ht := bounded_core g hG hp u hπ he {a} {a*a} (by simp)
    (by simpa using hk) (K p g a) hN (stable_K p g a)
    (fun x hx => hx a (Finset.mem_singleton_self _)) R
  simp only [Finset.mem_singleton, iSup_iSup_eq_left, iInf_iInf_eq_left] at ht
  refine ⟨ht.1, ?_, ht.2.2⟩
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← card_quotient_K]
  exact ht.2.1

/-- For several marks one splits every weight with a nonzero top component. -/
theorem several (hG : Nat.card G = p ^ n) (hp : 2 < p)
    (u : MulAut L) (hπ : Function.Surjective π) (he : ∀ x, π (u x) = g (π x))
    (s Ω : Finset (ZMod p)ˣ) (hom : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ Ω)
    (hk : π.ker = ⨆ a ∈ Ω, C p u a) (hN : Nat.card (D p g) = p ^ r)
    (hs : ∀ a ∉ s, e p g a = 0) (R : CentralSplit p g s) :
    (D p g ⊔ ⨆ a ∈ s, Z p g a).index ≤ p ^ (2*r*(r+1)^2) ∧
    ∑ a, e p R.coreAut a ≤ 2*r*(r+1)^2 ∧ Nat.card R.core ≤ p ^ (r + 2*r*(r+1)^2) := by
  have ht (a : (ZMod p)ˣ) (ha : a ∉ s) : K p g a = ⊤ := by
    apply index_eq_one.mp
    rw [index_eq_card, card_quotient_K, hs a ha, pow_zero]
  have hcover (x : G) (hx : ∀ a ∈ s, x ∈ K p g a) : x ∈ D p g := by
    apply (mem_D p g).mpr
    intro a
    by_cases ha : a ∈ s
    · exact hx a ha
    · rw [ht a ha]
      exact mem_top x
  obtain ⟨h1,h2,h3⟩ := bounded_core g hG hp u hπ he s Ω hom hk
    (D p g) hN (stable_D p g) hcover R
  refine ⟨h1, ?_, h3⟩
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [← card_quotient_D, ← index_eq_card]
  apply le_trans _ h2
  apply index_antitone
  intro x hx
  simp only [mem_iInf] at hx
  apply (mem_D p R.coreAut).mpr
  intro a
  by_cases ha : a ∈ s
  · exact hx a ha
  · rw [← map_K p a R.toCore_surjective R.toCore_eqv, ht a ha]
    exact ⟨x.val, mem_top _, R.toCore_fixed x⟩

#print axioms bounded_core
#print axioms single
#print axioms several
#print axioms bounded_fixed_center

end Porc.Top.CoreBound
