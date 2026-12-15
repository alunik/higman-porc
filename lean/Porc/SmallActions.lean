import Porc.CyclicRank
import Porc.Reconstruct
import Porc.Defect

/-! Recovery of the remaining actions in DirectTail §5.2.
The abstract derived subgroup is common to all realizations. Its law
and the commutators are fixed, as are the actions modulo Y. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SmallActions

open Reconstruct CyclicRank
open scoped commutatorElement

variable {T W ι : Type*} [Group W] [Finite W] [Finite ι]
  {p w u y : ℕ} [Fact p.Prime] {G : T → Type*} [∀ t, Group (G t)]
  {f : ∀ t, W →* G t} {x : ∀ t, ι → G t} {a : T → ι → MulAut W} {c : ι → ι → W}

omit [Finite W] [Finite ι] in
private theorem realized [Nonempty T] (C Y : Subgroup W)
    (hdata : ∀ t, ActionData (f t) (x t) (a t) c)
    (hfix : ∀ t i, ∀ z ∈ C, a t i z = z)
    (hdiff : ∀ t t' i z, (a t i z)⁻¹ * a t' i z ∈ Y)
    (hgen : Subgroup.closure (Set.range (Function.uncurry c)) = ⊤)
    (hinj : Function.Injective a) :
    ActionFiber (C ⊔ frattini W) Y c a Set.univ C := by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine ⟨hinj, ?_, fun t => (hdata t).cyclic, ?_, ?_, fun t t' i z _ => hdiff t t' i z,
    fun t t' i z hz => (hfix t' i z hz).trans (hfix t i z hz).symm, ?_⟩
  · intro i j
    apply (hdata t).inj
    rw [map_inv, (hdata t).comm, (hdata t).comm, commutatorElement_inv]
  · exact top_unique fun z _ => Subgroup.subset_closure (Set.mem_univ z)
  · rw [Subgroup.closure_eq]
  · rw [hgen, top_sup_eq]

/-- The actual dimension of the input for a difference homomorphism.
It can be smaller than the logarithm of the index of C. -/
def dim (p : ℕ) (C : Subgroup W) := Nat.log p (C ⊔ frattini W).index

omit [Finite ι] in
theorem dimension (C : Subgroup W) (hw : Nat.card W = p^w) (hc : C.index = p^u) :
    (C ⊔ frattini W).index = p ^ dim p C ∧ dim p C ≤ u := by
  have hd := (C ⊔ frattini W).index_dvd_card
  rw [hw] at hd
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have hp := (Fact.out : p.Prime).one_lt
  unfold dim
  rw [hl,Nat.log_pow hp]
  exact ⟨rfl,(Nat.pow_le_pow_iff_right hp).mp
    (hl.ge.trans ((Subgroup.index_antitone le_sup_left).trans hc.le))⟩

theorem bound_of_dim_le (C Y : Subgroup W) (hw : Nat.card W = p^w)
    (hsize : (C ⊔ frattini W).index = p ^ dim p C) (hle : dim p C ≤ u)
    (hy : Nat.card Y = p^y) (hYC : Y ≤ C) (hC : C ≤ Subgroup.center W)
    (hCp : ∀ z ∈ C, z^p = 1)
    (hdata : ∀ t, ActionData (f t) (x t) (a t) c)
    (hfix : ∀ t i, ∀ z ∈ C, a t i z = z)
    (hdiff : ∀ t t' i z, (a t i z)⁻¹ * a t' i z ∈ Y)
    (hgen : Subgroup.closure (Set.range (Function.uncurry c)) = ⊤)
    (hinj : Function.Injective a) :
    Nat.card T ≤ p^(y*pZero u) := by
  cases isEmpty_or_nonempty T with
  | inl ht => simp
  | inr ht =>
    let _ := Subgroup.normal_of_le_center hC
    let N := C ⊔ frattini W
    have hp := IsPGroup.of_card hw
    have hN : frattini W ≤ N := le_sup_right
    have hNc (u v : W ⧸ N) : u*v = v*u := by
      obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective N u
      obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective N v
      have he : QuotientGroup.mk' N (r*s*(s*r)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hN (Denominator.frattini_relations hp r s).2)
      rwa [map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one] at he
    have hNp (v : W ⧸ N) : v^p = 1 := by
      obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective N v
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hN (Denominator.frattini_relations hp r r).1)
    have hb : Nat.card (W ⧸ N) = p ^ dim p C := by
      rw [← Subgroup.index_eq_card]
      exact hsize
    exact (realized C Y hdata hfix hdiff hgen hinj).card_small (hYC.trans hC)
      (fun z => Subtype.ext (hCp z (hYC z.property))) hNc hNp hb hy hle le_rfl

/-- The cost for the lifts of the actions, at fixed commutators. -/
theorem bound (C Y : Subgroup W) (hw : Nat.card W = p^w) (hc : C.index = p^u)
    (hy : Nat.card Y = p^y) (hYC : Y ≤ C) (hC : C ≤ Subgroup.center W)
    (hCp : ∀ z ∈ C, z^p = 1)
    (hdata : ∀ t, ActionData (f t) (x t) (a t) c)
    (hfix : ∀ t i, ∀ z ∈ C, a t i z = z)
    (hdiff : ∀ t t' i z, (a t i z)⁻¹ * a t' i z ∈ Y)
    (hgen : Subgroup.closure (Set.range (Function.uncurry c)) = ⊤)
    (hinj : Function.Injective a) :
    Nat.card T ≤ p^(y*pZero u) := by
  obtain ⟨hb,hle⟩ := dimension C hw hc
  exact bound_of_dim_le C Y hw hb hle hy hYC hC hCp hdata hfix hdiff hgen hinj

#print axioms bound

/-- The sharper bound in terms of the dimension of W/(C Φ(W)).
The centrality and exponent conditions come from the ambient derived
groups. Equality after projection is the recorded quotient action. -/
theorem ambient {Q : Type*} [Group Q] {w' : ℕ} (C Y : Subgroup W)
    (hw : Nat.card W = p^w) (hc : C.index = p^u)
    (hy : Nat.card Y = p^(w-w')) (hYC : Y ≤ C)
    (hdata : ∀ t, ActionData (f t) (x t) (a t) c)
    (hcentral : ∀ t, C ≤ (Defect.centralDerived p (G t)).comap (f t))
    (q : W →* Q) (hq : q.ker = Y)
    (hsame : ∀ t t' i z, q (a t i z) = q (a t' i z))
    (hgen : Subgroup.closure (Set.range (Function.uncurry c)) = ⊤)
    (hinj : Function.Injective a) :
    ∃ l ≤ u, l = dim p C ∧ Nat.card T ≤ p^((w-w')*pZero l) := by
  obtain ⟨hb,hle⟩ := dimension C hw hc
  refine ⟨dim p C,hle,rfl,?_⟩
  cases isEmpty_or_nonempty T with
  | inl ht => simp
  | inr ht =>
    obtain ⟨t⟩ := ht
    have hz (i : T) (z : W) (h : z ∈ C) : f i z ∈ Subgroup.center (G i) :=
      (Defect.mem_centralDerived.mp (hcentral i h)).2.1
    have hC : C ≤ Subgroup.center W := by
      intro z h
      apply Subgroup.mem_center_iff.mpr
      intro v
      apply (hdata t).inj
      rw [map_mul,map_mul,Subgroup.mem_center_iff.mp (hz t z h) (f t v)]
    have hCp (z : W) (h : z ∈ C) : z^p = 1 := by
      apply (hdata t).inj
      rw [map_pow,map_one]
      exact (Defect.mem_centralDerived.mp (hcentral t h)).2.2
    have hfix (j : T) (i : ι) (z : W) (h : z ∈ C) : a j i z = z := by
      apply (hdata j).inj
      rw [(hdata j).act,Subgroup.mem_center_iff.mp (hz j z h),mul_inv_cancel_right]
    have hdiff (j k : T) (i : ι) (z : W) : (a j i z)⁻¹ * a k i z ∈ Y := by
      rw [← hq,MonoidHom.mem_ker,map_mul,map_inv,hsame j k i z,inv_mul_cancel]
    exact bound_of_dim_le C Y hw hb le_rfl hy hYC hC hCp hdata hfix hdiff hgen hinj

#print axioms ambient
end Porc.SmallActions
