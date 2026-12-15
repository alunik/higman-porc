import Porc.CentralCost

/-! DirectTail §5.2. Descend the conjugation data and the short powers
to the actual ambient quotient. Count the full commutators by lifting each
quotient pair, retaining the cyclic rank saving there. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SmallComms
open Reconstruct PivotSelection
open scoped commutatorElement

variable {p n w y u d d₀ : ℕ} {T W : Type*} [Group W]

theorem quotientActions {a : T → Fin d → MulAut W} (Y : Subgroup W) [Y.Normal] [Nonempty T]
    (hfix : ∀ t i, ∀ z ∈ Y, a t i z = z)
    (hdiff : ∀ t t' i z, (a t i z)⁻¹ * a t' i z ∈ Y) :
    ∃ A' : Fin d → MulAut (W ⧸ Y), ∀ t i z,
      QuotientGroup.mk' Y (a t i z) = A' i (QuotientGroup.mk' Y z) := by
  obtain ⟨r⟩ := ‹Nonempty T›
  have hs (i : Fin d) : Y.map (a r i).toMonoidHom = Y := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change a r i x ∈ Y
      rwa [hfix r i x hx]
    · exact fun hz => ⟨z,hz,hfix r i z hz⟩
  refine ⟨fun i => QuotientGroup.congr Y Y (a r i) (hs i), fun t i z => ?_⟩
  exact QuotientGroup.eq.mpr (hdiff t r i z)

section Descent
variable {H : Type*} [Group H] {f : W →* H} {x : Fin d → H}
  {a : Fin d → MulAut W} {c : Fin d → Fin d → W}
  (Y : Subgroup W) [Y.Normal] (N : Subgroup H) [N.Normal]

def descend (f : W →* H) (hN : Y.map f = N) : (W ⧸ Y) →* (H ⧸ N) :=
  QuotientGroup.map Y N f (Subgroup.map_le_iff_le_comap.mp hN.le)

theorem descent (h : ActionData f x a c) (hN : Y.map f = N)
    (A' : Fin d → MulAut (W ⧸ Y))
    (hA' : ∀ i z, QuotientGroup.mk' Y (a i z) = A' i (QuotientGroup.mk' Y z)) :
    ActionData (descend Y N f hN) (QuotientGroup.mk' N ∘ x) A'
      (fun i j => QuotientGroup.mk' Y (c i j)) where
  inj := by
    intro v z hv
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective Y v
    obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective Y z
    have he : (f u)⁻¹ * f r ∈ N := QuotientGroup.eq.mp hv
    rw [← map_inv, ← map_mul, ← hN] at he
    obtain ⟨t,ht,ht'⟩ := he
    exact QuotientGroup.eq.mpr ((h.inj ht') ▸ ht)
  act i z := by
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective Y z
    rw [← hA']
    change QuotientGroup.mk' N (f (a i v)) = QuotientGroup.mk' N (x i) *
      QuotientGroup.mk' N (f v) * (QuotientGroup.mk' N (x i))⁻¹
    rw [h.act, map_mul, map_mul, map_inv]
  comm i j := by
    change QuotientGroup.mk' N (f (c i j)) = ⁅QuotientGroup.mk' N (x i),QuotientGroup.mk' N (x j)⁆
    rw [h.comm, map_commutatorElement]

theorem descent_range (hf : f.range = commutator H) (hN : Y.map f = N) :
    (descend Y N f hN).range = commutator (H ⧸ N) := by
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N), ← hf]
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective Y v
    exact ⟨_,⟨u,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨QuotientGroup.mk' Y u,rfl⟩

omit [Y.Normal] in
theorem quotient_card [Finite W] [Fact p.Prime] (hw : Nat.card W = p^w) (hy : Nat.card Y = p^y) :
    Nat.card (W ⧸ Y) = p^(w-y) := by
  have hle : y ≤ w := by
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← hw, ← hy]
    exact Nat.card_le_card_of_injective _ Y.subtype_injective
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos y)
  rw [← pow_add, Nat.sub_add_cancel hle, ← hy, ← Y.card_eq_card_quotient_mul_card_subgroup, hw]

theorem index [Finite W] [Fact p.Prime] (hw : Nat.card W = p^w) (hy : Nat.card Y = p^y)
    (hu : u ≤ w-y) (hC : Nat.card (Defect.centralDerived p (H ⧸ N)) = p^(w-y-u))
    (h : ActionData f x a c) (hf : f.range = commutator H)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hN : Y.map f = N)
    (A' : Fin d → MulAut (W ⧸ Y))
    (hA' : ∀ i z, QuotientGroup.mk' Y (a i z) = A' i (QuotientGroup.mk' Y z)) :
    xSize p (W ⧸ Y) + tSize p (W ⧸ Y) + kSize p A' = u := by
  apply CentralCost.index (quotient_card Y hw hy) hu hC (descent Y N h hN A' hA')
    (descent_range Y N hf hN)
  rw [Set.range_comp, ← MonoidHom.map_closure, hx, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]

end Descent

variable [Fact p.Prime] [Finite W] {G : T → Type*} [∀ t, Group (G t)] [∀ t, Finite (G t)]
    {f : ∀ t, W →* G t} {x : ∀ t, Fin d → G t} {a : T → Fin d → MulAut W}
    {c : T → Fin d → Fin d → W} (Y : Subgroup W) [Y.Normal]
    (N : ∀ t, Subgroup (G t)) [∀ t, (N t).Normal]
    (hn : ∀ t, Nat.card (G t) = p^n) (hw : Nat.card W = p^w) (hy : Nat.card Y = p^y)
    (hp : n ≤ p-1) (h₀ : d₀ ≤ d)
    (h : ∀ t, ActionData (f t) (x t) (a t) (c t))
    (hN : ∀ t, Y.map (f t) = N t)
    (A' : Fin d → MulAut (W ⧸ Y))
    (hA' : ∀ t i z, QuotientGroup.mk' Y (a t i z) = A' i (QuotientGroup.mk' Y z))
    (hpow : ∀ i : Fin d, i.val < d₀ → ∃ v : W, ∀ t, f t v = x t i ^ p)

include hn hw hy hp h₀ h hN hA' hpow in
theorem bound_fixed [Finite T] (hi : Function.Injective c) :
    Nat.card T ≤ p ^ (slots p d₀ A' + y * d.choose 2) := by
  have size (t : T) : Nat.card (G t ⧸ N t) = p^(n-y) := by
    apply quotient_card (N t) (hn t)
    rw [← hN, Subgroup.card_map_of_injective (h t).inj, hy]
  apply card_commutator_lifts (A := A') (quotient_card Y hw hy) h₀
    ((Nat.sub_le n y).trans hp) (B := fun t => G t ⧸ N t) size
    (fun t => descend Y (N t) (f t) (hN t)) (fun t => QuotientGroup.mk' (N t) ∘ x t)
    (QuotientGroup.mk' Y) (by rw [QuotientGroup.ker_mk', hy]) c _
    (fun t => descent Y (N t) (h t) (hN t) A' (hA' t))
  · intro i hi'
    obtain ⟨v,hv⟩ := hpow i hi'
    refine ⟨QuotientGroup.mk' Y v, fun t => ?_⟩
    change QuotientGroup.mk' (N t) (f t v) = QuotientGroup.mk' (N t) (x t i) ^ p
    rw [hv, map_pow]
  · intro r t he
    apply hi
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact he i j hij
    · rw [(laws (h r)).diag, (laws (h t)).diag]
    · rw [(laws (h r)).skew j i, (laws (h t)).skew j i, he j i hji]

include hn hw hy hp h₀ h hN hA' hpow in
theorem bound_range_fixed :
    Nat.card (Set.range c) ≤ p ^ (slots p d₀ A' + y * d.choose 2) := by
  let rep (v : Set.range c) : T := v.property.choose
  have he (v : Set.range c) : c (rep v) = v.val := v.property.choose_spec
  apply bound_fixed (G := fun v => G (rep v)) (f := fun v => f (rep v))
    (x := fun v => x (rep v)) (a := fun v => a (rep v))
    (c := fun v : Set.range c => v.val) Y (fun v => N (rep v))
    (fun v => hn (rep v)) hw hy hp h₀ _ (fun v => hN (rep v)) A'
    (fun v => hA' (rep v)) _ Subtype.val_injective
  · intro v
    rw [← he v]
    exact h (rep v)
  · intro i hi
    obtain ⟨z,hz⟩ := hpow i hi
    exact ⟨z,fun v => hz (rep v)⟩


/- For a family with common actions modulo Y, one induced action accounts
for both the index formula and all quotient realizations. -/
include hn hw hy h hN hp h₀ hpow in
theorem bound_range [Nonempty T]
    (hu : u ≤ w-y) (hC : ∀ t, Nat.card (Defect.centralDerived p (G t ⧸ N t)) = p^(w-y-u))
    (hf : ∀ t, (f t).range = commutator (G t))
    (hx : ∀ t, Subgroup.closure (Set.range (x t)) = ⊤)
    (hfix : ∀ t i, ∀ z ∈ Y, a t i z = z)
    (hdiff : ∀ t t' i z, (a t i z)⁻¹ * a t' i z ∈ Y) :
    ∃ A' : Fin d → MulAut (W ⧸ Y),
      xSize p (W ⧸ Y) + tSize p (W ⧸ Y) + kSize p A' = u ∧
      Nat.card (Set.range c) ≤ p ^ (slots p d₀ A' + y * d.choose 2) := by
  obtain ⟨A',hA'⟩ := quotientActions Y hfix hdiff
  obtain ⟨r⟩ := ‹Nonempty T›
  exact ⟨A', index Y (N r) hw hy hu (hC r) (h r) (hf r) (hx r) (hN r) A' (hA' r),
    bound_range_fixed Y N hn hw hy hp h₀ h hN A' hA' hpow⟩

#print axioms quotientActions
#print axioms index
#print axioms bound_fixed
#print axioms bound_range_fixed
#print axioms bound_range
end Porc.SmallComms
