import Porc.SimsMap
import Mathlib.Algebra.Field.ZMod
import Porc.Reconstruct
import Porc.Compression
import Porc.Tail

/-! Commutator arrays from initial segments of Sims bases. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SimsCompress

open Module Reconstruct Finset
open scoped Classical commutatorElement

variable {p n d w s b : ℕ} [Fact p.Prime]

def head (hb : b ≤ w) (z : Fin w → Fin p) : Fin b → ZMod p :=
  fun j => ((z (j.castLE hb)).val : ZMod p)

private def rest (b : ℕ) (z : Fin w → Fin p) : Fin (w-b) → Fin p :=
  fun j => z ⟨b+j.val,by omega⟩

/-- The possible arrays with s-4 independent low-rank combinations
of the first b output coordinates. -/
def low (p d w b s : ℕ) [Fact p.Prime] : Set (PairSlots d → Fin w → Fin p) :=
  {c | ∀ hb : b ≤ w, Compression.Low (K := ZMod p) (Pi.basisFun (ZMod p) (Fin d))
    (fun t => head hb (c t)) (s-4) (2*Tail.sampleRank)}

theorem card_low (p d w b s : ℕ) [Fact p.Prime] (hb : b ≤ w) :
    Nat.card (low p d w b s) ≤
      p^((w-(s-4))*d.choose 2 + b*(s-4) + 2*(2*Tail.sampleRank)*d*(s-4)) := by
  let c (x : low p d w b s) (t : PairSlots d) := head hb (x.val t)
  let u (x : low p d w b s) (t : PairSlots d) := rest b (x.val t)
  have ht : Nat.card (Fin (w-b) → Fin p) ≤ Nat.card (ZMod p) ^ (w-b) := by
    simp
  have hrec (x y : low p d w b s) (hc : c x = c y) (hu : u x = u y) : x = y := by
    apply Subtype.ext
    funext t j
    by_cases hj : j.val < b
    · have he := congrFun (congrFun hc t) ⟨j.val,hj⟩
      change ((x.val t j).val : ZMod p) = ((y.val t j).val : ZMod p) at he
      apply Fin.ext
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (x.val t j).isLt,
        Nat.mod_eq_of_lt (y.val t j).isLt] using congrArg ZMod.val he
    · let i : Fin (w-b) := ⟨j.val-b,by omega⟩
      have he := congrFun (congrFun hu t) i
      have hij : (⟨b+i.val, by omega⟩ : Fin w) = j := Fin.ext (by dsimp [i]; omega)
      simpa only [u, rest, hij] using he
  have h := Compression.count (K := ZMod p) (Pi.basisFun (ZMod p) (Fin d)) c u
    (by simp) (by simp) hb ht hrec (fun x => x.property hb)
  rw [Nat.card_zmod] at h
  exact h

#print axioms card_low

variable {G : Type*} [Group G] [Finite G] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

private theorem projection (π : commutator G →* Multiplicative W)
    (hπ : Function.Surjective π)
    (hw : Nat.card (commutator G) = p ^ w) {u : Fin w → G}
    (hu : CentralCoordinates p (commutator G) u) (hb : b ≤ w)
    (hz : ∀ x : commutator G, x.val ∈ tail u b → π x = 1) :
    ∃ F : (Fin b → ZMod p) →ₗ[ZMod p] W, Function.Surjective F ∧
      ∀ (x : commutator G) (a : Fin w → Fin p),
        x.val = word (m := fun _ => p) u a → (π x).toAdd = F (head hb a) := by
  let v (i : Fin w) : commutator G :=
    ⟨u i, hu.generate ▸ mem_tail (Nat.zero_le i.val)⟩
  let F := (Pi.basisFun (ZMod p) (Fin b)).constr (ZMod p)
    (fun i => (π (v (i.castLE hb))).toAdd)
  have hF (x : commutator G) (a : Fin w → Fin p)
      (hx : x.val = word (m := fun _ => p) u a) : (π x).toAdd = F (head hb a) := by
    have hx' : x = word (m := fun _ => p) v a :=
      Subtype.ext (hx.trans (map_word (commutator G).subtype v a).symm)
    rw [hx', map_word, word, ← Fin.prod_univ_def, toAdd_prod]
    simp only [toAdd_pow, ← Nat.cast_smul_eq_nsmul (R := ZMod p), F,
      Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    symm
    let f := Fin.castLE hb
    let z (i : Fin w) := ((a i).val : ZMod p) • (π (v i)).toAdd
    change (∑ i, z (f i)) = ∑ i, z i
    rw [← sum_image (f := z) (show Set.InjOn f (↑(univ : Finset (Fin b))) from
      (Fin.castLE_injective hb).injOn)]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hbi : b ≤ i.val := by
      by_contra! h
      exact hi (mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩)
    simp [z,hz (v i) (mem_tail hbi)]
  refine ⟨F,?_,hF⟩
  intro y
  obtain ⟨x,hx⟩ := hπ (.ofAdd y)
  obtain ⟨e,he⟩ := hu.word_equiv (Fact.out : p.Prime).pos hw
  obtain ⟨a,rfl⟩ := e.surjective x
  exact ⟨head hb a,(hF (e a) a (he a)).symm.trans (congrArg Multiplicative.toAdd hx)⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]

private theorem low_of_basis (hb : b ≤ w) (c : PairSlots d → Fin w → Fin p)
    (v : Basis (Fin d) (ZMod p) V) (β : V →ₗ[ZMod p] V →ₗ[ZMod p] W)
    (F : (Fin b → ZMod p) →ₗ[ZMod p] W) (hF : Function.Surjective F)
    (hc : ∀ t, F (head hb (c t)) = β (v (Compression.first t)) (v t.1))
    (hs : s-4 ≤ b) (u : Basis (Fin b) (ZMod p) W)
    (hr : ∀ i : Fin (s-4), finrank (ZMod p)
      (LinearMap.range (β.compr₂ (u.coord (i.castLE hs)))) < 2*Tail.sampleRank) :
    c ∈ low p d w b s := by
  intro _
  let L (i : Fin (s-4)) := u.coord (i.castLE hs)
  have hi : LinearIndependent (ZMod p) L := by
    have hi' := u.dualBasis.linearIndependent.comp _ (Fin.castLE_injective hs)
    rw [Basis.coe_dualBasis] at hi'
    exact hi'
  refine ⟨F.dualMap ∘ L, hi.map' _ (LinearMap.ker_eq_bot.mpr
    (LinearMap.dualMap_injective_of_surjective hF)), ?_⟩
  intro i
  let B := β.compr₂ (L i)
  let E := (Pi.basisFun (ZMod p) (Fin d)).equiv v (Equiv.refl (Fin d))
  let P := E.toLinearMap
  refine ⟨P.dualMap.comp (B.comp P), ?_, ?_⟩
  · rw [LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (show Function.Surjective P from E.surjective),
      Submodule.map_top]
    exact (Submodule.finrank_map_le _ _).trans (hr i).le
  · intro t
    change L i (F (head hb (c t))) = B (E _) (E _)
    rw [hc]
    simp only [E,Basis.equiv_apply,Equiv.refl_apply]
    rfl

/-- The first s generators span the relative commutator quotient, and their
choice gives either a small input set or a compressed commutator record. -/
abbrev HasRecord (G : Type*) [Group G] (p n d w b : ℕ) [Fact p.Prime] : Prop :=
  ∃ (s : ℕ) (hs : s ≤ d) (x : Fin d → G) (u : Fin w → G)
    (t : SparseRecord p n d w w s b),
    Subgroup.closure (Set.range x) = ⊤ ∧ CentralCoordinates p (commutator G) u ∧
    tail u b = relativeFrattini p (commutator G) ∧
    commutator G ≤
      ⁅Subgroup.closure (x '' Set.range (Fin.castLE hs)),
        Subgroup.closure (x '' Set.range (Fin.castLE hs))⁆ ⊔ relativeFrattini p (commutator G) ∧
    SparseRealizes le_rfl (Fin.castLE hs) t x u ∧
    (100000000000000000*(s-1) < n ∨ (4 ≤ s ∧ s-4 ≤ b ∧ t.2.2.1 ∈ low p d w b s))

private theorem of_basis (hn : Nat.card G = p^n) (hw : Nat.card (commutator G) = p^w)
    (hB : Nat.card (relativeFrattini p (commutator G)) = p^(w-b)) (hb : b ≤ w)
    (π : commutator G →* Multiplicative W) (hπ : Function.Surjective π)
    (hz : ∀ x : commutator G, x.val ∈ relativeFrattini p (commutator G) → π x = 1)
    (β : V →ₗ[ZMod p] V →ₗ[ZMod p] W) (hs : s ≤ d) (v : Basis (Fin d) (ZMod p) V)
    (x : Fin d → G) (hx : Subgroup.closure (Set.range x) = ⊤)
    (hspan : commutator G ≤
      ⁅Subgroup.closure (x '' Set.range (Fin.castLE hs)),
        Subgroup.closure (x '' Set.range (Fin.castLE hs))⁆ ⊔ relativeFrattini p (commutator G))
    (hβ : ∀ i j, β (v i) (v j) = (π ⟨⁅x i,x j⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩).toAdd)
    (hdich : 100000000000000000*(s-1) < n ∨
      (4 ≤ s ∧ ∃ (h : s-4 ≤ b) (w : Basis (Fin b) (ZMod p) W), ∀ i : Fin (s-4),
        finrank (ZMod p) (LinearMap.range (β.compr₂ (w.coord (i.castLE h)))) <
          2*Tail.sampleRank)) : HasRecord G p n d w b := by
  have hG := IsPGroup.of_card hn
  obtain ⟨u,hu,ht,ha⟩ := coordinates_relativeFrattini hG hb hw hB
  obtain ⟨t,ht'⟩ := exists_sparse_record (b := b) hG hn hw hx hu le_rfl (Fin.castLE hs)
    (fun _ j _ hj => False.elim (not_le.mpr j.isLt hj)) (fun i j => ha _ _)
  refine ⟨s,hs,x,u,t,hx,hu,ht,hspan,ht',?_⟩
  rcases hdich with hsmall|⟨h4,h,U,hU⟩
  · exact Or.inl hsmall
  obtain ⟨F,hF,hproj⟩ := projection π hπ hw hu hb (by rw [ht]; exact hz)
  refine Or.inr ⟨h4,h,low_of_basis hb _ v β F hF ?_ h U hU⟩
  rintro ⟨j,i⟩
  rw [hβ]
  exact (hproj _ _ (ht'.comm _ _ i.isLt)).symm

/-- The actual group commutator on the Frattini quotient supplies both the
Sims generators and the low-rank restriction on their collected words. -/
theorem records {A : ℕ} (hn : Nat.card G = p^n)
    (hd : Nat.card (G ⧸ frattini G) = p^d)
    (hw : Nat.card (commutator G) = p^w)
    (hB : Nat.card (relativeFrattini p (commutator G)) = p^(w-b)) (hb : b ≤ w)
    (hwn : w ≤ n) (hlarge : Tail.threshold A Tail.budget ≤ (n : ℚ)) :
    HasRecord G p n d w b := by
  have hG := IsPGroup.of_card hn
  have hp := (Fact.out : p.Prime).one_lt
  have hd' : finrank (ZMod p) (SimsMap.V hG) = d :=
    Nat.pow_right_injective hp ((SimsMap.card_V hG).symm.trans hd)
  have hb' : finrank (ZMod p) (SimsMap.W p G) = b := by
    have h := SimsMap.card_W p G
    rw [hw,hB,← pow_add] at h
    have := Nat.pow_right_injective hp h
    omega
  obtain ⟨s,hs,v,hv,_,hdich⟩ := Isotropic.sims_bases (SimsMap.β hG)
    (SimsMap.alternating hG) (SimsMap.full hG) hd' hb' (hb.trans hwn)
    (a := Tail.sampleRank) (by unfold Tail.sampleRank; omega) (fun _ => Tail.sample_size hlarge)
  exact of_basis hn hw hB hb (SimsMap.π p) (SimsMap.π_surjective p G)
    (fun x => (SimsMap.π_eq_one p x).mpr) (SimsMap.β hG) hs v (SimsMap.lift hG v)
    (SimsMap.generating hG v) (SimsMap.hspan hG hs v hv) (SimsMap.β_lift hG v) hdich

#print axioms records
end Porc.SimsCompress
