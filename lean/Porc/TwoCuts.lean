import Porc.Reconstruct
import Porc.Defect

/-! Central flags through two nested normal subgroups, for the two
conditional counts in §5 of the direct group estimate. -/

set_option autoImplicit false
namespace Porc.Reconstruct
open scoped commutatorElement

variable {G : Type*} [Group G] {p w c y : ℕ}

/-- Refine a prescribed chain. Both cuts are counted from the top of W.
Equal and endpoint cuts are allowed. -/
theorem coordinates_at_two_cuts [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    {Y C W : Subgroup G} [Y.Normal] [C.Normal] [W.Normal]
    (hYC : Y ≤ C) (hCW : C ≤ W) (hcy : c ≤ y) (hyw : y ≤ w)
    (hW : Nat.card W = p ^ w) (hC : Nat.card C = p ^ (w-c))
    (hY : Nat.card Y = p ^ (w-y)) :
    ∃ u : Fin w → G, CentralCoordinates p W u ∧ tail u c = C ∧ tail u y = Y := by
  have hcw := hcy.trans hyw
  obtain ⟨v,hv,ht⟩ := coordinates_at_cut hG hYC
    (Nat.sub_le_sub_right hyw c) hC (by rw [show w-c-(y-c) = w-y by omega, hY])
  have he : Nat.card W = p ^ c * Nat.card C := by
    rw [hW,hC,← pow_add,Nat.add_sub_of_le hcw]
  have h : ∃ u : Fin (w-c+c) → G, CentralCoordinates p W u ∧ tail u c = C ∧ tail u y = Y := by
    obtain ⟨u,hu,huv⟩ := hv.extend hG hCW he
    refine ⟨u,hu,?_,?_⟩
    · simpa only [Nat.zero_add,hv.generate] using huv 0
    · simpa only [Nat.sub_add_cancel hcy,ht] using huv (y-c)
  rw [Nat.sub_add_cancel hcw] at h
  exact h

/-- The center of the derived group viewed as a subgroup of the ambient group. -/
def derivedCenter (G : Type*) [Group G] : Subgroup G :=
  (Subgroup.center (commutator G)).map (commutator G).subtype

instance : (derivedCenter G).Characteristic := by
  unfold derivedCenter
  infer_instance

theorem derivedCenter_card (G : Type*) [Group G] :
    Nat.card (derivedCenter G) = Nat.card (Subgroup.center (commutator G)) :=
  Subgroup.card_map_of_injective (commutator G).subtype_injective

theorem derivedCenter_le : derivedCenter G ≤ commutator G := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem centralDerived_le_derivedCenter : Defect.centralDerived p G ≤ derivedCenter G := by
  intro x hx
  obtain ⟨hx,hz,_⟩ := Defect.mem_centralDerived.mp hx
  exact ⟨⟨x,hx⟩,Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp hz y.val),rfl⟩

theorem derivedCenter_comm {x z : G} (hx : x ∈ commutator G) (hz : z ∈ derivedCenter G) :
    ⁅x,z⁆ = 1 := by
  obtain ⟨u,hu,rfl⟩ := hz
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨x,hx⟩))

theorem tail_comm_of_centralDerived {u : Fin w → G} (ht : tail u y = Defect.centralDerived p G)
    (g : G) (k : Fin w) (hk : y ≤ k.val) : ⁅g,u k⁆ = 1 := by
  have h : u k ∈ Defect.centralDerived p G := ht ▸ mem_tail hk
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (Defect.mem_centralDerived.mp h).2.1 g)

theorem coordinates_derived [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    (hcy : c ≤ y) (hyw : y ≤ w)
    (hW : Nat.card (commutator G) = p ^ w)
    (hC : Nat.card (derivedCenter G) = p ^ (w-c))
    (hY : Nat.card (Defect.centralDerived p G) = p ^ (w-y)) :
    ∃ u : Fin w → G, CentralCoordinates p (commutator G) u ∧
      tail u c = derivedCenter G ∧ tail u y = Defect.centralDerived p G ∧
      (∀ j k : Fin w, j < k → c ≤ k.val → ⁅u j,u k⁆ = 1) ∧
      (∀ g : G, ∀ k : Fin w, y ≤ k.val → ⁅g,u k⁆ = 1) := by
  obtain ⟨u,hu,hc,hy⟩ := coordinates_at_two_cuts hG centralDerived_le_derivedCenter
    derivedCenter_le hcy hyw hW hC hY
  refine ⟨u,hu,hc,hy,?_,tail_comm_of_centralDerived hy⟩
  intro j k _ hk
  exact derivedCenter_comm (hu.generate ▸ mem_tail (Nat.zero_le j.val)) (hc ▸ mem_tail hk)

/-- For the smaller quotient, both distinguished tails are central in G. -/
theorem coordinates_central [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    {Y : Subgroup G} (hle : Y ≤ Defect.centralDerived p G) (hcy : c ≤ y) (hyw : y ≤ w)
    (hW : Nat.card (commutator G) = p ^ w)
    (hC : Nat.card (Defect.centralDerived p G) = p ^ (w-c))
    (hY : Nat.card Y = p ^ (w-y)) :
    ∃ u : Fin w → G, CentralCoordinates p (commutator G) u ∧
      tail u c = Defect.centralDerived p G ∧ tail u y = Y ∧
      (∀ j k : Fin w, j < k → c ≤ k.val → ⁅u j,u k⁆ = 1) ∧
      (∀ g : G, ∀ k : Fin w, c ≤ k.val → ⁅g,u k⁆ = 1) := by
  let _ : Y.Normal := Subgroup.normal_of_le_center
    (fun _ hx => (Defect.mem_centralDerived.mp (hle hx)).2.1)
  obtain ⟨u,hu,hc,hy⟩ := coordinates_at_two_cuts hG hle
    (centralDerived_le_derivedCenter.trans derivedCenter_le) hcy hyw hW hC hY
  exact ⟨u,hu,hc,hy,fun j k _ => tail_comm_of_centralDerived hc (u j) k,
    tail_comm_of_centralDerived hc⟩

#print axioms coordinates_at_two_cuts
#print axioms derivedCenter_card
#print axioms coordinates_derived
#print axioms coordinates_central
end Porc.Reconstruct
