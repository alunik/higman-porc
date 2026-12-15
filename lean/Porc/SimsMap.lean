import Porc.Denominator
import Porc.Reconstruct
import Porc.CyclicRank
import Mathlib.Algebra.Module.Submodule.Bilinear

/-! The alternating map used by the Sims generating-subspace argument.
Only the commutator modulo the relative Frattini subgroup is bilinear. -/

set_option autoImplicit false
noncomputable section
namespace Porc.SimsMap
open Module Reconstruct
open scoped commutatorElement

section Output
variable (p : ℕ) (G : Type*) [Group G]

private def star : Subgroup (commutator G) :=
  (relativeFrattini p (commutator G)).subgroupOf (commutator G)

private instance : (star p G).Normal :=
  (relativeFrattini_normal p (commutator G)).subgroupOf _

/-- The maximal elementary central quotient of the derived subgroup. -/
def W := Additive (commutator G ⧸ star p G)

private abbrev outComm : CommGroup (commutator G ⧸ star p G) :=
  { (inferInstance : Group (commutator G ⧸ star p G)) with
    mul_comm := by
      intro u v
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (star p G) u
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (star p G) v
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← map_commutatorElement]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact (show ⁅(⊤ : Subgroup G), commutator G⁆ ≤ relativeFrattini p (commutator G)
        from le_sup_left) (Subgroup.commutator_mem_commutator (Subgroup.mem_top x.val) y.property) }

instance : AddCommGroup (W p G) :=
  let _ := outComm p G
  inferInstanceAs (AddCommGroup (Additive (commutator G ⧸ star p G)))

instance [Finite G] : Finite (W p G) :=
  inferInstanceAs (Finite (Additive (commutator G ⧸ star p G)))

def π {G : Type*} [Group G] : commutator G →* Multiplicative (W p G) :=
  QuotientGroup.mk' (star p G)

theorem π_surjective : Function.Surjective (π p (G := G)) :=
  QuotientGroup.mk'_surjective _

theorem π_eq_one {G : Type*} [Group G] (x : commutator G) :
    π p x = 1 ↔ x.val ∈ relativeFrattini p (commutator G) :=
  QuotientGroup.eq_one_iff x

instance : Module (ZMod p) (W p G) :=
  AddCommGroup.zmodModule (fun x => by
    change (Multiplicative.ofAdd x) ^ p = 1
    obtain ⟨y,hy⟩ := π_surjective p G (.ofAdd x)
    rw [← hy, ← map_pow, π_eq_one]
    exact (show Subgroup.closure ((fun z : G => z^p) '' (commutator G : Set G)) ≤
      relativeFrattini p (commutator G) from le_sup_right)
        (Subgroup.subset_closure ⟨y.val,y.property,rfl⟩))

theorem card_W [Fact p.Prime] [Finite G] :
    Nat.card (commutator G) = p ^ finrank (ZMod p) (W p G) *
      Nat.card (relativeFrattini p (commutator G)) := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W p G)
  rw [Nat.card_zmod] at h
  rw [← h, Subgroup.card_eq_card_quotient_mul_card_subgroup (star p G)]
  exact congrArg (Nat.card (W p G) * ·)
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (relativeFrattini_le p (commutator G))).toEquiv)

end Output

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)

def V (_ : IsPGroup p G) := Additive (G ⧸ frattini G)

instance : AddCommGroup (V hG) :=
  let _ := Denominator.quotientCommGroup hG
  inferInstanceAs (AddCommGroup (Additive (G ⧸ frattini G)))

instance : Module (ZMod p) (V hG) :=
  AddCommGroup.zmodModule (fun x => Denominator.quotient_pow hG x.toMul)

instance : Finite (V hG) := inferInstanceAs (Finite (Additive (G ⧸ frattini G)))

theorem card_V : Nat.card (G ⧸ frattini G) = p ^ finrank (ZMod p) (V hG) := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V hG)
  rw [Nat.card_zmod] at h
  exact h

def q (x : G) : V hG := Additive.ofMul (QuotientGroup.mk' (frattini G) x)

omit [Fact p.Prime] [Finite G] in
theorem q_surjective : Function.Surjective (q hG) := QuotientGroup.mk'_surjective _

private def descend {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y] (f : G → Y)
    (hf : ∀ x y, f (x*y) = f x + f y) : V hG →ₗ[ZMod p] Y :=
  let u : G →* Multiplicative Y :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x))
      (fun x y => congrArg Multiplicative.ofAdd (hf x y))
  let v := QuotientGroup.lift (frattini G) u
    (fun _ hx => congrArg Multiplicative.ofAdd (CyclicRank.kill_frattini p hf hx))
  (AddMonoidHom.mk' (fun x : V hG => (v x.toMul).toAdd)
    (fun x y => congrArg Multiplicative.toAdd (map_mul v x.toMul y.toMul))).toZModLinearMap p

section Bracket

variable (p : ℕ) {H : Type*} [Group H]

def bracket (x y : H) : commutator H :=
  ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

private def raw (x y : H) : W p H := (π p (bracket x y)).toAdd

private theorem projected_conj (x : H) (y z : commutator H)
    (hz : z.val = x * y.val * x⁻¹) : π p z = π p y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, π_eq_one]
  change z.val * y.val⁻¹ ∈ _
  rw [hz]
  exact (show ⁅(⊤ : Subgroup H), commutator H⁆ ≤ relativeFrattini p (commutator H)
    from le_sup_left) (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) y.property)

private theorem raw_mul_left (x y z : H) :
    raw p (x*y) z = raw p x z + raw p y z := by
  let t := bracket (x*y) z * (bracket x z)⁻¹
  have ht : t.val = x * (bracket y z).val * x⁻¹ := by
    change ⁅x*y,z⁆ * ⁅x,z⁆⁻¹ = x * ⁅y,z⁆ * x⁻¹
    rw [commutatorElement_mul_left_eq_conj_mul, mul_inv_cancel_right]
  have he := projected_conj p x (bracket y z) t ht
  unfold t at he
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
  rw [add_comm]
  exact congrArg Multiplicative.toAdd he

private theorem raw_swap (x y : H) : raw p x y = -raw p y x := by
  have he : bracket x y = (bracket y x)⁻¹ :=
    Subtype.ext (commutatorElement_inv y x).symm
  unfold raw
  rw [he, map_inv]
  rfl

private theorem raw_mul_right (x y z : H) :
    raw p x (y*z) = raw p x y + raw p x z := by
  rw [raw_swap, raw_mul_left, raw_swap p y x, raw_swap p z x, ← neg_add, neg_neg]

end Bracket

def β : V hG →ₗ[ZMod p] V hG →ₗ[ZMod p] W p G :=
  descend hG (fun x => descend hG (raw p x) (raw_mul_right p x)) (by
    intro x y
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := q_surjective hG u
    exact raw_mul_left p x y z)

theorem β_q (x y : G) : β hG (q hG x) (q hG y) = (π p (bracket x y)).toAdd := rfl

theorem alternating (u : V hG) : β hG u u = 0 := by
  obtain ⟨x,rfl⟩ := q_surjective hG u
  have h : bracket x x = 1 := Subtype.ext (by change ⁅x,x⁆ = 1; simp)
  rw [β_q,h,map_one]
  rfl

private def subspaces : Subgroup (Multiplicative (W p G)) ≃o Submodule (ZMod p) (W p G) :=
  let _ : Module (ZMod p) (Additive (Multiplicative (W p G))) :=
    inferInstanceAs (Module (ZMod p) (W p G))
  Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)

/-- The derived subgroup is generated by commutators, so their images span. -/
theorem full : Submodule.map₂ (β hG) ⊤ ⊤ = ⊤ := by
  let U := Submodule.map₂ (β hG) ⊤ ⊤
  let S := ((subspaces (p := p) (G := G)).symm U).comap (π p)
  have hs : commutator G ≤ S.map (commutator G).subtype := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    refine ⟨bracket x y, ?_, rfl⟩
    exact Submodule.apply_mem_map₂ (β hG)
      (Submodule.mem_top (x := q hG x)) (Submodule.mem_top (x := q hG y))
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨a,ha⟩ := π_surjective p G (.ofAdd z)
  obtain ⟨b,hb,he⟩ := hs a.property
  have hba : b = a := Subtype.ext he
  change (π p b).toAdd ∈ U at hb
  rw [hba, ha] at hb
  exact hb

variable {s d : ℕ}

def lift (v : Basis (Fin d) (ZMod p) (V hG)) (i : Fin d) : G :=
  (q_surjective hG (v i)).choose

theorem q_lift (v : Basis (Fin d) (ZMod p) (V hG)) (i : Fin d) :
    q hG (lift hG v i) = v i := (q_surjective hG (v i)).choose_spec

theorem β_lift (v : Basis (Fin d) (ZMod p) (V hG)) (i j : Fin d) :
    β hG (v i) (v j) = (π p (bracket (lift hG v i) (lift hG v j))).toAdd := by
  rw [← β_q, q_lift, q_lift]

theorem generating (v : Basis (Fin d) (ZMod p) (V hG)) :
    Subgroup.closure (Set.range (lift hG v)) = ⊤ := by
  let _ := Denominator.quotientCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := inferInstanceAs (Module (ZMod p) (V hG))
  rw [Denominator.generators_iff, Denominator.generators_span_iff p]
  change Submodule.span (ZMod p) (Set.range (q hG ∘ lift hG v)) = ⊤
  rw [show q hG ∘ lift hG v = v from funext (q_lift hG v), v.span_eq]

/-- A spanning upper triangle on the initial segment gives precisely the
subgroup condition in the reconstruction count. -/
theorem hspan (hs : s ≤ d) (v : Basis (Fin d) (ZMod p) (V hG))
    (hv : Submodule.span (ZMod p) (Set.range fun t : Σ j : Fin s, Fin j.val =>
      β hG (v ⟨t.2.val,lt_of_lt_of_le (lt_trans t.2.isLt t.1.isLt) hs⟩)
        (v (t.1.castLE hs))) = ⊤) :
    commutator G ≤
      ⁅Subgroup.closure (lift hG v '' Set.range (fun i : Fin s => i.castLE hs)),
        Subgroup.closure (lift hG v '' Set.range (fun i : Fin s => i.castLE hs))⁆ ⊔
      relativeFrattini p (commutator G) := by
  let K := Subgroup.closure (lift hG v '' Set.range (fun i : Fin s => i.castLE hs))
  have hk (i : Fin s) : lift hG v (i.castLE hs) ∈ K :=
    Subgroup.subset_closure ⟨_,⟨i,rfl⟩,rfl⟩
  let D := (⁅K,K⁆ : Subgroup G).subgroupOf (commutator G)
  let U := subspaces (D.map (π p))
  have hu : ⊤ ≤ U := by
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    dsimp only
    rw [β_lift]
    exact ⟨_,Subgroup.commutator_mem_commutator (hk ⟨i.val,lt_trans i.isLt j.isLt⟩) (hk j),rfl⟩
  intro x hx
  let z : commutator G := ⟨x,hx⟩
  have hy : π p z ∈ D.map (π p) := hu (Submodule.mem_top (x := (π p z).toAdd))
  obtain ⟨y,hy,he⟩ := hy
  have hm : (y⁻¹ * z).val ∈ relativeFrattini p (commutator G) := by
    rw [← π_eq_one, map_mul, map_inv, he, inv_mul_cancel]
  change z.val ∈ ⁅K,K⁆ ⊔ relativeFrattini p (commutator G)
  let T := ⁅K,K⁆ ⊔ relativeFrattini p (commutator G)
  have h := T.mul_mem ((show ⁅K,K⁆ ≤ T from le_sup_left) (show y.val ∈ ⁅K,K⁆ from hy))
    ((show relativeFrattini p (commutator G) ≤ T from le_sup_right) hm)
  simpa using h

#print axioms card_W
#print axioms full
#print axioms generating
#print axioms hspan

end Porc.SimsMap
