import Porc.Kernel
import Mathlib.GroupTheory.Index

/-!
Repeated scalar summands in §5.  The common kernel of the split top
has zero component in the added summand. Thus all central lifting tests
are indexed by subspaces of the original central kernel.
-/

set_option autoImplicit false
noncomputable section

namespace Porc.Repeat
open ExactMass Cocycle

variable {p : ℕ} [Fact p.Prime] {G H : Type*} [Group G] [Group H]
  (g : MulAut G) (h : MulAut H) (a : (ZMod p)ˣ) (s : ℕ) (b : (ZMod p)ˣ)

theorem K_prod :
    Top.K p (MulEquiv.prodCongr g h) b = (Top.K p g b).prod (Top.K p h b) := by
  ext x
  rw [Subgroup.mem_prod]
  constructor
  · intro hx
    exact ⟨Top.map_K_le p b (f := MonoidHom.fst G H)
        (g := MulEquiv.prodCongr g h) (g' := g) (fun _ => rfl) ⟨x, hx, rfl⟩,
      Top.map_K_le p b (f := MonoidHom.snd G H)
        (g := MulEquiv.prodCongr g h) (g' := h) (fun _ => rfl) ⟨x, hx, rfl⟩⟩
  · rintro ⟨hx, hy⟩
    have hl : (x.1, (1 : H)) ∈ Top.K p (MulEquiv.prodCongr g h) b :=
      Top.map_K_le p b (f := MonoidHom.inl G H) (g := g) (g' := MulEquiv.prodCongr g h)
        (fun t => Prod.ext rfl (map_one h).symm) ⟨x.1, hx, rfl⟩
    have hr : ((1 : G), x.2) ∈ Top.K p (MulEquiv.prodCongr g h) b :=
      Top.map_K_le p b (f := MonoidHom.inr G H) (g := h) (g' := MulEquiv.prodCongr g h)
        (fun t => Prod.ext (map_one g).symm rfl) ⟨x.2, hy, rfl⟩
    simpa using (Top.K p (MulEquiv.prodCongr g h) b).mul_mem hl hr

theorem e_prod [Finite G] [Finite H] :
    Top.e p (MulEquiv.prodCongr g h) b = Top.e p g b + Top.e p h b := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  change p ^ Top.e p (MulEquiv.prodCongr g h) b = p ^ (Top.e p g b + Top.e p h b)
  rw [pow_add, ← Top.card_quotient_K, ← Top.card_quotient_K, ← Top.card_quotient_K,
    K_prod, Nat.card_congr (QuotientGroup.prodEquiv _ _), Nat.card_prod]

abbrev Lines (p s : ℕ) := Multiplicative (Fin s → ZMod p)

abbrev action : MulAut (Lines p s) :=
  AddEquiv.toMultiplicative (diagonal (fun _ : Fin s => a))

abbrev mark : MulAut (G × Lines p s) := MulEquiv.prodCongr g (action a s)

theorem K_action : Top.K p (action a s) a = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  apply Subgroup.mem_bot.mpr
  apply Multiplicative.toAdd.injective
  funext i
  exact (Top.mem_K p (action a s) a).mp hv (fun x => x.toAdd i)
    ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem mem_Z_action (v : Lines p s) : v ∈ Top.Z p (action a s) a := by
  refine (Top.mem_Z _ _ _).mpr ⟨Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _), ?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    funext i
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  · apply Multiplicative.toAdd.injective
    funext i
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rfl

theorem e_action : Top.e p (action a s) b = if a = b then s else 0 := by
  unfold Top.e
  split_ifs with hab
  · subst b
    rw [K_action, ← Subgroup.index_eq_card, Subgroup.index_bot,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
      Nat.log_pow (Fact.out : p.Prime).one_lt]
  · have ht : Top.K p (action a s) b = ⊤ := top_unique fun v _ =>
      Top.Z_le_K_of_ne hab (mem_Z_action a s v)
    rw [ht, ← Subgroup.index_eq_card, Subgroup.index_top, Nat.log_one_right]

theorem e_mark [Finite G] :
    Top.e p (mark g a s) b = Top.e p g b + if a = b then s else 0 := by
  rw [mark, e_prod, e_action]

theorem mem_D_mark (x : G × Lines p s) :
    x ∈ Top.D p (mark g a s) ↔ x.1 ∈ Top.D p g ∧ x.2 = 1 := by
  simp only [mark, Top.mem_D, K_prod, Subgroup.mem_prod]
  constructor
  · intro hx
    exact ⟨fun c => (hx c).1, by simpa only [K_action, Subgroup.mem_bot] using (hx a).2⟩
  · rintro ⟨hx, he⟩ c
    exact ⟨hx c, he.symm ▸ (Top.K p (action a s) c).one_mem⟩

theorem mem_C_mark (x : G × Lines p s) :
    x ∈ Top.C p (mark g a s) b ↔ x.1 ∈ Top.C p g b ∧ x.2 = 1 := by
  rw [Top.mem_C, mem_D_mark, Top.mem_C]
  constructor
  · rintro ⟨hz, hd, he⟩
    exact ⟨⟨Top.map_Z_le p b (f := MonoidHom.fst G (Lines p s)) (g := mark g a s) (g' := g)
      (fun y => ⟨(y, 1), rfl⟩) (fun _ => rfl) ⟨x, hz, rfl⟩, hd⟩, he⟩
  · rcases x with ⟨x, v⟩
    change (_ ∧ _) ∧ v = 1 → _
    rintro ⟨⟨hz, hd⟩, rfl⟩
    obtain ⟨hc, hp, ha⟩ := (Top.mem_Z p g b).mp hz
    refine ⟨(Top.mem_Z _ _ _).mpr ⟨Subgroup.mem_center_iff.mpr ?_, ?_, ?_⟩, hd, rfl⟩
    · intro y
      exact Prod.ext (Subgroup.mem_center_iff.mp hc y.1) ((mul_one _).trans (one_mul _).symm)
    · exact Prod.ext hp (one_pow _)
    · exact Prod.ext ha ((map_one (action a s)).trans (one_pow _).symm)

private def centralMap : Central p g b →+ Central p (mark g a s) b where
  toFun y := Additive.ofMul ⟨(elt y, 1), (mem_C_mark g a s b _).mpr ⟨elt_mem y, rfl⟩⟩
  map_zero' := rfl
  map_add' _ _ := congrArg Additive.ofMul (Subtype.ext (Prod.ext rfl (one_mul _).symm))

/-- Inclusion of the core identifies the central kernels at every weight. -/
def centralEquiv : Central p g b ≃ₗ[ZMod p] Central p (mark g a s) b where
  __ := (centralMap g a s b).toZModLinearMap p
  invFun y := Additive.ofMul ⟨(elt y).1, ((mem_C_mark g a s b _).mp (elt_mem y)).1⟩
  left_inv _ := rfl
  right_inv y := congrArg Additive.ofMul (Subtype.ext (Prod.ext rfl
    ((mem_C_mark g a s b _).mp (elt_mem y)).2.symm))

@[simp] theorem elt_centralEquiv (y : Central p g b) :
    elt (centralEquiv g a s b y) = (elt y, 1) := rfl

@[simp] theorem elt_centralEquiv_symm (y : Central p (mark g a s) b) :
    elt ((centralEquiv g a s b).symm y) = (elt y).1 := rfl

def submoduleEquiv : Submodule (ZMod p) (Central p g b) ≃o
    Submodule (ZMod p) (Central p (mark g a s) b) :=
  Submodule.orderIsoMapComap (centralEquiv g a s b)

@[simp] theorem mem_submoduleEquiv (Y : Submodule (ZMod p) (Central p g b)) (y : Central p g b) :
    centralEquiv g a s b y ∈ submoduleEquiv g a s b Y ↔ y ∈ Y := by
  rw [submoduleEquiv, Submodule.orderIsoMapComap_apply', Submodule.mem_comap]
  simp

@[simp] theorem finrank_submoduleEquiv (Y : Submodule (ZMod p) (Central p g b)) :
    Module.finrank (ZMod p) (submoduleEquiv g a s b Y) = Module.finrank (ZMod p) Y :=
  ((centralEquiv g a s b).submoduleMap Y).finrank_eq.symm

#print axioms e_mark
#print axioms mem_C_mark
#print axioms centralEquiv
#print axioms mem_submoduleEquiv
#print axioms finrank_submoduleEquiv

end Porc.Repeat
