import Porc.Reconstruct
import Porc.Automorphism

/-! DirectTail §6. In the direct product, retain the diagonal factor explicitly
instead of taking the quotient. The form specified on increasing basis pairs
computes the central coordinate of every commutator modulo the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace Porc.Variation

open scoped commutatorElement
open Multiplicative Reconstruct Automorphism

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup C] [Module K C]
variable {E : Type*} [Group E] {D : Subgroup E} {z : Multiplicative C →* E}

def HasCoord (D : Subgroup E) (z : Multiplicative C →* E) (e : E) (c : C) : Prop :=
  ∃ u ∈ D, e = u * z (ofAdd c)

private theorem coord_zero {e : E} (h : e ∈ D) : HasCoord D z e 0 :=
  ⟨e,h,by simp⟩

private theorem coord_inv (hz : ∀ c, z c ∈ Subgroup.center E)
    {e : E} {c : C} (h : HasCoord D z e c) : HasCoord D z e⁻¹ (-c) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u⁻¹,D.inv_mem hu,?_⟩
  rw [mul_inv_rev,ofAdd_neg,map_inv,← Subgroup.mem_center_iff.mp
    ((Subgroup.center E).inv_mem (hz (ofAdd c))) u⁻¹]

private theorem coord_mul (hz : ∀ c, z c ∈ Subgroup.center E)
    {e f : E} {c d : C} (h : HasCoord D z e c) (k : HasCoord D z f d) :
    HasCoord D z (e*f) (c+d) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  refine ⟨u*v,D.mul_mem hu hv,?_⟩
  rw [ofAdd_add,map_mul,mul_assoc u,← mul_assoc (z _),← Subgroup.mem_center_iff.mp
    (hz (ofAdd c)) v]
  simp only [mul_assoc]

private theorem coord_conj (hz : ∀ c, z c ∈ Subgroup.center E)
    {a e : E} (ha : ∀ u ∈ D, a*u*a⁻¹ ∈ D) {c : C} (h : HasCoord D z e c) :
    HasCoord D z (a*e*a⁻¹) c := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨_,ha u hu,?_⟩
  rw [mul_assoc, mul_assoc u, ← Subgroup.mem_center_iff.mp (hz (ofAdd c)) a⁻¹]
  simp only [mul_assoc]

variable {q : E →* Multiplicative V} {B : Alt K V C}

private theorem coord_flip (hz : ∀ c, z c ∈ Subgroup.center E) {a b : E}
    (h : HasCoord D z ⁅a,b⁆ (B.val (q a).toAdd (q b).toAdd)) :
    HasCoord D z ⁅b,a⁆ (B.val (q b).toAdd (q a).toAdd) := by
  rw [← commutatorElement_inv, alt_swap B (q a).toAdd (q b).toAdd]
  exact coord_inv hz h

variable [Finite E]

private theorem coord_left {s : Set E} (hz : ∀ c, z c ∈ Subgroup.center E)
    (ha : ∀ a ∈ s, ∀ u ∈ D, a*u*a⁻¹ ∈ D) {b : E}
    (hc : ∀ a ∈ s, HasCoord D z ⁅a,b⁆ (B.val (q a).toAdd (q b).toAdd))
    {a : E} (h : a ∈ Subgroup.closure s) :
    HasCoord D z ⁅a,b⁆ (B.val (q a).toAdd (q b).toAdd) := by
  refine positive_induction
    (C := fun x => HasCoord D z ⁅x,b⁆ (B.val (q x).toAdd (q b).toAdd)) ?_ ?_ h
  · simp only [map_one,toAdd_one,map_zero,LinearMap.zero_apply,commutatorElement_one_left]
    exact coord_zero D.one_mem
  · intro x hx y ih
    rw [commutatorElement_mul_left_eq_conj_mul, map_mul, toAdd_mul, map_add,
      LinearMap.add_apply,add_comm]
    exact coord_mul hz (coord_conj hz (ha x hx) ih) (hc x hx)

/-- Propagation from increasing generator pairs to arbitrary paired words. -/
theorem comm_words {ι : Type*} [LinearOrder ι] {x : ι → E}
    (hz : ∀ c, z c ∈ Subgroup.center E)
    (ha : ∀ i, ∀ u ∈ D, x i*u*(x i)⁻¹ ∈ D)
    (hq : ∀ u ∈ D, q u = 1)
    (hc : ∀ i j, i < j → HasCoord D z ⁅x i,x j⁆ (B.val (q (x i)).toAdd (q (x j)).toAdd))
    {a b : E} (hu : a ∈ Subgroup.closure (Set.range x ∪ (D : Set E)))
    (hv : b ∈ Subgroup.closure (Set.range x ∪ (D : Set E))) :
    HasCoord D z ⁅a,b⁆ (B.val (q a).toAdd (q b).toAdd) := by
  have hn : ∀ t ∈ Set.range x ∪ (D : Set E), ∀ u ∈ D, t*u*t⁻¹ ∈ D := by
    rintro t (⟨i,rfl⟩|ht) u h
    · exact ha i u h
    · exact D.mul_mem (D.mul_mem ht h) (D.inv_mem ht)
  have hd : ∀ t ∈ Set.range x ∪ (D : Set E), ∀ u ∈ D,
      HasCoord D z ⁅t,u⁆ (B.val (q t).toAdd (q u).toAdd) := by
    intro t ht u h
    rw [hq u h,toAdd_one,map_zero]
    exact coord_zero (D.mul_mem (hn t ht u h) (D.inv_mem h))
  refine coord_left hz hn ?_ hu
  intro t ht
  refine coord_flip hz (coord_left hz hn ?_ hv)
  intro u h
  rcases ht with ⟨j,rfl⟩|ht
  · rcases h with ⟨i,rfl⟩|h
    · rcases lt_trichotomy i j with h'|rfl|h'
      · exact hc i j h'
      · rw [alt_self,commutatorElement_self]
        exact coord_zero D.one_mem
      · exact coord_flip hz (hc j i h')
    · exact coord_flip hz (hd _ (Or.inl ⟨j,rfl⟩) u h)
  · exact hd u h t ht

variable {W G H ι : Type*} [Group W] [Group G] [Group H] [LinearOrder ι]
  {f : W →* G} {f' : W →* H} {x : ι → G} {y : ι → H}
  {a : ι → MulAut W} {c c' : ι → ι → W} {r : Multiplicative C →* W}
  {g : MulAut G} {g' : MulAut H} {π : G →* Multiplicative V}
  {P : V ≃ₗ[K] V} {Q : C ≃ₗ[K] C}

/-- Paired letters and the diagonal of the fixed subgroup. -/
def paired (f : W →* G) (f' : W →* H) (x : ι → G) (y : ι → H) :=
  Subgroup.closure (Set.range (fun i => (x i, y i)) ∪ ((f.prod f').range : Set (G × H)))

/-- Agreement on all increasing basis pairs implies (11) everywhere. -/
theorem solutions_of_basis (b : Module.Basis ι K V)
    (h : ∀ i j, i < j → B.val (P (b i)) (P (b j)) = Q (B.val (b i) (b j))) :
    B ∈ solutions P Q := by
  have e : (B.val.comp P.toLinearMap).compl₂ P.toLinearMap = B.val.compr₂ Q.toLinearMap := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change B.val (P (b i)) (P (b j)) = Q (B.val (b i) (b j))
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact h i j hl
    · rw [alt_self,alt_self,map_zero]
    · rw [alt_swap B (P (b j)) (P (b i)),alt_swap B (b j) (b i),map_neg,h j i hl]
  exact (mem_solutions P Q B).mpr fun u v => LinearMap.congr_fun (LinearMap.congr_fun e u) v

variable [Finite G] [Finite H]

/-- Two realizations with common actions on W, common marked words and the
same commutators modulo C. The central differences belong to the solution
space of (11). Only the second copy of the central embedding is needed. -/
theorem paired_variation (b : Module.Basis ι K V) (δ : Upper ι → C)
    (h : ActionData f x a c) (h' : ActionData f' y a c')
    (hr : Function.Injective r) (hz : ∀ t, f' (r t) ∈ Subgroup.center H)
    (hπ : ∀ w, π (f w) = 1) (hb : ∀ i, (π (x i)).toAdd = b i)
    (hd : ∀ i j (hij : i < j), c' i j = c i j * r (ofAdd (δ ⟨(i,j),hij⟩)))
    (hw : ∀ i, (g (x i), g' (y i)) ∈ paired f f' x y)
    (hm : ∀ w, ∃ w', g (f w) = f w' ∧ g' (f' w) = f' w')
    (hp : ∀ i, (π (g (x i))).toAdd = P (b i))
    (hq : ∀ t, g' (f' (r (ofAdd t))) = f' (r (ofAdd (Q t)))) :
    (upperEquiv b).symm δ ∈ solutions P Q := by
  let B := (upperEquiv b).symm δ
  let D := (f.prod f').range
  let z : Multiplicative C →* G × H := (1 : Multiplicative C →* G).prod (f'.comp r)
  let q := π.comp (MonoidHom.fst G H)
  let X := fun i => (x i,y i)
  have hc : ∀ t, z t ∈ Subgroup.center (G × H) := by
    intro t
    rw [Subgroup.mem_center_iff]
    intro u
    apply Prod.ext
    · exact (mul_one u.1).trans (one_mul u.1).symm
    · exact Subgroup.mem_center_iff.mp (hz t) u.2
  have ha : ∀ i, ∀ u ∈ D, X i*u*(X i)⁻¹ ∈ D := by
    rintro i _ ⟨w,rfl⟩
    exact ⟨a i w, Prod.ext (h.act i w) (h'.act i w)⟩
  have hk : ∀ u ∈ D, q u = 1 := by
    rintro _ ⟨w,rfl⟩
    exact hπ w
  have ht : ∀ i j, i < j →
      HasCoord D z ⁅X i,X j⁆ (B.val (q (X i)).toAdd (q (X j)).toAdd) := by
    intro i j hij
    have he : B.val (b i) (b j) = δ ⟨(i,j),hij⟩ :=
      congrFun ((upperEquiv b).apply_symm_apply δ) ⟨(i,j),hij⟩
    change HasCoord D z _ (B.val (π (x i)).toAdd (π (x j)).toAdd)
    rw [hb,hb,he]
    refine ⟨_,⟨c i j,rfl⟩,Prod.ext ?_ ?_⟩
    · change ⁅x i,x j⁆ = f (c i j) * 1
      rw [h.comm,mul_one]
    · change ⁅y i,y j⁆ = f' (c i j) * f' (r (ofAdd (δ ⟨(i,j),hij⟩)))
      rw [← h'.comm,hd i j hij,map_mul]
  apply solutions_of_basis b
  intro i j hij
  obtain ⟨_,⟨w,rfl⟩,he⟩ := comm_words hc ha hk ht (hw i) (hw j)
  obtain ⟨u,hu,hu'⟩ := hm (c i j)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change ⁅g (x i),g (x j)⁆ = f w * 1 at h1
  change ⁅g' (y i),g' (y j)⁆ =
    f' w * f' (r (ofAdd (B.val (π (g (x i))).toAdd (π (g (x j))).toAdd))) at h2
  rw [← map_commutatorElement,← h.comm,hu,mul_one] at h1
  have huw := h.inj h1
  rw [← map_commutatorElement,← h'.comm,hd i j hij,map_mul,map_mul,hu',hq,huw,hp,hp] at h2
  have he' : B.val (b i) (b j) = δ ⟨(i,j),hij⟩ :=
    congrFun ((upperEquiv b).apply_symm_apply δ) ⟨(i,j),hij⟩
  change B.val (P (b i)) (P (b j)) = Q (B.val (b i) (b j))
  rw [he']
  exact ofAdd.injective (hr (h'.inj (mul_left_cancel h2))).symm

#print axioms paired_variation

end Porc.Variation

namespace Porc.Variation
open scoped commutatorElement
open Multiplicative Reconstruct Automorphism

variable {p d : ℕ} {K V C W G H : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup C] [Module K C] [Group W] [Group G] [Group H]

/-- A fiber in §6, fixing all data except the central commutator entries.
The named W is the common Frattini subgroup. The output bound works for
any such subgroup with the specified index and generators. -/
structure Frame (K V C W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup C] [Module K C] [Group W] (p d : ℕ) where
  basis : Module.Basis (Fin d) K V
  P : V ≃ₗ[K] V
  Q : C ≃ₗ[K] C
  incl : Multiplicative C →* W
  inj : Function.Injective incl
  action : Fin d → MulAut W
  residue : Upper (Fin d) → W
  power : Fin d → W
  mark : Fin d → Digits (fun _ : Fin d => p)
  offset : Fin d → W
  onW : W → W

variable {F : Frame K V C W p d} {g : MulAut G} {g' : MulAut H}
  {u v : Upper (Fin d) → C}

/-- Witness data for a marked group in a fixed fiber. -/
structure Realizes (F : Frame K V C W p d) (g : MulAut G) (u : Upper (Fin d) → C) where
  x : Fin d → G
  f : W →* G
  π : G →* Multiplicative V
  comm : Fin d → Fin d → W
  data : ActionData f x F.action comm
  entries : ∀ i j (h : i < j), comm i j = F.residue ⟨(i,j),h⟩ * F.incl (ofAdd (u ⟨(i,j),h⟩))
  central : ∀ t, f (F.incl t) ∈ Subgroup.center G
  ker : ∀ w, π (f w) = 1
  lifts : ∀ i, (π (x i)).toAdd = F.basis i
  power : ∀ i, x i ^ p = f (F.power i)
  words : ∀ i, g (x i) = word x (F.mark i) * f (F.offset i)
  onW : ∀ w, g (f w) = f (F.onW w)
  onV : ∀ i, (π (g (x i))).toAdd = F.P (F.basis i)
  onC : ∀ t, g (f (F.incl (ofAdd t))) = f (F.incl (ofAdd (F.Q t)))
  generates : Subgroup.closure (Set.range x) = ⊤
  size : p ^ d * Nat.card W = Nat.card G

theorem Realizes.paired_words (R : Realizes F g u) (S : Realizes F g' v) (i : Fin d) :
    (g (R.x i), g' (S.x i)) ∈ paired R.f S.f R.x S.x := by
  rw [R.words,S.words]
  let L := paired R.f S.f R.x S.x
  change (word R.x (F.mark i), word S.x (F.mark i)) * (R.f (F.offset i),S.f (F.offset i)) ∈ L
  apply L.mul_mem
  · rw [← pair_word]
    apply L.list_prod_mem
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    apply L.pow_mem
    exact Subgroup.subset_closure (k := Set.range (fun j => (R.x j,S.x j)) ∪
      ((R.f.prod S.f).range : Set (G × H))) (Or.inl ⟨j,rfl⟩)
  · exact Subgroup.subset_closure (k := Set.range (fun j => (R.x j,S.x j)) ∪
      ((R.f.prod S.f).range : Set (G × H))) (Or.inr ⟨F.offset i,rfl⟩)

variable [Finite G] [Finite H]

theorem Realizes.difference (R : Realizes F g u) (S : Realizes F g' v) :
    (upperEquiv F.basis).symm (v-u) ∈ solutions F.P F.Q := by
  refine paired_variation F.basis _ R.data S.data F.inj S.central R.ker R.lifts ?_
    (R.paired_words S) (fun w => ⟨F.onW w,R.onW w,S.onW w⟩) R.onV S.onC
  intro i j hij
  rw [S.entries i j hij,R.entries i j hij,mul_assoc,← map_mul,← ofAdd_add,
    Pi.sub_apply,add_sub_cancel]

/-- Equal entries recover an isomorphism intertwining the marked automorphisms. -/
theorem Realizes.iso (hp : 0 < p) (R : Realizes F g u) (S : Realizes F g' u) :
    ∃ e : G ≃* H, ∀ t, e (g t) = g' (e t) := by
  let D := (R.f.prod S.f).range
  let X := fun i => (R.x i,S.x i)
  have ht : Triangular D X (fun _ => p) := by
    refine ⟨fun _ => hp, ?_, ?_, ?_⟩
    · intro i
      apply le_later
      exact ⟨F.power i, Prod.ext (R.power i).symm (S.power i).symm⟩
    · rintro i _ ⟨w,rfl⟩
      apply le_later
      apply D.mul_mem
      · exact ⟨F.action i w, Prod.ext (R.data.act i w) (S.data.act i w)⟩
      · exact D.inv_mem ⟨w,rfl⟩
    · intro i j hij
      apply le_later
      have he : R.comm i j = S.comm i j := (R.entries i j hij).trans (S.entries i j hij).symm
      exact ⟨R.comm i j,Prod.ext (R.data.comm i j) (by rw [he]; exact S.data.comm i j)⟩
  let _ : Finite W := Finite.of_injective _ R.data.inj
  have hsize : (∏ _i : Fin d, p) * Nat.card D ≤ p ^ d * Nat.card W := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _
      (R.f.prod S.f).rangeRestrict_surjective)
  obtain ⟨e,he,hd⟩ := paired_reconstruction R.generates S.generates ht
    (hsize.trans_eq R.size) (hsize.trans_eq S.size)
  have hf (w : W) : e (R.f w) = S.f w := hd _ ⟨w,rfl⟩
  have hm : e.toMonoidHom.comp g.toMonoidHom = g'.toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense R.generates
    rintro _ ⟨i,rfl⟩
    change e (g (R.x i)) = g' (e (R.x i))
    rw [he,R.words,S.words,map_mul,hf]
    have hw := map_word e.toMonoidHom R.x (F.mark i)
    simp only [MulEquiv.coe_toMonoidHom,he] at hw
    rw [hw]
  exact ⟨e,fun z => DFunLike.congr_fun hm z⟩


/-- Number of pairwise nonisomorphic marked realizations in a fixed frame.
No consistency assertion for unrealized arrays is required. -/
theorem fiber_card [Finite C] {I : Type*} (hp : 0 < p)
    (A : I → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (α : ∀ i, MulAut (A i)) (entry : I → Upper (Fin d) → C)
    (R : ∀ i, Realizes F (α i) (entry i))
    (sep : ∀ i j, (∃ e : A i ≃* A j, ∀ t, e (α i t) = α j (e t)) → i = j) :
    Nat.card I ≤ Nat.card (solutions F.P F.Q) := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    obtain ⟨i₀⟩ := h
    let encode : I → solutions F.P F.Q := fun i =>
      ⟨_, (R i₀).difference (R i)⟩
    let _ : Finite (Alt K V C) := Finite.of_injective _ (upperEquiv F.basis (C := C)).injective
    apply Nat.card_le_card_of_injective encode
    intro i j he
    have h : entry i - entry i₀ = entry j - entry i₀ :=
      (upperEquiv F.basis).symm.injective (congrArg Subtype.val he)
    have hij : entry i = entry j := sub_left_inj.mp h
    exact sep i j ((R i).iso hp (hij.symm ▸ R j))

#print axioms Realizes.difference
#print axioms Realizes.iso
#print axioms fiber_card

end Porc.Variation
