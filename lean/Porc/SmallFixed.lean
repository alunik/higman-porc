import Porc.CentralLaws
import Porc.CentralPowers
import Porc.KeepCenter
import Porc.PivotSelection
import Porc.SmallArrays

/-!
DirectTail §5.2. On one fiber of the inner code, identify the derived
subgroups with that of a reference group. The identifications preserve
both central cuts and the outer actions modulo the smaller cut.
-/

set_option autoImplicit false
noncomputable section
namespace Porc.SmallFixed
open Reconstruct Defect PivotSelection
open scoped commutatorElement

universe uG
variable {I : Type*} [Finite I] [Nonempty I] {p n d d₀ w u v : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem bound (G : I → Type uG) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (g : ∀ i, MulAut (G i)) (a : ∀ i, Fin d → G i)
    (Y : ∀ i, Subgroup (G i)) [∀ i, (Y i).Normal]
    (hp : n+1 < p) (h₀ : d₀ ≤ d)
    (hn : ∀ i, Nat.card (G i) = p^n)
    (hW : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hC : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u))
    (hY : ∀ i, Nat.card (Y i) = p^(w-v))
    (hle : ∀ i, Y i ≤ centralDerived p (G i)) (huv : u ≤ v) (hvw : v ≤ w)
    (hQ : ∀ i, centralDerived p (G i ⧸ Y i) = (centralDerived p (G i)).map (QuotientGroup.mk' (Y i)))
    (hx : ∀ i, Subgroup.closure (Set.range (a i)) = ⊤)
    (hs : ∀ i, ∀ k : Fin d, k.val < d₀ → a i k ^ p ∈ commutator (G i))
    (hspan : ∀ i, Subgroup.closure (Set.range
      (fun ij : Fin d × Fin d => ⁅a i ij.1,a i ij.2⁆)) = commutator (G i))
    (he : ∀ j i, ∃ e : commutator (G j) ≃* commutator (G i),
      (∀ z, (e z).val ∈ centralDerived p (G i) ↔ z.val ∈ centralDerived p (G j)) ∧
      (∀ z, (e z).val ∈ Y i ↔ z.val ∈ Y j) ∧
      ∀ k z, ((e (CentralLaws.action (a j k) z))⁻¹ * CentralLaws.action (a i k) (e z)).val ∈ Y i)
    (hsep : ∀ i j, (∃ e : G i ≃* G j, ∀ z, e (g i z) = g j (e z)) → i = j) :
    ∃ (Q : Type uG) (_ : Group Q) (_ : Finite Q) (A' : Fin d → MulAut Q),
      Nat.card Q = p^v ∧ xSize p Q + tSize p Q + kSize p A' = u ∧
      Nat.card I ≤ p^(d+n*d+w*d+(slots p d₀ A' + (w-v)*d.choose 2 + (w-v)*CyclicRank.pZero u)+n*d) := by
  classical
  let j := Classical.choice (inferInstance : Nonempty I)
  let W := commutator (G j)
  let C := (centralDerived p (G j)).subgroupOf W
  let N := (Y j).subgroupOf W
  have hCW (i : I) : centralDerived p (G i) ≤ commutator (G i) :=
    fun _ hz => (mem_centralDerived.mp hz).1
  have hNC : N ≤ C := fun _ hz => hle j hz
  have hN : Nat.card N = p^(w-v) :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe ((hle j).trans (hCW j))).toEquiv).trans (hY j)
  have hcard : Nat.card C = p^(w-u) :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hCW j)).toEquiv).trans (hC j)
  have hc : C.index = p^u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos : 0 < Nat.card C)
    rw [C.card_mul_index, hcard, ← pow_add, Nat.sub_add_cancel (huv.trans hvw)]
    exact hW j
  have hq : Nat.card (↥W ⧸ N) = p^v := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card N)
    rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, hN, ← pow_add,
      Nat.add_sub_of_le hvw]
    exact hW j
  have hqC (i : I) : Nat.card (centralDerived p (G i ⧸ Y i)) = p^(w-(w-v)-u) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card (Y i))
    rw [hQ, KeepCenter.card_image _ _ (hle i), hC, hY, ← pow_add,
      show w-(w-v)-u+(w-v) = w-u by omega]
  choose e heC heY heA using he j
  let f (i : I) := (commutator (G i)).subtype.comp (e i).toMonoidHom
  have hf (i : I) : (f i).range = commutator (G i) := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact (e i v).property
    · intro hz
      exact ⟨(e i).symm ⟨z,hz⟩, congrArg Subtype.val ((e i).apply_symm_apply ⟨z,hz⟩)⟩
  have hfC (i : I) : (centralDerived p (G i)).comap (f i) = C :=
    Subgroup.ext fun z => heC i z
  have hfY (i : I) : N.map (f i) = Y i := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (heY i v).mpr hv
    · intro hz
      have hz' : z ∈ (f i).range := by rw [hf]; exact hCW i (hle i hz)
      obtain ⟨v,rfl⟩ := hz'
      exact ⟨v,(heY i v).mp hz,rfl⟩
  let A (i : I) (k : Fin d) : MulAut W :=
    ((e i).trans (CentralLaws.action (a i k))).trans (e i).symm
  let c (i : I) (k l : Fin d) : W := (e i).symm (CentralLaws.arr (a i k) (a i l))
  have hA (i : I) (k : Fin d) (z : W) :
      e i (A i k z) = CentralLaws.action (a i k) (e i z) :=
    (e i).apply_symm_apply _
  have ha (i : I) : ActionData (f i) (a i) (A i) (c i) := by
    refine ⟨Subtype.val_injective.comp (e i).injective, ?_, ?_⟩
    · intro k z
      exact congrArg Subtype.val (hA i k z)
    · intro k l
      exact congrArg Subtype.val ((e i).apply_symm_apply (CentralLaws.arr (a i k) (a i l)))
  have hdiff (i i' : I) (k : Fin d) (z : W) : (A i k z)⁻¹ * A i' k z ∈ N := by
    have h (r : I) : (CentralLaws.action (a j k) z)⁻¹ * A r k z ∈ N := by
      refine (heY r ((CentralLaws.action (a j k) z)⁻¹ * A r k z)).mp ?_
      rw [map_mul,map_inv,hA]
      exact heA r k z
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      N.mul_mem (N.inv_mem (h i)) (h i')
  have hgen (i : I) : Subgroup.closure (Set.range (Function.uncurry (c i))) = ⊤ := by
    apply Subgroup.map_injective (ha i).inj
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, hf]
    refine Eq.trans ?_ (hspan i)
    exact congrArg (fun r => Subgroup.closure (Set.range r))
      (funext fun kl => (ha i).comm kl.1 kl.2)
  obtain ⟨A', hsize, harr⟩ := SmallArrays.arrays C N Y hn (hW j) hc hN hNC
    (show u ≤ w-(w-v) by omega) hqC (by omega) h₀ ha hf hx hfY hfC hgen hdiff
  exact ⟨↥W ⧸ N, inferInstance, inferInstance, A', hq, hsize,
    CentralPowers.marked G g hp (hW j) hn hW f hf a hx hs A c ha harr hsep⟩

#print axioms bound
end Porc.SmallFixed
