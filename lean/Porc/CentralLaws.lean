import Porc.TwoCuts
import Porc.Reconstruct
import Porc.Defect

/-! DirectTail §5.1. Record the derived subgroup law in normal words.
Conjugation of a letter changes it by a word in later letters only, and
fixes all letters in the central elementary tail. -/
set_option autoImplicit false
noncomputable section
namespace Porc.CentralLaws

open Reconstruct Defect
open scoped commutatorElement

variable {G : Type*} [Group G] {p d w x u : ℕ}

def action (a : G) : MulAut (commutator G) :=
  MulAut.conjNormal (H := commutator G) a

def arr (a b : G) : commutator G :=
  ⟨⁅a,b⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩

theorem data (a : Fin d → G) :
    ActionData (commutator G).subtype a (fun i => action (a i)) (fun i j => arr (a i) (a j)) :=
  ⟨Subtype.val_injective, fun _ _ => rfl, fun _ _ => rfl⟩

private abbrev Slots (w u : ℕ) := Σ i : Fin u, Fin (w-(i.val+1))

private theorem card_slots (huw : u ≤ w) :
    Nat.card (Slots w u) = w.choose 2 - (w-u).choose 2 := by
  rw [Slots,Nat.card_sigma]
  simp only [Nat.card_fin]
  suffices h : (∑ i : Fin u, (w-(i.val+1))) + (w-u).choose 2 = w.choose 2 by omega
  induction u with
  | zero => simp
  | succ u ih =>
    have h := ih (by omega)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [show w-u = (w-(u+1))+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right] at h
    change (∑ i : Fin u, (w-(i.val+1))) + ((w-(u+1)) + (w-(u+1)).choose 2) = w.choose 2 at h
    omega

abbrev Digs (p w : ℕ) := Digits (fun _ : Fin w => p)

theorem word_letter (b : Fin w → G) (a : Digs p w) (k : Fin w)
    (ha : ∀ j, (a j).val = if j = k then 1 else 0) :
    word b a = b k := by
  induction w with
  | zero => exact Fin.elim0 k
  | succ w ih =>
    rw [word_head]
    cases k using Fin.cases with
    | zero =>
      rw [ha,ite_eq_left rfl,pow_one]
      have hh (i : Fin w) : (a i.succ).val = 0 := by simp [ha]
      simp [word,hh]
    | succ k =>
      rw [ha,ite_eq_right (Fin.succ_ne_zero k).symm,pow_zero,one_mul]
      exact ih (fun i => b i.succ) (fun i => a i.succ) k (fun i => by simp [ha])

variable [Fact p.Prime]

def letter (k : Fin w) : Digs p w :=
  fun j => ⟨if j = k then 1 else 0,by split; exact (Fact.out : p.Prime).one_lt; exact (Fact.out : p.Prime).pos⟩

private def select (huw : u ≤ w) (r : Fin w → Digs p w) (a : Slots w u) : Fin p :=
  r ⟨a.1.val,lt_of_lt_of_le a.1.isLt huw⟩ ⟨a.1.val+1+a.2.val,by have := a.2.isLt; omega⟩

omit [Fact p.Prime] in
private theorem select_eq (huw : u ≤ w) {r s : Fin w → Digs p w}
    (hr : ∀ k j, j.val < k.val+1 → (r k j).val = 0)
    (hs : ∀ k j, j.val < k.val+1 → (s k j).val = 0)
    (he : select huw r = select huw s) (k : Fin w) (hk : k.val < u) : r k = s k := by
  funext j
  by_cases hj : j.val < k.val+1
  · exact Fin.ext ((hr k j hj).trans (hs k j hj).symm)
  have h := congrFun he ⟨⟨k.val,hk⟩,⟨j.val-(k.val+1),by dsimp; omega⟩⟩
  have hval : k.val+1+(j.val-(k.val+1)) = j.val := by omega
  have hjj : (⟨k.val+1+(j.val-(k.val+1)), by omega⟩ : Fin w) = j := Fin.ext hval
  rw [← hjj]
  exact h

omit [Fact p.Prime] in
theorem letters_generate {b : Fin w → G} (hb : CentralCoordinates p (commutator G) b)
    (z : Fin w → commutator G) (hz : ∀ k, (z k).val = b k) :
    Subgroup.closure (Set.range z) = ⊤ := by
  have hmap : (Subgroup.closure (Set.range z)).map (commutator G).subtype = commutator G := by
    rw [MonoidHom.map_closure, ← Set.range_comp,
      show (commutator G).subtype ∘ z = b from funext hz,← tail_zero,hb.generate]
  refine top_unique fun v _ => ?_
  obtain ⟨t,ht,he⟩ := (show v.val ∈ (Subgroup.closure (Set.range z)).map
    (commutator G).subtype by rw [hmap]; exact v.property)
  exact (show t = v from Subtype.ext he) ▸ ht

theorem action_formula (a : G) (v z : commutator G)
    (he : v.val = ⁅a,z.val⁆) : action a z = v * z := by
  apply Subtype.ext
  change a * z.val * a⁻¹ = v.val * z.val
  rw [he,← MulAut.conj_apply,conj_eq_commutatorElement_mul]

set_option maxHeartbeats 800000 in
/-- The common code fixes the law of the derived subgroup and all the
actions of the outer letters, including their simultaneous identification.
The letters need not generate for this counting step. -/
theorem bound {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (a : ∀ i, Fin d → G i) (hG : ∀ i, IsPGroup p (G i))
    (hw : ∀ i, Nat.card (commutator (G i)) = p^w)
    (hz : ∀ i, Nat.card (Subgroup.center (commutator (G i))) = p^(w-x))
    (hc : ∀ i, Nat.card (centralDerived p (G i)) = p^(w-u)) (hxu : x ≤ u) (huw : u ≤ w) :
    ∃ (Y : Type) (_ : Finite Y) (code : I → Y),
      Nat.card Y ≤ p^(w*w+w*x.choose 2 + d*(w.choose 2 - (w-u).choose 2)) ∧
      ∀ i j, code i = code j → ∃ e : commutator (G i) ≃* commutator (G j),
        ∀ k z, e (action (a i k) z) = action (a j k) (e z) := by
  have hp := (Fact.out : p.Prime).pos
  choose b hb _ _ hZ hC using fun i => coordinates_derived (hG i) hxu huw
    (hw i) ((derivedCenter_card _).trans (hz i)) (hc i)
  choose e he using fun i => (hb i).word_equiv hp (hw i)
  let M : I → InnerLaw p w := fun i v t => (e i).symm (e i v * e i t)
  have hM (i : I) (v t : Digs p w) :
      e i (M i v t) = e i v * e i t := (e i).apply_symm_apply _
  have hcard : Nat.card (Set.range M) ≤ p^(w*w+w*x.choose 2) := by
    apply inner_laws_bound G (fun i => commutator (G i)) b M (hxu.trans huw) hp hb hw hZ
    intro i v t
    rw [← he i,← he i,← he i,hM]
    rfl
  choose r hr hzero using fun i (l : Fin d) (k : Fin w) =>
    ((hb i).triangular hp).exists_word_tail ((hb i).action k (a i l))
  let Y := Set.range M × (Fin d → Slots w u → Fin p)
  let code : I → Y := fun i => (⟨M i,i,rfl⟩,fun l => select huw (r i l))
  refine ⟨Y,inferInstance,code,?_,?_⟩
  · rw [show Nat.card Y = Nat.card (Set.range M) * Nat.card (Fin d → Slots w u → Fin p)
        from Nat.card_prod _ _, Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,
        card_slots huw,← pow_mul,Nat.mul_comm _ d,pow_add]
    exact Nat.mul_le_mul_right _ hcard
  · intro i j hcode
    have hmul : M i = M j := congrArg (fun z : Y => z.1.val) hcode
    let f := (e i).symm.trans (e j)
    have hf (v : Digs p w) : f (e i v) = e j v := by simp [f]
    have hm : ∀ v t, f (v*t) = f v * f t := by
      intro v t
      obtain ⟨v,rfl⟩ := (e i).surjective v
      obtain ⟨t,rfl⟩ := (e i).surjective t
      rw [← hM i,hf,hf,hf,hmul,hM]
    let E : commutator (G i) ≃* commutator (G j) := ⟨f,hm⟩
    have hE (v : Digs p w) : E (e i v) = e j v := hf v
    let z := fun (s : I) (k : Fin w) => e s (letter k)
    have hz' (s : I) (k : Fin w) : (z s k).val = b s k :=
      (he s (letter k)).trans (word_letter _ _ _ (fun _ => rfl))
    have hEz (k : Fin w) : E (z i k) = z j k := hE _
    refine ⟨E,?_⟩
    intro l
    have ha (s : I) (k : Fin w) :
        action (a s l) (z s k) = e s (r s l k) * z s k :=
      action_formula _ _ _ (by rw [he,hr,hz'])
    have hfix (s : I) (k : Fin w) (hk : u ≤ k.val) :
        action (a s l) (z s k) = z s k := by
      rw [action_formula _ 1 _ (by rw [hz',hC s _ k hk]; rfl),one_mul]
    have hh : E.toMonoidHom.comp (action (a i l)).toMonoidHom =
        (action (a j l)).toMonoidHom.comp E.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense (letters_generate (hb i) (z i) (hz' i))
      rintro _ ⟨k,rfl⟩
      change E (action (a i l) (z i k)) = action (a j l) (E (z i k))
      by_cases hk : k.val < u
      · have hr' := select_eq huw (hzero i l) (hzero j l)
          (congrArg (fun z : Y => z.2 l) hcode) k hk
        rw [ha,map_mul,hE,hEz,ha,hr']
      · rw [hfix i k (le_of_not_gt hk),hEz,hfix j k (le_of_not_gt hk)]
    exact fun v => DFunLike.congr_fun hh v

#print axioms bound
#print axioms data
end Porc.CentralLaws
