import Porc.FrameActual
import Porc.FrameCount
import Porc.FrameBase
import Porc.Realization
import Porc.FrameLaw

/-! Counting marked groups with bounded distance between the Frattini
subgroup and the central elementary part of the derived subgroup.
Choose a reference Frattini group for each realized multiplication law.
A fixed inclusion and transversal eliminate all coordinate costs except
those already charged in Automorphism.slots. -/

set_option autoImplicit false
noncomputable section
namespace Porc.FrameEncode

open Defect Variation Automorphism GroupHistogram

variable {p d c t n A L : ℕ} [Fact p.Prime]

private abbrev Recorded (p d c : ℕ) [Fact p.Prime] (W : Type) [Group W] :=
  Variation.Frame (ZMod p) (Vec p d) (Vec p c) W p d

private def Matches {G W : Type} [Group G] [Group W] (g : MulAut G)
    (F : Recorded p d c W) : Prop :=
  ∃ (q : G ⧸ frattini G ≃* Multiplicative (Vec p d))
    (i : Multiplicative (Vec p c) ≃* centralDerived p G),
    F.P = inducedP (p := p) g q ∧ F.Q = inducedQ g i ∧
      ∃ u, Nonempty (Realizes F g u)

variable {I : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]

private theorem compare_fiber {Y : Type} (W : Y → Type) [∀ y, Group (W y)]
    (F : ∀ y, Recorded p d c (W y)) (g : ∀ i, MulAut (G i))
    (sep : ∀ i j, (∃ e : G i ≃* G j, ∀ t, e (g i t) = g j (e t)) → i = j)
    (f : I → Y) (hf : ∀ i, Matches (g i) (F (f i))) (x : I) :
    ∃ (q : G x ⧸ frattini (G x) ≃* Multiplicative (Vec p d))
      (i : Multiplicative (Vec p c) ≃* centralDerived p (G x)),
      Nat.card {u // f u = f x} ≤ Nat.card
        (solutions (inducedP (p := p) (g x) q) (inducedQ (g x) i)) := by
  obtain ⟨q,i,hP,hQ,_⟩ := hf x
  refine ⟨q,i,?_⟩
  rw [← hP,← hQ]
  have hr (a : {u // f u = f x}) : ∃ v, Nonempty (Realizes (F (f x)) (g a.val) v) := by
    obtain ⟨j,hj⟩ := a
    change ∃ v, Nonempty (Realizes (F (f x)) (g j) v)
    rw [← hj]
    obtain ⟨_,_,_,_,he⟩ := hf j
    exact he
  choose v hv using hr
  exact fiber_card (Fact.out : p.Prime).pos (fun a => G a.val) (fun a => g a.val)
    v (fun a => (hv a).some) (fun a b he => Subtype.ext (sep a.val b.val he))

private def Carrier (_o : Object n p) := Fin (p^n)

private instance (o : Object n p) : Group (Carrier o) := o.out.val.2
private instance (o : Object n p) : Finite (Carrier o) := inferInstanceAs (Finite (Fin (p^n)))

private def mark (o : Object n p) : MulAut (Carrier o) := automorphism o.out

set_option maxHeartbeats 700000 in
private theorem frame_injection {w δ : ℚ} (hn : Tail.minSize A ≤ n) (hL : Tail.bound A ≤ L)
    (h : Tail.Size n d w δ) (hb : Tail.Balanced n d w δ)
    (hc : (n : ℚ) - d - Tail.radius A Tail.budget ≤ c)
    (S : Finset (Object n p)) (hS : S ⊆ Excluded.missing n p L)
    {Y : Type} [Finite Y] (hY : Nat.card Y ≤ p ^ slots n d c)
    (W : Y → Type) [∀ y, Group (W y)] (F : ∀ y, Recorded p d c (W y))
    (f : S → Y) (hf : ∀ x : S,
      let _ : Group (Fin (p^n)) := x.val.out.val.2
      Matches (automorphism x.val.out) (F (f x))) :
    ∃ E : ℕ, Tail.Rejected A Tail.budget n E ∧ Nonempty (↥S ↪ (Fin E → Fin p)) := by
  let G : S → Type := fun x => Carrier x.val
  let g : ∀ x : S, MulAut (G x) := fun x => mark x.val
  have sep : ∀ i j, (∃ e : G i ≃* G j, ∀ t, e (g i t) = g j (e t)) → i = j := by
    rintro i j ⟨e,he⟩
    exact Subtype.ext (Endpoint.obj_eq_of_label (G := Carrier i.val) (g := g i)
      ⟨MulEquiv.refl _, fun _ => rfl⟩ ⟨e,he⟩)
  have hd : Module.finrank (ZMod p) (Vec p d) = d := by simp [Vec]
  have hdim : Module.finrank (ZMod p) (Vec p c) = c := by simp [Vec]
  exact encode_missing (V₀ := Vec p d) (C₀ := Vec p c) (w := w) (δ := δ)
    hn hL (by rwa [hd]) (by rwa [hd]) (by rwa [hd,hdim]) S hS f
    (by rwa [hd,hdim]) (compare_fiber W F g sep f hf)

set_option maxHeartbeats 900000 in
private theorem build (g : ∀ i, MulAut (G i))
    (hG : ∀ i, IsPGroup p (G i)) (hd : ∀ i, Nat.card (G i ⧸ frattini (G i)) = p^d)
    (ht : ∀ i, Nat.card (frattini (G i)) = p^t)
    (hc : ∀ i, Nat.card (centralDerived p (G i)) = p^c) (hct : c ≤ t) (hn : d+t=n) :
    ∃ (Y : Type) (_ : Finite Y) (B : Y → Type) (_ : ∀ y, Group (B y))
      (F : ∀ y, Recorded p d c (B y)) (f : I → Y),
      Nat.card Y ≤ p ^ slots n d c ∧ ∀ i, Matches (g i) (F (f i)) := by
  obtain ⟨M,hM,hm⟩ := FrameLaw.laws G hG ht hc hct
  let J := Set.range M
  choose r hr using fun j : J => j.property
  let W : J → Type := fun j => frattini (G (r j))
  let k := fun j : J => FrameActual.centralCoords (hc (r j))
  have hW (j : J) : Nat.card (W j) = p^t := ht (r j)
  choose incl hinj hcen hi using fun j : J => FrameCount.lift (hG (r j)) (k j)
  choose T hT using fun j : J => FrameCount.exists_T (hW j) hct (incl j) (hinj j) (hcen j)
  let Y := Σ j : J, {F // FrameBase.Good (d := d) (incl j) (T j) F}
  have hY : Nat.card Y ≤ p ^ slots n d c :=
    FrameCount.card hM hn hct W hW incl hinj hcen T hT
  let B : Y → Type := fun z => W z.1
  let F : ∀ z, Recorded p d c (B z) := fun z => z.2.val
  have hrep (a : I) : ∃ z : Y, Matches (g a) (F z) := by
    let j : J := ⟨M a,a,rfl⟩
    obtain ⟨e,he⟩ := hm (r j) a (hr j).symm
    obtain ⟨i,hi'⟩ := FrameCount.transport (hG a) (k j) (incl j) (hi j) e he
    let q := FrameActual.quotientCoords (hG a) (hd a)
    obtain ⟨F',good,hP,hQ,hu⟩ :=
      FrameActual.exists_frame (hG a) (g a) e q i (incl j) hi' (T j) (hT j)
    exact ⟨⟨j,F',good⟩,q,i,hP,hQ,hu⟩
  choose f hf using hrep
  exact ⟨Y,inferInstance,B,inferInstance,F,f,hY,hf⟩

set_option maxHeartbeats 900000 in
/-- DirectTail §6 for a whole fixed numerical stratum. The group laws,
marked frames, and embeddings in the finite code are constructed here. -/
theorem encode {w δ : ℚ} (hn : Tail.minSize A ≤ n) (hL : Tail.bound A ≤ L)
    (h : Tail.Size n d w δ) (hb : Tail.Balanced n d w δ)
    (hc : (n : ℚ) - d - Tail.radius A Tail.budget ≤ c)
    (S : Finset (Object n p)) (hS : S ⊆ Excluded.missing n p L)
    (hs : ∀ o ∈ S,
      let _ : Group (Fin (p^n)) := o.out.val.2
      Nat.card (Fin (p^n) ⧸ frattini (Fin (p^n))) = p^d ∧
      Nat.card (centralDerived p (Fin (p^n))) = p^c) :
    ∃ E : ℕ, Tail.Rejected A Tail.budget n E ∧ Nonempty (↥S ↪ (Fin E → Fin p)) := by
  rcases isEmpty_or_nonempty ↥S with hempty | hx
  · refine ⟨0,Tail.Rejected.abelian ?_,⟨⟨isEmptyElim,fun a => isEmptyElim a⟩⟩⟩
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨x⟩ := hx
  let G : S → Type := fun i => Carrier i.val
  let g : ∀ i : S, MulAut (G i) := fun i => mark i.val
  have hnG (i : S) : Nat.card (G i) = p^n := Nat.card_fin _
  have hG (i : S) : IsPGroup p (G i) := IsPGroup.of_card (hnG i)
  have hd (i : S) : Nat.card (G i ⧸ frattini (G i)) = p^d := (hs i.val i.property).1
  have hC (i : S) : Nat.card (centralDerived p (G i)) = p^c := (hs i.val i.property).2
  have hdc : d+c ≤ n := by
    have hsize := Defect.sizes (hnG x) (FrameActual.quotientCoords (hG x) (hd x))
      (FrameActual.centralCoords (hC x))
    simpa [Vec] using hsize
  have hdn : d + (n-d) = n := by omega
  have ht (i : S) : Nat.card (frattini (G i)) = p^(n-d) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos d)
    rw [← pow_add,hdn,← hnG i,← hd i,← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  obtain ⟨Y,hfin,B,hgroup,F,f,hY,hf⟩ :=
    build g hG hd ht hC (by omega) hdn
  exact frame_injection hn hL h hb hc S hS hY B F f hf

#print axioms encode

end Porc.FrameEncode
