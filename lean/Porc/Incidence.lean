import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
The incidence diagram in §7 in an ordered, normalized projective frame.
Both point and line labels range over projective classes of nonzero triples.
Incidence is vanishing of the homogeneous dot product. In particular, none of
the variables in the diagram are required to lie in a particular affine chart.
-/

namespace Porc.Incidence

open Projectivization Matrix

abbrev Plane (K : Type*) [Field K] := Projectivization K (Fin 3 → K)

variable {K : Type*} [Field K]

def aff (x y : K) : Plane K := Projectivization.mk K ![x,y,1] (by
  intro h
  have h₂ := congrFun h 2
  simp at h₂)

def dir (m : K) : Plane K := Projectivization.mk K ![1,m,0] (by
  intro h
  have h₀ := congrFun h 0
  simp at h₀)

def up (K : Type*) [Field K] : Plane K := Projectivization.mk K ![0,1,0] (by
  intro h
  have h₁ := congrFun h 1
  simp at h₁)

def graph (m b : K) : Plane K := Projectivization.mk K ![m,-1,b] (by
  intro h
  have h₁ := congrFun h 1
  simp at h₁)

def vert (a : K) : Plane K := Projectivization.mk K ![1,0,-a] (by
  intro h
  have h₀ := congrFun h 0
  simp at h₀)

def horizon (K : Type*) [Field K] : Plane K := Projectivization.mk K ![0,0,1] (by
  intro h
  have h₂ := congrFun h 2
  simp at h₂)

def Join (p q l : Plane K) : Prop := orthogonal p l ∧ orthogonal q l

def Meet (l m p : Plane K) : Prop := orthogonal p l ∧ orthogonal p m

@[simp] lemma aff_graph (x y m b : K) :
    orthogonal (aff x y) (graph m b) ↔ y = m*x+b := by
  simp [aff, graph, orthogonal_mk]
  constructor <;> intro h <;> linear_combination -h

@[simp] lemma aff_vert (x y a : K) :
    orthogonal (aff x y) (vert a) ↔ x = a := by
  simp [aff, vert, orthogonal_mk, sub_eq_zero, ← sub_eq_add_neg]

@[simp] lemma dir_graph (r m b : K) :
    orthogonal (dir r) (graph m b) ↔ r = m := by
  simp [dir, graph, orthogonal_mk, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

@[simp] lemma aff_horizon (x y : K) : ¬ orthogonal (aff x y) (horizon K) := by
  simp [aff, horizon, orthogonal_mk]

@[simp] lemma dir_horizon (r : K) : orthogonal (dir r) (horizon K) := by
  simp [dir, horizon, orthogonal_mk]

@[simp] lemma up_horizon : orthogonal (up K) (horizon K) := by
  simp [up, horizon, orthogonal_mk]

@[simp] lemma up_vert (a : K) : orthogonal (up K) (vert a) := by
  simp [up, vert, orthogonal_mk]

lemma aff_x_inj {x x' y y' : K} (h : aff x y = aff x' y') : x = x' := by
  apply (aff_vert x y x').mp
  rw [h]
  simp

/-! Unique joins. The calculations use arbitrary homogeneous coordinates for
the unknown line. -/

lemma join_aff_dir {a b m : K} {l : Plane K} (h : Join (aff a b) (dir m) l) :
    l = graph m (b-m*a) := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Join, aff, dir, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [graph, mk_eq_mk_iff']
    refine ⟨-v 1, ?_⟩
    funext i
    fin_cases i <;> simp
    · linear_combination -h.2
    · linear_combination -h.1 + a * h.2

lemma join_aff_up {a b : K} {l : Plane K} (h : Join (aff a b) (up K) l) :
    l = vert a := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Join, aff, up, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [vert, mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [h.2]
    linear_combination -h.1 + b * h.2

lemma join_left_right {b c : K} {l : Plane K}
    (h : Join (aff 0 b) (aff 1 c) l) : l = graph (c-b) b := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Join, aff, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [graph, mk_eq_mk_iff']
    refine ⟨-v 1, ?_⟩
    funext i
    fin_cases i <;> simp
    · linear_combination h.1 - h.2
    · linear_combination -h.1

lemma join_bottom_top {a : K} {l : Plane K}
    (h : Join (aff a 0) (aff a 1) l) : l = vert a := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Join, aff, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [vert, mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp
    · linear_combination h.1 - h.2
    · linear_combination -h.1

lemma join_directions {l : Plane K} (h : Join (dir 0) (up K) l) :
    l = horizon K := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Join, dir, up, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [horizon, mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    funext i
    fin_cases i <;> simp [h.1, h.2]

/-! Unique meets, allowing an arbitrary projective point in each case. -/

lemma meet_graph_vert {m b a : K} {p : Plane K} (h : Meet (graph m b) (vert a) p) :
    p = aff a (m*a+b) := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [Meet, graph, vert, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [aff, mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    funext i
    fin_cases i <;> simp
    · linear_combination -h.2
    · linear_combination h.1 - m * h.2

lemma meet_diagonal_axis {b : K} {p : Plane K} (h : Meet (graph (-1) b) (graph 0 0) p) :
    p = aff b 0 := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [Meet, graph, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [aff, mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    funext i
    fin_cases i <;> simp [h.2]
    linear_combination h.1 + h.2

lemma meet_horizontals {p : Plane K} (h : Meet (graph 0 0) (graph 0 1) p) :
    p = dir 0 := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [Meet, graph, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [dir, mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [h.1]
    linear_combination -h.1 - h.2

lemma meet_verticals {p : Plane K} (h : Meet (vert 0) (vert 1) p) :
    p = up K := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [Meet, vert, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [up, mk_eq_mk_iff']
    refine ⟨v 1, ?_⟩
    funext i
    fin_cases i <;> simp [h.1]
    linear_combination h.2 - h.1

lemma meet_horizon {m b : K} {p : Plane K} (h : Meet (horizon K) (graph m b) p) :
    p = dir m := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [Meet, horizon, graph, orthogonal_mk, vec3_dotProduct] at h
    simp at h
    rw [dir, mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [h.1]
    linear_combination h.2 - b * h.1

lemma axis_affine {p : Plane K} (hx : orthogonal p (graph 0 0))
    (hn : ¬orthogonal p (horizon K)) : ∃ z : K, p = aff z 0 := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [graph, horizon, orthogonal_mk, vec3_dotProduct] at hx hn
    simp at hx hn
    refine ⟨v 0 / v 2, ?_⟩
    rw [aff, mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    funext i
    fin_cases i <;> simp [hx, mul_div_cancel₀ _ hn]

/-- The four labelled frame points are parameters. -/
structure Frame (K : Type*) [Field K] where
  O : Plane K
  U : Plane K
  V : Plane K
  W : Plane K

def standard (K : Type*) [Field K] : Frame K where
  O := aff 0 0
  U := aff 1 0
  V := aff 0 1
  W := aff 1 1

/-- The other eleven points and all fifteen lines. No distinctness assumptions
are imposed on different labels. -/
@[ext]
structure Diagram (K : Type*) [Field K] where
  A : Plane K
  B : Plane K
  D : Plane K
  C : Plane K
  X : Plane K
  Y : Plane K
  Q : Plane K
  R : Plane K
  S : Plane K
  P : Plane K
  Z : Plane K
  OU : Plane K
  VW : Plane K
  OV : Plane K
  UW : Plane K
  AB : Plane K
  UV : Plane K
  WD : Plane K
  CA : Plane K
  XD : Plane K
  YA : Plane K
  OQ : Plane K
  XB : Plane K
  RA : Plane K
  SD : Plane K
  PB : Plane K

/-- Each field is an incidence or nonincidence test, with only the final
test of membership in the line CA left out. -/
structure Construction (f : Frame K) (d : Diagram K) : Prop where
  ou : Join f.O f.U d.OU
  vw : Join f.V f.W d.VW
  ov : Join f.O f.V d.OV
  uw : Join f.U f.W d.UW
  ou_off : ¬orthogonal f.V d.OU ∧ ¬orthogonal f.W d.OU
  vw_off : ¬orthogonal f.O d.VW ∧ ¬orthogonal f.U d.VW
  ov_off : ¬orthogonal f.U d.OV ∧ ¬orthogonal f.W d.OV
  uw_off : ¬orthogonal f.O d.UW ∧ ¬orthogonal f.V d.UW
  a : Meet d.OU d.VW d.A
  b : Meet d.OV d.UW d.B
  ab : Join d.A d.B d.AB
  uv : Join f.V f.U d.UV
  d_inf : Meet d.AB d.UV d.D
  wd : Join f.W d.D d.WD
  c : Meet d.WD d.OV d.C
  ca : Join d.C d.A d.CA
  x : orthogonal d.X d.OU
  x_off : ¬orthogonal d.X d.AB
  xd : Join d.X d.D d.XD
  y : Meet d.XD d.OV d.Y
  ya : Join d.Y d.A d.YA
  q : Meet d.YA d.UW d.Q
  oq : Join f.O d.Q d.OQ
  xb : Join d.X d.B d.XB
  r : Meet d.OQ d.XB d.R
  ra : Join d.R d.A d.RA
  s : Meet d.RA d.OV d.S
  sd : Join d.S d.D d.SD
  p : Meet d.SD d.OU d.P
  pb : Join d.P d.B d.PB
  z : Meet d.OQ d.PB d.Z

/-- The complete list of required point-line tests in the diagram. -/
def Valid (f : Frame K) (d : Diagram K) : Prop :=
  Construction f d ∧ orthogonal d.Z d.CA

def realize (z : K) : Diagram K where
  A := dir 0
  B := up K
  D := dir (-1)
  C := aff 0 2
  X := aff z 0
  Y := aff 0 z
  Q := aff 1 z
  R := aff z (z^2)
  S := aff 0 (z^2)
  P := aff (z^2) 0
  Z := aff (z^2) (z^3)
  OU := graph 0 0
  VW := graph 0 1
  OV := vert 0
  UW := vert 1
  AB := horizon K
  UV := graph (-1) 1
  WD := graph (-1) 2
  CA := graph 0 2
  XD := graph (-1) z
  YA := graph 0 z
  OQ := graph z 0
  XB := vert z
  RA := graph 0 (z^2)
  SD := graph (-1) (z^2)
  PB := vert (z^2)

theorem construction_realize (z : K) : Construction (standard K) (realize z) := by
  constructor <;> simp [Join, Meet, standard, realize] <;> ring

@[simp] theorem valid_realize (z : K) : Valid (standard K) (realize z) ↔ z^3 = 2 := by
  rw [Valid, and_iff_right (construction_realize z)]
  simp [realize]

/-- Conversely all coordinates are forced, including all unknown lines.
Only the affine parameter of X is free. -/
theorem construction_forces {d : Diagram K} (h : Construction (standard K) d) :
    ∃ z : K, d = realize z := by
  have hou : d.OU = graph 0 0 := by simpa using join_left_right h.ou
  have hvw : d.VW = graph 0 1 := by simpa using join_left_right h.vw
  have hov : d.OV = vert 0 := join_bottom_top h.ov
  have huw : d.UW = vert 1 := join_bottom_top h.uw
  have ha : d.A = dir 0 :=
    meet_horizontals (by simpa only [hou, hvw] using h.a)
  have hb : d.B = up K :=
    meet_verticals (by simpa only [hov, huw] using h.b)
  have hab : d.AB = horizon K :=
    join_directions (by simpa only [ha, hb] using h.ab)
  have huv : d.UV = graph (-1) 1 := by simpa using join_left_right h.uv
  have hd : d.D = dir (-1) :=
    meet_horizon (b := 1) (by simpa only [hab, huv] using h.d_inf)
  have hwd : d.WD = graph (-1) 2 := by
    have hw := h.wd
    rw [hd] at hw
    simpa [standard, one_add_one_eq_two] using join_aff_dir hw
  have hc : d.C = aff 0 2 := by
    have hm := h.c
    rw [hwd, hov] at hm
    simpa using meet_graph_vert hm
  have hca : d.CA = graph 0 2 := by
    have hj := h.ca
    rw [hc, ha] at hj
    simpa using join_aff_dir hj
  obtain ⟨z, hx⟩ := axis_affine (p := d.X) (by simpa only [hou] using h.x)
    (by simpa only [hab] using h.x_off)
  have hxd : d.XD = graph (-1) z := by
    have hj := h.xd
    rw [hx, hd] at hj
    simpa using join_aff_dir hj
  have hy : d.Y = aff 0 z := by
    have hm := h.y
    rw [hxd, hov] at hm
    simpa using meet_graph_vert hm
  have hya : d.YA = graph 0 z := by
    have hj := h.ya
    rw [hy, ha] at hj
    simpa using join_aff_dir hj
  have hq : d.Q = aff 1 z := by
    have hm := h.q
    rw [hya, huw] at hm
    simpa using meet_graph_vert hm
  have hoq : d.OQ = graph z 0 := by
    have hj := h.oq
    rw [hq] at hj
    simpa [standard] using join_left_right hj
  have hxb : d.XB = vert z :=
    join_aff_up (b := 0) (by simpa only [hx, hb] using h.xb)
  have hr : d.R = aff z (z^2) := by
    have hm := h.r
    rw [hoq, hxb] at hm
    simpa [pow_two] using meet_graph_vert hm
  have hra : d.RA = graph 0 (z^2) := by
    have hj := h.ra
    rw [hr, ha] at hj
    simpa using join_aff_dir hj
  have hs : d.S = aff 0 (z^2) := by
    have hm := h.s
    rw [hra, hov] at hm
    simpa using meet_graph_vert hm
  have hsd : d.SD = graph (-1) (z^2) := by
    have hj := h.sd
    rw [hs, hd] at hj
    simpa using join_aff_dir hj
  have hp : d.P = aff (z^2) 0 :=
    meet_diagonal_axis (by simpa only [hsd, hou] using h.p)
  have hpb : d.PB = vert (z^2) :=
    join_aff_up (b := 0) (by simpa only [hp, hb] using h.pb)
  have hz : d.Z = aff (z^2) (z^3) := by
    have hm := h.z
    rw [hoq, hpb] at hm
    simpa [pow_succ'] using meet_graph_vert hm
  exact ⟨z, Diagram.ext ha hb hd hc hx hy hq hr hs hp hz hou hvw hov huw hab huv hwd hca
    hxd hya hoq hxb hra hsd hpb⟩

theorem realize_injective : Function.Injective (realize : K → Diagram K) := by
  intro z z' h
  exact aff_x_inj (y := 0) (y' := 0) (congrArg Diagram.X h)

/-- For every affine choice of X there is exactly one completion before
the last incidence is tested. -/
theorem unique_completion (z : K) :
    ∃! d : Diagram K, Construction (standard K) d ∧ d.X = aff z 0 := by
  refine ⟨realize z, ⟨construction_realize z, rfl⟩, ?_⟩
  rintro d ⟨hd, hx⟩
  obtain ⟨w, rfl⟩ := construction_forces hd
  have hw : w = z := aff_x_inj (y := 0) hx
  rw [hw]

/-- The set of roots maps bijectively onto all labelled configurations
with the four prescribed frame coordinates. -/
noncomputable def rootEquiv (K : Type*) [Field K] :
    {z : K // z^3 = 2} ≃ {d : Diagram K // Valid (standard K) d} := by
  refine Equiv.ofBijective
    (fun z => ⟨realize z.val, (valid_realize _).mpr z.property⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (realize_injective (congrArg Subtype.val h))
  · rintro ⟨d, hd⟩
    obtain ⟨z, rfl⟩ := construction_forces hd.1
    exact ⟨⟨z, (valid_realize _).mp hd⟩, rfl⟩

theorem normalized_card (K : Type*) [Field K] :
    Nat.card {d : Diagram K // Valid (standard K) d} = Nat.card {z : K // z^3 = 2} :=
  Nat.card_congr (rootEquiv K).symm

#print axioms Porc.Incidence.unique_completion
#print axioms Porc.Incidence.rootEquiv
#print axioms Porc.Incidence.normalized_card

/-! Transport to arbitrary projective frames. -/

abbrev V3 (K : Type*) := Fin 3 → K
abbrev Change (K : Type*) [Field K] := V3 K ≃ₗ[K] V3 K

def proj (e : Change K) (p : Plane K) : Plane K :=
  Projectivization.map e.toLinearMap e.injective p

lemma proj_mk (e : Change K) (v : V3 K) (h : v ≠ 0) :
    proj e (Projectivization.mk K v h) =
    Projectivization.mk K (e v) (by simpa using h) := rfl

@[simp] theorem proj_symm (e : Change K) (p : Plane K) : proj e.symm (proj e p) = p := by
  induction p using Projectivization.ind with
  | h v hv => simp [proj_mk]

@[simp] theorem proj_symm' (e : Change K) (p : Plane K) : proj e (proj e.symm p) = p :=
  proj_symm e.symm p

def contragredient (e : Change K) : Change K :=
  ((dotProductEquiv K (Fin 3)).trans e.symm.dualMap).trans (dotProductEquiv K (Fin 3)).symm

lemma contragredient_symm (e : Change K) :
    contragredient e.symm = (contragredient e).symm := by
  ext w
  simp [contragredient]

lemma dot_contragredient (e : Change K) (u v : V3 K) :
    contragredient e u ⬝ᵥ e v = u ⬝ᵥ v := by
  change (dotProductEquiv K (Fin 3)) (contragredient e u) (e v) = _
  rw [contragredient, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  simp

lemma proj_incident (e : Change K) (p l : Plane K) :
    orthogonal (proj e p) (proj (contragredient e) l) ↔ orthogonal p l := by
  induction p using Projectivization.ind with
  | h v hv =>
    induction l using Projectivization.ind with
    | h w hw =>
      rw [orthogonal_comm, proj_mk, proj_mk, orthogonal_mk, dot_contragredient,
        dotProduct_comm, orthogonal_mk]

def Frame.change (f : Frame K) (e : Change K) : Frame K :=
  ⟨proj e f.O, proj e f.U, proj e f.V, proj e f.W⟩

def Diagram.change (d : Diagram K) (e : Change K) : Diagram K :=
  let p := proj e
  let l := proj (contragredient e)
  ⟨p d.A, p d.B, p d.D, p d.C, p d.X, p d.Y, p d.Q, p d.R, p d.S, p d.P, p d.Z,
    l d.OU, l d.VW, l d.OV, l d.UW, l d.AB, l d.UV, l d.WD, l d.CA,
    l d.XD, l d.YA, l d.OQ, l d.XB, l d.RA, l d.SD, l d.PB⟩

@[simp] theorem Frame.change_back (f : Frame K) (e : Change K) :
    (f.change e).change e.symm = f := by simp [Frame.change]

@[simp] theorem Diagram.change_back (d : Diagram K) (e : Change K) :
    (d.change e).change e.symm = d := by
  simp [Diagram.change, contragredient_symm]

theorem Valid.change {f : Frame K} {d : Diagram K} (h : Valid f d) (e : Change K) :
    Valid (f.change e) (d.change e) := by
  have hc := h.1
  have hz := h.2
  refine ⟨?_, ?_⟩
  · cases hc
    constructor <;> simp only [Join, Meet, Frame.change, Diagram.change, proj_incident]
      <;> assumption
  · simpa only [Diagram.change, proj_incident] using hz

noncomputable def coord (l : Plane K) : V3 K →ₗ[K] K := dotProductEquiv K (Fin 3) l.rep

theorem coord_incident (p l : Plane K) :
    orthogonal p l ↔ coord l p.rep = 0 := by
  have h := orthogonal_mk (show l.rep ≠ 0 from l.out.property) (show p.rep ≠ 0 from p.out.property)
  rw [mk_rep, mk_rep] at h
  exact orthogonal_comm.trans h

private def rows (u v w : V3 K →ₗ[K] K) : V3 K →ₗ[K] V3 K :=
  LinearMap.pi ![u, v, u+v-w]

private lemma rows_apply (u v w : V3 K →ₗ[K] K) (p : V3 K) :
    rows u v w p = ![u p, v p, u p + v p - w p] := by
  funext i
  fin_cases i <;> rfl

private lemma frame_span (f : V3 K →ₗ[K] V3 K) (o u v : V3 K)
    (ho : f o = ![0,0,1]) (hu : f u = ![1,0,1]) (hv : f v = ![0,1,1]) :
    Function.Surjective f := by
  intro p
  refine ⟨p 0 • u + p 1 • v + (p 2 - p 0 - p 1) • o, ?_⟩
  rw [map_add, map_add, map_smul, map_smul, map_smul, ho, hu, hv]
  funext i
  fin_cases i <;> simp

private lemma lift_frame (g : V3 K →ₗ[K] V3 K) (f : Frame K)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ho : g f.O.rep = a • ![0,0,1]) (hu : g f.U.rep = b • ![1,0,1])
    (hv : g f.V.rep = c • ![0,1,1]) (hw : g f.W.rep = ![1,1,1]) :
    ∃ e : Change K, f.change e = standard K := by
  have sur : Function.Surjective g :=
    frame_span g (a⁻¹ • f.O.rep) (b⁻¹ • f.U.rep) (c⁻¹ • f.V.rep)
      (by rw [map_smul, ho, inv_smul_smul₀ ha])
      (by rw [map_smul, hu, inv_smul_smul₀ hb])
      (by rw [map_smul, hv, inv_smul_smul₀ hc])
  let e : Change K := LinearEquiv.ofBijective g
    ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩
  have hm (p : Plane K) (x y d : K) (h : g p.rep = d • ![x,y,1]) :
      proj e p = aff x y := by
    conv_lhs => rw [← p.mk_rep]
    rw [proj_mk, aff, mk_eq_mk_iff']
    exact ⟨d, h.symm⟩
  refine ⟨e, ?_⟩
  rw [Frame.change, standard, hm f.O 0 0 a ho, hm f.U 1 0 b hu, hm f.V 0 1 c hv,
    hm f.W 1 1 1 (by simpa using hw)]

/-- The required nonincidences rule out degenerate frames. The dual forms
are normalized at W, and the resulting three rows send the given frame
to the standard affine square. -/
theorem Construction.normalize {f : Frame K} {d : Diagram K} (h : Construction f d) :
    ∃ e : Change K, f.change e = standard K := by
  let x := coord d.OV
  let y := coord d.OU
  let z := coord d.VW
  have xo : x f.O.rep = 0 := (coord_incident _ _).mp h.ov.1
  have xv : x f.V.rep = 0 := (coord_incident _ _).mp h.ov.2
  have xu : x f.U.rep ≠ 0 := mt (coord_incident _ _).mpr h.ov_off.1
  have xw : x f.W.rep ≠ 0 := mt (coord_incident _ _).mpr h.ov_off.2
  have yo : y f.O.rep = 0 := (coord_incident _ _).mp h.ou.1
  have yu : y f.U.rep = 0 := (coord_incident _ _).mp h.ou.2
  have yv : y f.V.rep ≠ 0 := mt (coord_incident _ _).mpr h.ou_off.1
  have yw : y f.W.rep ≠ 0 := mt (coord_incident _ _).mpr h.ou_off.2
  have zv : z f.V.rep = 0 := (coord_incident _ _).mp h.vw.1
  have zw : z f.W.rep = 0 := (coord_incident _ _).mp h.vw.2
  have zo : z f.O.rep ≠ 0 := mt (coord_incident _ _).mpr h.vw_off.1
  have zu : z f.U.rep ≠ 0 := mt (coord_incident _ _).mpr h.vw_off.2
  let t := z - (z f.U.rep / x f.U.rep) • x
  have tu : t f.U.rep = 0 := by simp [t, div_mul_cancel₀ _ xu]
  have tv : t f.V.rep = 0 := by simp [t, zv, xv]
  have to' : t f.O.rep ≠ 0 := by simp [t, xo, zo]
  have tw : t f.W.rep ≠ 0 := by simp [t, zw, zu, xu, xw]
  let g := rows ((x f.W.rep)⁻¹ • x) ((y f.W.rep)⁻¹ • y) ((t f.W.rep)⁻¹ • t)
  apply lift_frame g f (a := -((t f.W.rep)⁻¹ * t f.O.rep))
    (b := (x f.W.rep)⁻¹ * x f.U.rep) (c := (y f.W.rep)⁻¹ * y f.V.rep)
  · exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero tw) to')
  · exact mul_ne_zero (inv_ne_zero xw) xu
  · exact mul_ne_zero (inv_ne_zero yw) yv
  · simp [g, rows_apply, xo, yo]
  · simp [g, rows_apply, yu, tu]
  · simp [g, rows_apply, xv, tv]
  · simp [g, rows_apply, xw, yw, tw]

abbrev OrderedFrame (K : Type*) [Field K] :=
  {f : Frame K // ∃ e : Change K, f.change e = standard K}

abbrev Configurations (K : Type*) [Field K] :=
  {p : Frame K × Diagram K // Valid p.1 p.2}

noncomputable def normalizeFrame (f : OrderedFrame K) : Change K :=
  Classical.choose f.property

theorem normalizeFrame_spec (f : OrderedFrame K) :
    f.val.change (normalizeFrame f) = standard K := Classical.choose_spec f.property

noncomputable def frameLift (f : OrderedFrame K) : Change K :=
  (normalizeFrame f).symm

theorem frameLift_spec (f : OrderedFrame K) :
    (standard K).change (frameLift f) = f.val := by
  exact (congrArg (fun z => Frame.change z (normalizeFrame f).symm)
    (normalizeFrame_spec f).symm).trans (Frame.change_back _ _)

noncomputable def separateFrame (K : Type*) [Field K] :
    Configurations K ≃ OrderedFrame K × {d : Diagram K // Valid (standard K) d} where
  toFun c :=
    let f : OrderedFrame K := ⟨c.val.1, c.property.1.normalize⟩
    ⟨f, ⟨c.val.2.change (normalizeFrame f), by
      rw [← normalizeFrame_spec f]
      exact c.property.change _⟩⟩
  invFun x := ⟨⟨x.1.val, x.2.val.change (frameLift x.1)⟩, by
    change Valid x.1.val _
    rw [← frameLift_spec x.1]
    exact x.2.property.change _⟩
  left_inv c := Subtype.ext (Prod.ext rfl (Diagram.change_back _ _))
  right_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext (Diagram.change_back x.2.val (frameLift x.1)))

/-- All configurations, without a prescribed frame. -/
noncomputable def allEquiv (K : Type*) [Field K] :
    Configurations K ≃ OrderedFrame K × {z : K // z^3 = 2} :=
  (separateFrame K).trans (Equiv.prodCongr (Equiv.refl _) (rootEquiv K).symm)

def scaled (e : Change K) (a : Kˣ) : Change K :=
  e.trans (LinearEquiv.smulOfUnit a)

lemma scaled_apply (e : Change K) (a : Kˣ) (v : V3 K) :
    scaled e a v = (a : K) • e v := rfl

lemma proj_scaled (e : Change K) (a : Kˣ) (p : Plane K) :
    proj (scaled e a) p = proj e p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [proj_mk, proj_mk, mk_eq_mk_iff']
    exact ⟨a.val, rfl⟩

lemma Frame.scaled_change (f : Frame K) (e : Change K) (a : Kˣ) :
    f.change (scaled e a) = f.change e := by simp [Frame.change, proj_scaled]

private lemma same_aff {g e : Change K} {x y : K}
    (h : proj g (aff x y) = proj e (aff x y)) :
    ∃ a : Kˣ, g ![x,y,1] = (a : K) • e ![x,y,1] := by
  rw [aff, proj_mk, proj_mk, mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.symm⟩

private lemma v3_expand (v : V3 K) :
    v = v 0 • ![1,0,1] + v 1 • ![0,1,1] + (v 2 - v 0 - v 1) • ![0,0,1] := by
  funext i
  fin_cases i <;> simp

/-- The only ambiguity in the linear change realizing a frame is common
rescaling. This proof works over fields of every characteristic. -/
theorem same_frame {g e : Change K} (h : (standard K).change g = (standard K).change e) :
    ∃ a : Kˣ, g = scaled e a := by
  obtain ⟨a, ha⟩ := same_aff (g := g) (e := e) (x := 0) (y := 0) (congrArg Frame.O h)
  obtain ⟨b, hb⟩ := same_aff (g := g) (e := e) (x := 1) (y := 0) (congrArg Frame.U h)
  obtain ⟨c, hc⟩ := same_aff (g := g) (e := e) (x := 0) (y := 1) (congrArg Frame.V h)
  obtain ⟨d, hd⟩ := same_aff (g := g) (e := e) (x := 1) (y := 1) (congrArg Frame.W h)
  have sum : (![1,1,1] : V3 K) = ![1,0,1] + ![0,1,1] - ![0,0,1] := by
    funext i
    fin_cases i <;> simp
  have eq : (b : K) • ![1,0,1] + (c : K) • ![0,1,1] - (a : K) • ![0,0,1] =
      (d : K) • (![1,1,1] : V3 K) := by
    apply e.injective
    rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
        ← ha, ← hb, ← hc, ← hd, ← map_add, ← map_sub, ← sum]
  have hb' : b = d := Units.ext (by simpa using congrFun eq 0)
  have hc' : c = d := Units.ext (by simpa using congrFun eq 1)
  have ha' : a = d := Units.ext (by
    have hs := congrFun eq 2
    simp [hb', hc'] at hs
    linear_combination -hs)
  subst a b c
  refine ⟨d, ?_⟩
  apply LinearEquiv.ext
  intro x
  rw [v3_expand x, map_add, map_add, map_smul, map_smul, map_smul,
    hb, hc, ha]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  rfl

lemma scaled_injective (e : Change K) : Function.Injective (scaled e) := by
  intro a b hab
  have h := congrArg (fun f : Change K => f (e.symm ![0,0,1])) hab
  rw [scaled_apply, scaled_apply, e.apply_symm_apply] at h
  apply Units.ext
  simpa using congrFun h 2

/-- A lift of a frame to a linear transformation has one free unit. -/
noncomputable def frameEquiv (K : Type*) [Field K] :
    OrderedFrame K × Kˣ ≃ Change K := by
  refine Equiv.ofBijective (fun x => scaled (frameLift x.1) x.2) ⟨?_, ?_⟩
  · rintro ⟨f,a⟩ ⟨g,b⟩ h
    change scaled (frameLift f) a = scaled (frameLift g) b at h
    have he := congrArg (Frame.change (standard K)) h
    rw [Frame.scaled_change, Frame.scaled_change, frameLift_spec, frameLift_spec] at he
    have hfg : f = g := Subtype.ext he
    subst g
    exact Prod.ext rfl (scaled_injective _ h)
  · intro g
    let f : OrderedFrame K := ⟨(standard K).change g, ⟨g.symm, Frame.change_back _ _⟩⟩
    obtain ⟨a, ha⟩ := same_frame (g := g) (e := frameLift f) (frameLift_spec f).symm
    exact ⟨⟨f,a⟩, ha.symm⟩

theorem configurations_card (K : Type*) [Field K] :
    Nat.card (Configurations K) * Nat.card Kˣ =
      Nat.card (Change K) * Nat.card {z : K // z^3 = 2} := by
  rw [Nat.card_congr (allEquiv K), Nat.card_prod, ← Nat.card_congr (frameEquiv K),
    Nat.card_prod, mul_right_comm]

#print axioms Porc.Incidence.allEquiv
#print axioms Porc.Incidence.frameEquiv
#print axioms Porc.Incidence.configurations_card

/-- This is the cardinality identity in §7 with the scalar denominator
cleared. It needs no convention for a quotient group PGL. -/
theorem configurations_card_GL (K : Type*) [Field K] [Fintype K] :
    Nat.card (Configurations K) * (Fintype.card K - 1) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) * Nat.card {z : K // z^3 = 2} := by
  let E : Matrix.GeneralLinearGroup (Fin 3) K ≃ Change K :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V3 K))).toEquiv
  have h := configurations_card K
  rw [Nat.card_units, Nat.card_eq_fintype_card (α := K), ← Nat.card_congr E] at h
  exact h

theorem configurations_card_formula (K : Type*) [Field K] [Fintype K] :
    Nat.card (Configurations K) * (Fintype.card K - 1) =
      (∏ i : Fin 3, (Fintype.card K ^ 3 - Fintype.card K ^ i.val)) *
        Nat.card {z : K // z^3 = 2} := by
  rw [configurations_card_GL, Matrix.card_GL_field]

#print axioms Porc.Incidence.configurations_card_GL
#print axioms Porc.Incidence.configurations_card_formula

/-! Identifying the incidence condition with the dimension measured in
the dual of the three-dimensional space in §7. -/

open Module

abbrev DualSpace (K : Type*) [Field K] (r : ℕ) :=
  {W : Submodule K (Module.Dual K (V3 K)) // finrank K W = r}

private def dualProjective (K : Type*) [Field K] :
    Plane K ≃ Projectivization K (Module.Dual K (V3 K)) where
  toFun := Projectivization.map (dotProductEquiv K (Fin 3)).toLinearMap
    (dotProductEquiv K (Fin 3)).injective
  invFun := Projectivization.map (dotProductEquiv K (Fin 3)).symm.toLinearMap
    (dotProductEquiv K (Fin 3)).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]

noncomputable def pointEquiv (K : Type*) [Field K] : Plane K ≃ DualSpace K 1 :=
  (dualProjective K).trans (Projectivization.equivSubmodule K _)

private def annihilatorEquiv (K : Type*) [Field K] :
    {W : Submodule K (V3 K) // finrank K W = 1} ≃ DualSpace K 2 where
  toFun W := ⟨W.val.dualAnnihilator, by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W.val
    rw [W.property, show finrank K (V3 K) = 3 by simp [V3]] at h
    omega⟩
  invFun W := ⟨W.val.dualCoannihilator, by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W.val
    rw [W.property, show finrank K (V3 K) = 3 by simp [V3]] at h
    omega⟩
  left_inv _ := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv _ := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq

noncomputable def lineEquiv (K : Type*) [Field K] : Plane K ≃ DualSpace K 2 :=
  (Projectivization.equivSubmodule K _).trans (annihilatorEquiv K)

theorem orthogonal_iff_le (p l : Plane K) :
    orthogonal p l ↔ (pointEquiv K p).val ≤ (lineEquiv K l).val := by
  change orthogonal p l ↔ (dualProjective K p).submodule ≤ l.submodule.dualAnnihilator
  induction p using Projectivization.ind with
  | h v hv =>
    induction l using Projectivization.ind with
    | h w hw =>
      rw [orthogonal_mk, submodule_mk]
      change v ⬝ᵥ w = 0 ↔
        (Projectivization.map (dotProductEquiv K (Fin 3)).toLinearMap (dotProductEquiv K (Fin 3)).injective
          (Projectivization.mk K v hv)).submodule ≤ _
      rw [Projectivization.map_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_dualAnnihilator]
      constructor
      · intro h x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul]
        change a • (v ⬝ᵥ w) = 0
        rw [h, smul_zero]
      · exact fun h => h w (Submodule.mem_span_singleton_self _)

theorem finrank_meet (p l : Plane K) [Decidable (orthogonal p l)] :
    finrank K ((pointEquiv K p).val ⊓ (lineEquiv K l).val : Submodule K (Module.Dual K (V3 K))) =
      if orthogonal p l then 1 else 0 := by
  split_ifs with h
  · rw [inf_eq_left.mpr ((orthogonal_iff_le p l).mp h)]
    exact (pointEquiv K p).property
  · have hle := Submodule.finrank_mono
      (show (pointEquiv K p).val ⊓ (lineEquiv K l).val ≤ (pointEquiv K p).val from inf_le_left)
    rw [(pointEquiv K p).property] at hle
    by_contra hn
    have he := Submodule.eq_of_le_of_finrank_eq
      (show (pointEquiv K p).val ⊓ (lineEquiv K l).val ≤ (pointEquiv K p).val from inf_le_left)
      (by rw [(pointEquiv K p).property]; omega)
    exact h ((orthogonal_iff_le p l).mpr (inf_eq_left.mp he))

#print axioms Porc.Incidence.pointEquiv
#print axioms Porc.Incidence.lineEquiv
#print axioms Porc.Incidence.finrank_meet

/-! An indexed form of the same diagram for use with multiplicity tests.
The point order is O, U, V, W, A, B, D, C, X, Y, Q, R, S, P, Z.
The line order is OU, VW, OV, UW, AB, UV, WD, CA, XD, YA, OQ, XB, RA, SD, PB.
-/

structure Tests (r : Fin 15 → Fin 15 → Prop) : Prop where
  ou : r 0 0 ∧ r 1 0
  vw : r 2 1 ∧ r 3 1
  ov : r 0 2 ∧ r 2 2
  uw : r 1 3 ∧ r 3 3
  ou_off : ¬r 2 0 ∧ ¬r 3 0
  vw_off : ¬r 0 1 ∧ ¬r 1 1
  ov_off : ¬r 1 2 ∧ ¬r 3 2
  uw_off : ¬r 0 3 ∧ ¬r 2 3
  a : r 4 0 ∧ r 4 1
  b : r 5 2 ∧ r 5 3
  ab : r 4 4 ∧ r 5 4
  uv : r 2 5 ∧ r 1 5
  d_inf : r 6 4 ∧ r 6 5
  wd : r 3 6 ∧ r 6 6
  c : r 7 6 ∧ r 7 2
  ca : r 7 7 ∧ r 4 7
  x : r 8 0
  x_off : ¬r 8 4
  xd : r 8 8 ∧ r 6 8
  y : r 9 8 ∧ r 9 2
  ya : r 9 9 ∧ r 4 9
  q : r 10 9 ∧ r 10 3
  oq : r 0 10 ∧ r 10 10
  xb : r 8 11 ∧ r 5 11
  r_point : r 11 10 ∧ r 11 11
  ra : r 11 12 ∧ r 4 12
  s : r 12 12 ∧ r 12 2
  sd : r 12 13 ∧ r 6 13
  p : r 13 13 ∧ r 13 0
  pb : r 13 14 ∧ r 5 14
  z : r 14 10 ∧ r 14 14
  last : r 14 7

abbrev Arrays (K : Type*) [Field K] := (Fin 15 → Plane K) × (Fin 15 → Plane K)

def arrayEquiv (K : Type*) [Field K] : Arrays K ≃ Frame K × Diagram K where
  toFun x :=
    let p := x.1
    let l := x.2
    ⟨⟨p 0,p 1,p 2,p 3⟩, ⟨p 4,p 5,p 6,p 7,p 8,p 9,p 10,p 11,p 12,p 13,p 14,
      l 0,l 1,l 2,l 3,l 4,l 5,l 6,l 7,l 8,l 9,l 10,l 11,l 12,l 13,l 14⟩⟩
  invFun x :=
    let f := x.1
    let d := x.2
    ⟨![f.O,f.U,f.V,f.W,d.A,d.B,d.D,d.C,d.X,d.Y,d.Q,d.R,d.S,d.P,d.Z],
      ![d.OU,d.VW,d.OV,d.UW,d.AB,d.UV,d.WD,d.CA,d.XD,d.YA,d.OQ,d.XB,d.RA,d.SD,d.PB]⟩
  left_inv x := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv x := rfl

theorem tests_iff (x : Arrays K) :
    Tests (fun i j => orthogonal (x.1 i) (x.2 j)) ↔
      Valid (arrayEquiv K x).1 (arrayEquiv K x).2 := by
  constructor
  · intro h
    exact ⟨⟨h.ou,h.vw,h.ov,h.uw,h.ou_off,h.vw_off,h.ov_off,h.uw_off,
      h.a,h.b,h.ab,h.uv,h.d_inf,h.wd,h.c,h.ca,h.x,h.x_off,h.xd,h.y,h.ya,h.q,h.oq,h.xb,
      h.r_point,h.ra,h.s,h.sd,h.p,h.pb,h.z⟩, h.last⟩
  · rintro ⟨h, hz⟩
    exact ⟨h.ou,h.vw,h.ov,h.uw,h.ou_off,h.vw_off,h.ov_off,h.uw_off,
      h.a,h.b,h.ab,h.uv,h.d_inf,h.wd,h.c,h.ca,h.x,h.x_off,h.xd,h.y,h.ya,h.q,h.oq,h.xb,
      h.r,h.ra,h.s,h.sd,h.p,h.pb,h.z,hz⟩

abbrev Spaces (K : Type*) [Field K] := (Fin 15 → DualSpace K 1) × (Fin 15 → DualSpace K 2)

/-- This set is specified entirely by finranks of subspaces and their
intersections. It involves no projective-coordinate choices. -/
abbrev SpaceConfigurations (K : Type*) [Field K] :=
  {x : Spaces K // Tests (fun i j =>
    finrank K ((x.1 i).val ⊓ (x.2 j).val : Submodule K (Module.Dual K (V3 K))) = 1)}

noncomputable def spaceArrayEquiv (K : Type*) [Field K] : Arrays K ≃ Spaces K :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (pointEquiv K))
    (Equiv.arrowCongr (Equiv.refl _) (lineEquiv K))

theorem orthogonal_iff_finrank (p l : Plane K) :
    orthogonal p l ↔
      finrank K ((pointEquiv K p).val ⊓ (lineEquiv K l).val : Submodule K (Module.Dual K (V3 K))) = 1 := by
  classical
  by_cases h : orthogonal p l <;> simp [finrank_meet, h]

noncomputable def spaceConfigEquiv (K : Type*) [Field K] :
    SpaceConfigurations K ≃ Configurations K := by
  let I := {x : Arrays K // Tests (fun i j => orthogonal (x.1 i) (x.2 j))}
  let e : I ≃ Configurations K := (arrayEquiv K).subtypeEquiv tests_iff
  refine Equiv.trans (Equiv.symm (show I ≃ SpaceConfigurations K from ?_)) e
  refine (spaceArrayEquiv K).subtypeEquiv ?_
  intro x
  simp only [orthogonal_iff_finrank]
  rfl

theorem spaceConfigurations_card_GL (K : Type*) [Field K] [Fintype K] :
    Nat.card (SpaceConfigurations K) * (Fintype.card K - 1) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) * Nat.card {z : K // z^3 = 2} := by
  rw [Nat.card_congr (spaceConfigEquiv K)]
  exact configurations_card_GL K

#print axioms Porc.Incidence.spaceConfigEquiv
#print axioms Porc.Incidence.spaceConfigurations_card_GL

/-- After dividing by the centralizer factors attached to the frame space
and the thirty generator lines, each assignment contributes the root count
divided by $(q-1)^{31}$. -/
theorem spaceConfigurations_mass (K : Type*) [Field K] [Fintype K] :
    (Nat.card (SpaceConfigurations K) : ℚ) /
        ((Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) : ℚ) *
          ((Fintype.card K : ℚ) - 1)^30) =
      (Nat.card {z : K // z^3 = 2} : ℚ) / ((Fintype.card K : ℚ) - 1)^31 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hn : (Fintype.card K : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hq))
  have hg : (Nat.card (Matrix.GeneralLinearGroup (Fin 3) K) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := congrArg (fun a : ℕ => (a : ℚ)) (spaceConfigurations_card_GL K)
  simp only [Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one] at h
  rw [div_eq_div_iff (mul_ne_zero hg (pow_ne_zero _ hn)) (pow_ne_zero _ hn),
    pow_succ' _ 30, ← mul_assoc, h]
  ring

#print axioms Porc.Incidence.spaceConfigurations_mass
end Porc.Incidence
