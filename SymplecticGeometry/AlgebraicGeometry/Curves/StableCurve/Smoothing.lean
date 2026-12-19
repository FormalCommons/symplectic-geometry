/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Topology.Compactification.OnePoint.ScaledInversion
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Smoothing the nodes of a tree of spheres

The nodes of a tree of spheres `C : TreeCurve L` are smoothed here by plumbing, with one complex
parameter `t ≠ 0` for all of them, and the marks are followed in the coordinates of every
component as `t` tends to `0`.

For each branch `e` of the Serre graph of `C`, `TreeCurve.flagChart C e` is a Möbius
transformation of the component of the source of `e` that sends the flag point of `e` to `0`. The
plumbing map `TreeCurve.plumbing C t e` passes from the coordinate of the target of `e` to that of
its source: in the coordinates normalized by the flag charts of `e` and of its reverse, it is the
scaled inversion `u ↦ t / u` (`OnePoint.scaledInversion`), which glues the two sides of the node
by `u v = t`. Since the scaled inversion is an involution, the plumbing map of the reverse branch
is the inverse map (`TreeCurve.plumbing_rev`).

The tree is a spanning tree of itself (Tau Ceti's `TauCeti.SerreGraph.IsTree.spanningTree`), and
the weight of the path in the tree from `v` to `w`, for the plumbing maps of its branches, is the
transition map `TreeCurve.transition C t v w` from the coordinate of `w` to that of `v`. These
maps compose along the tree (`TreeCurve.transition_mul_transition`, from Tau Ceti's
`TauCeti.SerreGraph.SpanningTree.weight_path_mul_weight_path`), and across one branch the
transition map is its plumbing map (`TreeCurve.transition_src_tgt`, from
`TauCeti.SerreGraph.SpanningTree.weight_path_tgt`).

The coordinate `TreeCurve.plumbingCoord C t v i` of the mark of `i` on the component `v` is the
position of the mark on its own component, carried to `v` by the transition map. The coordinates
on two components differ by a transition map (`TreeCurve.plumbingCoord_eq_transition_smul`), so
for each `t` they are the positions of the marks on one sphere, read in different coordinates.

As `t` tends to `0`, the coordinate of the mark of `i` on `v` tends to its projection
`TreeCurve.pointToward C v i` onto `v` (`TreeCurve.tendsto_plumbingCoord`). The proof is an
induction on the distance from `v` to the component of the mark. If the path starts with the
branch `e` from `v` to `w`, the coordinate on `w` tends to the projection onto `w`, which is not
the flag point of the reverse of `e` (`TreeCurve.pointToward_eq_flagPoint_iff`); so the plumbing
map of `e` carries it to points tending to the flag point of `e`
(`TreeCurve.tendsto_plumbing_smul`, from `OnePoint.tendsto_scaledInversion_smul`), which is the
projection onto `v` (`TreeCurve.pointToward_eq_flagPoint`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.plumbing`: the plumbing map of a branch.
* `SymplecticGeometry.StableCurve.TreeCurve.transition`: the transition map between the
  coordinates of two components.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingCoord`: the coordinate of a mark on a
  component of the smoothed curve.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.plumbingCoord_eq_transition_smul`: the coordinates
  on two components differ by the transition map, a Möbius transformation.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_plumbingCoord`: as the parameter tends to
  `0`, the coordinates of the marks on a component tend to their projections onto it.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Plumbing maps and transition maps -/

/-- A Möbius transformation of the component of the source of the branch `e` that sends the flag
point of `e` to `0`. -/
def flagChart (e : (serreGraph C.data).E) : PGL(2, ℂ) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL
    (MulAction.exists_smul_eq PSL(2, ℂ) (flagPoint C.data e).2 ((0 : ℂ) : OnePoint ℂ)).choose

/-- The flag chart of a branch sends its flag point to `0`. -/
@[simp]
theorem flagChart_smul_flagPoint (e : (serreGraph C.data).E) :
    C.flagChart e • (flagPoint C.data e).2 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [flagChart, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]
  exact (MulAction.exists_smul_eq PSL(2, ℂ) _ _).choose_spec

/-- The inverse of the flag chart of a branch sends `0` to its flag point. -/
theorem inv_flagChart_smul_zero (e : (serreGraph C.data).E) :
    (C.flagChart e)⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (flagPoint C.data e).2 :=
  inv_smul_eq_iff.2 (C.flagChart_smul_flagPoint e).symm

/-- **The plumbing map of a branch.** For a unit `t` and a branch `e`, the Möbius transformation
from the coordinate of the target of `e` to that of its source which, after the flag points of the
reverse of `e` and of `e` are moved to `0` by their flag charts, is the scaled inversion
`u ↦ t / u`. -/
def plumbing (t : ℂˣ) (e : (serreGraph C.data).E) : PGL(2, ℂ) :=
  (C.flagChart e)⁻¹ * scaledInversion t * C.flagChart ((serreGraph C.data).rev e)

/-- The definition of the plumbing map. -/
theorem plumbing_def (t : ℂˣ) (e : (serreGraph C.data).E) : C.plumbing t e =
    (C.flagChart e)⁻¹ * scaledInversion t * C.flagChart ((serreGraph C.data).rev e) :=
  (rfl)

/-- **The plumbing map near the node.** As the units `t x` tend to `0`, if points `z x` of the
target of the branch `e` tend to a point `b` other than the flag point of the reverse of `e`, then
their images `C.plumbing (t x) e • z x` tend to the flag point of `e`. -/
theorem tendsto_plumbing_smul {α : Type*} {l : Filter α} {t : α → ℂˣ} {z : α → OnePoint ℂ}
    {b : OnePoint ℂ} (e : (serreGraph C.data).E) (ht : Tendsto t l (comap Units.val (𝓝 0)))
    (hz : Tendsto z l (𝓝 b)) (hb : b ≠ (flagPoint C.data ((serreGraph C.data).rev e)).2) :
    Tendsto (fun x ↦ C.plumbing (t x) e • z x) l (𝓝 (flagPoint C.data e).2) := by
  have hb' : C.flagChart ((serreGraph C.data).rev e) • b ≠ ((0 : ℂ) : OnePoint ℂ) := by
    rw [← C.flagChart_smul_flagPoint ((serreGraph C.data).rev e)]
    exact (MulAction.injective _).ne hb
  have h := (tendsto_scaledInversion_smul ht
    (hz.const_smul (C.flagChart ((serreGraph C.data).rev e))) hb').const_smul (C.flagChart e)⁻¹
  rw [inv_flagChart_smul_zero] at h
  simpa [plumbing_def, mul_smul] using h

/-- The plumbing map of the reverse of a branch is the inverse of its plumbing map. -/
theorem plumbing_rev (t : ℂˣ) (e : (serreGraph C.data).E) :
    C.plumbing t ((serreGraph C.data).rev e) = (C.plumbing t e)⁻¹ := by
  simp [plumbing_def, mul_assoc]

/-- **The transition map between two components.** For a unit `t` and components `v` and `w`,
the weight of the path in the tree from `v` to `w` for the plumbing maps of its branches: the
Möbius transformation from the coordinate of `w` to that of `v`. -/
def transition (t : ℂˣ) (v w : C.V) : PGL(2, ℂ) :=
  (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbing t e.val

/-- The definition of the transition map. -/
theorem transition_def (t : ℂˣ) (v w : C.V) : C.transition t v w =
    (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbing t e.val :=
  (rfl)

/-- Transition maps compose along the tree. -/
@[simp]
theorem transition_mul_transition (t : ℂˣ) (u v w : C.V) :
    C.transition t u v * C.transition t v w = C.transition t u w :=
  C.isTree.spanningTree.weight_path_mul_weight_path (fun e _ ↦ C.plumbing_rev t e) u v w

/-- The transition map from a component to itself is the identity. -/
@[simp]
theorem transition_self (t : ℂˣ) (v : C.V) : C.transition t v v = 1 :=
  mul_eq_right.1 (C.transition_mul_transition t v v v)

/-- The transition map from `w` to `v` is the inverse of the one from `v` to `w`. -/
@[simp]
theorem inv_transition (t : ℂˣ) (v w : C.V) : (C.transition t v w)⁻¹ = C.transition t w v :=
  inv_eq_of_mul_eq_one_right <| by rw [transition_mul_transition, transition_self]

/-- Across one branch, the transition map is the plumbing map of the branch. -/
theorem transition_src_tgt (t : ℂˣ) (e : (serreGraph C.data).E) :
    C.transition t ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) = C.plumbing t e := by
  have h := C.isTree.spanningTree.weight_path_tgt (wt := C.plumbing t)
    ((serreGraph C.data).src e) (e := e) (by simp) (C.plumbing_rev t e)
  have h1 := (C.transition_def t ((serreGraph C.data).src e) ((serreGraph C.data).src e)).symm.trans
    (C.transition_self t _)
  rw [h1, one_mul] at h
  exact (C.transition_def t _ _).trans h

/-! ### The coordinates of the marks -/

/-- **The coordinate of a mark on a component of the smoothed curve.** For a unit `t`, a component
`v` and a label `i`, the position of the mark of `i` on its own component, carried to the
coordinate of `v` by the transition map. -/
def plumbingCoord (t : ℂˣ) (v : C.V) (i : L) : OnePoint ℂ :=
  C.transition t v (C.marking.point i).1 • (C.marking.point i).2

/-- The definition of the coordinate of a mark. -/
theorem plumbingCoord_def (t : ℂˣ) (v : C.V) (i : L) :
    C.plumbingCoord t v i = C.transition t v (C.marking.point i).1 • (C.marking.point i).2 :=
  (rfl)

/-- **The coordinates on two components differ by a Möbius transformation**, the transition map
between them. -/
theorem plumbingCoord_eq_transition_smul (t : ℂˣ) (v w : C.V) (i : L) :
    C.plumbingCoord t v i = C.transition t v w • C.plumbingCoord t w i := by
  rw [plumbingCoord_def, plumbingCoord_def, smul_smul, transition_mul_transition]

/-- On the component of a mark, the coordinate of the mark is its position. -/
@[simp]
theorem plumbingCoord_fst (t : ℂˣ) (i : L) :
    C.plumbingCoord t (C.marking.point i).1 i = (C.marking.point i).2 := by
  rw [plumbingCoord_def, transition_self, one_smul]

/-- **The coordinates of the marks converge to their projections.** As the unit `t` tends to `0`,
the coordinate of the mark of `i` on the component `v` tends to the projection
`C.pointToward v i` of that mark onto `v`. -/
theorem tendsto_plumbingCoord (v : C.V) (i : L) :
    Tendsto (fun t ↦ C.plumbingCoord t v i) (comap Units.val (𝓝 0))
      (𝓝 (C.pointToward v i)) := by
  induction hn : (serreGraph C.data).dist v (C.marking.point i).1
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : (C.marking.point i).1 = v
  · subst hv
    simp only [plumbingCoord_fst, pointToward_fst]
    exact tendsto_const_nhds
  obtain ⟨e, hes, he⟩ := exists_crosses_of_fst_ne hv
  -- The path from `v` to the mark starts with `e`; its target is closer to the mark.
  have hdist :
      (serreGraph C.data).dist ((serreGraph C.data).tgt e) (C.marking.point i).1 < n := by
    have h1 := he.isBetween_tgt.dist_add_dist
    have h2 := he.dist_tgt
    have h3 := SerreGraph.dist_self (Γ := serreGraph C.data) v
    rw [hes] at h2
    omega
  have hw := ih _ hdist _ rfl
  -- The projection onto the target of `e` is not the flag point of the reverse of `e`.
  have hne : C.pointToward ((serreGraph C.data).tgt e) i ≠
      (flagPoint C.data ((serreGraph C.data).rev e)).2 := by
    rw [Ne, pointToward_eq_flagPoint_iff (SerreGraph.src_rev (serreGraph C.data) e)]
    exact fun h ↦ he.not_crosses_right (SerreGraph.crosses_rev.1 h)
  have hlim := C.tendsto_plumbing_smul e tendsto_id hw hne
  rw [← pointToward_eq_flagPoint hes he] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [C.plumbingCoord_eq_transition_smul t v ((serreGraph C.data).tgt e), ← hes,
    transition_src_tgt, id_eq]

end TreeCurve

end SymplecticGeometry.StableCurve

end
