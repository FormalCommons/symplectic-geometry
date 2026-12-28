/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark
public import SymplecticGeometry.Topology.Constructions.Subtype
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regluing a stable tree of spheres

The labels are `K ⊕ M`: the marks `inl k` stay where they are and the marks `inr j` move. Let
`C : TreeCurve (K ⊕ M)` be a stable tree of spheres, `y` homogeneous coordinates of its special
points, `Z e` the matrices of Möbius coordinates at the branches `e` of its nodes, `σ e` node
positions, `τ f` gluing parameters, one for each node, and `x j` homogeneous coordinates of the
marks `inr j`. The marks `inl k` keep their coordinates `y (inr (inl k))`
(`TreeCurve.reglueMarks`). The regluing `TreeCurve.reglueBase C hC y Z σ τ x` is the point of
`Moduli (K ⊕ M)` whose cross ratio at a quadruple `q` is that of the vectors of the marks on
`TreeCurve.plumbComponent C q`, computed with the branch matrices of the moved coordinate
matrices `Z e * !![1, σ e; 0, 1]` (`TreeCurve.reglueCrossRatios`), wherever these cross ratios
lie in `moduliSet (K ⊕ M)`, and the point `C.toModuli hC` of the tree elsewhere
(`Subtype.mkD`), as `TreeCurve.plumb` is defined for the plumbing matrices.

Near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, for invertible `Z` and coordinates `y` as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, the cross ratios lie in
`moduliSet (K ⊕ M)` (`TreeCurve.eventually_coe_reglueBase`), and the regluing is continuous in
`((σ, τ), x)`, through the nodes where some `τ f = 0` included
(`TreeCurve.eventually_continuousAt_reglueBase`). Both follow from the statements of
`Smooth/Plumbing/Branch.lean` for all the marks, composed with the continuous map that adds the
fixed coordinates of the marks `inl k`, and the continuity then follows from
`ContinuousAt.subtype_mkD`, as `TreeCurve.eventually_continuousAt_plumb` does.

At node positions `0` and gluing parameters `0`, if `y` are coordinates of the actual special
points of `C`, the regluing is `remarkBase` (`Smooth/Remark.lean`) at the position over
`C.toModuli hC` given by the points `ofHomogeneous (x j)` of the components of the marks `inr j`
(`TreeCurve.fiberSmoothPoints`), for `x` near `x₀`
(`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`). Near `x₀` the coordinates of distinct
special points of a component stay independent (`TreeCurve.eventually_eq_of_det_eq_zero`). The
cross ratios are then those of the tree with its special points moved to the points of their
coordinates (`TreeCurve.branchCrossRatios_zero_eq_crossRatios`), which are those
of the tree `C.moveMarks` with the marks `inr j` moved within their components
(`TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks`); that tree is stable
(`TreeCurve.isStable_moveMarks_iff`) and gives the cross ratios of `remarkBase` at that position
(`coe_remarkBase_fiberSmoothPoints`).

The regluing with an extra point `TreeCurve.reglueMove C hC y Z σ τ x v w` takes also a point of
the normalization of `C`: a component `v` and homogeneous coordinates `w` on it. For a point `z`
of `v` that is not special, `TreeCurve.reglueMoveCrossRatios` are the cross ratios of the regluing
of the tree `C.markAt v z _`, the new mark `none` having the coordinates `w`, whatever the point
`ofHomogeneous w` is. Moving `z` within `v` off the special points changes neither the vectors of
the marks nor the components on which the cross ratios are computed
(`TreeCurve.plumbComponent_markAt_congr`, in `Smooth/Plumbing/CrossRatio.lean`), so these cross
ratios do not depend on `z` (`TreeCurve.reglueMoveCrossRatios_congr`). The regluing with an extra
point is `Subtype.mkD` of these cross ratios, for a fixed `z`, and so for every `z`
(`TreeCurve.reglueMove_eq_mkD`), except where the extra point sits at a node that stays
(`TreeCurve.IsAtStayingNode`).

These cross ratios are wrong at such a node: if `τ e.1 = 0` at a branch `e` on `v` and `w` is
proportional to `Z e *ᵥ ![σ e, 1]`, the coordinates of the moved flag point, then the vector of
`none` and those of the marks beyond the node are proportional on the component of `v`, and some
cross ratios are `projDiv 0 0`. The limit there, as `w` tends to that point with `τ e.1 = 0`, is
the curve with a new sphere at the node carrying `none`, as `TreeCurve.addMark` gives at a node.
So there the regluing with an extra point takes the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree `C.bubbleNode e.1`, computed with the moved
branch matrices extended to it (`TreeCurve.extendBubbleNode`, with gluing parameter `0` at both
nodes of the new sphere) and with `none` at the point `1` of the new sphere
(`TreeCurve.reglueMove_eq_mkD_of_isAtStayingNode`, and `TreeCurve.reglueMove_eq_mkD_of_branch` when
only one node of `v` is such a point); these depend on `σ` and `τ` like the regluing.

In both cases, where the cross ratios leave `moduliSet`, the regluing with an extra point is
`TreeCurve.reglueMoveDefault`: when the points `TreeCurve.reglueMovedPoints` given by the
coordinates `x j` can carry the marks `inr j`, the point `toFiber` of the stable tree
`C.moveMarks` at the point given by `w` on `v`, which adds the new mark there as `remarkMove`
does, and otherwise the point `toFiber` of `C` there. Near `(((0, 0), x₀), w₀)`, for
`ofHomogeneous w₀` off the special points of `v` and `w₀` independent of their coordinates in
`y`, the extra point is at no node that stays
(`TreeCurve.eventually_not_isAtStayingNode`), and the coordinates `y`
with `w₀` added satisfy the hypothesis of `TreeCurve.markVector_branchMatrix_zero_ne_zero`
on the tree with the new mark at `ofHomogeneous w₀`, so the statements of
`Smooth/Plumbing/Branch.lean` for that tree give the cross ratios of `reglueMove`
(`TreeCurve.eventually_coe_reglueMove`) and its continuity, through the nodes included
(`TreeCurve.eventually_continuousAt_reglueMove`).

The same holds for `w₀ ≠ 0` at the point `ofHomogeneous (y (inr l))` of a mark `l` of `v`. Then
the coordinates of the mark `l` are the only coordinates in `y` of a special point of `v` that
depend on `w₀` (`TreeCurve.eq_inr_of_det_eq_zero_of_ofHomogeneous_eq`, in
`Smooth/Plumbing/Branch.lean`), so the extra point is again at no node that stays, and on the
tree `C.markAt v z _`, for any point `z` of `v` that is not special, the coordinates with `w₀`
added are as in the statements of `Smooth/Plumbing/Branch.lean` for one pair of marks with
dependent coordinates, the pair `none`, `some l` (`TreeCurve.eq_or_of_det_markAt_eq_zero`).
Near `(((0, 0), x₀), w₀)` the cross ratios then stay in `moduliSet`, also where `w` is
proportional to the coordinates of `l` and the gluing parameters are not `0`, so they are the
cross ratios of `reglueMove` (`TreeCurve.eventually_coe_reglueMove_of_mark`), and `reglueMove` is
continuous there (`TreeCurve.eventually_continuousAt_reglueMove_of_mark`). Both cases follow from
one statement for any point `z` of `v` that is not special and any pair of marks of the tree
`C.markAt v z _` that may have dependent coordinates: when `w₀` is independent of the
coordinates of the flag points of `v` and the cross ratios stay in `moduliSet` near
`(((0, 0), x₀), w₀)`, they are those of `reglueMove`
(`TreeCurve.eventually_coe_reglueMove_of_eventually_mem`), and `reglueMove` is continuous there
(`TreeCurve.eventually_continuousAt_reglueMove_of_pair`).

At node positions `0` and gluing parameters `0`, with `y` and `x` as for `remarkBase` above, the
regluing with an extra point at a point `ofHomogeneous w` of `v`, `w ≠ 0`, that is neither a
special point of `C` nor one of the points `ofHomogeneous (x j)` on `v`, is `remarkMove` at the
position `(C.toModuli hC, fiberSmoothPoints hC hgn)`, applied to the image under
`fiberHomeomorph hC` of that point of the glued curve
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove`). On a stable tree the vectors `y p` are
nonzero (`TreeCurve.ne_zero_of_det_eq_zero_imp_eq`), so `w` is independent of the coordinates
of the special points of `v`, no moved flag point of `v` is at `w`, and the cross ratios
`TreeCurve.reglueMoveCrossRatios` are, as for `remarkBase`, those of the tree with moved special
points on `C.markAt v _ _`. These are the cross ratios of `C.moveMarks` with the new mark at
`ofHomogeneous w`, which is the tree of `remarkMove` there (`remarkMove_fiberSmoothPoints`,
`TreeCurve.addMark_mk_of_notMem`).

The same holds when `ofHomogeneous w` is the flag point of a branch `e` on `v`
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint`). Then `w` is proportional to
`y (inl e)`, and to the coordinates of no other special point of `v`, so the extra point is at
the node of `e` and at no other node, and the regluing with an extra point takes the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of `C.bubbleNode e.1`. At `σ = 0`, `τ = 0` these are the
cross ratios of `C.moveMarks` with a new sphere at that node
(`TreeCurve.reglueBubbleCrossRatios_zero_eq_crossRatios_bubbleNode`, through the coordinates and
the moved special points of `Smooth/Plumbing/BubbleNode.lean`). That tree is the tree of
`remarkMove` at the node (`TreeCurve.addMark_nodeOfFlag`); it is stable, so stabilizing it keeps
its cross ratios.

The thick domain `TreeCurve.reglueThickDomain Z σ τ v` of the parameters `(σ, τ)` on `v`, as for
`CurveChart.BranchCoordinates.thickDomain` in `StableMap/GluingChart.lean` but in the
coordinates of this file, is the set of homogeneous coordinates `w` that, at each branch `e` on
`v` with `Z e` invertible, lie in no open disc of radius `‖τ e.1‖ ^ (1 / 2)` around the moved flag
point of `e` in the coordinate `u ↦ Z e *ᵥ ![σ e + u, 1]`. It is written as an inequality between
the entries of `adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`, which makes sense for every `Z e`, is
homogeneous in `w`, holds at the branches whose node stays, and needs no case split on `τ e.1`.
On it, at a branch `e` on `v` with `Z e` invertible, the point of `w` is the moved flag point
only where the node of `e` stays (`TreeCurve.eq_zero_of_mem_reglueThickDomain`), and the gluing
parameter `τ e.1 / u`, `u` the coordinate of `w` in that chart, has norm at most
`‖τ e.1‖ ^ (1 / 2)` (`TreeCurve.norm_div_sq_le_of_mem_reglueThickDomain`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reglueCrossRatios`: the cross ratios of the marks for
  the moved branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBase`: the regluing of a stable tree of
  spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios`: the cross ratios of the marks
  and of an extra point, computed on the tree with a new mark at a point that is not special.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios`: the cross ratios of the
  marks and of an extra point at a node that stays, computed on the tree with a new sphere there.
* `SymplecticGeometry.StableCurve.TreeCurve.IsAtStayingNode`: the extra point is at the moved flag
  point of a branch on its component whose node stays.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueThickDomain`: the coordinates on a component
  that lie in none of the discs of radius `‖τ f‖ ^ (1 / 2)` around its moved flag points.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveDefault`: the point of the tree with the
  moved marks and the extra point, where those cross ratios leave `moduliSet`.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMove`: the regluing with an extra point.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_coe_reglueBase`: near `((0, 0), x₀)` the
  cross ratios of the regluing are `TreeCurve.reglueCrossRatios`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_reglueBase`: the regluing is
  continuous at every point near `((0, 0), x₀)`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueBase_zero_eq_remarkBase`: at
  `σ = 0`, `τ = 0` and `x` near `x₀` the regluing is `remarkBase` at the position of the marks
  `x`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_coe_reglueMove`: near
  `(((0, 0), x₀), w₀)`, for `w₀` off the special points, the cross ratios of the regluing with an
  extra point are `TreeCurve.reglueMoveCrossRatios`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_reglueMove`: the regluing with
  an extra point is continuous at every point near `(((0, 0), x₀), w₀)`, for `w₀` off the special
  points.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_coe_reglueMove_of_mark`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_reglueMove_of_mark`: the same
  for `w₀` at the point of a mark of `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_zero_eq_remarkMove`: at
  `σ = 0`, `τ = 0` and `x` near `x₀` the regluing with an extra point off the special points is
  `remarkMove` at the position of the marks `x`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint`:
  the same for the extra point at a node.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

section RemarkMove

open TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- **`remarkMove` at the points of the glued curve.** For a stable tree `C` and points `x j` as
in `TreeCurve.moveMarks`, `remarkMove` at the position `(C.toModuli hC, fiberSmoothPoints hC hn)`
sends the point of the fibre at a point `P` of the glued curve of `C` to the stabilization of
`C.moveMarks x` with the extra mark at `P`. -/
theorem remarkMove_fiberSmoothPoints {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {x : M → GluedCurve C.data} (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet C.data)
    (hm : ∀ j k, x j ≠ Quotient.mk _ (C.marking.point (.inl k))) (P : GluedCurve C.data) :
    remarkMove h (C.toModuli hC, fiberSmoothPoints hC hn) (fiberHomeomorph hC P) =
      ((C.moveMarks x hx hn hm).addMark P).stabilize.toModuli
        (isStable_stabilize (Fintype.le_card_option_of_le_card h) _) := by
  rw [remarkMove_eq (mem_remarkPositions_fiberSmoothPoints h hC hx hn hm) hC rfl
    (proj_fiberHomeomorph hC _)]
  -- The marks of both trees are at the same points, by `fiberPoints_fiberSmoothPoints`; the proofs
  -- that `moveMarks` takes differ, so the equality goes through a general `f`.
  have key : ∀ f : M → GluedCurve C.data, f = x → ∀ h₁ h₂ h₃ (Q : GluedCurve C.data), Q = P →
      ((C.moveMarks f h₁ h₂ h₃).addMark Q).crossRatios =
        ((C.moveMarks x hx hn hm).addMark P).crossRatios := by
    rintro f rfl _ _ _ Q rfl
    rfl
  ext q
  rw [coe_toModuli, coe_toModuli, crossRatios_stabilize, crossRatios_stabilize,
    key _ (fiberPoints_fiberSmoothPoints hC rfl hn _) _ _ _ _
      ((fiberHomeomorph hC).symm_apply_apply _)]

end RemarkMove

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **The coordinates of the marks for regluing**: the marks `inl k` keep their coordinates
`y (inr (inl k))` and the marks `inr j` get the coordinates `x j`. -/
def reglueMarks (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) (x : M → Fin 2 → ℂ) :
    K ⊕ M → Fin 2 → ℂ :=
  Sum.elim (fun k ↦ y (.inr (.inl k))) x

/-- The definition of the coordinates of the marks for regluing. -/
theorem reglueMarks_def (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueMarks y x = Sum.elim (fun k ↦ y (.inr (.inl k))) x :=
  (rfl)

@[simp]
theorem reglueMarks_inl (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) (x : M → Fin 2 → ℂ)
    (k : K) : C.reglueMarks y x (.inl k) = y (.inr (.inl k)) :=
  (rfl)

@[simp]
theorem reglueMarks_inr (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) (x : M → Fin 2 → ℂ)
    (j : M) : C.reglueMarks y x (.inr j) = x j :=
  (rfl)

/-- With the marks `inr j` at their coordinates in `y`, the coordinates of the marks for regluing
are those of `y`. -/
theorem reglueMarks_self (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) :
    C.reglueMarks y (fun j ↦ y (.inr (.inr j))) = fun j ↦ y (.inr j) := by
  ext (k | j) <;> rfl

/-- The coordinates of the marks for regluing are continuous in the coordinates of the marks
`inr j`. -/
theorem continuous_reglueMarks (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) :
    Continuous (C.reglueMarks y) := by
  refine continuous_pi fun i ↦ ?_
  rcases i with k | j
  · exact continuous_const
  · exact continuous_apply j

/-- **The cross ratios of the marks for regluing**: the cross ratios
`TreeCurve.branchCrossRatios` of the marks on the components `plumbComponent C q`, for the moved
coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, the marks having the
coordinates `C.reglueMarks y x`. -/
def reglueCrossRatios (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ :=
  C.branchCrossRatios Z σ τ (C.reglueMarks y x)

/-- The definition of the cross ratios of the marks for regluing. -/
theorem reglueCrossRatios_def (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueCrossRatios y Z σ τ x = C.branchCrossRatios Z σ τ (C.reglueMarks y x) :=
  (rfl)

variable [Fintype K] [Fintype M]

/-- **The regluing of a stable tree of spheres** with homogeneous coordinates `y` of the special
points, matrices `Z e` of Möbius coordinates at the branches, node positions `σ`, gluing
parameters `τ` and homogeneous coordinates `x` of the marks `inr j`: the point of the space of
stable curves whose cross ratios are `TreeCurve.reglueCrossRatios C y Z σ τ x`, near
`((0, 0), x₀)` (`TreeCurve.eventually_coe_reglueBase`), and the point `C.toModuli hC` of the tree
where these cross ratios are not in `moduliSet (K ⊕ M)`. -/
def reglueBase (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) : Moduli (K ⊕ M) :=
  Subtype.mkD (C.reglueCrossRatios y Z σ τ x) (C.toModuli hC)

/-- The definition of the regluing of a stable tree of spheres. -/
theorem reglueBase_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueBase hC y Z σ τ x = Subtype.mkD (C.reglueCrossRatios y Z σ τ x) (C.toModuli hC) :=
  (rfl)

/-- Where the cross ratios of the marks for regluing lie in `moduliSet (K ⊕ M)`, they are the
cross ratios of the regluing. -/
theorem coe_reglueBase_of_mem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∈ moduliSet (K ⊕ M)) :
    (C.reglueBase hC y Z σ τ x : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
      C.reglueCrossRatios y Z σ τ x := by
  rw [reglueBase_def, Subtype.coe_mkD_of_pos h]

/-- Where the cross ratios of the marks for regluing are not in `moduliSet (K ⊕ M)`, the regluing
is the point of the tree. -/
theorem reglueBase_of_notMem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∉ moduliSet (K ⊕ M)) :
    C.reglueBase hC y Z σ τ x = C.toModuli hC := by
  rw [reglueBase_def, Subtype.mkD_of_neg h]

/-! ### Near `((0, 0), x₀)` -/

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

omit [Fintype K] [Fintype M] in
/-- The map `Prod.map id (C.reglueMarks y)`, which keeps the parameters `(σ, τ)` and adds the
fixed coordinates of the marks `inl k`, is continuous. -/
theorem continuous_prodMap_reglueMarks :
    Continuous (Prod.map id (C.reglueMarks y) :
      (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) → _) :=
  continuous_id.prodMap (C.continuous_reglueMarks y)

omit [Fintype K] [Fintype M] in
/-- The map `Prod.map id (C.reglueMarks y)` tends to `((0, 0), m₀)` at `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))` and `m₀ j = y (inr j)`. -/
theorem tendsto_prodMap_reglueMarks :
    Tendsto (Prod.map id (C.reglueMarks y) :
        (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) → _)
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j))) := by
  simpa [reglueMarks_self] using (C.continuous_prodMap_reglueMarks y).tendsto
    ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j)))

include hy hZ in
/-- **Near `((0, 0), x₀)` the cross ratios of the marks for regluing lie in `moduliSet`.** Let
`C` be stable, let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of
the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. For
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the vector
`TreeCurve.reglueCrossRatios C y Z σ τ x` lies in `moduliSet (K ⊕ M)`. -/
theorem eventually_reglueCrossRatios_mem_moduliSet (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueCrossRatios y Z p.1.1 p.1.2 p.2 ∈ moduliSet (K ⊕ M) := by
  filter_upwards [(C.tendsto_prodMap_reglueMarks y).eventually
    (C.eventually_branchCrossRatios_mem_moduliSet y hy hZ hC hdet)] with p hp
  rwa [reglueCrossRatios_def]

include hy hZ in
/-- **Near `((0, 0), x₀)` the cross ratios of the regluing are those of the marks.** Let `C` be
stable, let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the
special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. For
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the cross ratios of
`C.reglueBase hC y Z σ τ x` are `TreeCurve.reglueCrossRatios C y Z σ τ x`. -/
theorem eventually_coe_reglueBase (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      (C.reglueBase hC y Z p.1.1 p.1.2 p.2 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
        C.reglueCrossRatios y Z p.1.1 p.1.2 p.2 := by
  filter_upwards [C.eventually_reglueCrossRatios_mem_moduliSet y hy hZ hC hdet] with p hp
  exact C.coe_reglueBase_of_mem hC hp

include hy hZ in
/-- **The regluing is continuous near `((0, 0), x₀)`.** Let `C` be stable, let the matrices
`Z e` be invertible, and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. Then `C.reglueBase hC y Z σ τ x` is
continuous in `((σ, τ), x)` at every point near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`,
the points where some gluing parameter `τ f` is `0` included. -/
theorem eventually_continuousAt_reglueBase (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
        C.reglueBase hC y Z p.1.1 p.1.2 p.2) p := by
  obtain ⟨l⟩ : Nonempty (K ⊕ M) :=
    Fintype.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) (C.three_le_card_of_isStable hC))
  filter_upwards [(C.tendsto_prodMap_reglueMarks y).eventually
      (C.eventually_continuousAt_branchCrossRatios_of_pair (i₀ := l) (j₀ := l) y
        (fun p q h hd ↦ Or.inl (hy p q h hd)) hZ),
    (C.eventually_reglueCrossRatios_mem_moduliSet y hy hZ hC hdet).eventually_nhds]
    with p hc hmem
  simp only [reglueBase_def, reglueCrossRatios_def] at hmem ⊢
  exact (hc.comp (C.continuous_prodMap_reglueMarks y).continuousAt).subtype_mkD hmem _

end Near

/-! ### The points at the coordinates of the moved marks -/

/-- **The points of the glued curve at the coordinates of the moved marks**: the point of the
glued curve of `C` given by the coordinates `x j` on the component of the mark `inr j`. -/
def reglueMovedPoints (x : M → Fin 2 → ℂ) (j : M) : GluedCurve C.data :=
  Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩

omit [Fintype K] [Fintype M] in
/-- The definition of the points of the glued curve at the coordinates of the moved marks. -/
theorem reglueMovedPoints_def (x : M → Fin 2 → ℂ) (j : M) :
    C.reglueMovedPoints x j = Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ :=
  (rfl)

omit [Fintype K] [Fintype M] in
/-- Where the point `C.reglueMovedPoints x j` is not a node, its chosen lift to the normalization
is the point `ofHomogeneous (x j)` of the component of the mark `inr j`. -/
theorem out_reglueMovedPoints {x : M → Fin 2 → ℂ} {j : M}
    (hn : C.reglueMovedPoints x j ∉ nodeSet C.data) :
    (C.reglueMovedPoints x j).out = ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ := by
  rw [reglueMovedPoints_def, mk_mem_nodeSet_iff] at hn
  rw [reglueMovedPoints_def, out_mk_of_notMem_flagPointSet hn]

omit [Fintype K] [Fintype M] in
/-- Where the point `C.reglueMovedPoints x j` is not a node, its chosen lift to the normalization
lies on the component of the mark `inr j`. -/
theorem out_reglueMovedPoints_fst {x : M → Fin 2 → ℂ} {j : M}
    (hn : C.reglueMovedPoints x j ∉ nodeSet C.data) :
    (C.reglueMovedPoints x j).out.1 = (C.marking.point (.inr j)).1 := by
  rw [C.out_reglueMovedPoints hn]

/-- Where the points `C.reglueMovedPoints x j` are pairwise distinct, and none of them is a node
or a mark `inl k`, the tree `C.moveMarks` with these marks `inr j` is stable when `C` is. -/
theorem IsStable.moveMarks_reglueMovedPoints {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {x : M → Fin 2 → ℂ} (hx : Function.Injective (C.reglueMovedPoints x))
    (hn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hm : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))) :
    (C.moveMarks _ hx hn hm).IsStable :=
  (isStable_moveMarks_iff fun j ↦ C.out_reglueMovedPoints_fst (hn j)).2 hC

/-! ### The value at `σ = 0`, `τ = 0` -/

section Zero

variable [DecidableEq K] [DecidableEq M] {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hy in
/-- Near `x₀`, `x₀ j = y (inr (inr j))`, the coordinates of the special points with those of the
marks `inr j` replaced by `x j` still satisfy the hypothesis `hy` of
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, by
`TreeCurve.eventually_eq_of_det_eq_zero`. -/
theorem eventually_eq_of_det_reglueMarks_eq_zero [Finite K] [Finite M] :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)), ∀ p q,
      (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p,
        Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) q]).det = 0 → p = q := by
  have h0 : Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y fun j ↦ y (.inr (.inr j))) = y := by
    rw [reglueMarks_self]
    exact Sum.elim_comp_inl_inr y
  refine C.eventually_eq_of_det_eq_zero (Y := fun x ↦ Sum.elim (fun e ↦ y (.inl e))
    (C.reglueMarks y x)) (continuous_pi fun p ↦ ?_).continuousAt (by rwa [h0])
  rcases p with e | l
  · exact continuous_const
  · exact (continuous_apply l).comp (C.continuous_reglueMarks y)

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing is `remarkBase`.** Let `C` be stable, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points
`C.reglueMovedPoints x j` of the glued curve are pairwise distinct and none is a node (`hgn`) or a
mark `inl k`, so that the points `fiberSmoothPoints hC hgn` over `C.toModuli hC` form a position
(`mem_remarkPositions_fiberSmoothPoints`), and the regluing with node positions `0` and gluing
parameters `0` is `remarkBase` at that position. -/
theorem eventually_reglueBase_zero_eq_remarkBase (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective (C.reglueMovedPoints x))
        (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
        (_ : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))),
        C.reglueBase hC y Z 0 0 x = remarkBase (C.three_le_card_of_isStable hC)
          (C.toModuli hC, fiberSmoothPoints hC hgn) := by
  filter_upwards [C.eventually_eq_of_det_reglueMarks_eq_zero y hy] with x hx
  -- The coordinates of the special points, those of the marks `inr j` being `x j`.
  set Y := Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) with hY
  have hX : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      ofHomogeneous (Y p) = ofHomogeneous (Y q) → p = q :=
    fun _ _ ↦ C.eq_of_ofHomogeneous_eq Y hx
  have hf (e : C.Flag × Bool) : ofHomogeneous (Y (.inl e)) = (flagPoint C.data e).2 := by
    rw [hY, Sum.elim_inl, hyC, Marking.specialPoint_inl]
  have hk (k : K) : ofHomogeneous (Y (.inr (.inl k))) = (C.marking.point (.inl k)).2 := by
    rw [hY, Sum.elim_inr, reglueMarks_inl, hyC, Marking.specialPoint_inr]
  have hxj (j : M) : Y (.inr (.inr j)) = x j := by
    rw [hY, Sum.elim_inr, reglueMarks_inr]
  have hg (j : M) : (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ :
      GluedCurve C.data) = C.reglueMovedPoints x j :=
    (C.reglueMovedPoints_def x j).symm
  -- The points of the statement, and that `C.moveMarks` may move the marks `inr j` to them.
  have hgn := mk_moveSpecialPoints_inr_notMem_nodeSet hX hf
  have hgi := injective_mk_moveSpecialPoints_inr hX hf
  have hgk := mk_moveSpecialPoints_inr_ne_mk_inl hX hf hk
  simp only [hxj, hg] at hgn hgi hgk
  refine ⟨hgi, hgn, hgk, Subtype.ext ?_⟩
  -- At `σ = 0`, `τ = 0` the cross ratios are those of `C` with the marks `inr j` moved.
  have hcr : C.reglueCrossRatios y Z 0 0 x = (C.moveMarks _ hgi hgn hgk).crossRatios := by
    have hm : C.reglueMarks y x = fun l ↦ Y (.inr l) := by
      funext l
      rw [hY, Sum.elim_inr]
    rw [reglueCrossRatios_def, hm, C.branchCrossRatios_zero_eq_crossRatios Y hx hZ,
      crossRatios_moveSpecialPoints_eq_moveMarks hX hf hk]
    simp only [hxj, hg]
  rw [C.coe_reglueBase_of_mem hC
      (hcr ▸ crossRatios_mem_moduliSet _ (hC.moveMarks_reglueMovedPoints hgi hgn hgk)), hcr,
    coe_remarkBase_fiberSmoothPoints]

end Zero

/-! ### Moving the special points of the tree with an extra mark -/

omit [Fintype K] [Fintype M] in
variable {C} in
/-- **Moving the marks `inr j` as special points or as marks, with a new mark.** Let `x` be new
positions of the special points of `C` that leave the flag points (`hf`) and the marks `inl k`
(`hk`) in place, and let `f j` be the point of the glued curve of `C` at the new position
`x (inr j)` of the mark `inr j` on its component. Add a mark `none` at a point `z` of the
component `v` that is special neither in `C` nor in `C.moveMarks f`. Then the tree
`C.markAt v z hz`, with its special points moved to positions `x'` that agree with `x` on the flag
points and the old marks and put the new mark at `z`, has the cross ratios of `C.moveMarks f` with
the new mark at `z`. This is the counterpart of
`TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks` for the tree with the new mark, whose
labels `Option (K ⊕ M)` are not of the form `K' ⊕ M'`. -/
theorem crossRatios_moveSpecialPoints_markAt_eq_markAt_moveMarks
    {x : C.Flag × Bool ⊕ (K ⊕ M) → OnePoint ℂ} (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2)
    (hk : ∀ k, x (.inr (.inl k)) = (C.marking.point (.inl k)).2) {f : M → GluedCurve C.data}
    (hfx : ∀ j, f j = Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩)
    (hfi : Function.Injective f) (hfn : ∀ j, f j ∉ nodeSet C.data)
    (hfm : ∀ j k, f j ≠ Quotient.mk _ (C.marking.point (.inl k))) {v : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v)
    (hz' : z ∉ (C.moveMarks f hfi hfn hfm).marking.specialPoints v)
    {x' : C.Flag × Bool ⊕ Option (K ⊕ M) → OnePoint ℂ}
    (hx' : ∀ p q, ((C.markAt v z hz).marking.specialPoint p).1 =
      ((C.markAt v z hz).marking.specialPoint q).1 → x' p = x' q → p = q)
    (hxe : ∀ e, x' (.inl e) = x (.inl e)) (hxn : x' (.inr none) = z)
    (hxs : ∀ l, x' (.inr (Option.some l)) = x (.inr l)) :
    ((C.markAt v z hz).moveSpecialPoints x' hx').crossRatios =
      ((C.moveMarks f hfi hfn hfm).markAt v z hz').crossRatios := by
  ext q
  refine crossRatios_eq_of_pointToward_eq (C := (C.moveMarks f hfi hfn hfm).markAt v z hz')
    (C' := (C.markAt v z hz).moveSpecialPoints x' hx') (fun u : C.V ↦ u) fun u m ↦ ?_
  rw [pointToward_moveSpecialPoints_of_flagPoint hx' fun e ↦ (hxe e).trans (hf e)]
  generalize q m = l
  rcases l with _ | k | j
  · rw [marking_point_markAt_none, hxn]
    by_cases hu : v = u
    · subst hu
      simp only [↓reduceIte, pointToward_markAt_none_self]
    · simp only [hu, ↓reduceIte]
      rw [pointToward_markAt_none_of_ne (C.moveMarks f hfi hfn hfm) v z hz' (Ne.symm hu),
        flagPointToward_withMarking]
      exact (flagPointToward_withMarking C _ u v).symm
  · rw [marking_point_markAt_some, pointToward_markAt_some, pointToward_moveMarks_inl,
      pointToward_def, flagPointToward_withMarking, hxs, hk]
  · rw [marking_point_markAt_some, pointToward_markAt_some, pointToward_moveMarks_inr, hfx,
      pointTowardPoint_mk, flagPointToward_withMarking, hxs]

/-! ### Regluing with an extra point -/

section Move

variable {v : C.V}

/-- **The cross ratios for regluing with an extra point.** For a point `z` of the component `v`
that is not special: the cross ratios `TreeCurve.branchCrossRatios` of the marks of the tree
`C.markAt v z hz` on its components `plumbComponent q`, for the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, the marks `some l` having the coordinates
`C.reglueMarks y x` and the mark `none` the coordinates `w`. They do not depend on `z`
(`TreeCurve.reglueMoveCrossRatios_congr`). -/
def reglueMoveCrossRatios {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) :
    (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ :=
  (C.markAt v z hz).branchCrossRatios Z σ τ fun o ↦ o.elim w (C.reglueMarks y x)

omit [Fintype K] [Fintype M] in
/-- The definition of the cross ratios for regluing with an extra point. -/
theorem reglueMoveCrossRatios_def {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) :
    C.reglueMoveCrossRatios hz y Z σ τ x w =
      (C.markAt v z hz).branchCrossRatios Z σ τ fun o ↦ o.elim w (C.reglueMarks y x) :=
  (rfl)

omit [Fintype K] [Fintype M] in
/-- The cross ratios for regluing with an extra point do not depend on the point `z` of `v` on
which the tree with the new mark is built. -/
theorem reglueMoveCrossRatios_congr {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) :
    C.reglueMoveCrossRatios hz y Z σ τ x w = C.reglueMoveCrossRatios hz' y Z σ τ x w := by
  funext q
  simp only [reglueMoveCrossRatios_def, branchCrossRatios_def, branchMatrix_withMarking]
  rw [C.plumbComponent_markAt_congr v hz hz', C.crossRatioNum_markAt_congr v hz hz',
    C.crossRatioDen_markAt_congr v hz hz']

variable [DecidableEq K] [DecidableEq M]

open Classical in
/-- **The default point for regluing with an extra point.** Where the points
`C.reglueMovedPoints x j` are pairwise distinct, and none of them is a node or a mark `inl k`, it
is the point `toFiber` of the stable tree `C.moveMarks` with these marks `inr j`, at the point of
the glued curve given by `ofHomogeneous w` on `v`: the tree with the moved marks and the new mark
`none` added there, as `remarkMove` places the new mark. Elsewhere it is the point `toFiber` of
`C` at that point of the glued curve. -/
def reglueMoveDefault (hC : C.IsStable) (x : M → Fin 2 → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    Moduli (Option (K ⊕ M)) :=
  if h : Function.Injective (C.reglueMovedPoints x) ∧
      (∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data) ∧
      ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)) then
    toFiber (hC.moveMarks_reglueMovedPoints h.1 h.2.1 h.2.2) (Quotient.mk _ ⟨v, ofHomogeneous w⟩)
  else toFiber hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)

/-- Where the points `C.reglueMovedPoints x j` are pairwise distinct, and none of them is a node
or a mark `inl k`, the default point for regluing with an extra point is the point `toFiber` of
the tree with these moved marks at the point given by `w` on `v`. -/
theorem reglueMoveDefault_of_moveMarks (hC : C.IsStable) {x : M → Fin 2 → ℂ}
    (hx : Function.Injective (C.reglueMovedPoints x))
    (hn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hm : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)))
    (v : C.V) (w : Fin 2 → ℂ) :
    C.reglueMoveDefault hC x v w =
      toFiber (hC.moveMarks_reglueMovedPoints hx hn hm) (Quotient.mk _ ⟨v, ofHomogeneous w⟩) := by
  rw [reglueMoveDefault, dite_eq_left_of_eq_true (eq_true ⟨hx, hn, hm⟩)]

/-- Where the points `C.reglueMovedPoints x j` are not pairwise distinct, or one of them is a node
or a mark `inl k`, the default point for regluing with an extra point is the point `toFiber` of
`C` at the point of the glued curve given by `w` on `v`. -/
theorem reglueMoveDefault_of_not (hC : C.IsStable) {x : M → Fin 2 → ℂ}
    (h : ¬ (Function.Injective (C.reglueMovedPoints x) ∧
      (∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data) ∧
      ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))))
    (v : C.V) (w : Fin 2 → ℂ) :
    C.reglueMoveDefault hC x v w = toFiber hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩) := by
  rw [reglueMoveDefault, dite_eq_right_of_eq_false (eq_false h)]

/-! ### The extra point at a node that stays -/

/-- **The cross ratios for regluing with the extra point at a node.** The cross ratios
`TreeCurve.branchCrossRatios` of the marks of the tree `C.bubbleNode f`, on which the mark `none`
is the point `1` of a new sphere inserted at the node `f`, on its components `plumbComponent q`.
They are computed, as `TreeCurve.reglueCrossRatios`, with the branch matrices of the moved
coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, extended to
the new tree (`TreeCurve.extendBubbleNode`): the branches at the points `0` and `∞` of the new
sphere get the coordinate matrices `1` and `!![0, 1; 1, 0]` and the node position `0`, and the new
node `none` gets the gluing parameter `τ f`. The marks `some l` have the coordinates
`C.reglueMarks y x` and the mark `none` the coordinates `![1, 1]`. -/
def reglueBubbleCrossRatios (f : C.Flag) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ :=
  (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
    (C.extendBubbleNode f σ 0 0) (fun o ↦ o.elim (τ f) τ)
    fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The definition of the cross ratios for regluing with the extra point at a node. -/
theorem reglueBubbleCrossRatios_def (f : C.Flag) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueBubbleCrossRatios f y Z σ τ x =
      (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0) (fun o ↦ o.elim (τ f) τ)
        fun o ↦ o.elim ![1, 1] (C.reglueMarks y x) :=
  (rfl)

/-! ### The regluing with an extra point -/

/-- **The extra point at a node that stays**: at some branch `e` on the component `v` whose node
stays (`τ e.1 = 0`), the coordinates `w` are proportional to `Z e *ᵥ ![σ e, 1]`, those of the
flag point of `e` moved by the node position `σ e`. -/
def IsAtStayingNode (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) (w : Fin 2 → ℂ) : Prop :=
  ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧ τ e.1 = 0 ∧
    (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The definition of the extra point at a node that stays. -/
theorem isAtStayingNode_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    C.IsAtStayingNode Z σ τ v w ↔ ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧
      τ e.1 = 0 ∧ (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0 :=
  Iff.rfl

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The extra point is at no node that stays exactly when, at every branch `e` on `v` whose node
stays, the coordinates `w` are independent of `Z e *ᵥ ![σ e, 1]`. -/
theorem not_isAtStayingNode_iff {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ} :
    ¬ C.IsAtStayingNode Z σ τ v w ↔ ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      τ e.1 = 0 → (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0 := by
  simp only [isAtStayingNode_def, not_exists, not_and, ne_eq]

section ThickDomain

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

open Matrix

/-- **The thick domain** of the node positions `σ` and gluing parameters `τ` on the component
`v`: the homogeneous coordinates `w` such that, at every branch `e` on `v`, the vector
`a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w` satisfies `‖τ e.1‖ * ‖a 1‖ ^ 2 ≤ ‖a 0‖ ^ 2`.
Where `Z e` is invertible and `a 1 ≠ 0`, the point of `w` is the point `σ e + a 0 / a 1` of the
coordinate `u ↦ Z e *ᵥ ![u, 1]` of `e`, so the condition says that it lies in no open disc of radius
`‖τ e.1‖ ^ (1 / 2)` around the moved flag point `Z e *ᵥ ![σ e, 1]` of `e`; it holds at every
branch whose node stays, `τ e.1 = 0`. The condition is homogeneous in `w`
(`TreeCurve.smul_mem_reglueThickDomain`). -/
def reglueThickDomain (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) : Set (Fin 2 → ℂ) :=
  {w | ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
    ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2 ≤
      ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖ ^ 2}

/-- The definition of the thick domain. -/
theorem reglueThickDomain_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) :
    C.reglueThickDomain Z σ τ v = {w | ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2 ≤
        ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖ ^ 2} :=
  (rfl)

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
  {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ}

/-- Membership in the thick domain. -/
theorem mem_reglueThickDomain_iff :
    w ∈ C.reglueThickDomain Z σ τ v ↔ ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2 ≤
        ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖ ^ 2 :=
  Iff.rfl

/-- If the nodes of all the branches on `v` stay, the thick domain is everything. -/
theorem reglueThickDomain_eq_univ (hτ : ∀ e : (serreGraph C.data).E,
    (flagPoint C.data e).1 = v → τ e.1 = 0) : C.reglueThickDomain Z σ τ v = univ :=
  eq_univ_of_forall fun _ e he ↦ by simp [hτ e he]

variable (Z σ v) in
/-- Without gluing, the thick domain is everything. -/
@[simp]
theorem reglueThickDomain_zero : C.reglueThickDomain Z σ 0 v = univ :=
  C.reglueThickDomain_eq_univ fun _ _ ↦ rfl

/-- The thick domain is closed under scaling, by any number. -/
theorem smul_mem_reglueThickDomain (c : ℂ) (hw : w ∈ C.reglueThickDomain Z σ τ v) :
    c • w ∈ C.reglueThickDomain Z σ τ v := fun e he ↦ by
  have := mul_le_mul_of_nonneg_left (hw e he) (sq_nonneg ‖c‖)
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  linarith

/-- In the thick domain, at a branch `e` on `v` where `a 1 ≠ 0`, for
`a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`, the point `σ e + u`, `u = a 0 / a 1`, of `w` in
the coordinate of `e` satisfies `‖τ e.1‖ ≤ ‖u‖ ^ 2`. -/
theorem norm_le_sq_of_mem_reglueThickDomain (hw : w ∈ C.reglueThickDomain Z σ τ v)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v)
    (h₁ : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0) :
    ‖τ e.1‖ ≤ ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2 := by
  rw [norm_div, div_pow, le_div_iff₀ (by positivity)]
  exact hw e he

/-- In the thick domain, at a branch `e` on `v` where `a 0 = 0` and `a 1 ≠ 0` for
`a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`, the node of `e` stays. When `Z e` is invertible,
these two conditions say that `w` is a multiple of the moved flag point `Z e *ᵥ ![σ e, 1]`
of `e`. -/
theorem eq_zero_of_mem_reglueThickDomain (hw : w ∈ C.reglueThickDomain Z σ τ v)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v)
    (h₀ : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 = 0)
    (h₁ : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0) : τ e.1 = 0 :=
  norm_le_zero_iff.1 <| by simpa [h₀] using C.norm_le_sq_of_mem_reglueThickDomain hw he h₁

/-- In the thick domain, at a branch `e` on `v`, with `a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`
and `u = a 0 / a 1`, the gluing parameter `τ e.1 / u` satisfies `‖τ e.1 / u‖ ^ 2 ≤ ‖τ e.1‖`.
Where `u = 0`, also where `a 1 = 0`, the quotient `τ e.1 / u` is `0`. -/
theorem norm_div_sq_le_of_mem_reglueThickDomain (hw : w ∈ C.reglueThickDomain Z σ τ v)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v) :
    ‖τ e.1 / ((adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1)‖ ^ 2 ≤ ‖τ e.1‖ := by
  by_cases hu : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 = 0
  · rw [hu, div_zero, norm_zero, sq, zero_mul]
    exact norm_nonneg _
  have h := C.norm_le_sq_of_mem_reglueThickDomain hw he (div_ne_zero_iff.1 hu).2
  generalize (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
    (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 = u at hu h ⊢
  rw [norm_div, div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 hu) 2), sq]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end ThickDomain

open Classical in
/-- **The regluing of a stable tree of spheres with an extra point.** With the data of
`TreeCurve.reglueBase` and a point of the normalization of `C` given by a component `v` and
homogeneous coordinates `w` on it, this is the point of `Moduli (Option (K ⊕ M))` given by
`Subtype.mkD`, with default `TreeCurve.reglueMoveDefault`, of these cross ratios:
* if the extra point is at a node that stays (`TreeCurve.IsAtStayingNode`), at a branch `e`, the
  cross ratios `TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node `e.1`
  carrying the mark `none` (`TreeCurve.reglueMove_eq_mkD_of_isAtStayingNode`,
  `TreeCurve.reglueMove_eq_mkD_of_branch`);
* otherwise, the cross ratios `TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new
  mark at a fixed point of `v` that is not special and with the mark `none` at the coordinates
  `w`; these cross ratios do not depend on that point (`TreeCurve.reglueMove_eq_mkD`). -/
def reglueMove (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    Moduli (Option (K ⊕ M)) :=
  Subtype.mkD
    (if h : C.IsAtStayingNode Z σ τ v w then
      C.reglueBubbleCrossRatios ((C.isAtStayingNode_def Z σ τ v w).1 h).choose.1 y Z σ τ x
    else
      C.reglueMoveCrossRatios (C.marking.finite_specialPoints v).infinite_compl.nonempty.some_mem
        y Z σ τ x w)
    (C.reglueMoveDefault hC x v w)

/-- **The regluing with an extra point at a node that stays.** If the extra point is at a node
that stays, the regluing with an extra point is `Subtype.mkD` of the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node of the branch chosen
by `h`, with default `TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_eq_mkD_of_isAtStayingNode (hC : C.IsStable)
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ} (h : C.IsAtStayingNode Z σ τ v w) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD
        (C.reglueBubbleCrossRatios ((C.isAtStayingNode_def Z σ τ v w).1 h).choose.1 y Z σ τ x)
        (C.reglueMoveDefault hC x v w) := by
  rw [reglueMove, dite_eq_left_of_eq_true (eq_true h)]

/-- **The regluing with an extra point at a given node that stays.** If, at the branch `e` on `v`
whose node stays (`τ e.1 = 0`), the coordinates `w` are proportional to `Z e *ᵥ ![σ e, 1]`, and
`e.1` is the only node with a branch on `v` at which this holds, the regluing with an extra point
is `Subtype.mkD` of the cross ratios `TreeCurve.reglueBubbleCrossRatios` of the tree with a new
sphere at the node `e.1`, with default `TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_eq_mkD_of_branch (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ} (e : (serreGraph C.data).E)
    (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 = 0)
    (hd : (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0)
    (hu : ∀ e' : (serreGraph C.data).E, (flagPoint C.data e').1 = v → τ e'.1 = 0 →
      (Matrix.of ![Z e' *ᵥ ![σ e', 1], w]).det = 0 → e'.1 = e.1) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD (C.reglueBubbleCrossRatios e.1 y Z σ τ x) (C.reglueMoveDefault hC x v w) := by
  have h : C.IsAtStayingNode Z σ τ v w := (C.isAtStayingNode_def Z σ τ v w).2 ⟨e, he, hτ, hd⟩
  obtain ⟨he', hτ', hd'⟩ := ((C.isAtStayingNode_def Z σ τ v w).1 h).choose_spec
  rw [C.reglueMove_eq_mkD_of_isAtStayingNode hC h, hu _ he' hτ' hd']

/-- **The regluing with an extra point, on the tree with the new mark at any point of `v` that is
not special.** If the extra point is at no node that stays, then for every point `z` of `v` that
is not special, the regluing with an extra point is `Subtype.mkD` of the cross ratios
`TreeCurve.reglueMoveCrossRatios` computed on `C.markAt v z hz`, with default
`TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_eq_mkD (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ} (hn : ¬ C.IsAtStayingNode Z σ τ v w) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD (C.reglueMoveCrossRatios hz y Z σ τ x w) (C.reglueMoveDefault hC x v w) := by
  rw [reglueMove, dite_eq_right_of_eq_false (eq_false hn), C.reglueMoveCrossRatios_congr _ hz]

/-- If the extra point is at no node that stays, where the cross ratios for regluing with an
extra point lie in `moduliSet`, computed on the tree with the new mark at any point `z` of `v`
that is not special, they are the cross ratios of the regluing with the extra point. -/
theorem coe_reglueMove_of_mem (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ} (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    (h : C.reglueMoveCrossRatios hz y Z σ τ x w ∈ moduliSet (Option (K ⊕ M))) :
    (C.reglueMove hC y Z σ τ x v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
      C.reglueMoveCrossRatios hz y Z σ τ x w := by
  rw [C.reglueMove_eq_mkD hC hz hn, Subtype.coe_mkD_of_pos h]

/-- If the extra point is at no node that stays, where the cross ratios for regluing with an
extra point do not lie in `moduliSet`, computed on the tree with the new mark at any point `z` of
`v` that is not special, the regluing with the extra point is `TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_of_notMem (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ} (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    (h : C.reglueMoveCrossRatios hz y Z σ τ x w ∉ moduliSet (Option (K ⊕ M))) :
    C.reglueMove hC y Z σ τ x v w = C.reglueMoveDefault hC x v w := by
  rw [C.reglueMove_eq_mkD hC hz hn, Subtype.mkD_of_neg h]

/-! ### Near `(0, 0, x₀, w₀)` -/

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
  {w₀ : Fin 2 → ℂ} (hz₀ : ofHomogeneous w₀ ∉ C.marking.specialPoints v)
  (hw₀ : ∀ p, (C.marking.specialPoint p).1 = v → (Matrix.of ![y p, w₀]).det ≠ 0)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hy hw₀ in
/-- The coordinates `y` of the special points, with `w₀` added at the new mark, satisfy the
hypothesis of `TreeCurve.markVector_branchMatrix_zero_ne_zero` on the tree with the new
mark at `ofHomogeneous w₀`. -/
theorem eq_of_det_markAt_eq_zero (p q : C.Flag × Bool ⊕ Option (K ⊕ M))
    (hpq : ((C.markAt v _ hz₀).marking.specialPoint p).1 =
      ((C.markAt v _ hz₀).marking.specialPoint q).1)
    (h : (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun l ↦ y (.inr l)) p,
      Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun l ↦ y (.inr l)) q]).det = 0) :
    p = q := by
  rw [Marking.specialPoint_def] at hy hw₀
  rcases p with e | _ | l <;> rcases q with e' | _ | l' <;>
    simp only [Marking.specialPoint_inl, Marking.specialPoint_inr,
      Marking.point_optionElim_some, Marking.point_optionElim_none, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some] at hpq h ⊢
  · simpa using hy (.inl e) (.inl e') hpq h
  · exact hw₀ (.inl e) hpq h |>.elim
  · exact Sum.inl_ne_inr (hy (.inl e) (.inr l') hpq h) |>.elim
  · exact hw₀ (.inl e') hpq.symm (by rw [Matrix.det_of_swap, h, neg_zero]) |>.elim
  · exact hw₀ (.inr l') hpq.symm (by rw [Matrix.det_of_swap, h, neg_zero]) |>.elim
  · exact Sum.inr_ne_inl (hy (.inr l) (.inl e') hpq h) |>.elim
  · exact hw₀ (.inr l) hpq h |>.elim
  · simpa using hy (.inr l) (.inr l') hpq h

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The map that keeps the parameters `(σ, τ)` and gives the marks `some l` the coordinates
`C.reglueMarks y x` and the mark `none` the coordinates `w` is continuous. -/
theorem continuous_reglueMoveParams :
    Continuous (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) ×
        (Fin 2 → ℂ) ↦ (p.1.1, fun o : Option (K ⊕ M) ↦ o.elim p.2 (C.reglueMarks y p.1.2))) := by
  refine continuous_fst.fst.prodMk (continuous_pi fun o ↦ ?_)
  rcases o with _ | l
  · exact continuous_snd
  · exact (continuous_apply l).comp ((C.continuous_reglueMarks y).comp continuous_fst.snd)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The map of `TreeCurve.continuous_reglueMoveParams` tends to `((0, 0), m₀)` at
`(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, `m₀ none = w₀` and
`m₀ (some l) = y (inr l)`. -/
theorem tendsto_reglueMoveParams (w₀ : Fin 2 → ℂ) :
    Tendsto (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) ×
        (Fin 2 → ℂ) ↦ (p.1.1, fun o : Option (K ⊕ M) ↦ o.elim p.2 (C.reglueMarks y p.1.2)))
      (𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun o : Option (K ⊕ M) ↦ o.elim w₀ fun l ↦ y (.inr l))) := by
  simpa only [reglueMarks_self] using (C.continuous_reglueMoveParams y).tendsto
    (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hZ in
/-- If `w₀` is independent of the coordinates `y (inl e)` of the flag point of a branch `e`, then
for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)` the coordinates `w` are independent of the
coordinates `Z e *ᵥ ![σ e, 1]` of the moved flag point of `e`. -/
theorem eventually_det_mulVec_ne_zero {e : (serreGraph C.data).E}
    (he : (Matrix.of ![y (.inl e), w₀]).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      (Matrix.of ![Z e *ᵥ ![p.1.1.1 e, 1], p.2]).det ≠ 0 := by
  -- The determinant at the branch `e`, as a function of the parameters.
  let F : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) →
      ℂ := fun p ↦ (Matrix.of ![Z e *ᵥ ![p.1.1.1 e, 1], p.2]).det
  have hc : Continuous F := by
    simp only [F, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have h0 : F (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      w₀) ≠ 0 := by
    simp only [F, Prod.fst_zero, Pi.zero_apply]
    rw [← hZ e]
    exact he
  exact hc.continuousAt.eventually_ne h0

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hZ in
/-- **Near `(0, 0, x₀, w₀)` the extra point is at no node that stays.** If `w₀` is independent of
the coordinates in `y` of the flag points of `v`, then for `(((σ, τ), x), w)` near
`(((0, 0), x₀), w₀)` the coordinates `w` are proportional to the coordinates `Z e *ᵥ ![σ e, 1]`
of no moved flag point of `v` whose node stays (`τ e.1 = 0`), so that the hypothesis `hn` of
`TreeCurve.reglueMove_eq_mkD` holds. -/
theorem eventually_not_isAtStayingNode
    (hf : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      (Matrix.of ![y (.inl e), w₀]).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ¬ C.IsAtStayingNode Z p.1.1.1 p.1.1.2 v p.2 := by
  simp_rw [not_isAtStayingNode_iff]
  refine eventually_all.2 fun e ↦ ?_
  by_cases he : (flagPoint C.data e).1 = v
  · exact (C.eventually_det_mulVec_ne_zero y hZ (hf e he)).mono fun p hp _ _ ↦ hp
  · exact Eventually.of_forall fun p h ↦ absurd h he

include hZ in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios of the regluing with an extra point, once they lie in
`moduliSet`.** If `w₀` is independent of the coordinates in `y` of the flag points of `v`, and
for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)` the cross ratios
`TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new mark at a point `z` of `v`
that is not special, lie in `moduliSet (Option (K ⊕ M))`, then near that point they are the cross
ratios of `C.reglueMove hC y Z σ τ x v w`. -/
theorem eventually_coe_reglueMove_of_eventually_mem (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v)
    (hf : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      (Matrix.of ![y (.inl e), w₀]).det ≠ 0)
    (hmem : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun j ↦ y (.inr (.inr j))), w₀),
      C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈
        moduliSet (Option (K ⊕ M))) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      (C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 :
          (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
        C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  filter_upwards [hmem, C.eventually_not_isAtStayingNode y hZ hf] with p hp hn
  exact C.coe_reglueMove_of_mem hC hz hn hp

include hZ in
/-- **The regluing with an extra point is continuous near `(0, 0, x₀, w₀)` when one pair of marks
may have dependent coordinates.** Let `z` be a point of `v` that is not special, and suppose that
on the tree `C.markAt v z hz` the coordinates `y` with `w₀` added at the new mark satisfy the
hypothesis of `TreeCurve.eventually_continuousAt_branchCrossRatios_of_pair` for the marks `i₀` and
`j₀`, that `w₀` is independent of the coordinates in `y` of the flag points of `v`, and that the
cross ratios `TreeCurve.reglueMoveCrossRatios` on that tree lie in `moduliSet (Option (K ⊕ M))`
near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`. Then
`C.reglueMove hC y Z σ τ x v w` is continuous in `(((σ, τ), x), w)` at every point near
`(((0, 0), x₀), w₀)`. -/
theorem eventually_continuousAt_reglueMove_of_pair (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {i₀ j₀ : Option (K ⊕ M)}
    (hp : ∀ p q : C.Flag × Bool ⊕ Option (K ⊕ M),
      ((C.markAt v z hz).marking.specialPoint p).1 =
        ((C.markAt v z hz).marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun i ↦ y (.inr i)) p,
        Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun i ↦ y (.inr i)) q]).det = 0 →
      p = q ∨ p = .inr i₀ ∧ q = .inr j₀ ∨ p = .inr j₀ ∧ q = .inr i₀)
    (hf : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
      (Matrix.of ![y (.inl e), w₀]).det ≠ 0)
    (hmem : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun j ↦ y (.inr (.inr j))), w₀),
      C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈
        moduliSet (Option (K ⊕ M))) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2) p := by
  filter_upwards [(C.tendsto_reglueMoveParams y w₀).eventually
      ((C.markAt v z hz).eventually_continuousAt_branchCrossRatios_of_pair _ hp hZ),
    (C.eventually_coe_reglueMove_of_eventually_mem y hZ hC hz hf hmem).eventually_nhds,
    hmem.eventually_nhds] with p hc hcoe hmem
  have hc' : ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2) p :=
    (hc.comp_of_eq (C.continuous_reglueMoveParams y).continuousAt rfl).congr
      (Eventually.of_forall fun p' ↦
        (C.reglueMoveCrossRatios_def hz y Z p'.1.1.1 p'.1.1.2 p'.1.2 p'.2).symm)
  refine (hc'.subtype_mkD hmem ((C.markAt v z hz).toModuli (hC.markAt v z hz))).congr ?_
  filter_upwards [hcoe, hmem] with p' h1 h2
  exact Subtype.ext ((Subtype.coe_mkD_of_pos h2 _).trans h1.symm)

omit [DecidableEq K] [DecidableEq M] in
include hy hZ hw₀ in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios for regluing with an extra point lie in
`moduliSet`.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`,
and let `ofHomogeneous w₀` not be a special point of `v`, with `w₀` independent of the
coordinates in `y` of the special points of `v`. For `(((σ, τ), x), w)` near
`(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, the cross ratios
`TreeCurve.reglueMoveCrossRatios` lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_reglueMoveCrossRatios_mem_moduliSet (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.reglueMoveCrossRatios hz₀ y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈
        moduliSet (Option (K ⊕ M)) := by
  filter_upwards [(C.tendsto_reglueMoveParams y w₀).eventually
    ((C.markAt v _ hz₀).eventually_branchCrossRatios_mem_moduliSet _
      (C.eq_of_det_markAt_eq_zero y hy hz₀ hw₀) hZ (hC.markAt v _ hz₀) hdet)] with p hp
  rwa [reglueMoveCrossRatios_def]

include hy hZ hw₀ in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios of the regluing with an extra point.** Under the
hypotheses of `TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet`, for
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)` the cross ratios of
`C.reglueMove hC y Z σ τ x v w` are `TreeCurve.reglueMoveCrossRatios`, computed on the tree with
the new mark at `ofHomogeneous w₀`. -/
theorem eventually_coe_reglueMove (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      (C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 :
          (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
        C.reglueMoveCrossRatios hz₀ y Z p.1.1.1 p.1.1.2 p.1.2 p.2 :=
  C.eventually_coe_reglueMove_of_eventually_mem y hZ hC hz₀
    (fun e he ↦ hw₀ (.inl e) ((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he))
    (C.eventually_reglueMoveCrossRatios_mem_moduliSet y hy hZ hz₀ hw₀ hC hdet)

include hy hZ hz₀ hw₀ in
/-- **The regluing with an extra point is continuous near `(0, 0, x₀, w₀)` for `w₀` off the
special points.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`,
and let `ofHomogeneous w₀` not be a special point of the component `v`, with `w₀` independent of
the coordinates in `y` of the special points of `v`. Then `C.reglueMove hC y Z σ τ x v w` is
continuous in `(((σ, τ), x), w)` at every point near `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`, the points where some gluing parameter `τ f` is `0` included. -/
theorem eventually_continuousAt_reglueMove (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2) p :=
  C.eventually_continuousAt_reglueMove_of_pair y hZ hC hz₀ (i₀ := none) (j₀ := none)
    (fun p q h hd ↦ Or.inl (C.eq_of_det_markAt_eq_zero y hy hz₀ hw₀ p q h hd))
    (fun e he ↦ hw₀ (.inl e) ((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he))
    (C.eventually_reglueMoveCrossRatios_mem_moduliSet y hy hZ hz₀ hw₀ hC hdet)

end Near

/-! ### Near `(0, 0, x₀, w₀)` for `w₀` at a mark -/

section NearMark

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
  {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {l : K ⊕ M}
  (hl : (C.marking.point l).1 = v) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0)
  (hwl : ofHomogeneous w₀ = ofHomogeneous (y (.inr l)))

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hy in
/-- If the coordinates `w₀` are independent of the coordinates in `y` of every special point of
`v` other than the mark `l`, the coordinates `y` with `w₀` added at the new mark satisfy, on the
tree with the new mark at a point `z` of `v` that is not special, the hypothesis of
`TreeCurve.eventually_continuousAt_branchCrossRatios_of_pair` for the pair of marks `none` and
`some l`. -/
theorem eq_or_of_det_markAt_eq_zero
    (hw : ∀ p, (C.marking.specialPoint p).1 = v → (Matrix.of ![y p, w₀]).det = 0 → p = .inr l)
    (p q : C.Flag × Bool ⊕ Option (K ⊕ M))
    (hpq : ((C.markAt v z hz).marking.specialPoint p).1 =
      ((C.markAt v z hz).marking.specialPoint q).1)
    (h : (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun i ↦ y (.inr i)) p,
      Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w₀ fun i ↦ y (.inr i)) q]).det = 0) :
    p = q ∨ p = .inr none ∧ q = .inr (Option.some l) ∨
      p = .inr (Option.some l) ∧ q = .inr none := by
  have hw' (r) (hr : (C.marking.specialPoint r).1 = v) (hd : (Matrix.of ![w₀, y r]).det = 0) :
      r = .inr l :=
    hw r hr (by rw [Matrix.det_of_swap, hd, neg_zero])
  rw [Marking.specialPoint_def] at hy hw hw'
  rcases p with e | _ | i <;> rcases q with e' | _ | i' <;>
    simp only [Marking.specialPoint_inl, Marking.specialPoint_inr,
      Marking.point_optionElim_some, Marking.point_optionElim_none, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some] at hpq h
  · exact Or.inl (congrArg Sum.inl (Sum.inl_injective (hy (.inl e) (.inl e') hpq h)))
  · exact absurd (hw (.inl e) hpq h) Sum.inl_ne_inr
  · exact absurd (hy (.inl e) (.inr i') hpq h) Sum.inl_ne_inr
  · exact absurd (hw' (.inl e') hpq.symm h) Sum.inl_ne_inr
  · exact Or.inl rfl
  · obtain rfl := Sum.inr_injective (hw' (.inr i') hpq.symm h)
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd (hy (.inr i) (.inl e') hpq h) Sum.inr_ne_inl
  · obtain rfl := Sum.inr_injective (hw (.inr i) hpq h)
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · obtain rfl := Sum.inr_injective (hy (.inr i) (.inr i') hpq h)
    exact Or.inl rfl

omit [DecidableEq K] [DecidableEq M] in
include hy hZ hl hw₀ hwl in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios for regluing with an extra point lie in `moduliSet`,
for `w₀` at a mark.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, let `l` be a mark of the component `v`, and let
`w₀ ≠ 0` be homogeneous coordinates of the point `ofHomogeneous (y (inr l))`. For
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, the cross ratios
`TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new mark at a point `z` of `v`
that is not special, lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈
        moduliSet (Option (K ⊕ M)) := by
  filter_upwards [(C.tendsto_reglueMoveParams y w₀).eventually
    ((C.markAt v z hz).eventually_branchCrossRatios_mem_moduliSet_of_pair _
      (C.eq_or_of_det_markAt_eq_zero y hy hz
        fun _ hp ↦
          eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC y hy hw₀ hwl (hp.trans hl.symm)) hZ
      (hC.markAt v z hz) hdet (Option.some_ne_none l).symm
      (by rw [marking_point_markAt_none, marking_point_markAt_some, hl]))] with p hp
  rwa [reglueMoveCrossRatios_def]

include hy hZ hl hw₀ hwl in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios of the regluing with an extra point, for `w₀` at a
mark.** Under the hypotheses of `TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark`,
for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)` the cross ratios of
`C.reglueMove hC y Z σ τ x v w` are `TreeCurve.reglueMoveCrossRatios`, computed on the tree with
the new mark at a point `z` of `v` that is not special. -/
theorem eventually_coe_reglueMove_of_mark (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      (C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 :
          (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
        C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 :=
  C.eventually_coe_reglueMove_of_eventually_mem y hZ hC hz
    (fun e he h ↦ Sum.inl_ne_inr (eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC y hy hw₀ hwl
      (((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he).trans hl.symm) h))
    (C.eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark y hy hZ hz hl hw₀ hwl hC hdet)

include hy hZ hl hw₀ hwl in
/-- **The regluing with an extra point is continuous near `(0, 0, x₀, w₀)` for `w₀` at a mark.**
Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous coordinates of the
special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, let `l` be a mark of the
component `v`, and let `w₀ ≠ 0` be homogeneous coordinates of the point `ofHomogeneous (y (inr l))`.
Then `C.reglueMove hC y Z σ τ x v w` is continuous in `(((σ, τ), x), w)` at every point near
`(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, the points where some gluing parameter `τ f`
is `0` or where `w` is proportional to the coordinates of a mark included. -/
theorem eventually_continuousAt_reglueMove_of_mark (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2) p := by
  -- A point of `v` that is not special, on which the tree with the new mark is built.
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  exact C.eventually_continuousAt_reglueMove_of_pair y hZ hC hz
    (C.eq_or_of_det_markAt_eq_zero y hy hz
      fun _ hp ↦ eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC y hy hw₀ hwl (hp.trans hl.symm))
    (fun e he h ↦ Sum.inl_ne_inr (eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC y hy hw₀ hwl
      (((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he).trans hl.symm) h))
    (C.eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark y hy hZ hz hl hw₀ hwl hC hdet)

end NearMark

/-! ### The value at `σ = 0`, `τ = 0` with an extra point -/

section Zero

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing with an extra point is `remarkMove`, off the special
points.** Let `C` be stable, and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points
`C.reglueMovedPoints x` give a position over `C.toModuli hC`, as in
`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`. Let `v` be a component and `w ≠ 0`
homogeneous coordinates of a point `ofHomogeneous w` of `v` that is not a special point of `C` and
not one of the points `ofHomogeneous (x j)` of the marks `inr j` on `v`. Then the regluing with an
extra point, with node positions `0` and gluing parameters `0`, is `remarkMove` at that position,
applied to the point of the fibre that `fiberHomeomorph hC` gives for the point of the glued curve
at `ofHomogeneous w` on `v`. -/
theorem eventually_reglueMove_zero_eq_remarkMove (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective (C.reglueMovedPoints x))
        (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
        (_ : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))),
        ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → ofHomogeneous w ∉ C.marking.specialPoints v →
          (∀ j, (C.marking.point (.inr j)).1 = v → ofHomogeneous w ≠ ofHomogeneous (x j)) →
          C.reglueMove hC y Z 0 0 x v w = remarkMove (C.three_le_card_of_isStable hC)
            (C.toModuli hC, fiberSmoothPoints hC hgn)
            (fiberHomeomorph hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)) := by
  filter_upwards [C.eventually_reglueBase_zero_eq_remarkBase (Z := Z) y hy hZ hC hyC,
    C.eventually_eq_of_det_reglueMarks_eq_zero y hy] with x hb hx
  obtain ⟨hgi, hgn, hgk, -⟩ := hb
  replace hgi : Function.Injective (C.reglueMovedPoints x) := by
    rwa [funext (C.reglueMovedPoints_def x)]
  replace hgn (j : M) : C.reglueMovedPoints x j ∉ nodeSet C.data := by
    rw [reglueMovedPoints_def]
    exact hgn j
  replace hgk (j : M) (k : K) :
      C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)) := by
    rw [reglueMovedPoints_def]
    exact hgk j k
  refine ⟨hgi, hgn, hgk, fun v w hw hz hzx ↦ ?_⟩
  -- The coordinates of the special points, those of the marks `inr j` being `x j`.
  set Y := Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) with hY
  set z := ofHomogeneous w
  -- The vector `w` is independent of the vectors in `Y` of the special points of `v`.
  have hYw (p) (hp : (C.marking.specialPoint p).1 = v) : (Matrix.of ![Y p, w]).det ≠ 0 := by
    intro hd
    have he := (ofHomogeneous_eq_ofHomogeneous_iff
      (C.ne_zero_of_det_eq_zero_imp_eq hC Y hx p) hw).2 hd
    rcases p with e | k | j
    · exact hz ((C.marking.mem_specialPoints_iff_exists_specialPoint).2
        ⟨.inl e, hp, (hyC (.inl e)).symm.trans he⟩)
    · exact hz ((C.marking.mem_specialPoints_iff_exists_specialPoint).2
        ⟨.inr (.inl k), hp, (hyC (.inr (.inl k))).symm.trans he⟩)
    · rw [Marking.specialPoint_inr] at hp
      exact hzx j hp (he.symm.trans (by rw [hY, Sum.elim_inr, reglueMarks_inr]))
  have hn : ¬ C.IsAtStayingNode Z 0 0 v w := C.not_isAtStayingNode_iff.2 fun e he _ ↦ by
    rw [Pi.zero_apply, ← hZ e]
    exact hYw (.inl e) ((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he)
  -- The tree with the marks `inr j` moved, and the point `z` of `v`, not special in it.
  set T := C.moveMarks _ hgi hgn hgk
  have hz' : z ∉ T.marking.specialPoints v := by
    rw [mem_specialPoints_moveMarks_iff]
    rintro (h | ⟨k, h⟩ | ⟨j, h⟩)
    · exact hz (Marking.mem_specialPoints_iff.2 (.inl h))
    · exact hz (Marking.mem_specialPoints_iff.2 (.inr ⟨.inl k, h⟩))
    · rw [C.out_reglueMovedPoints (hgn j), Sigma.mk.inj_iff] at h
      exact hzx j h.1 (eq_of_heq h.2).symm
  -- At `σ = 0`, `τ = 0` the cross ratios are those of `T` with the new mark at `z`.
  have hcr : C.reglueMoveCrossRatios hz y Z 0 0 x w = (T.markAt v z hz').crossRatios := by
    rw [reglueMoveCrossRatios_def]
    refine ((C.markAt v z hz).branchCrossRatios_zero_eq_crossRatios _
      (C.eq_of_det_markAt_eq_zero Y hx hz hYw) hZ).trans ?_
    rw [crossRatios_moveSpecialPoints_markAt_eq_markAt_moveMarks
      (x := fun p ↦ ofHomogeneous (Y p))
      (fun e ↦ by rw [hY, Sum.elim_inl, hyC, Marking.specialPoint_inl])
      (fun k ↦ by rw [hY, Sum.elim_inr, reglueMarks_inl, hyC, Marking.specialPoint_inr])
      (fun j ↦ by rw [reglueMovedPoints_def, hY, Sum.elim_inr, reglueMarks_inr]) hgi hgn hgk hz hz'
      _ (fun _ ↦ by rw [Sum.elim_inl]) (by rw [Sum.elim_inr, Option.elim_none])
      (fun _ ↦ by rw [Sum.elim_inr, Option.elim_some])]
  have hst : (T.markAt v z hz').IsStable :=
    IsStable.markAt (C := T) v z hz' (hC.moveMarks_reglueMovedPoints hgi hgn hgk)
  rw [C.reglueMove_eq_mkD hC hz hn, remarkMove_fiberSmoothPoints hC hgi hgn hgk]
  refine Subtype.ext ?_
  rw [Subtype.coe_mkD_of_pos (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr, coe_toModuli]
  funext q
  rw [crossRatios_stabilize, addMark_mk_of_notMem T v z hz']

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hZ in
/-- **At `σ = 0`, `τ = 0` the cross ratios for the extra point at a node are those of the tree
with the moved marks and a new sphere there.** Let `y` be coordinates of the actual special points
of `C` (`hyC`), and let `x` be coordinates of the marks `inr j` such that the coordinates `y`, with
those of the marks `inr j` replaced by `x j`, satisfy the hypothesis `hx` of
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. If the points `C.reglueMovedPoints x j` are
pairwise distinct, and none of them is a node or a mark `inl k`, then the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the node `g`, with node positions `0` and gluing
parameters `0`, are those of the tree `C.moveMarks` with these marks `inr j` and a new sphere
inserted at `g`. -/
theorem reglueBubbleCrossRatios_zero_eq_crossRatios_bubbleNode (g : C.Flag)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) {x : M → Fin 2 → ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p,
        Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) q]).det = 0 → p = q)
    (hgi : Function.Injective (C.reglueMovedPoints x))
    (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hgk : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))) :
    C.reglueBubbleCrossRatios g y Z 0 0 x =
      ((C.moveMarks _ hgi hgn hgk).bubbleNode g).crossRatios := by
  -- The coordinates of the special points of `C`, those of the marks `inr j` being `x j`, and
  -- the coordinates they give on `C.bubbleNode g`.
  set Y := Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) with hY
  have hYZ (e : (serreGraph C.data).E) : Y (.inl e) = Z e *ᵥ ![0, 1] := hZ e
  have hye (e : (serreGraph C.data).E) : ofHomogeneous (y (.inl e)) = (flagPoint C.data e).2 :=
    (hyC (.inl e)).trans (congrArg Sigma.snd (C.marking.specialPoint_inl e))
  have hm : C.reglueMarks y x = fun l ↦ Y (.inr l) := by
    funext l
    rw [hY, Sum.elim_inr]
  have hσ : C.extendBubbleNode g (0 : (serreGraph C.data).E → ℂ) 0 0 = 0 :=
    C.extendBubbleNode_zero g
  have hτ : (fun o : Option C.Flag ↦ o.elim ((0 : C.Flag → ℂ) g) 0) = 0 := by
    funext o
    cases o <;> rfl
  have hv : (fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y x)) =
      fun o ↦ C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inr o) := by
    funext o
    rcases o with _ | l
    · rw [Option.elim_none, bubbleNodeVec_inr_none]
    · rw [Option.elim_some, bubbleNodeVec_inr_some, hm]
  rw [reglueBubbleCrossRatios_def, hσ, hτ, hv,
    (C.bubbleNode g).branchCrossRatios_zero_eq_crossRatios _
      (C.eq_of_det_bubbleNodeVec_eq_zero g Z Y hx hYZ) (fun e ↦ bubbleNodeVec_inl g Z _ e)]
  refine crossRatios_moveSpecialPoints_bubbleNode_eq_bubbleNode_moveMarks
    (x := fun p ↦ ofHomogeneous (Y p))
    (fun k ↦ by rw [hY, Sum.elim_inr, reglueMarks_inl, hyC, Marking.specialPoint_inr])
    (fun j ↦ by rw [reglueMovedPoints_def, hY, Sum.elim_inr, reglueMarks_inr]) hgi hgn hgk g _
    (fun e ↦ ofHomogeneous_bubbleNodeVec_inl g Z _
      (fun e ↦ (congrArg ofHomogeneous (hZ e)).symm.trans (hye e)) e)
    (by rw [bubbleNodeVec_inr_none, ofHomogeneous_vecCons_one])
    (fun l ↦ by rw [bubbleNodeVec_inr_some])

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing with an extra point at a node is `remarkMove`.** Let `C` be
stable, and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points
`C.reglueMovedPoints x` give a position over `C.toModuli hC`, as in
`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`. Let `e` be a branch on the component `v`
and `w ≠ 0` homogeneous coordinates of its flag point. Then the regluing with an extra point,
with node positions `0` and gluing parameters `0`, is `remarkMove` at that position, applied to
the point of the fibre that `fiberHomeomorph hC` gives for the point of the glued curve at
`ofHomogeneous w` on `v`, which is the node of `e`. -/
theorem eventually_reglueMove_zero_eq_remarkMove_of_flagPoint (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective (C.reglueMovedPoints x))
        (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
        (_ : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))),
        ∀ (v : C.V) (e : (serreGraph C.data).E), (flagPoint C.data e).1 = v →
          ∀ w : Fin 2 → ℂ, w ≠ 0 → ofHomogeneous w = (flagPoint C.data e).2 →
          C.reglueMove hC y Z 0 0 x v w = remarkMove (C.three_le_card_of_isStable hC)
            (C.toModuli hC, fiberSmoothPoints hC hgn)
            (fiberHomeomorph hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)) := by
  filter_upwards [C.eventually_reglueBase_zero_eq_remarkBase (Z := Z) y hy hZ hC hyC,
    C.eventually_eq_of_det_reglueMarks_eq_zero y hy] with x hb hx
  obtain ⟨hgi, hgn, hgk, -⟩ := hb
  refine ⟨hgi, hgn, hgk, fun v e he w hw hwe ↦ ?_⟩
  -- The vector `w` is proportional to the coordinates `y (inl e')` of a flag point of `v`
  -- exactly when `e' = e`.
  have hsp (e' : (serreGraph C.data).E) (he' : (flagPoint C.data e').1 = v) :
      (C.marking.specialPoint (.inl e')).1 = v :=
    (congrArg Sigma.fst (C.marking.specialPoint_inl e')).trans he'
  have hye (e' : (serreGraph C.data).E) :
      ofHomogeneous (y (.inl e')) = (flagPoint C.data e').2 :=
    (hyC (.inl e')).trans (congrArg Sigma.snd (C.marking.specialPoint_inl e'))
  have hdet (e' : (serreGraph C.data).E) (he' : (flagPoint C.data e').1 = v) :
      (Matrix.of ![y (.inl e'), w]).det = 0 ↔ e' = e := by
    rw [← ofHomogeneous_eq_ofHomogeneous_iff (C.ne_zero_of_det_eq_zero_imp_eq hC y hy _) hw]
    refine ⟨fun h ↦ Sum.inl_injective (C.eq_of_ofHomogeneous_eq y hy
      ((hsp e' he').trans (hsp e he).symm) (h.trans (hwe.trans (hye e).symm))), ?_⟩
    intro h
    rw [h]
    exact (hye e).trans hwe.symm
  have hd (e' : (serreGraph C.data).E) :
      Z e' *ᵥ ![(0 : (serreGraph C.data).E → ℂ) e', 1] = y (.inl e') := by
    rw [Pi.zero_apply, hZ]
  -- The extra point is at the node of `e`, which stays, and at no other.
  have hr := C.reglueMove_eq_mkD_of_branch hC (y := y) (σ := 0) (τ := 0) (x := x) e he rfl
    (by rw [hd, hdet e he]) fun e' he' _ h ↦ by rw [(hdet e' he').1 (by rwa [hd] at h)]
  -- The tree with the marks `inr j` moved, and its point at the node of `e`.
  set T := C.moveMarks _ hgi hgn hgk
  have hst : (T.bubbleNode e.1).IsStable :=
    IsStable.bubbleNode T e.1 (hC.moveMarks_reglueMovedPoints hgi hgn hgk)
  have hcr := C.reglueBubbleCrossRatios_zero_eq_crossRatios_bubbleNode y hZ e.1 hyC hx hgi hgn hgk
  have hP : (Quotient.mk _ ⟨v, ofHomogeneous w⟩ : GluedCurve C.data) = nodeOfFlag C.data e.1 := by
    subst he
    exact (congrArg (fun z ↦ (Quotient.mk _ ⟨(flagPoint C.data e).1, z⟩ : GluedCurve C.data))
      hwe).trans (mk_flagPoint C.data e)
  rw [hr, remarkMove_fiberSmoothPoints hC hgi hgn hgk]
  refine Subtype.ext ?_
  rw [Subtype.coe_mkD_of_pos (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr, coe_toModuli]
  funext q
  rw [crossRatios_stabilize, hP, addMark_nodeOfFlag]

end Zero

end Move

end TreeCurve

end SymplecticGeometry.StableCurve

end
