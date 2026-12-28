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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, the cross ratios lie in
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
coordinates (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios`), which are those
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
(`TreeCurve.reglueMove_eq_mkD`), except where the extra point sits at a node that stays.

These cross ratios are wrong at such a node: if `τ e.1 = 0` at a branch `e` on `v` and `w` is
proportional to `Z e *ᵥ ![σ e, 1]`, the coordinates of the moved flag point, then the vector of
`none` and those of the marks beyond the node are proportional on the component of `v`, and some
cross ratios are `projDiv 0 0`. The limit there, as `w` tends to that point with `τ e.1 = 0`, is
the curve with a new sphere at the node carrying `none`, as `TreeCurve.addMark` gives at a node.
So there the regluing with an extra point takes the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree `C.bubbleNode e.1`, computed with the moved
branch matrices extended to it (`TreeCurve.extendBubbleNode`, with gluing parameter `0` at both
nodes of the new sphere) and with `none` at the point `1` of the new sphere
(`TreeCurve.reglueMove_eq_mkD_of_exists`); these depend on `σ` and `τ` like the regluing.

In both cases, where the cross ratios leave `moduliSet`, the regluing with an extra point is
`TreeCurve.reglueMoveDefault`: when the points `TreeCurve.reglueMovedPoints` given by the
coordinates `x j` can carry the marks `inr j`, the point `toFiber` of the stable tree
`C.moveMarks` at the point given by `w` on `v`, which adds the new mark there as `remarkMove`
does, and otherwise the point `toFiber` of `C` there. Near `(((0, 0), x₀), w₀)`, for
`ofHomogeneous w₀` off the special points of `v` and `w₀` independent of their coordinates in
`y`, the extra point is at no moved flag point of `v`
(`TreeCurve.eventually_det_moved_flagPoint_ne_zero`), and the coordinates `y`
with `w₀` added satisfy the hypothesis of `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`
on the tree with the new mark at `ofHomogeneous w₀`, so the statements of
`Smooth/Plumbing/Branch.lean` for that tree give the cross ratios of `reglueMove`
(`TreeCurve.eventually_coe_reglueMove`) and its continuity, through the nodes included
(`TreeCurve.eventually_continuousAt_reglueMove`).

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
`ofHomogeneous w`, which is the tree of `remarkMove` there (`remarkMove_eq`,
`TreeCurve.addMark_mk_of_notMem`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reglueCrossRatios`: the cross ratios of the marks for
  the moved branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBase`: the regluing of a stable tree of
  spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios`: the cross ratios of the marks
  and of an extra point, computed on the tree with a new mark at a point that is not special.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios`: the cross ratios of the
  marks and of an extra point at a node that stays, computed on the tree with a new sphere there.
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
  an extra point is continuous at every point near `(((0, 0), x₀), w₀)`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_zero_eq_remarkMove`: at
  `σ = 0`, `τ = 0` and `x` near `x₀` the regluing with an extra point off the special points is
  `remarkMove` at the position of the marks `x`.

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

/-- **The cross ratios of the marks for regluing**: at a quadruple `q`, the cross ratio of the
vectors of the marks on `plumbComponent C q`, for the branch matrices of the moved coordinate
matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, the marks having the
coordinates `C.reglueMarks y x`. -/
def reglueCrossRatios (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ :=
  fun q ↦ projDiv
    (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) (C.reglueMarks y x)
      (C.plumbComponent q) q : ℂ)
    (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) (C.reglueMarks y x)
      (C.plumbComponent q) q : ℂ)

/-- The definition of the cross ratios of the marks for regluing. -/
theorem reglueCrossRatios_def (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (q : Fin 4 ↪ K ⊕ M) :
    C.reglueCrossRatios y Z σ τ x q = projDiv
      (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) (C.reglueMarks y x)
        (C.plumbComponent q) q : ℂ)
      (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) (C.reglueMarks y x)
        (C.plumbComponent q) q : ℂ) :=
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
the special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the vector
`TreeCurve.reglueCrossRatios C y Z σ τ x` lies in `moduliSet (K ⊕ M)`. -/
theorem eventually_reglueCrossRatios_mem_moduliSet (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueCrossRatios y Z p.1.1 p.1.2 p.2 ∈ moduliSet (K ⊕ M) := by
  filter_upwards [(C.tendsto_prodMap_reglueMarks y).eventually
    (C.eventually_projDiv_crossRatioNum_branchMatrix_mem_moduliSet y hy hZ hC hdet)] with p hp
  rwa [funext (C.reglueCrossRatios_def y Z p.1.1 p.1.2 p.2)]

include hy hZ in
/-- **Near `((0, 0), x₀)` the cross ratios of the regluing are those of the marks.** Let `C` be
stable, let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the
special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For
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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. Then `C.reglueBase hC y Z σ τ x` is
continuous in `((σ, τ), x)` at every point near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`,
the points where some gluing parameter `τ f` is `0` included. -/
theorem eventually_continuousAt_reglueBase (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
        C.reglueBase hC y Z p.1.1 p.1.2 p.2) p := by
  filter_upwards [(C.tendsto_prodMap_reglueMarks y).eventually
      (C.eventually_continuousAt_projDiv_crossRatioNum_branchMatrix y hy hZ),
    (C.eventually_reglueCrossRatios_mem_moduliSet y hy hZ hC hdet).eventually_nhds]
    with p hc hmem
  simp only [reglueBase_def]
  exact (hc.comp (C.continuous_prodMap_reglueMarks y).continuousAt).subtype_mkD hmem _

end Near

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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, by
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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, let `g j` be the point
`ofHomogeneous (x j)` of the component of the mark `inr j`, as a point of the glued curve. These
points are pairwise distinct and none is a node (`hgn`) or a mark `inl k`, so that the points
`fiberSmoothPoints hC hgn` over `C.toModuli hC` form a position
(`mem_remarkPositions_fiberSmoothPoints`), and the regluing with node positions `0` and gluing
parameters `0` is `remarkBase` at that position. -/
theorem eventually_reglueBase_zero_eq_remarkBase (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective fun j ↦
          (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ : GluedCurve C.data))
        (hgn : ∀ j, (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ :
          GluedCurve C.data) ∉ nodeSet C.data)
        (_ : ∀ j k, (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩ :
          GluedCurve C.data) ≠ Quotient.mk _ (C.marking.point (.inl k))),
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
  -- The points `g j` of the statement, and that `C.moveMarks` may move the marks `inr j` to them.
  have hgn := mk_moveSpecialPoints_inr_notMem_nodeSet hX hf
  have hgi := injective_mk_moveSpecialPoints_inr hX hf
  have hgk := mk_moveSpecialPoints_inr_ne_mk_inl hX hf hk
  have hgC (j : M) : (Quotient.mk _ ⟨(C.marking.point (.inr j)).1,
      ofHomogeneous (Y (.inr (.inr j)))⟩ : GluedCurve C.data).out.1 =
        (C.marking.point (.inr j)).1 := by
    rw [← eq_of_mk_eq_of_notMem_flagPointSet
      (notMem_flagPointSet_of_moveSpecialPoints hX hf (.inr j))
      (Quotient.out_eq _).symm]
  simp only [hxj] at hgn hgi hgk hgC
  refine ⟨hgi, hgn, hgk, Subtype.ext ?_⟩
  -- At `σ = 0`, `τ = 0` the cross ratios are those of `C` with the marks `inr j` moved.
  have hcr : C.reglueCrossRatios y Z 0 0 x = (C.moveMarks _ hgi hgn hgk).crossRatios := by
    ext q
    have hm : C.reglueMarks y x = fun l ↦ Y (.inr l) := by
      funext l
      rw [hY, Sum.elim_inr]
    rw [reglueCrossRatios_def]
    simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
    rw [hm, C.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios Y hx hZ q,
      crossRatios_moveSpecialPoints_eq_moveMarks hX hf hk]
    simp only [hxj]
  have hst : (C.moveMarks _ hgi hgn hgk).IsStable := (isStable_moveMarks_iff hgC).2 hC
  rw [C.coe_reglueBase_of_mem hC (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr,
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
that is not special, at a quadruple `q` of `Option (K ⊕ M)`: the cross ratio of the vectors of
the marks of the tree `C.markAt v z hz` on its component `plumbComponent q`, for the branch
matrices of the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters
`τ`, the marks `some l` having the coordinates `C.reglueMarks y x` and the mark `none` the
coordinates `w`. They do not depend on `z` (`TreeCurve.reglueMoveCrossRatios_congr`). -/
def reglueMoveCrossRatios {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) :
    (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ :=
  fun q ↦ projDiv
    ((C.markAt v z hz).crossRatioNum
      ((C.markAt v z hz).branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
      (fun o ↦ o.elim w (C.reglueMarks y x)) ((C.markAt v z hz).plumbComponent q) q : ℂ)
    ((C.markAt v z hz).crossRatioDen
      ((C.markAt v z hz).branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
      (fun o ↦ o.elim w (C.reglueMarks y x)) ((C.markAt v z hz).plumbComponent q) q : ℂ)

omit [Fintype K] [Fintype M] in
/-- The definition of the cross ratios for regluing with an extra point. -/
theorem reglueMoveCrossRatios_def {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) (q : Fin 4 ↪ Option (K ⊕ M)) :
    C.reglueMoveCrossRatios hz y Z σ τ x w q = projDiv
      ((C.markAt v z hz).crossRatioNum
      ((C.markAt v z hz).branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun o ↦ o.elim w (C.reglueMarks y x)) ((C.markAt v z hz).plumbComponent q) q : ℂ)
      ((C.markAt v z hz).crossRatioDen
      ((C.markAt v z hz).branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun o ↦ o.elim w (C.reglueMarks y x)) ((C.markAt v z hz).plumbComponent q) q : ℂ) :=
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
  simp only [reglueMoveCrossRatios_def, branchMatrix_withMarking]
  rw [C.plumbComponent_markAt_congr v hz hz', C.crossRatioNum_markAt_congr v hz hz',
    C.crossRatioDen_markAt_congr v hz hz']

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
  rw [reglueMovedPoints_def, ← eq_of_mk_eq_of_notMem_flagPointSet hn (Quotient.out_eq _).symm]

omit [Fintype K] [Fintype M] in
/-- Where the point `C.reglueMovedPoints x j` is not a node, its chosen lift to the normalization
lies on the component of the mark `inr j`. -/
theorem out_reglueMovedPoints_fst {x : M → Fin 2 → ℂ} {j : M}
    (hn : C.reglueMovedPoints x j ∉ nodeSet C.data) :
    (C.reglueMovedPoints x j).out.1 = (C.marking.point (.inr j)).1 := by
  rw [C.out_reglueMovedPoints hn]

variable [DecidableEq K] [DecidableEq M]

omit [DecidableEq K] [DecidableEq M] in
/-- Where the points `C.reglueMovedPoints x j` are pairwise distinct, and none of them is a node
or a mark `inl k`, the tree `C.moveMarks` with these marks `inr j` is stable when `C` is. -/
theorem IsStable.moveMarks_reglueMovedPoints {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {x : M → Fin 2 → ℂ} (hx : Function.Injective (C.reglueMovedPoints x))
    (hn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hm : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))) :
    (C.moveMarks _ hx hn hm).IsStable :=
  (isStable_moveMarks_iff fun j ↦ C.out_reglueMovedPoints_fst (hn j)).2 hC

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

/-- **The cross ratios for regluing with the extra point at a node.** At a quadruple `q` of
`Option (K ⊕ M)`: the cross ratio of the vectors of the marks of the tree `C.bubbleNode f`, on
which the mark `none` is the point `1` of a new sphere inserted at the node `f`, on its component
`plumbComponent q`. It is computed, as `TreeCurve.reglueCrossRatios`, with the branch matrices of
the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, extended to
the new tree (`TreeCurve.extendBubbleNode`): the branches at the points `0` and `∞` of the new
sphere get the coordinate matrices `1` and `!![0, 1; 1, 0]` and the node position `0`, and the new
node `none` gets the gluing parameter `τ f`. The marks `some l` have the coordinates
`C.reglueMarks y x` and the mark `none` the coordinates `![1, 1]`. -/
def reglueBubbleCrossRatios (f : C.Flag) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ :=
  fun q ↦ projDiv
    ((C.bubbleNode f).crossRatioNum
      ((C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
          !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
      (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) ((C.bubbleNode f).plumbComponent q) q : ℂ)
    ((C.bubbleNode f).crossRatioDen
      ((C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
          !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
      (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) ((C.bubbleNode f).plumbComponent q) q : ℂ)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- The definition of the cross ratios for regluing with the extra point at a node. -/
theorem reglueBubbleCrossRatios_def (f : C.Flag) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (q : Fin 4 ↪ Option (K ⊕ M)) :
    C.reglueBubbleCrossRatios f y Z σ τ x q = projDiv
      ((C.bubbleNode f).crossRatioNum
        ((C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
          !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
        (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) ((C.bubbleNode f).plumbComponent q) q : ℂ)
      ((C.bubbleNode f).crossRatioDen
        ((C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
          !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
        (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) ((C.bubbleNode f).plumbComponent q) q : ℂ) :=
  (rfl)

/-! ### The regluing with an extra point -/

open Classical in
/-- **The regluing of a stable tree of spheres with an extra point.** With the data of
`TreeCurve.reglueBase` and a point of the normalization of `C` given by a component `v` and
homogeneous coordinates `w` on it, this is the point of `Moduli (Option (K ⊕ M))` given by
`Subtype.mkD`, with default `TreeCurve.reglueMoveDefault`, of these cross ratios:
* if, at a branch `e` on `v` whose node stays (`τ e.1 = 0`), the coordinates `w` are proportional
  to `Z e *ᵥ ![σ e, 1]`, those of the moved flag point, the cross ratios
  `TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node `e.1` carrying the
  mark `none` (`TreeCurve.reglueMove_eq_mkD_of_exists`);
* otherwise, the cross ratios `TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new
  mark at a fixed point of `v` that is not special and with the mark `none` at the coordinates
  `w`; these cross ratios do not depend on that point (`TreeCurve.reglueMove_eq_mkD`). -/
def reglueMove (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    Moduli (Option (K ⊕ M)) :=
  Subtype.mkD
    (if h : ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧ τ e.1 = 0 ∧
        (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0 then
      C.reglueBubbleCrossRatios h.choose.1 y Z σ τ x
    else
      C.reglueMoveCrossRatios (C.marking.finite_specialPoints v).infinite_compl.nonempty.some_mem
        y Z σ τ x w)
    (C.reglueMoveDefault hC x v w)

/-- **The regluing with an extra point at a node that stays.** If, at some branch `e` on `v` with
`τ e.1 = 0`, the coordinates `w` are proportional to those of the moved flag point,
`Z e *ᵥ ![σ e, 1]`, the regluing with an extra point is `Subtype.mkD` of the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node of the branch chosen
by `h`, with default `TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_eq_mkD_of_exists (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (h : ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧ τ e.1 = 0 ∧
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD (C.reglueBubbleCrossRatios h.choose.1 y Z σ τ x)
        (C.reglueMoveDefault hC x v w) := by
  rw [reglueMove, dite_eq_left_of_eq_true (eq_true h)]

/-- **The regluing with an extra point, on the tree with the new mark at any point of `v` that is
not special.** If at no branch `e` on `v` with `τ e.1 = 0` the coordinates `w` are proportional to
those of the moved flag point, `Z e *ᵥ ![σ e, 1]`, then for every point `z` of `v` that is not
special, the regluing with an extra point is `Subtype.mkD` of the cross ratios
`TreeCurve.reglueMoveCrossRatios` computed on `C.markAt v z hz`, with default
`TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_eq_mkD (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (hn : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 = 0 →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD (C.reglueMoveCrossRatios hz y Z σ τ x w) (C.reglueMoveDefault hC x v w) := by
  rw [reglueMove, dite_eq_right_of_eq_false (eq_false fun ⟨e, he, hτ, hd⟩ ↦ hn e he hτ hd),
    C.reglueMoveCrossRatios_congr _ hz]

/-- Under the hypothesis `hn` of `TreeCurve.reglueMove_eq_mkD`, where the cross ratios for
regluing with an extra point lie in `moduliSet`, computed on the tree with the new mark at any
point `z` of `v` that is not special, they are the cross ratios of the regluing with the extra
point. -/
theorem coe_reglueMove_of_mem (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (hn : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 = 0 →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0)
    (h : C.reglueMoveCrossRatios hz y Z σ τ x w ∈ moduliSet (Option (K ⊕ M))) :
    (C.reglueMove hC y Z σ τ x v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
      C.reglueMoveCrossRatios hz y Z σ τ x w := by
  rw [C.reglueMove_eq_mkD hC hz hn, Subtype.coe_mkD_of_pos h]

/-- Under the hypothesis `hn` of `TreeCurve.reglueMove_eq_mkD`, where the cross ratios for
regluing with an extra point do not lie in `moduliSet`, computed on the tree with the new mark at
any point `z` of `v` that is not special, the regluing with the extra point is
`TreeCurve.reglueMoveDefault`. -/
theorem reglueMove_of_notMem (hC : C.IsStable) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (hn : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 = 0 →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0)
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
hypothesis of `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` on the tree with the new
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
include hZ hw₀ in
/-- **Near `(0, 0, x₀, w₀)` the extra point is at no moved flag point of `v`.** If `w₀` is
independent of the coordinates in `y` of the special points of `v`, then for
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)` the coordinates `w` are proportional to the
coordinates `Z e *ᵥ ![σ e, 1]` of no moved flag point of `v`, so that the hypothesis `hn` of
`TreeCurve.reglueMove_eq_mkD` holds. -/
theorem eventually_det_moved_flagPoint_ne_zero :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → p.1.1.2 e.1 = 0 →
        (Matrix.of ![Z e *ᵥ ![p.1.1.1 e, 1], p.2]).det ≠ 0 := by
  refine eventually_all.2 fun e ↦ ?_
  by_cases he : (flagPoint C.data e).1 = v
  · -- The determinant at the branch `e`, as a function of the parameters.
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
      exact hw₀ (.inl e) ((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he)
    exact (hc.continuousAt.eventually_ne h0).mono fun p hp _ _ ↦ hp
  · exact Eventually.of_forall fun p h ↦ absurd h he

omit [DecidableEq K] [DecidableEq M] in
include hy hZ hw₀ in
/-- **Near `(0, 0, x₀, w₀)` the cross ratios for regluing with an extra point lie in
`moduliSet`.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`,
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
    ((C.markAt v _ hz₀).eventually_projDiv_crossRatioNum_branchMatrix_mem_moduliSet _
      (C.eq_of_det_markAt_eq_zero y hy hz₀ hw₀) hZ (hC.markAt v _ hz₀) hdet)] with p hp
  rw [funext (C.reglueMoveCrossRatios_def hz₀ y Z p.1.1.1 p.1.1.2 p.1.2 p.2)]
  exact hp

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
        C.reglueMoveCrossRatios hz₀ y Z p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  filter_upwards [C.eventually_reglueMoveCrossRatios_mem_moduliSet y hy hZ hz₀ hw₀ hC hdet,
    C.eventually_det_moved_flagPoint_ne_zero y hZ hw₀] with p hp hn
  exact C.coe_reglueMove_of_mem hC hz₀ hn hp

include hy hZ hz₀ hw₀ in
/-- **The regluing with an extra point is continuous near `(0, 0, x₀, w₀)` for `w₀` off the
special points.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`,
and let `ofHomogeneous w₀` not be a special point of the component `v`, with `w₀` independent of
the coordinates in `y` of the special points of `v`. Then `C.reglueMove hC y Z σ τ x v w` is
continuous in `(((σ, τ), x), w)` at every point near `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`, the points where some gluing parameter `τ f` is `0` included. -/
theorem eventually_continuousAt_reglueMove (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2) p := by
  filter_upwards [(C.tendsto_reglueMoveParams y w₀).eventually
      ((C.markAt v _ hz₀).eventually_continuousAt_projDiv_crossRatioNum_branchMatrix _
        (C.eq_of_det_markAt_eq_zero y hy hz₀ hw₀) hZ),
    (C.eventually_coe_reglueMove y hy hZ hz₀ hw₀ hC hdet).eventually_nhds,
    (C.eventually_reglueMoveCrossRatios_mem_moduliSet y hy hZ hz₀ hw₀ hC hdet).eventually_nhds]
    with p hc hcoe hmem
  have hc' : ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMoveCrossRatios hz₀ y Z p.1.1.1 p.1.1.2 p.1.2 p.2) p :=
    (hc.comp_of_eq (C.continuous_reglueMoveParams y).continuousAt rfl).congr
      (Eventually.of_forall fun p' ↦ funext fun q ↦
        (C.reglueMoveCrossRatios_def hz₀ y Z p'.1.1.1 p'.1.1.2 p'.1.2 p'.2 q).symm)
  refine (hc'.subtype_mkD hmem
    ((C.markAt v _ hz₀).toModuli (hC.markAt v _ hz₀))).congr ?_
  filter_upwards [hcoe, hmem] with p' h1 h2
  exact Subtype.ext ((Subtype.coe_mkD_of_pos h2 _).trans h1.symm)

end Near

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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` that are coordinates of the actual special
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
  have hn (e : (serreGraph C.data).E) (he : (flagPoint C.data e).1 = v)
      (_ : (0 : C.Flag → ℂ) e.1 = 0) :
      (Matrix.of ![Z e *ᵥ ![(0 : (serreGraph C.data).E → ℂ) e, 1], w]).det ≠ 0 := by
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
    funext q
    rw [reglueMoveCrossRatios_def]
    simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
    refine ((C.markAt v z hz).projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios _
      (C.eq_of_det_markAt_eq_zero Y hx hz hYw) hZ q).trans ?_
    rw [crossRatios_moveSpecialPoints_markAt_eq_markAt_moveMarks
      (x := fun p ↦ ofHomogeneous (Y p))
      (fun e ↦ by rw [hY, Sum.elim_inl, hyC, Marking.specialPoint_inl])
      (fun k ↦ by rw [hY, Sum.elim_inr, reglueMarks_inl, hyC, Marking.specialPoint_inr])
      (fun j ↦ by rw [reglueMovedPoints_def, hY, Sum.elim_inr, reglueMarks_inr]) hgi hgn hgk hz hz'
      _ (fun _ ↦ by rw [Sum.elim_inl]) (by rw [Sum.elim_inr, Option.elim_none])
      (fun _ ↦ by rw [Sum.elim_inr, Option.elim_some])]
  have hst : (T.markAt v z hz').IsStable :=
    IsStable.markAt (C := T) v z hz' (hC.moveMarks_reglueMovedPoints hgi hgn hgk)
  -- The tree of `remarkMove` at this position, before stabilizing, is `T` with the new mark at
  -- `z`; the proofs that `moveMarks` takes differ, so the equality goes through a general `f`.
  have key : ∀ f : M → GluedCurve C.data, f = C.reglueMovedPoints x → ∀ h₁ h₂ h₃
      (P : GluedCurve C.data), P = Quotient.mk _ ⟨v, z⟩ →
      (C.moveMarks f h₁ h₂ h₃).addMark P = T.markAt v z hz' := by
    rintro f rfl _ _ _ P rfl
    exact addMark_mk_of_notMem T v z hz'
  have hp := mem_remarkPositions_fiberSmoothPoints (C.three_le_card_of_isStable hC) hC hgi hgn hgk
  rw [C.reglueMove_eq_mkD hC hz hn, remarkMove_eq hp hC rfl (proj_fiberHomeomorph hC _)]
  refine Subtype.ext ?_
  rw [Subtype.coe_mkD_of_pos (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr, coe_toModuli]
  funext q
  rw [crossRatios_stabilize, key _ (fiberPoints_fiberSmoothPoints hC rfl hgn _) _ _ _ _
    ((fiberHomeomorph hC).symm_apply_apply _)]

end Zero

end Move

end TreeCurve

end SymplecticGeometry.StableCurve

end
