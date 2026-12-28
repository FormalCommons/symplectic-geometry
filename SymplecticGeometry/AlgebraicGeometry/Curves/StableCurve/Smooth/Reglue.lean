/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark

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
(`Moduli.mkD`), as `TreeCurve.plumb` is defined for the plumbing matrices.

Near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, for invertible `Z` and coordinates `y` as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, the cross ratios lie in
`moduliSet (K ⊕ M)` (`TreeCurve.eventually_coe_reglueBase`), and the regluing is continuous in
`((σ, τ), x)`, through the nodes where some `τ f = 0` included
(`TreeCurve.eventually_continuousAt_reglueBase`). Both follow from the statements of
`Smooth/Plumbing/Branch.lean` for all the marks, composed with the continuous map that adds the
fixed coordinates of the marks `inl k`, and the continuity then follows from
`Moduli.continuousAt_mkD`, as `TreeCurve.eventually_continuousAt_plumb` does.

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
the normalization of `C`: a component `v` and homogeneous coordinates `w` on it. Where
`z = ofHomogeneous w` is not a special point of `v`, its cross ratios are those of the regluing of
the tree `C.markAt v z _` with the new mark `none` at `z`, the mark `none` having the coordinates
`w` (`TreeCurve.reglueMoveCrossRatios`), wherever these lie in `moduliSet`. Moving the new mark
within `v` off the special points changes neither the vectors of the marks nor the components on
which the cross ratios are computed, since it changes no comparison between the projections of
the marks (`TreeCurve.plumbComponent_markAt_congr`), so these cross ratios may be computed on the
tree with the new mark at any such point (`TreeCurve.reglueMoveCrossRatios_congr`). Elsewhere
`reglueMove` is the point of the stabilization of `C.addMark` at the point given by `z`. Near
`(((0, 0), x₀), w₀)`, for `ofHomogeneous w₀` off the special points of `v` and `w₀` independent of
their coordinates in `y`, the coordinates `y` with `w₀` added satisfy the hypothesis of
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` on the tree with the new mark at
`ofHomogeneous w₀`, so the statements of `Smooth/Plumbing/Branch.lean` for that tree give the
cross ratios of `reglueMove` (`TreeCurve.eventually_coe_reglueMove`) and its continuity, through
the nodes included (`TreeCurve.eventually_continuousAt_reglueMove`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reglueCrossRatios`: the cross ratios of the marks for
  the moved branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBase`: the regluing of a stable tree of
  spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios`: the cross ratios of the marks
  and of an extra point that is not special.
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
  Moduli.mkD (C.reglueCrossRatios y Z σ τ x) (C.toModuli hC)

/-- The definition of the regluing of a stable tree of spheres. -/
theorem reglueBase_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueBase hC y Z σ τ x = Moduli.mkD (C.reglueCrossRatios y Z σ τ x) (C.toModuli hC) :=
  (rfl)

/-- Where the cross ratios of the marks for regluing lie in `moduliSet (K ⊕ M)`, they are the
cross ratios of the regluing. -/
theorem coe_reglueBase_of_mem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∈ moduliSet (K ⊕ M)) :
    (C.reglueBase hC y Z σ τ x : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
      C.reglueCrossRatios y Z σ τ x := by
  rw [reglueBase_def, Moduli.coe_mkD_of_mem h]

/-- Where the cross ratios of the marks for regluing are not in `moduliSet (K ⊕ M)`, the regluing
is the point of the tree. -/
theorem reglueBase_of_notMem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∉ moduliSet (K ⊕ M)) :
    C.reglueBase hC y Z σ τ x = C.toModuli hC := by
  rw [reglueBase_def, Moduli.mkD_of_notMem h]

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
  exact Moduli.continuousAt_mkD (hc.comp (C.continuous_prodMap_reglueMarks y).continuousAt)
    hmem _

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

/-! ### A new mark at a point that is not special, for the branch matrices -/

section MarkAt

variable {L : Type*} (D : TreeCurve L) (v : D.V) {R : Type*} [CommRing R]
  (M : (serreGraph D.data).E → Matrix (Fin 2) (Fin 2) R)

/-- The vector of an old mark `some l` of the tree with a new mark is that of the mark `l`
of `D`. -/
theorem markVector_markAt_some {z : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
    (m : Option L → Fin 2 → R) (u : D.V) (l : L) :
    (D.markAt v z hz).markVector M m u (Option.some l) =
      D.markVector M (fun l ↦ m (Option.some l)) u l := by
  rw [markVector_withMarking, Marking.point_optionElim_some, markVector_def]

/-- The vector of the new mark `none` on a component `u` is its coordinates carried from the
component `v` that carries it by the transition matrix. -/
theorem markVector_markAt_none {z : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
    (m : Option L → Fin 2 → R) (u : D.V) :
    (D.markAt v z hz).markVector M m u none = D.transitionMatrix M u v *ᵥ m none := by
  rw [markVector_withMarking, Marking.point_optionElim_none]

/-- The vectors of the marks of the tree with a new mark on `v` do not depend on where on `v`
the new mark is. -/
theorem markVector_markAt_congr {z z' : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
    (hz' : z' ∉ D.marking.specialPoints v) (m : Option L → Fin 2 → R) (u : D.V)
    (o : Option L) :
    (D.markAt v z hz).markVector M m u o = (D.markAt v z' hz').markVector M m u o := by
  rcases o with _ | l
  · rw [markVector_markAt_none, markVector_markAt_none]
  · rw [markVector_markAt_some, markVector_markAt_some]

/-- The numerators of the cross ratios of the tree with a new mark on `v` do not depend on where
on `v` the new mark is. -/
theorem crossRatioNum_markAt_congr {z z' : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
    (hz' : z' ∉ D.marking.specialPoints v) (m : Option L → Fin 2 → R) (u : D.V)
    (q : Fin 4 ↪ Option L) :
    (D.markAt v z hz).crossRatioNum M m u q = (D.markAt v z' hz').crossRatioNum M m u q := by
  simp only [crossRatioNum_def, D.markVector_markAt_congr v M hz hz']

/-- The denominators of the cross ratios of the tree with a new mark on `v` do not depend on
where on `v` the new mark is. -/
theorem crossRatioDen_markAt_congr {z z' : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
    (hz' : z' ∉ D.marking.specialPoints v) (m : Option L → Fin 2 → R) (u : D.V)
    (q : Fin 4 ↪ Option L) :
    (D.markAt v z hz).crossRatioDen M m u q = (D.markAt v z' hz').crossRatioDen M m u q := by
  simp only [crossRatioDen_def, D.markVector_markAt_congr v M hz hz']

omit [CommRing R] in
/-- Two projections of marks of the tree with a new mark on `v` onto a component agree for one
position of the new mark exactly when they agree for another: the new mark projects onto `v`
to its position, which no old mark projects to, and onto every other component to the flag
point toward `v`. -/
theorem pointToward_markAt_eq_iff_congr {z z' : OnePoint ℂ}
    (hz : z ∉ D.marking.specialPoints v) (hz' : z' ∉ D.marking.specialPoints v) (u : D.V)
    (a b : Option L) :
    (D.markAt v z hz).pointToward u a = (D.markAt v z hz).pointToward u b ↔
      (D.markAt v z' hz').pointToward u a = (D.markAt v z' hz').pointToward u b := by
  by_cases hu : u = v
  · subst hu
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [pointToward_markAt_some, pointToward_markAt_none_self]
    · exact iff_of_false (fun h ↦ hz (h ▸ D.pointToward_mem_specialPoints u b))
        (fun h ↦ hz' (h ▸ D.pointToward_mem_specialPoints u b))
    · exact iff_of_false (fun h ↦ hz (h ▸ D.pointToward_mem_specialPoints u a))
        (fun h ↦ hz' (h ▸ D.pointToward_mem_specialPoints u a))
  · rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [pointToward_markAt_some, D.pointToward_markAt_none_of_ne v _ hz hu,
        D.pointToward_markAt_none_of_ne v _ hz' hu]

omit [CommRing R] in
/-- The component on which the cross ratio of a quadruple of the tree with a new mark on `v` is
computed does not depend on where on `v` the new mark is. -/
theorem plumbComponent_markAt_congr {z z' : OnePoint ℂ}
    (hz : z ∉ D.marking.specialPoints v) (hz' : z' ∉ D.marking.specialPoints v)
    (q : Fin 4 ↪ Option L) :
    (D.markAt v z hz).plumbComponent q = (D.markAt v z' hz').plumbComponent q := by
  have hP : (fun u ↦ (D.markAt v z hz).pointToward u (q 0) ≠
        (D.markAt v z hz).pointToward u (q 1) ∧
      (D.markAt v z hz).pointToward u (q 0) ≠ (D.markAt v z hz).pointToward u (q 2) ∧
      (D.markAt v z hz).pointToward u (q 1) ≠ (D.markAt v z hz).pointToward u (q 2)) =
      fun u ↦ (D.markAt v z' hz').pointToward u (q 0) ≠
        (D.markAt v z' hz').pointToward u (q 1) ∧
      (D.markAt v z' hz').pointToward u (q 0) ≠ (D.markAt v z' hz').pointToward u (q 2) ∧
      (D.markAt v z' hz').pointToward u (q 1) ≠ (D.markAt v z' hz').pointToward u (q 2) :=
    funext fun u ↦ by simp only [ne_eq, D.pointToward_markAt_eq_iff_congr v hz hz' u]
  have key : ∀ {P P' : D.V → Prop} (h : ∃ u, P u) (h' : ∃ u, P' u), P = P' →
      h.choose = h'.choose := by
    rintro P P' h h' rfl
    rfl
  rw [plumbComponent_def, plumbComponent_def]
  exact key _ _ hP

end MarkAt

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
  rw [C.plumbComponent_markAt_congr v hz hz',
    C.crossRatioNum_markAt_congr v _ hz hz', C.crossRatioDen_markAt_congr v _ hz hz']

variable [DecidableEq K] [DecidableEq M]

open Classical in
/-- **The regluing of a stable tree of spheres with an extra point.** With the data of
`TreeCurve.reglueBase` and a point of the normalization of `C` given by a component `v` and
homogeneous coordinates `w` on it, let `z = ofHomogeneous w`. If `z` is not a special point of
`v`, this is the point of `Moduli (Option (K ⊕ M))` whose cross ratios are
`TreeCurve.reglueMoveCrossRatios` (the regluing of the tree with the new mark `none` at `z`),
where these lie in `moduliSet`. Where they do not, and where `z` is special, it is the point
of the stabilization of the tree `C.addMark` with the new mark at the point of the glued curve
given by `z` on `v`. -/
def reglueMove (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    Moduli (Option (K ⊕ M)) :=
  if hz : ofHomogeneous w ∉ C.marking.specialPoints v then
    Moduli.mkD (C.reglueMoveCrossRatios hz y Z σ τ x w)
      ((C.addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).stabilize.toModuli
        (isStable_stabilize (Fintype.le_card_option_of_le_card (C.three_le_card_of_isStable hC))
          _))
  else (C.addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).stabilize.toModuli
    (isStable_stabilize (Fintype.le_card_option_of_le_card (C.three_le_card_of_isStable hC)) _)

open Classical in
/-- The definition of the regluing with an extra point. -/
theorem reglueMove_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V) (w : Fin 2 → ℂ) :
    C.reglueMove hC y Z σ τ x v w =
      if hz : ofHomogeneous w ∉ C.marking.specialPoints v then
        Moduli.mkD (C.reglueMoveCrossRatios hz y Z σ τ x w)
          ((C.addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).stabilize.toModuli
            (isStable_stabilize
              (Fintype.le_card_option_of_le_card (C.three_le_card_of_isStable hC)) _))
      else (C.addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).stabilize.toModuli
        (isStable_stabilize
          (Fintype.le_card_option_of_le_card (C.three_le_card_of_isStable hC)) _) :=
  (rfl)

/-- Where the point `ofHomogeneous w` is not special and the cross ratios for regluing with
an extra point lie in `moduliSet`, they are the cross ratios of the regluing with the extra
point. -/
theorem coe_reglueMove_of_mem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (hz : ofHomogeneous w ∉ C.marking.specialPoints v)
    (h : C.reglueMoveCrossRatios hz y Z σ τ x w ∈ moduliSet (Option (K ⊕ M))) :
    (C.reglueMove hC y Z σ τ x v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
      C.reglueMoveCrossRatios hz y Z σ τ x w := by
  rw [reglueMove_def, dite_eq_left_of_eq_true (eq_true hz), Moduli.coe_mkD_of_mem h]

/-- Where the point `ofHomogeneous w` is a special point of `v`, the regluing with the extra
point is the point of the stabilization of `C.addMark` at that point. -/
theorem reglueMove_of_mem_specialPoints (hC : C.IsStable)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {w : Fin 2 → ℂ}
    (hz : ofHomogeneous w ∈ C.marking.specialPoints v) :
    C.reglueMove hC y Z σ τ x v w =
      (C.addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).stabilize.toModuli
        (isStable_stabilize
          (Fintype.le_card_option_of_le_card (C.three_le_card_of_isStable hC)) _) := by
  rw [reglueMove_def, dite_eq_right_of_eq_false (eq_false (not_not.2 hz))]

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
  have hdet (a b : Fin 2 → ℂ) : (Matrix.of ![a, b]).det = -(Matrix.of ![b, a]).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [Marking.specialPoint_def] at hy hw₀
  rcases p with e | _ | l <;> rcases q with e' | _ | l' <;>
    simp only [Marking.specialPoint_inl, Marking.specialPoint_inr,
      Marking.point_optionElim_some, Marking.point_optionElim_none, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some] at hpq h ⊢
  · simpa using hy (.inl e) (.inl e') hpq h
  · exact hw₀ (.inl e) hpq h |>.elim
  · exact Sum.inl_ne_inr (hy (.inl e) (.inr l') hpq h) |>.elim
  · exact hw₀ (.inl e') hpq.symm (by rw [hdet, h, neg_zero]) |>.elim
  · exact hw₀ (.inr l') hpq.symm (by rw [hdet, h, neg_zero]) |>.elim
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
include hw₀ in
/-- A stable tree has special points on `v`, so the vector `w₀` is not zero. -/
theorem ne_zero_of_det_ne_zero [Fintype K] [Fintype M] (hC : C.IsStable) : w₀ ≠ 0 := by
  rintro rfl
  obtain ⟨l⟩ : Nonempty (K ⊕ M) :=
    Fintype.card_pos_iff.1 (by have := C.three_le_card_of_isStable hC; omega)
  obtain ⟨p, hp⟩ :=
    C.marking.mem_specialPoints_iff_exists_specialPoint.1 (C.pointToward_mem_specialPoints v l)
  exact hw₀ p hp.1 (by simp [Matrix.det_fin_two])

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hz₀ in
/-- Near a nonzero vector `w₀` whose point is not a special point of `v`, no vector has a special
point of `v` as its point. -/
theorem eventually_ofHomogeneous_notMem_specialPoints [Finite K] [Finite M] (hw0 : w₀ ≠ 0) :
    ∀ᶠ w in 𝓝 w₀, ofHomogeneous w ∉ C.marking.specialPoints v :=
  continuousAt_ofHomogeneous hw0
    ((C.marking.finite_specialPoints v).isClosed.isOpen_compl.mem_nhds hz₀)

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
    continuous_snd.continuousAt.eventually (C.eventually_ofHomogeneous_notMem_specialPoints hz₀
      (C.ne_zero_of_det_ne_zero y hw₀ hC))] with p hp hz
  rw [C.coe_reglueMove_of_mem hC hz (by rwa [C.reglueMoveCrossRatios_congr hz hz₀]),
    C.reglueMoveCrossRatios_congr hz hz₀]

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
  refine (Moduli.continuousAt_mkD hc' hmem
    ((C.markAt v _ hz₀).toModuli (hC.markAt v _ hz₀))).congr ?_
  filter_upwards [hcoe, hmem] with p' h1 h2
  exact Subtype.ext ((Moduli.coe_mkD_of_mem h2 _).trans h1.symm)

end Near

end Move

end TreeCurve

end SymplecticGeometry.StableCurve

end
