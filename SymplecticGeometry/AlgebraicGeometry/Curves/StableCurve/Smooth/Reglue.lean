/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch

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

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reglueCrossRatios`: the cross ratios of the marks for
  the moved branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBase`: the regluing of a stable tree of
  spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_coe_reglueBase`: near `((0, 0), x₀)` the
  cross ratios of the regluing are `TreeCurve.reglueCrossRatios`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_reglueBase`: the regluing is
  continuous at every point near `((0, 0), x₀)`.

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

end TreeCurve

end SymplecticGeometry.StableCurve

end
