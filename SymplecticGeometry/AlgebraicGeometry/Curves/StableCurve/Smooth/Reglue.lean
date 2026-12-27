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
lie in `moduliSet (K ⊕ M)`, and the point `C.toModuli hC` of the tree elsewhere, as
`TreeCurve.plumb` is defined for the plumbing matrices.

Near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, for invertible `Z` and coordinates `y` as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, the cross ratios lie in
`moduliSet (K ⊕ M)` (`TreeCurve.eventually_coe_reglueBase`), and the regluing is continuous in
`((σ, τ), x)`, through the nodes where some `τ f = 0` included
(`TreeCurve.eventually_continuousAt_reglueBase`). Both follow from the statements of
`Smooth/Plumbing/Branch.lean` for all the marks, composed with the continuous map that adds the
fixed coordinates of the marks `inl k`; the proof of the continuity follows that of
`TreeCurve.eventually_continuousAt_plumb`.

At node positions `0` and gluing parameters `0`, if `y` are coordinates of the actual special
points of `C`, the regluing is `remarkBase` (`Smooth/Remark.lean`) at the position over
`C.toModuli hC` given by the points `ofHomogeneous (x j)` of the components of the marks `inr j`,
for `x` near `x₀` (`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`). The cross ratios are
then those of the tree with its special points moved to the points of their coordinates
(`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios`), which are those of the tree
`C.moveMarks` with the marks `inr j` moved within their components
(`TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks`); that tree is stable
(`TreeCurve.isStable_moveMarks_iff`) and is the tree whose point `remarkBase` is.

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
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueBase_zero_eq_remarkBase`: at
  `σ = 0`, `τ = 0` and `x` near `x₀` the regluing is `remarkBase` at the position of the marks
  `x`.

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

open scoped Classical in
/-- **The regluing of a stable tree of spheres** with homogeneous coordinates `y` of the special
points, matrices `Z e` of Möbius coordinates at the branches, node positions `σ`, gluing
parameters `τ` and homogeneous coordinates `x` of the marks `inr j`: the point of the space of
stable curves whose cross ratios are `TreeCurve.reglueCrossRatios C y Z σ τ x`, near
`((0, 0), x₀)` (`TreeCurve.eventually_coe_reglueBase`), and the point `C.toModuli hC` of the tree
where these cross ratios are not in `moduliSet (K ⊕ M)`. -/
def reglueBase (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) : Moduli (K ⊕ M) :=
  if h : C.reglueCrossRatios y Z σ τ x ∈ moduliSet (K ⊕ M) then ⟨_, h⟩
  else C.toModuli hC

open scoped Classical in
/-- The definition of the regluing of a stable tree of spheres. -/
theorem reglueBase_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) :
    C.reglueBase hC y Z σ τ x =
      if h : C.reglueCrossRatios y Z σ τ x ∈ moduliSet (K ⊕ M) then ⟨_, h⟩
      else C.toModuli hC :=
  (rfl)

/-- Where the cross ratios of the marks for regluing lie in `moduliSet (K ⊕ M)`, they are the
cross ratios of the regluing. -/
theorem coe_reglueBase_of_mem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∈ moduliSet (K ⊕ M)) :
    (C.reglueBase hC y Z σ τ x : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
      C.reglueCrossRatios y Z σ τ x := by
  simp [reglueBase_def, h]

/-- Where the cross ratios of the marks for regluing are not in `moduliSet (K ⊕ M)`, the regluing
is the point of the tree. -/
theorem reglueBase_of_notMem (hC : C.IsStable) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    (h : C.reglueCrossRatios y Z σ τ x ∉ moduliSet (K ⊕ M)) :
    C.reglueBase hC y Z σ τ x = C.toModuli hC := by
  simp [reglueBase_def, h]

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
/-- **Near `((0, 0), x₀)` the cross ratios of the regluing are those of the marks.** Let `C` be
stable, let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the
special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the cross ratios of
`C.reglueBase hC y Z σ τ x` are `TreeCurve.reglueCrossRatios C y Z σ τ x`. -/
theorem eventually_coe_reglueBase (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      (C.reglueBase hC y Z p.1.1 p.1.2 p.2 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
        C.reglueCrossRatios y Z p.1.1 p.1.2 p.2 := by
  filter_upwards [(C.tendsto_prodMap_reglueMarks y).eventually
    (C.eventually_projDiv_crossRatioNum_branchMatrix_mem_moduliSet y hy hZ hC hdet)] with p hp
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
    (C.eventually_coe_reglueBase y hy hZ hC hdet).eventually_nhds] with p hc hcoe
  refine IsInducing.subtypeVal.continuousAt_iff.2
    ((hc.comp (C.continuous_prodMap_reglueMarks y).continuousAt).congr ?_)
  filter_upwards [hcoe] with p' h
  exact h.symm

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
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`: two special points of one component with
dependent coordinates are equal. -/
private theorem eventually_det_ne_zero_reglueMarks [Finite K] [Finite M] :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)), ∀ p q,
      (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p,
        Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) q]).det = 0 → p = q := by
  have hc (p : C.Flag × Bool ⊕ (K ⊕ M)) :
      Continuous fun x ↦ Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p := by
    rcases p with e | l
    · exact continuous_const
    · exact (continuous_apply l).comp (C.continuous_reglueMarks y)
  have h0 : Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y fun j ↦ y (.inr (.inr j))) = y := by
    rw [reglueMarks_self]
    exact Sum.elim_comp_inl_inr y
  refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
  by_cases hpq : p = q
  · exact Eventually.of_forall fun _ _ _ ↦ hpq
  by_cases hv : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1
  · have hdet : Continuous fun x ↦ (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p,
        Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) q]).det := by
      refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
      fin_cases a <;> exact (continuous_apply b).comp (hc _)
    have hne : (Matrix.of ![Sum.elim (fun e ↦ y (.inl e))
        (C.reglueMarks y fun j ↦ y (.inr (.inr j))) p, Sum.elim (fun e ↦ y (.inl e))
        (C.reglueMarks y fun j ↦ y (.inr (.inr j))) q]).det ≠ 0 := by
      rw [h0]
      exact fun h ↦ hpq (hy p q hv h)
    filter_upwards [hdet.continuousAt.eventually_ne hne] with x hx _ h
    exact absurd h hx
  · exact Eventually.of_forall fun _ h ↦ absurd h hv

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing is `remarkBase`.** Let `C` be stable, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points `y' j` of the fibre
of `proj` over the point `C.toModuli hC` that `fiberHomeomorph` gives to the points
`ofHomogeneous (x j)` of the components of the marks `inr j` lie in the smooth locus and form a
position (`remarkPositions`), and the regluing with node positions `0` and gluing parameters `0`
is `remarkBase` at that position. -/
theorem eventually_reglueBase_zero_eq_remarkBase (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)), ∃ y' : M → curveSmoothLocus (K ⊕ M),
      (∀ j, (y' j : Moduli (Option (K ⊕ M))) = fiberHomeomorph hC
        (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (x j)⟩)) ∧
      (C.toModuli hC, y') ∈ remarkPositions (C.three_le_card_of_isStable hC) ∧
      C.reglueBase hC y Z 0 0 x =
        remarkBase (C.three_le_card_of_isStable hC) (C.toModuli hC, y') := by
  filter_upwards [C.eventually_det_ne_zero_reglueMarks y hy] with x hx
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
  -- The points of the glued curve of `C` at the new positions of the marks `inr j`.
  set g : M → GluedCurve C.data :=
    fun j ↦ Quotient.mk _ ⟨(C.marking.point (.inr j)).1, ofHomogeneous (Y (.inr (.inr j)))⟩
  have hgn := mk_moveSpecialPoints_inr_notMem_nodeSet hX hf
  have hgi := injective_mk_moveSpecialPoints_inr hX hf
  have hgk := mk_moveSpecialPoints_inr_ne_mk_inl hX hf hk
  let y' : M → curveSmoothLocus (K ⊕ M) := fun j ↦
    ⟨fiberHomeomorph hC (g j), by
      rw [mem_compl_iff, coe_fiberHomeomorph_mem_nodeLocus_iff]
      exact hgn j⟩
  have hp : (C.toModuli hC, y') ∈ remarkPositions (C.three_le_card_of_isStable hC) :=
    (mem_remarkPositions_iff _).2 ⟨fun j ↦ (fiberHomeomorph hC (g j)).property, fun i j hij ↦
      hgi ((fiberHomeomorph hC).injective (Subtype.ext
        (congrArg (fun z : curveSmoothLocus (K ⊕ M) ↦ (z : Moduli (Option (K ⊕ M)))) hij))),
      fun j k h ↦ hgk j k ((coe_fiberHomeomorph_eq_markSection_iff hC _ _).1 h)⟩
  refine ⟨y', fun j ↦ by rw [← hxj], hp, ?_⟩
  -- At `σ = 0`, `τ = 0` the cross ratios are those of `C` with the marks `inr j` moved to `g`.
  have hcr : C.reglueCrossRatios y Z 0 0 x = (C.moveMarks g hgi hgn hgk).crossRatios := by
    ext q
    have hm : C.reglueMarks y x = fun l ↦ Y (.inr l) := by
      funext l
      rw [hY, Sum.elim_inr]
    rw [reglueCrossRatios_def]
    simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
    rw [hm, C.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios Y hx hZ q,
      crossRatios_moveSpecialPoints_eq_moveMarks hX hf hk]
  have hgC (j : M) : (g j).out.1 = (C.marking.point (.inr j)).1 := by
    rw [← eq_of_mk_eq_of_notMem_flagPointSet
      (notMem_flagPointSet_of_moveSpecialPoints hX hf (.inr j))
      (Quotient.out_eq (g j)).symm]
  have hst : (C.moveMarks g hgi hgn hgk).IsStable := (isStable_moveMarks_iff hgC).2 hC
  have hfp : fiberPoints hC rfl (proj_eq_of_mem_remarkPositions hp) = g :=
    funext fun j ↦ (fiberHomeomorph hC).injective (Subtype.ext
      (coe_fiberHomeomorph_fiberPoints hC rfl (proj_eq_of_mem_remarkPositions hp) j))
  refine Subtype.ext ?_
  rw [C.coe_reglueBase_of_mem hC (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr,
    coe_remarkBase hp hC rfl]
  -- The trees with the marks moved to `g` and to the points `fiberPoints` are the same.
  have hmm : ∀ (f₁ f₂ : M → GluedCurve C.data), f₁ = f₂ → ∀ h₁ h₂ h₃ h₁' h₂' h₃',
      (C.moveMarks f₁ h₁ h₂ h₃).crossRatios = (C.moveMarks f₂ h₁' h₂' h₃').crossRatios := by
    rintro f _ rfl _ _ _ _ _ _
    rfl
  exact hmm _ _ hfp.symm _ _ _ _ _ _

end Zero

end TreeCurve

end SymplecticGeometry.StableCurve

end
