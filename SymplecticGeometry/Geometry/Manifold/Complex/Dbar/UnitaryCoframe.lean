/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import SymplecticGeometry.Geometry.Manifold.Complex.ConjCoordForm
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Frame
import SymplecticGeometry.Analysis.Calculus.ContDiff.Bounds
import SymplecticGeometry.Analysis.Calculus.ContDiff.Matrix
import SymplecticGeometry.LinearAlgebra.Matrix.Basis
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic

/-!
# A unitary frame of `(0,1)`-forms on the source of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
Riemannian metric that need not be compatible with the complex structure, and let `b` be a
complex basis of `E`, indexed by a finite linear order `ι`. On the source of the chart at `p`,
the coordinate forms `dz̄ₖ = SymplecticGeometry.conjCoordFormAt b p k` are a complex basis of the
`(0,1)`-forms at each point. This file applies the normalized Gram–Schmidt process, for the
Hermitian Gram product of `SymplecticGeometry.WithHermitianGram`, to the family `k ↦ dz̄ₖ x`
at every point `x`. The result, `SymplecticGeometry.unitaryCoframeAt b p j`, is a family of
complex `1`-forms which, on the source of the chart, is smooth, orthonormal at every point, made
of `(0,1)`-forms, and spans the `(0,1)`-forms.

Write `ω j` for `unitaryCoframeAt b p j` and `a j k x` for its coefficients in the coordinate
forms, `SymplecticGeometry.unitaryCoframeCoeffAt b p j k x`: the value of `ω j x` on the
preimage under the differential of the chart of the basis vector `b k`, so that
`ω j x = ∑ k, a j k x • dz̄ₖ x`. At every point of the source, the matrix whose entry in row `k`
and column `j` is the Hermitian product `⟪ω j x, dz̄ₖ x⟫` is a left inverse of `a x`, so `a x` is
invertible. For a smooth metric, `y ↦ a j k ((extChartAt p).symm y)` is smooth on the
chart target: it is the coordinate expression of the smooth form `ω j` evaluated on the constant
vector `b k` (Tau Ceti's `TauCeti.RoughForm.contDiffOn_inChartAt_of_contMDiffOn`).

Since `dz̄ₖ` is conjugate linear on tangent vectors, the vectors `∑ m, c j m • b m` of `E`, carried
to `x` by the differential of the inverse chart, are dual to the frame `ω` exactly when the
matrix `c` is the conjugate transpose of `(a x)⁻¹`. These coefficients `c`, read in the chart,
are `SymplecticGeometry.unitaryCoframeDualCoeffAt b p j k y`, and the vector `∑ k, c j k • b k`
is `SymplecticGeometry.unitaryCoframeDualAt b p j y`. The coefficients are smooth on the chart
target by Cramer's rule, in the form of the library's `ContDiffOn.matrix_inv_apply`, and so
are the vectors. On each compact subset of the target, the coefficients `a` and `c`, the dual
vectors, and their iterated derivatives of bounded order are bounded, by the library's
`ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite`, which bounds finitely many
functions at once.

The frame is only meaningful on the source of the chart. To get global forms, fix a smooth bump
function `χ = SymplecticGeometry.unitaryCoframeCutoff E p` about `p` for the chart at `p`, and let
`U = SymplecticGeometry.unitaryCoframeDomain E p` be the set of points of the source whose image
under the chart lies in the open ball of half the inner radius of `χ` about the image of `p`. Then
`U` is an open neighbourhood of `p` with compact closure inside the source, `χ` is `1` near
that closure, and the forms `SymplecticGeometry.unitaryCoframeCutoffForm b p j`, equal to
`χ • ω j`, are smooth forms on all of `M` by Mathlib's `ContMDiffOn.smul_section_of_tsupport`,
of type `(0,1)` everywhere, and equal to `ω j` on `U`. A `(0,1)`-form that vanishes outside
`U` is, at every point of `M`, the combination of these forms whose coefficients are its
Hermitian Gram products with them.

The smoothness of the frame is the Hermitian Gram–Schmidt step of
`ContMDiffOn.gramSchmidtNormed_bundle_complex`, applied to the bundle
`SymplecticGeometry.WithHermitianGram`, whose real inner product is smooth for a smooth metric.

Last, for a function `u : M → ℂ` and a `(0,1)`-form `α` at a point `x = φ.symm z` of `U`, with
`φ` the chart at `p`, the Hermitian Gram product `⟪∂bar u x, α⟫` is
`∑ j, conj (∂̄_{X j} (u ∘ φ.symm) z) * ⟪ω' j x, α⟫`, where `ω'` is the cut-off frame and
`X j = unitaryCoframeDualAt b p j z`. Indeed `∂bar u x` has type `(0,1)`, its
coefficient along `ω j` is its value on the dual vector, and that value is a conjugate Wirtinger
derivative in the chart (`dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm`).

## Main definitions

* `SymplecticGeometry.unitaryCoframeAt b p j`: the `j`-th form of the Gram–Schmidt
  orthonormalization of the coordinate `(0,1)`-forms of the chart at `p`.
* `SymplecticGeometry.unitaryCoframeCoeffAt b p j k x`: its coefficients in the coordinate
  forms.
* `SymplecticGeometry.unitaryCoframeDualCoeffAt b p j k y`: the coefficients, in the basis `b`,
  of the frame of vectors dual to the unitary frame, read in the chart.
* `SymplecticGeometry.unitaryCoframeDualAt b p j y`: the vector of `E` with these coefficients,
  the `j`-th vector of the dual frame read in the chart.
* `SymplecticGeometry.unitaryCoframeCutoff E p`: a smooth bump function about `p` for the chart.
* `SymplecticGeometry.unitaryCoframeDomainBump E p`: a smaller bump function about `p`, whose
  support is `unitaryCoframeDomain E p`, so that the closure of that set and its compactness come
  from Mathlib's lemmas on supports of bump functions.
* `SymplecticGeometry.unitaryCoframeDomain E p`: an open neighbourhood of `p` with compact
  closure in the source of the chart, near whose closure the bump function is `1`.
* `SymplecticGeometry.unitaryCoframeCutoffForm b p j`: the global smooth form `χ • ω j`.

## Main results

* `SymplecticGeometry.contMDiffOn_unitaryCoframeAt`: the forms are smooth on the source.
* `SymplecticGeometry.orthonormal_unitaryCoframeAt`: they are orthonormal for the Hermitian Gram
  product at every point of the source.
* `SymplecticGeometry.isOfType_unitaryCoframeAt`: they have type `(0,1)` there.
* `SymplecticGeometry.eq_sum_inner_smul_unitaryCoframeAt`: every `(0,1)`-form `α` at a point `x`
  of the source is `∑ j, ⟪ω j x, α⟫ • ω j x`.
* `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt` and
  `SymplecticGeometry.complexAlternatingFormInner_self_eq_sum_unitaryCoframeAt`: Parseval's
  identity, `|α|² = ∑ j, ‖⟪ω j x, α⟫‖²` for such `α`.
* `SymplecticGeometry.contMDiffOn_inner_unitaryCoframeAt`: the coefficients `x ↦ ⟪ω j x, f x⟫`
  of a form `f` smooth on a subset of the source are smooth there.
* `SymplecticGeometry.contMDiffOn_sum_smul_unitaryCoframeAt`,
  `SymplecticGeometry.isOfType_sum_smul_unitaryCoframeAt` and
  `SymplecticGeometry.inner_unitaryCoframeAt_sum_smul`: conversely, for functions `c j` smooth on
  a subset of the source, `∑ j, c j • ω j` is smooth there, of type `(0,1)`, and has the
  coefficients `c j`.
* `SymplecticGeometry.unitaryCoframeAt_eq_sum_smul`: `ω j x = ∑ k, a j k x • dz̄ₖ x`.
* `SymplecticGeometry.inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt`: the
  matrix of the products `⟪ω j x, dz̄ₖ x⟫`, with `k` indexing rows, is a left inverse of `a x`.
* `SymplecticGeometry.isUnit_unitaryCoframeCoeffAt`: the matrix `a x` is invertible.
* `SymplecticGeometry.contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm`: the coefficients are
  smooth in the chart.
* `SymplecticGeometry.unitaryCoframeAt_apply_unitaryCoframeDualAt`: the dual frame is dual
  to the unitary frame.
* `SymplecticGeometry.linearIndependent_unitaryCoframeDualAt`: its vectors are linearly
  independent at every point of the chart target.
* `SymplecticGeometry.complexAlternatingFormInner_unitaryCoframeAt_eq_apply_unitaryCoframeDualAt`:
  the coefficient of a `(0,1)`-form along `ω j` is its value on the `j`-th dual vector.
* `SymplecticGeometry.contDiffOn_unitaryCoframeDualCoeffAt` and
  `SymplecticGeometry.contDiffOn_unitaryCoframeDualAt`: its coefficients and its vectors are
  smooth on the chart target.
* `SymplecticGeometry.exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le` and
  `SymplecticGeometry.exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le`: the coefficients
  of the frame and of its dual frame, read in the chart, with their derivatives up to any order,
  are bounded on compact subsets of the chart target.
* `SymplecticGeometry.exists_norm_iteratedFDeriv_unitaryCoframeDualAt_le`: so are the vectors of
  the dual frame.
* `SymplecticGeometry.isCompact_closure_unitaryCoframeDomain`,
  `SymplecticGeometry.closure_unitaryCoframeDomain_subset_source`,
  `SymplecticGeometry.closure_unitaryCoframeDomain_subset_extChartAt_source` and
  `SymplecticGeometry.unitaryCoframeCutoff_eventuallyEq_one`: the closure of `U` is compact and
  lies in the source of the chart and of the extended chart, and `χ` is `1` near it.
* `SymplecticGeometry.isOfType_unitaryCoframeCutoffForm` and
  `SymplecticGeometry.unitaryCoframeCutoffForm_apply_of_mem_closure`: the cut-off forms have type
  `(0,1)` and agree with the unitary frame on the closure of `U`.
* `SymplecticGeometry.contMDiff_inner_unitaryCoframeCutoffForm`: the coefficients of a smooth
  `1`-form along the cut-off forms are smooth on `M`.
* `SymplecticGeometry.eq_sum_inner_smul_unitaryCoframeCutoffForm` and
  `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm`: expansion and
  Parseval's identity, at every point, for `(0,1)`-forms that vanish outside `U`.
* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm` and
  `mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply_unitaryCoframeDualAt`:
  read in the chart on the image of `U`, a `(0,1)`-form is the combination of the cut-off forms
  with its Hermitian Gram products as coefficients, and the cut-off forms are dual to the dual
  frame.
* `SymplecticGeometry.unitaryCoframeCutoffForm_spec`: these facts, together with those on the
  coefficients `a` and on the dual frame over `U` and its closure, in one statement.
* `SymplecticGeometry.complexAlternatingFormInner_dbarRoughForm_eq_sum_unitaryCoframeCutoffForm`:
  `⟪∂bar u, α⟫` in the cut-off frame and the chart.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set Submodule TauCeti InnerProductSpace Metric Filter
open scoped Topology Manifold ContDiff InnerProductSpace TauCeti.ComplexManifold ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

open WithHermitianGram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (b : Module.Basis ι ℂ E) (p : M)

/-- On the source of the chart at `p`, the coordinate forms `dz̄ₖ x`, read in the copy
`WithHermitianGram`, are complex linearly independent. -/
theorem linearIndependent_toWithHermitianGram_conjCoordFormAt [IsManifold 𝓘(ℝ, E) 1 M] {x : M}
    (hx : x ∈ (chartAt E p).source) :
    LinearIndependent ℂ fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x) :=
  (linearIndependent_conjCoordFormAt b p hx).map'
    (toWithHermitianGram 𝓘(ℝ, E) M 1 x).toLinearEquiv.toLinearMap (LinearEquiv.ker _)

section Domain

variable (E) in
/-- A smooth bump function about `p` for the chart at `p`: a fixed choice of a
`SmoothBumpFunction 𝓘(ℝ, E) p`, by which the unitary frame is cut off outside the source of the
chart. -/
def unitaryCoframeCutoff : SmoothBumpFunction 𝓘(ℝ, E) p :=
  Classical.arbitrary _

variable (E) in
/-- A smooth bump function about `p` for the chart at `p`, of outer radius half the inner radius
of `unitaryCoframeCutoff E p` and of inner radius a quarter of it. Its support is
`unitaryCoframeDomain E p`, so that Mathlib's API for supports of bump functions applies to that
set. -/
def unitaryCoframeDomainBump : SmoothBumpFunction 𝓘(ℝ, E) p where
  rIn := (unitaryCoframeCutoff E p).rIn / 4
  rOut := (unitaryCoframeCutoff E p).rIn / 2
  rIn_pos := by linarith [(unitaryCoframeCutoff E p).rIn_pos]
  rIn_lt_rOut := by linarith [(unitaryCoframeCutoff E p).rIn_pos]
  closedBall_subset := (inter_subset_inter_left _ (closedBall_subset_closedBall (by
    linarith [(unitaryCoframeCutoff E p).rIn_pos, (unitaryCoframeCutoff E p).rIn_lt_rOut]))).trans
    (unitaryCoframeCutoff E p).closedBall_subset

omit [FiniteDimensional ℂ E] in
/-- The outer radius of `unitaryCoframeDomainBump E p` is half the inner radius of
`unitaryCoframeCutoff E p`. -/
theorem unitaryCoframeDomainBump_rOut :
    (unitaryCoframeDomainBump E p).rOut = (unitaryCoframeCutoff E p).rIn / 2 :=
  (rfl)

omit [FiniteDimensional ℂ E] in
/-- The inner radius of `unitaryCoframeDomainBump E p` is a quarter of the inner radius of
`unitaryCoframeCutoff E p`. -/
theorem unitaryCoframeDomainBump_rIn :
    (unitaryCoframeDomainBump E p).rIn = (unitaryCoframeCutoff E p).rIn / 4 :=
  (rfl)

variable (E) in
/-- The open neighbourhood of `p` on which the cut-off unitary frame is the unitary frame: the
points of the source of the chart at `p` whose image under the chart lies in the open ball about
the image of `p` of half the inner radius of `unitaryCoframeCutoff E p`. -/
def unitaryCoframeDomain : Set M :=
  (chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹'
    ball (extChartAt 𝓘(ℝ, E) p p) ((unitaryCoframeCutoff E p).rIn / 2)

omit [FiniteDimensional ℂ E] in
/-- The definition of `unitaryCoframeDomain`. -/
theorem unitaryCoframeDomain_def :
    unitaryCoframeDomain E p = (chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹'
      ball (extChartAt 𝓘(ℝ, E) p p) ((unitaryCoframeCutoff E p).rIn / 2) :=
  (rfl)

omit [FiniteDimensional ℂ E] in
/-- A point lies in `unitaryCoframeDomain E p` if and only if it lies in the source of the chart
at `p` and its image under the chart lies in the open ball about the image of `p` of half the
inner radius of `unitaryCoframeCutoff E p`. -/
theorem mem_unitaryCoframeDomain {x : M} :
    x ∈ unitaryCoframeDomain E p ↔ x ∈ (chartAt E p).source ∧
      extChartAt 𝓘(ℝ, E) p x ∈
        ball (extChartAt 𝓘(ℝ, E) p p) ((unitaryCoframeCutoff E p).rIn / 2) := by
  rw [unitaryCoframeDomain_def, mem_inter_iff, mem_preimage]

/-- The set `unitaryCoframeDomain E p` is the support of `unitaryCoframeDomainBump E p`. -/
theorem unitaryCoframeDomain_eq_support :
    unitaryCoframeDomain E p = Function.support (unitaryCoframeDomainBump E p) := by
  rw [SmoothBumpFunction.support_eq_inter_preimage, unitaryCoframeDomainBump_rOut,
    unitaryCoframeDomain_def]

/-- The closure of `unitaryCoframeDomain E p` is the topological support of
`unitaryCoframeDomainBump E p`. -/
theorem closure_unitaryCoframeDomain :
    closure (unitaryCoframeDomain E p) = tsupport (unitaryCoframeDomainBump E p) := by
  rw [unitaryCoframeDomain_eq_support, tsupport]

/-- The set `unitaryCoframeDomain E p` is open. -/
theorem isOpen_unitaryCoframeDomain : IsOpen (unitaryCoframeDomain E p) :=
  unitaryCoframeDomain_eq_support (E := E) p ▸ (unitaryCoframeDomainBump E p).isOpen_support

/-- The point `p` lies in `unitaryCoframeDomain E p`. -/
theorem mem_unitaryCoframeDomain_self : p ∈ unitaryCoframeDomain E p :=
  unitaryCoframeDomain_eq_support (E := E) p ▸ (unitaryCoframeDomainBump E p).c_mem_support

/-- The set `unitaryCoframeDomain E p` lies in the source of the chart at `p`. -/
theorem unitaryCoframeDomain_subset_source : unitaryCoframeDomain E p ⊆ (chartAt E p).source :=
  unitaryCoframeDomain_eq_support (E := E) p ▸ (unitaryCoframeDomainBump E p).support_subset_source

/-- The set `unitaryCoframeDomain E p` lies in the source of the extended chart at `p`. -/
theorem unitaryCoframeDomain_subset_extChartAt_source :
    unitaryCoframeDomain E p ⊆ (extChartAt 𝓘(ℝ, E) p).source := by
  simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p

/-- The intersection `unitaryCoframeDomain E p ∩ Ω` lies in the intersection of `Ω` with the
source of the extended chart at `p`. -/
theorem unitaryCoframeDomain_inter_subset_extChartAt_source_inter (Ω : Set M) :
    unitaryCoframeDomain E p ∩ Ω ⊆ (extChartAt 𝓘(ℝ, E) p).source ∩ Ω :=
  inter_subset_inter_left _ (unitaryCoframeDomain_subset_extChartAt_source p)

omit [FiniteDimensional ℂ E] in
/-- The image of `unitaryCoframeDomain E p` under the chart at `p` is the open ball of half the
inner radius of `unitaryCoframeCutoff E p` about the image of `p`. -/
theorem image_extChartAt_unitaryCoframeDomain :
    extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p =
      ball (extChartAt 𝓘(ℝ, E) p p) ((unitaryCoframeCutoff E p).rIn / 2) := by
  refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun y hy ↦ ?_
  have hyt : y ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    (unitaryCoframeDomainBump E p).closedBall_subset ⟨ball_subset_closedBall hy, by simp⟩
  refine ⟨(extChartAt 𝓘(ℝ, E) p).symm y, ⟨?_, ?_⟩, (extChartAt 𝓘(ℝ, E) p).right_inv hyt⟩
  · simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hyt
  · rwa [mem_preimage, (extChartAt 𝓘(ℝ, E) p).right_inv hyt]

omit [FiniteDimensional ℂ E] in
/-- The image of `unitaryCoframeDomain E p` under the chart at `p` is open. -/
theorem isOpen_image_extChartAt_unitaryCoframeDomain :
    IsOpen (extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) := by
  rw [image_extChartAt_unitaryCoframeDomain]
  exact isOpen_ball

/-- A point lies in the image of `unitaryCoframeDomain E p` under the chart `φ` at `p` if and
only if it lies in the target of `φ` and `φ.symm` takes it into `unitaryCoframeDomain E p`. -/
theorem mem_image_extChartAt_unitaryCoframeDomain_iff {y : E} :
    y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p ↔
      y ∈ (extChartAt 𝓘(ℝ, E) p).target ∧
        (extChartAt 𝓘(ℝ, E) p).symm y ∈ unitaryCoframeDomain E p := by
  rw [(extChartAt 𝓘(ℝ, E) p).image_eq_target_inter_inv_preimage
    (unitaryCoframeDomain_subset_extChartAt_source p),
    mem_inter_iff, mem_preimage]

/-- The image of `unitaryCoframeDomain E p ∩ Ω` under the extended chart at `p` lies in the chart
target. -/
theorem image_extChartAt_unitaryCoframeDomain_inter_subset_target (Ω : Set M) :
    extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω) ⊆ (extChartAt 𝓘(ℝ, E) p).target :=
  ((extChartAt 𝓘(ℝ, E) p).mapsTo.mono_left
    (inter_subset_left.trans (unitaryCoframeDomain_subset_extChartAt_source p))).image_subset

/-- For `Ω` open, the image of `unitaryCoframeDomain E p ∩ Ω` under the extended chart at `p` is
open. -/
theorem isOpen_image_extChartAt_unitaryCoframeDomain_inter {Ω : Set M} (hΩ : IsOpen Ω) :
    IsOpen (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :=
  ((isOpen_unitaryCoframeDomain (E := E) p).inter hΩ).image_extChartAt p
    (inter_subset_left.trans (unitaryCoframeDomain_subset_extChartAt_source p))

/-- The inverse of the extended chart at `p` maps the chart image of
`unitaryCoframeDomain E p ∩ Ω` back into `unitaryCoframeDomain E p ∩ Ω`. -/
theorem mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (Ω : Set M) :
    MapsTo (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))
      (unitaryCoframeDomain E p ∩ Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [(extChartAt 𝓘(ℝ, E) p).left_inv (unitaryCoframeDomain_subset_extChartAt_source p hx.1)]

/-- The image of `unitaryCoframeDomain E p ∩ Ω` under the extended chart `φ` at `p` lies in
`φ.target ∩ φ.symm ⁻¹' Ω`, the chart-side domain of `Ω`. -/
theorem image_extChartAt_unitaryCoframeDomain_inter_subset_target_inter_preimage (Ω : Set M) :
    extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω) ⊆
      (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω := fun _ hy ↦
  ⟨image_extChartAt_unitaryCoframeDomain_inter_subset_target p Ω hy,
    (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter p Ω hy).2⟩

variable [T2Space M]

/-- The closure of `unitaryCoframeDomain E p` is compact. -/
theorem isCompact_closure_unitaryCoframeDomain : IsCompact (closure (unitaryCoframeDomain E p)) :=
  closure_unitaryCoframeDomain (E := E) p ▸ (unitaryCoframeDomainBump E p).hasCompactSupport

/-- The closure of `unitaryCoframeDomain E p` lies in the source of the chart at `p`. -/
theorem closure_unitaryCoframeDomain_subset_source :
    closure (unitaryCoframeDomain E p) ⊆ (chartAt E p).source :=
  closure_unitaryCoframeDomain (E := E) p ▸
    (unitaryCoframeDomainBump E p).tsupport_subset_chartAt_source

/-- The closure of `unitaryCoframeDomain E p` lies in the source of the extended chart at `p`. -/
theorem closure_unitaryCoframeDomain_subset_extChartAt_source :
    closure (unitaryCoframeDomain E p) ⊆ (extChartAt 𝓘(ℝ, E) p).source := by
  simpa only [extChartAt_source] using closure_unitaryCoframeDomain_subset_source p

/-- The image under the chart at `p` of the closure of `unitaryCoframeDomain E p` lies in the
chart target. -/
theorem image_closure_unitaryCoframeDomain_subset_target :
    extChartAt 𝓘(ℝ, E) p '' closure (unitaryCoframeDomain E p) ⊆
      (extChartAt 𝓘(ℝ, E) p).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (extChartAt 𝓘(ℝ, E) p).map_source
    (closure_unitaryCoframeDomain_subset_extChartAt_source p hx)

/-- The image under the chart at `p` of the closure of `unitaryCoframeDomain E p` is compact. -/
theorem isCompact_image_closure_unitaryCoframeDomain :
    IsCompact (extChartAt 𝓘(ℝ, E) p '' closure (unitaryCoframeDomain E p)) :=
  (isCompact_closure_unitaryCoframeDomain p).image_of_continuousOn
    ((continuousOn_extChartAt p).mono (closure_unitaryCoframeDomain_subset_extChartAt_source p))

/-- A function whose support lies in `unitaryCoframeDomain E p` has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_unitaryCoframeDomain {β : Type*} [Zero β]
    {g : M → β} (hg : tsupport g ⊆ unitaryCoframeDomain E p) : HasCompactSupport g :=
  (isCompact_closure_unitaryCoframeDomain p).of_isClosed_subset (isClosed_tsupport _)
    (hg.trans subset_closure)

/-- The image under the chart at `p` of the support of a function supported in
`unitaryCoframeDomain E p` is compact. -/
theorem isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain {β : Type*} [Zero β]
    {g : M → β} (hg : tsupport g ⊆ unitaryCoframeDomain E p) :
    IsCompact (extChartAt 𝓘(ℝ, E) p '' tsupport g) :=
  (hasCompactSupport_of_tsupport_subset_unitaryCoframeDomain p hg).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt p).mono (hg.trans (unitaryCoframeDomain_subset_extChartAt_source p)))

/-- The cut-off function `unitaryCoframeCutoff E p` is `1` on a neighbourhood of each point of
the closure of `unitaryCoframeDomain E p`. -/
theorem unitaryCoframeCutoff_eventuallyEq_one {x : M}
    (hx : x ∈ closure (unitaryCoframeDomain E p)) : unitaryCoframeCutoff E p =ᶠ[𝓝 x] 1 := by
  rw [closure_unitaryCoframeDomain] at hx
  obtain ⟨y, hy, rfl⟩ := (unitaryCoframeDomainBump E p).tsupport_subset_symm_image_closedBall hx
  have hyt := (unitaryCoframeDomainBump E p).closedBall_subset hy
  refine (unitaryCoframeCutoff E p).eventuallyEq_one_of_dist_lt
    (by simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hyt) ?_
  rw [(extChartAt 𝓘(ℝ, E) p).right_inv hyt]
  linarith [mem_closedBall.1 hy.1, unitaryCoframeDomainBump_rOut (E := E) p,
    (unitaryCoframeCutoff E p).rIn_pos]

end Domain

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LinearOrder ι]
  [LocallyFiniteOrderBot ι]

section Real

variable [IsManifold 𝓘(ℝ, E) 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The unitary frame of `(0,1)`-forms of the chart at `p` for the basis `b`: at every point `x`,
the family `j ↦ unitaryCoframeAt b p j x` is the normalized Gram–Schmidt process, for the
Hermitian Gram product of complex `1`-forms, applied to the coordinate forms `k ↦ dz̄ₖ x` of the
chart. It is meaningful on the source of the chart. -/
def unitaryCoframeAt (j : ι) : RoughForm 𝓘(ℝ, E) M ℂ 1 := fun x ↦
  (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm (gramSchmidtNormed ℂ
    (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j)

/-- The value of `unitaryCoframeAt` at a point. -/
theorem unitaryCoframeAt_apply (j : ι) (x : M) :
    unitaryCoframeAt b p j x = (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm (gramSchmidtNormed ℂ
      (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j) :=
  (rfl)

/-- In the copy `WithHermitianGram` carrying the Hermitian Gram product, the unitary frame at
`x` is the normalized Gram–Schmidt process applied to the coordinate forms `dz̄ₖ x`. -/
theorem toWithHermitianGram_unitaryCoframeAt (j : ι) (x : M) :
    toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) = gramSchmidtNormed ℂ
      (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j := by
  rw [unitaryCoframeAt_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- At every point, the unitary frame and the coordinate forms span the same subspace of the
complex `1`-forms. -/
theorem span_range_unitaryCoframeAt (x : M) :
    span ℂ (range fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x)) =
      span ℂ (range fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) := by
  simp only [toWithHermitianGram_unitaryCoframeAt]
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]

/-- On the source of the chart at `p`, the unitary frame is orthonormal at every point for the
Hermitian Gram product. -/
theorem orthonormal_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source) :
    Orthonormal ℂ fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) := by
  simp only [toWithHermitianGram_unitaryCoframeAt]
  exact gramSchmidtNormed_orthonormal
    (linearIndependent_toWithHermitianGram_conjCoordFormAt b p hx)

/-- The coefficients of the unitary frame in the coordinate forms: `unitaryCoframeCoeffAt b p j k x`
is the value of `unitaryCoframeAt b p j x` on the preimage of the basis vector `b k` under the
differential of the chart at `p`, so that on the source the `j`-th form of the frame is
`∑ k, unitaryCoframeCoeffAt b p j k x • dz̄ₖ x`. -/
def unitaryCoframeCoeffAt (j k : ι) (x : M) : ℂ :=
  unitaryCoframeAt b p j x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b k)]

/-- The definition of `unitaryCoframeCoeffAt`. -/
theorem unitaryCoframeCoeffAt_def (j k : ι) (x : M) :
    unitaryCoframeCoeffAt b p j k x =
      unitaryCoframeAt b p j x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b k)] :=
  (rfl)

/-- On the source of the chart at `p`, the Hermitian Gram product of the `i`-th form of the
unitary frame `ω` with `∑ j, c j • ω j x` is `c i`. -/
theorem inner_unitaryCoframeAt_sum_smul [Fintype ι] {x : M} (hx : x ∈ (chartAt E p).source)
    (c : ι → ℂ) (i : ι) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p i x)
      (∑ j, c j • unitaryCoframeAt b p j x) = c i := by
  rw [← inner_toWithHermitianGram, map_sum]
  simp only [map_smul]
  exact (orthonormal_unitaryCoframeAt b p hx).inner_right_fintype c i

variable [Fintype ι]

/-- The coefficients of the frame of vector fields dual to the unitary frame, read in the chart
at `p`: at a point `y` of the chart target, `unitaryCoframeDualCoeffAt b p j k y` is the entry in
row `j` and column `k` of the conjugate transpose of the inverse of the matrix
`a = (unitaryCoframeCoeffAt b p j k ((extChartAt p).symm y))`. Since the coordinate forms are
conjugate linear, the vectors `unitaryCoframeDualAt b p j y` of `E` with these coefficients in
the basis `b` are then dual to the unitary frame
(`unitaryCoframeAt_apply_unitaryCoframeDualAt`). -/
def unitaryCoframeDualCoeffAt (j k : ι) (y : E) : ℂ :=
  Matrix.conjTranspose (Matrix.of fun j k ↦
    unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ j k

/-- The definition of `unitaryCoframeDualCoeffAt`. -/
theorem unitaryCoframeDualCoeffAt_def (j k : ι) (y : E) :
    unitaryCoframeDualCoeffAt b p j k y = Matrix.conjTranspose (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ j k :=
  (rfl)

/-- The conjugate of `unitaryCoframeDualCoeffAt b p j k y` is the entry in row `k` and column `j`
of the inverse of the matrix of the coefficients of the unitary frame. -/
theorem conj_unitaryCoframeDualCoeffAt (j k : ι) (y : E) :
    conj (unitaryCoframeDualCoeffAt b p j k y) = (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ k j := by
  rw [unitaryCoframeDualCoeffAt_def, Matrix.conjTranspose_apply]
  exact star_star _

/-- The frame of vectors dual to the unitary frame, read in the chart at `p`: at a point `y` of
the chart target, `unitaryCoframeDualAt b p j y` is the vector
`∑ k, unitaryCoframeDualCoeffAt b p j k y • b k` of `E`. Carried to `(extChartAt p).symm y` by
the differential of the inverse chart, these vectors are dual to the unitary frame
(`unitaryCoframeAt_apply_unitaryCoframeDualAt`). -/
def unitaryCoframeDualAt (j : ι) (y : E) : E :=
  ∑ k, unitaryCoframeDualCoeffAt b p j k y • b k

/-- The definition of `unitaryCoframeDualAt`. -/
theorem unitaryCoframeDualAt_def (j : ι) (y : E) :
    unitaryCoframeDualAt b p j y = ∑ k, unitaryCoframeDualCoeffAt b p j k y • b k :=
  (rfl)

/-- The coordinates of `unitaryCoframeDualAt b p j y` in the basis `b` are the coefficients
`unitaryCoframeDualCoeffAt b p j k y`. -/
@[simp]
theorem repr_unitaryCoframeDualAt (j : ι) (y : E) (k : ι) :
    b.repr (unitaryCoframeDualAt b p j y) k = unitaryCoframeDualCoeffAt b p j k y := by
  rw [unitaryCoframeDualAt_def, Module.Basis.repr_sum_self]

end Real

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

/-- For a smooth Riemannian metric, the forms of the unitary frame are smooth sections of the
bundle of complex `1`-forms over the source of the chart at `p`. -/
theorem contMDiffOn_unitaryCoframeAt (j : ι) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x (unitaryCoframeAt b p j x))
      (chartAt E p).source := by
  rw [← contMDiffOn_totalSpaceMk_toWithHermitianGram_iff]
  simp only [toWithHermitianGram_unitaryCoframeAt]
  exact ContMDiffOn.gramSchmidtNormed_bundle_complex (b := id) j
    (fun k _ ↦ contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      (contMDiffOn_conjCoordFormAt b p k))
    fun x hx ↦ (linearIndependent_toWithHermitianGram_conjCoordFormAt b p hx).linearIndepOn _

/-- For a smooth Riemannian metric, the coefficients of the unitary frame in the coordinate
forms, read in the chart at `p`, are smooth on the chart target. -/
theorem contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm (j k : ι) :
    ContDiffOn ℝ ∞ (fun y ↦ unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))
      (extChartAt 𝓘(ℝ, E) p).target := by
  have h := (unitaryCoframeAt b p j).contDiffOn_inChartAt_of_contMDiffOn
    (chartAt E p).open_source (contMDiffOn_unitaryCoframeAt b p j) p
  have ht : (extChartAt 𝓘(ℝ, E) p).target ⊆ interior (extChartAt 𝓘(ℝ, E) p).target ∩
      (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' (chartAt E p).source := fun y hy ↦
    ⟨by rwa [(isOpen_extChartAt_target p).interior_eq], mem_preimage.2 (by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy)⟩
  refine ((ContinuousAlternatingMap.apply ℝ E ℂ ![b k]).contDiff.comp_contDiffOn
    (h.mono ht)).congr fun y hy ↦ ?_
  rw [Function.comp_apply, ContinuousAlternatingMap.apply_apply,
    ← RoughForm.coordFrameReading_apply b p (unitaryCoframeAt b p j) y k,
    RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin, unitaryCoframeCoeffAt_def,
    (extChartAt 𝓘(ℝ, E) p).right_inv hy]

/-- **Bounds on compact sets.** For a smooth Riemannian metric, on every compact subset `K` of
the target of the chart at `p` and for every order `m`, one constant bounds the norms of the
iterated derivatives of order at most `m` (the values themselves for order `0`) of the
coefficients `y ↦ unitaryCoframeCoeffAt b p j k ((extChartAt p).symm y)` of the unitary frame
read in the chart, at every point of `K` and for all `j` and `k`. -/
theorem exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le [Finite ι]
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (m : ℕ) :
    ∃ C, ∀ j k, ∀ l ≤ m, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun y ↦ unitaryCoframeCoeffAt b p j k
      ((extChartAt 𝓘(ℝ, E) p).symm y)) y‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite
    (u := fun (q : ι × ι) y ↦ unitaryCoframeCoeffAt b p q.1 q.2 ((extChartAt 𝓘(ℝ, E) p).symm y))
    (n := m) (fun q ↦ (contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p q.1 q.2).of_le
      (by exact_mod_cast le_top)) (isOpen_extChartAt_target p) hK hKt
  exact ⟨C, fun j k ↦ hC (j, k)⟩

/-- For a smooth Riemannian metric, the Hermitian Gram products `x ↦ ⟪ω j x, f x⟫` of the forms
`ω j` of the unitary frame with a complex `1`-form `f` that is smooth on a subset `V` of the source
of the chart at `p` are smooth on `V`. -/
theorem contMDiffOn_inner_unitaryCoframeAt (j : ι) {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {V : Set M}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x (f x)) V)
    (hV : V ⊆ (chartAt E p).source) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) (f x)) V := by
  simpa only [toWithHermitianGram_apply] using ContMDiffOn.complexAlternatingFormInner_bundle
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      ((contMDiffOn_unitaryCoframeAt b p j).mono hV))
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2 hf)

/-- For a smooth Riemannian metric and complex functions `c j` smooth on a subset `V` of the source
of the chart at `p`, the complex `1`-form `x ↦ ∑ j, c j x • ω j x`, where `ω` is the unitary
frame, is smooth on `V`. -/
theorem contMDiffOn_sum_smul_unitaryCoframeAt [Fintype ι] {c : ι → M → ℂ} {V : Set M}
    (hc : ∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (c j) V) (hV : V ⊆ (chartAt E p).source) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x
        (∑ j, c j x • unitaryCoframeAt b p j x)) V := by
  rw [← contMDiffOn_totalSpaceMk_toWithHermitianGram_iff]
  simp only [map_sum, map_smul]
  exact ContMDiffOn.sum_section fun j _ ↦ (hc j).smul_totalSpace
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      ((contMDiffOn_unitaryCoframeAt b p j).mono hV))

end Smooth

section Complex

variable [IsManifold 𝓘(ℂ, E) ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On the source of the chart at `p`, the forms of the unitary frame have type `(0,1)` for the
complex structure of `M`. -/
theorem isOfType_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source) (j : ι) :
    (unitaryCoframeAt b p j x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 := by
  have hmem : toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) ∈
      span ℂ (range fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) :=
    span_range_unitaryCoframeAt b p x ▸ subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  have h := congrArg (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm hc
  simp only [Finsupp.sum, map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact ContinuousAlternatingMap.IsOfType.sum rfl fun k _ ↦
    (isOfType_conjCoordFormAt b p k hx).smul (c k)

variable [Fintype ι]

/-- On the source of the chart at `p`, every complex `1`-form `α` at `x` of type `(0,1)` for the
complex structure of `M` is `∑ j, ⟪ω j x, α⟫ • ω j x`, where `ω` is the unitary frame and
`⟪·, ·⟫` the Hermitian Gram product, conjugate linear in its first argument. -/
theorem eq_sum_inner_smul_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source)
    {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    α = ∑ j, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) α •
      unitaryCoframeAt b p j x := by
  have hmem : toWithHermitianGram 𝓘(ℝ, E) M 1 x α ∈
      span ℂ (range fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x)) := by
    rw [span_range_unitaryCoframeAt, eq_sum_smul_conjCoordFormAt b p hx hα, map_sum]
    exact sum_mem fun k _ ↦ by rw [map_smul]; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ).1 hmem
  have hcoef (j : ι) :
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) α =
        c j := by
    rw [← inner_toWithHermitianGram, ← hc,
      (orthonormal_unitaryCoframeAt b p hx).inner_right_fintype]
  refine (toWithHermitianGram 𝓘(ℝ, E) M 1 x).injective ?_
  simp only [map_sum, map_smul, hcoef]
  exact hc.symm

/-- On the source of the chart at `p`, every combination `∑ j, c j • ω j x` of the forms of the
unitary frame has type `(0,1)`. -/
theorem isOfType_sum_smul_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source)
    (c : ι → ℂ) :
    (∑ j, c j • unitaryCoframeAt b p j x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 :=
  ContinuousAlternatingMap.IsOfType.sum rfl fun j _ ↦
    (isOfType_unitaryCoframeAt b p hx j).smul (c j)

/-- **Parseval's identity** in the unitary frame: on the source of the chart at `p`, the squared
norm, for the Hermitian Gram product, of a complex `1`-form `α` at `x` of type `(0,1)` is the
sum of the squared moduli of its coefficients `⟪ω j x, α⟫` in the unitary frame `ω`. -/
theorem norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt {x : M}
    (hx : x ∈ (chartAt E p).source) {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    ‖toWithHermitianGram 𝓘(ℝ, E) M 1 x α‖ ^ 2 =
      ∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) α‖ ^ 2 := by
  conv_lhs => rw [eq_sum_inner_smul_unitaryCoframeAt b p hx hα]
  simpa [map_sum, map_smul] using
    (orthonormal_unitaryCoframeAt b p hx).orthogonalFamily.norm_sum _ Finset.univ

/-- **Parseval's identity** in the unitary frame, for the Hermitian Gram product itself: on the
source of the chart at `p`, for a complex `1`-form `α` at `x` of type `(0,1)`, `⟪α, α⟫` is the sum
of the squared moduli of the coefficients `⟪ω j x, α⟫` of `α` in the unitary frame `ω`. -/
theorem complexAlternatingFormInner_self_eq_sum_unitaryCoframeAt {x : M}
    (hx : x ∈ (chartAt E p).source) {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 α α =
      ((∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) α‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toWithHermitianGram, inner_self_eq_norm_sq_to_K,
    ← norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt b p hx hα]
  norm_cast

/-- On the source of the chart at `p`, the `j`-th form of the unitary frame at `x` is
`∑ k, unitaryCoframeCoeffAt b p j k x • dz̄ₖ x`. -/
theorem unitaryCoframeAt_eq_sum_smul {x : M} (hx : x ∈ (chartAt E p).source) (j : ι) :
    unitaryCoframeAt b p j x = ∑ k, unitaryCoframeCoeffAt b p j k x • conjCoordFormAt b p k x := by
  simp only [unitaryCoframeCoeffAt_def]
  exact eq_sum_smul_conjCoordFormAt b p hx (isOfType_unitaryCoframeAt b p hx j)

/-- On the source of the chart at `p`, the matrix whose entry in row `k` and column `j` is the
Hermitian Gram product `⟪ω j x, dz̄ₖ x⟫` is a left inverse of the matrix of the coefficients of
the unitary frame `ω` in the coordinate forms. -/
theorem inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt {x : M}
    (hx : x ∈ (chartAt E p).source) :
    (Matrix.of fun k j ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) (conjCoordFormAt b p k x)) *
      Matrix.of (fun j k ↦ unitaryCoframeCoeffAt b p j k x) = 1 := by
  ext k l
  -- Expand `dz̄ₖ x` in the frame and evaluate on the preimage of `b l`.
  have h := congrArg (fun α ↦ α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b l)])
    (eq_sum_inner_smul_unitaryCoframeAt b p hx (isOfType_conjCoordFormAt b p k hx))
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    conjCoordFormAt_apply_mfderivWithin_extChartAt_symm_basis b p l hx k,
    ← unitaryCoframeCoeffAt_def, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [Matrix.of_apply] using h.symm

/-- On the source of the chart at `p`, the matrix of the coefficients of the unitary frame in the
coordinate forms is invertible. -/
theorem isUnit_unitaryCoframeCoeffAt {x : M} (hx : x ∈ (chartAt E p).source) :
    IsUnit (Matrix.of fun j k ↦ unitaryCoframeCoeffAt b p j k x) :=
  .of_mul_eq_one_right _ (inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt b p hx)

/-- **Duality.** At a point `y` of the target of the chart at `p`, the `k`-th form of the unitary
frame at `(extChartAt p).symm y` takes the preimage under the differential of the chart of the
vector `unitaryCoframeDualAt b p j y` to `1` if `k = j` and to `0`
otherwise. -/
theorem unitaryCoframeAt_apply_unitaryCoframeDualAt {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (j k : ι) :
    unitaryCoframeAt b p k ((extChartAt 𝓘(ℝ, E) p).symm y)
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) y
          (unitaryCoframeDualAt b p j y : E)] = if k = j then 1 else 0 := by
  set x := (extChartAt 𝓘(ℝ, E) p).symm y
  have hx : x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy
  have hxy : extChartAt 𝓘(ℝ, E) p x = y := (extChartAt 𝓘(ℝ, E) p).right_inv hy
  have hA := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_unitaryCoframeCoeffAt b p hx)
  have hd (l : ι) (z : E) : conjCoordFormAt b p l x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) y z] = conj (b.coord l z) := by
    have h := conjCoordFormAt_apply_mfderivWithin_extChartAt_symm b p l hx z
    rwa [hxy] at h
  rw [unitaryCoframeAt_eq_sum_smul b p hx k, ContinuousAlternatingMap.sum_apply, ← Matrix.one_apply,
    ← Matrix.mul_nonsing_inv _ hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply]
  refine (congrArg (_ • ·) (hd l _)).trans ?_
  rw [Module.Basis.coord_apply, repr_unitaryCoframeDualAt, conj_unitaryCoframeDualCoeffAt,
    smul_eq_mul, Matrix.of_apply]

/-- At every point `z` of the target of the chart at `p`, the vectors `unitaryCoframeDualAt b p j z`
of the frame dual to the unitary frame, read in the chart, are linearly independent over `ℂ`. -/
theorem linearIndependent_unitaryCoframeDualAt {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    LinearIndependent ℂ fun j ↦ unitaryCoframeDualAt b p j z := by
  have hx : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  -- In the basis `b`, the coordinate matrix of these vectors is the conjugate transpose of the
  -- inverse of the coefficient matrix of the unitary frame, which is invertible.
  refine b.linearIndependent_of_det_ne_zero
    (A := Matrix.conjTranspose (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm z))⁻¹)
    (fun j ↦ by simp only [unitaryCoframeDualAt_def, unitaryCoframeDualCoeffAt_def]) ?_
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_conjTranspose,
    Matrix.isUnit_nonsing_inv_iff]
  exact isUnit_unitaryCoframeCoeffAt b p hx

/-- **A coefficient in the unitary frame is a value on the dual frame.** Let `z` be a point of
the target of the chart `φ` at `p`, and `α` a complex `1`-form at `φ.symm z` of type `(0,1)`.
Then the Hermitian Gram product of the `j`-th form of the unitary frame with `α` is the value
of `α` on `dφ⁻¹ (unitaryCoframeDualAt b p j z)`. -/
theorem complexAlternatingFormInner_unitaryCoframeAt_eq_apply_unitaryCoframeDualAt {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    {α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
      ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 1) (j : ι) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        (unitaryCoframeAt b p j ((extChartAt 𝓘(ℝ, E) p).symm z)) α =
      α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
        (unitaryCoframeDualAt b p j z : E)] := by
  have hx : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  -- Evaluate the expansion of `α` in the unitary frame on that vector; duality leaves the
  -- `j`-th coefficient.
  conv_rhs => rw [eq_sum_inner_smul_unitaryCoframeAt b p hx hα]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, unitaryCoframeAt_apply_unitaryCoframeDualAt b p hz, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Coefficients of a `(0,1)`-form in the unitary frame.** Let `z` be a point of the target of
the chart `φ` at `p`, and `α` a complex `1`-form at `φ.symm z` of type `(0,1)`. Then the Hermitian
Gram product of the `j`-th form of the unitary frame with `α` is
`∑ k, conj (unitaryCoframeDualCoeffAt b p j k z) * α (dφ⁻¹ (b k))`. -/
theorem complexAlternatingFormInner_unitaryCoframeAt_eq_sum {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    {α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
      ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 1) (j : ι) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        (unitaryCoframeAt b p j ((extChartAt 𝓘(ℝ, E) p).symm z)) α =
      ∑ k, conj (unitaryCoframeDualCoeffAt b p j k z) *
        α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
          (b k)] := by
  have hx : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  have hxz : extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm z) = z :=
    (extChartAt 𝓘(ℝ, E) p).right_inv hz
  -- In the unitary frame, duality picks out the `j`-th coefficient: it is the value of `α`
  -- on the preimage `w` of the dual vector `X j`.
  rw [complexAlternatingFormInner_unitaryCoframeAt_eq_apply_unitaryCoframeDualAt b p hz hα j]
  set w := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
    (unitaryCoframeDualAt b p j z : E)
  -- In the frame `dz̄ₖ`, the coefficients of `X j` in `b` appear.
  have h₂ := congrArg (fun β ↦ β ![w]) (eq_sum_smul_conjCoordFormAt b p hx hα)
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at h₂
  rw [h₂]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := conjCoordFormAt_apply_mfderivWithin_extChartAt_symm b p k hx
    (unitaryCoframeDualAt b p j z)
  rw [hxz, Module.Basis.coord_apply, repr_unitaryCoframeDualAt] at h
  rw [h, mul_comm, hxz]

end Complex

section DualFrame

variable [IsManifold 𝓘(ℂ, E) ∞ M] [Fintype ι]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

/-- For a smooth Riemannian metric, the coefficients of the frame dual to the unitary frame are
smooth on the target of the chart at `p`. -/
theorem contDiffOn_unitaryCoframeDualCoeffAt (j k : ι) :
    ContDiffOn ℝ ∞ (unitaryCoframeDualCoeffAt b p j k) (extChartAt 𝓘(ℝ, E) p).target := by
  have hdet (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) : (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_unitaryCoframeCoeffAt b p (by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy))).ne_zero
  have hM (i l : ι) : ContDiffOn ℝ ∞ (fun y ↦ (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y)) i l)
      (extChartAt 𝓘(ℝ, E) p).target :=
    contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p i l
  refine (Complex.conjCLE.restrictScalars ℝ).contDiff.comp_contDiffOn
    (ContDiffOn.matrix_inv_apply hM hdet k j) |>.congr fun y _ ↦ ?_
  simp [unitaryCoframeDualCoeffAt_def, Matrix.conjTranspose_apply]

/-- **Bounds on compact sets.** For a smooth Riemannian metric, on every compact subset `K` of
the target of the chart at `p` and for every order `m`, one constant bounds the norms of the
iterated derivatives of order at most `m` (the values themselves for order `0`) of the
coefficients `unitaryCoframeDualCoeffAt b p j k` of the frame dual to the unitary frame, at every
point of `K` and for all `j` and `k`. -/
theorem exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (m : ℕ) :
    ∃ C, ∀ j k, ∀ l ≤ m, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l (unitaryCoframeDualCoeffAt b p j k) y‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite
    (u := fun q : ι × ι ↦ unitaryCoframeDualCoeffAt b p q.1 q.2) (n := m)
    (fun q ↦ (contDiffOn_unitaryCoframeDualCoeffAt b p q.1 q.2).of_le
      (by exact_mod_cast le_top)) (isOpen_extChartAt_target p) hK hKt
  exact ⟨C, fun j k ↦ hC (j, k)⟩

/-- For a smooth Riemannian metric, the vectors `unitaryCoframeDualAt b p j` of the frame dual to
the unitary frame, read in the chart, are smooth on the target of the chart at `p`. -/
theorem contDiffOn_unitaryCoframeDualAt (j : ι) :
    ContDiffOn ℝ ∞ (unitaryCoframeDualAt b p j) (extChartAt 𝓘(ℝ, E) p).target :=
  (ContDiffOn.sum fun k _ ↦
    (contDiffOn_unitaryCoframeDualCoeffAt b p j k).smul contDiffOn_const).congr
    fun y _ ↦ unitaryCoframeDualAt_def b p j y

/-- **Bounds on compact sets.** For a smooth Riemannian metric, on every compact subset `K` of
the target of the chart at `p` and for every order `m`, one constant bounds the norms of the
iterated derivatives of order at most `m` (the values themselves for order `0`) of the vectors
`unitaryCoframeDualAt b p j` of the frame dual to the unitary frame, at every point of `K` and
for all `j`. -/
theorem exists_norm_iteratedFDeriv_unitaryCoframeDualAt_le {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (m : ℕ) :
    ∃ C, ∀ j, ∀ l ≤ m, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (unitaryCoframeDualAt b p j) y‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen_of_finite (n := m)
    (fun j ↦ (contDiffOn_unitaryCoframeDualAt b p j).of_le (by exact_mod_cast le_top))
    (isOpen_extChartAt_target p) hK hKt
  exact ⟨C, hC⟩

end DualFrame

section Cutoff

variable [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [T2Space M]

/-- The section `x ↦ χ x • ω j x`, where `χ` is the cut-off function `unitaryCoframeCutoff E p`
and `ω` the unitary frame, is a smooth form on all of `M`. -/
theorem isSmoothForm_unitaryCoframeCutoff_smul_unitaryCoframeAt (j : ι) :
    IsSmoothForm 𝓘(ℝ, E) ∞
      ((unitaryCoframeCutoff E p : M → ℝ) • unitaryCoframeAt b p j : RoughForm 𝓘(ℝ, E) M ℂ 1) :=
  (isSmoothForm_def ∞ _).2 <| ContMDiffOn.smul_section_of_tsupport
    (unitaryCoframeCutoff E p).contMDiff.contMDiffOn (chartAt E p).open_source
    (unitaryCoframeCutoff E p).tsupport_subset_chartAt_source (contMDiffOn_unitaryCoframeAt b p j)

/-- The unitary frame of `(0,1)`-forms of the chart at `p` for the basis `b`, cut off by the
bump function `χ = unitaryCoframeCutoff E p`: the global smooth complex `1`-form whose value at
`x` is `χ x • unitaryCoframeAt b p j x`. -/
def unitaryCoframeCutoffForm (j : ι) : SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  ⟨_, (isSmoothForm_unitaryCoframeCutoff_smul_unitaryCoframeAt b p j).mem_smoothBundleForms⟩

/-- The value of `unitaryCoframeCutoffForm` at a point. -/
@[simp]
theorem unitaryCoframeCutoffForm_apply (j : ι) (x : M) :
    (unitaryCoframeCutoffForm b p j).val x =
      (unitaryCoframeCutoff E p x : ℂ) • unitaryCoframeAt b p j x :=
  ContinuousAlternatingMap.ext fun v ↦ by
    simp [unitaryCoframeCutoffForm, Complex.real_smul]

/-- On the closure of `unitaryCoframeDomain E p`, the cut-off frame is the unitary frame. -/
theorem unitaryCoframeCutoffForm_apply_of_mem_closure {x : M}
    (hx : x ∈ closure (unitaryCoframeDomain E p)) (j : ι) :
    (unitaryCoframeCutoffForm b p j).val x = unitaryCoframeAt b p j x := by
  rw [unitaryCoframeCutoffForm_apply, (unitaryCoframeCutoff_eventuallyEq_one p hx).eq_of_nhds,
    Pi.one_apply, Complex.ofReal_one, one_smul]

/-- The forms of the cut-off frame have type `(0,1)` for the complex structure of `M`. -/
theorem isOfType_unitaryCoframeCutoffForm (j : ι) :
    (unitaryCoframeCutoffForm b p j).IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M)
      0 1 := by
  refine SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x ↦ ?_⟩
  rw [unitaryCoframeCutoffForm_apply]
  by_cases hx : x ∈ (chartAt E p).source
  · exact (isOfType_unitaryCoframeAt b p hx j).smul _
  · rw [Function.notMem_support.1 fun h ↦ hx ((unitaryCoframeCutoff E p).support_subset_source h),
      Complex.ofReal_zero, show (0 : ℂ) • unitaryCoframeAt b p j x = 0 from
        ContinuousAlternatingMap.ext fun v ↦ by simp]
    exact ContinuousAlternatingMap.isOfType_zero_iff.2 rfl

/-- The Hermitian Gram product of the `j`-th form of the cut-off frame with a complex `1`-form
`α` at `x` is `χ x` times that of the unitary frame, `χ` being `unitaryCoframeCutoff E p`. -/
theorem complexAlternatingFormInner_unitaryCoframeCutoffForm (j : ι) (x : M)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        ((unitaryCoframeCutoffForm b p j).val x) α =
      (unitaryCoframeCutoff E p x : ℂ) *
        complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) α := by
  rw [unitaryCoframeCutoffForm_apply, ← inner_toWithHermitianGram,
    ← inner_toWithHermitianGram, map_smul, inner_smul_left, Complex.conj_ofReal]

/-- For every smooth complex `1`-form `f` on `M`, the coefficient `x ↦ ⟪ω' j x, f x⟫` of `f`
along the `j`-th form `ω'` of the cut-off frame is a smooth function on all of `M`. -/
theorem contMDiff_inner_unitaryCoframeCutoffForm (j : ι) (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun x ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) x) 1 ((unitaryCoframeCutoffForm b p j).val x) (f.val x) := by
  simp only [complexAlternatingFormInner_unitaryCoframeCutoffForm, ← Complex.real_smul]
  exact (unitaryCoframeCutoff E p).contMDiff_smul
    (contMDiffOn_inner_unitaryCoframeAt b p j f.contMDiff.contMDiffOn subset_rfl)

/-- On `unitaryCoframeDomain E p`, the cut-off frame is orthonormal at every point for the
Hermitian Gram product. -/
theorem orthonormal_unitaryCoframeCutoffForm {x : M} (hx : x ∈ unitaryCoframeDomain E p) :
    Orthonormal ℂ fun j ↦
      toWithHermitianGram 𝓘(ℝ, E) M 1 x ((unitaryCoframeCutoffForm b p j).val x) := by
  simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx)]
  exact orthonormal_unitaryCoframeAt b p (unitaryCoframeDomain_subset_source p hx)

variable [Fintype ι]

/-- **Expansion in the cut-off frame.** Let `f` be a complex `1`-form on `M` and `x` a point
of `M` at which `f` has type `(0,1)`, and at which `f` is zero if `x` lies outside
`unitaryCoframeDomain E p`. Then `f x = ∑ j, ⟪ω' j x, f x⟫ • ω' j x`, `ω'` being the cut-off
frame. -/
theorem eq_sum_inner_smul_unitaryCoframeCutoffForm {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {x : M} (hf : (f x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1)
    (hfU : x ∉ unitaryCoframeDomain E p → f x = 0) :
    f x = ∑ j, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
      ((unitaryCoframeCutoffForm b p j).val x) (f x) • (unitaryCoframeCutoffForm b p j).val x := by
  by_cases hx : x ∈ unitaryCoframeDomain E p
  · simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx)]
    exact eq_sum_inner_smul_unitaryCoframeAt b p (unitaryCoframeDomain_subset_source p hx) hf
  · simp [hfU hx, ← inner_toWithHermitianGram]

/-- **A `(0,1)`-form in the cut-off frame, read in the chart.** Let `f` be a complex `1`-form
and `y` a point of `φ '' U`, `φ` being the chart at `p` and `U = unitaryCoframeDomain E p`, such
that `f` has type `(0,1)` at `φ.symm y`. Then the reading of `f` in `φ` at `y` on `w` is
`∑ m, Fₘ y * ω'_m(y)(w)`, where `Fₘ y = ⟪ω' m, f⟫ (φ.symm y)` and `ω'_m(y)(w)` is the reading
of `ω' m = unitaryCoframeCutoffForm b p m` at `y` on `w`. -/
theorem mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {y : E}
    (hy : y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p)
    (hf : (f ((extChartAt 𝓘(ℝ, E) p).symm y)).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        ((extChartAt 𝓘(ℝ, E) p).symm y)) 0 1) (w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) f y ![w] =
      ∑ m, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f ((extChartAt 𝓘(ℝ, E) p).symm y)) *
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
          (unitaryCoframeCutoffForm b p m).val y ![w] := by
  have hx := ((mem_image_extChartAt_unitaryCoframeDomain_iff p).1 hy).2
  simp only [mpullbackWithin_apply]
  conv_lhs => rw [eq_sum_inner_smul_unitaryCoframeCutoffForm b p hf fun h ↦ absurd hx h]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

/-- **Duality for the cut-off frame, read in the chart.** At a point `y` of `φ '' U`, `φ` being
the chart at `p` and `U = unitaryCoframeDomain E p`, the reading in `φ` of the `k`-th form of the
cut-off frame on the vector `unitaryCoframeDualAt b p j y` of the dual frame is
`1` if `k = j` and `0` otherwise. -/
theorem mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply_unitaryCoframeDualAt
    {y : E} (hy : y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k : ι) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        (unitaryCoframeCutoffForm b p k).val y
        ![(unitaryCoframeDualAt b p j y : E)] = if k = j then 1 else 0 := by
  obtain ⟨hyt, hyU⟩ := (mem_image_extChartAt_unitaryCoframeDomain_iff p).1 hy
  refine (mpullbackWithin_apply_one _ _ _ y _).trans ?_
  rw [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hyU)]
  exact unitaryCoframeAt_apply_unitaryCoframeDualAt b p hyt j k

/-- **Parseval's identity** in the cut-off frame. Let `f` be a complex `1`-form on `M` and `x`
a point of `M` at which `f` has type `(0,1)`, and at which `f` is zero if `x` lies outside
`unitaryCoframeDomain E p`. Then the squared norm of `f x` for the Hermitian Gram product is
`∑ j, ‖⟪ω' j x, f x⟫‖ ^ 2`, `ω'` being the cut-off frame. -/
theorem norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {x : M} (hf : (f x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1)
    (hfU : x ∉ unitaryCoframeDomain E p → f x = 0) :
    ‖toWithHermitianGram 𝓘(ℝ, E) M 1 x (f x)‖ ^ 2 =
      ∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        ((unitaryCoframeCutoffForm b p j).val x) (f x)‖ ^ 2 := by
  by_cases hx : x ∈ unitaryCoframeDomain E p
  · simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx)]
    exact norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt b p
      (unitaryCoframeDomain_subset_source p hx) hf
  · simp [hfU hx, ← inner_toWithHermitianGram]

/-- **A global unitary frame of `(0,1)`-forms near a point.** On a complex manifold `M` with
a smooth Riemannian metric, take a point `p`, `φ` the chart at `p`, `U = unitaryCoframeDomain E p`,
`χ = unitaryCoframeCutoff E p`, `ω' j = unitaryCoframeCutoffForm b p j`, and let `a` be the
coefficients `unitaryCoframeCoeffAt b p` of the unitary frame `ω` in the coordinate forms
`dz̄ₖ`. Then:
* `U` is an open neighbourhood of `p` whose closure is compact and lies in the source of `φ`;
* `χ` is smooth, with compact support inside the source of `φ`, and is `1` near `closure U`;
* the `ω' j` are global smooth forms of type `(0,1)`, equal to `ω j` on `U`, orthonormal at every
  point of `U`, and they span the `(0,1)`-forms at every point of `U`;
* on `U`, `ω' j = ∑ k, a j k • dz̄ₖ`, where `a ∘ φ.symm` is smooth on `φ '' U` and invertible at
  each of its points;
* for each order `m`, one constant bounds, on `φ '' closure U`, the derivatives of order at
  most `m` of `a ∘ φ.symm` and of the coefficients `unitaryCoframeDualCoeffAt b p` of the dual
  frame;
* for every smooth `1`-form `f`, the coefficients `x ↦ ⟪ω' j x, f x⟫` are smooth on `M`;
* every `1`-form `f` of type `(0,1)` that vanishes outside `U` is `∑ j, ⟪ω' j, f⟫ • ω' j` at
  every point, and its squared pointwise norm is `∑ j, ‖⟪ω' j, f⟫‖ ^ 2`. -/
theorem unitaryCoframeCutoffForm_spec :
    IsOpen (unitaryCoframeDomain E p) ∧ p ∈ unitaryCoframeDomain E p ∧
    IsCompact (closure (unitaryCoframeDomain E p)) ∧
    closure (unitaryCoframeDomain E p) ⊆ (chartAt E p).source ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (unitaryCoframeCutoff E p) ∧
    tsupport (unitaryCoframeCutoff E p) ⊆ (chartAt E p).source ∧
    HasCompactSupport (unitaryCoframeCutoff E p) ∧
    (∀ x ∈ closure (unitaryCoframeDomain E p), unitaryCoframeCutoff E p =ᶠ[𝓝 x] 1) ∧
    (∀ j, (unitaryCoframeCutoffForm b p j).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) ∧
    (∀ j, ∀ x ∈ unitaryCoframeDomain E p,
      (unitaryCoframeCutoffForm b p j).val x = unitaryCoframeAt b p j x) ∧
    (∀ x ∈ unitaryCoframeDomain E p, Orthonormal ℂ fun j ↦
      toWithHermitianGram 𝓘(ℝ, E) M 1 x ((unitaryCoframeCutoffForm b p j).val x)) ∧
    (∀ x ∈ unitaryCoframeDomain E p, ∀ α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ,
      α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 →
      α = ∑ j, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        ((unitaryCoframeCutoffForm b p j).val x) α • (unitaryCoframeCutoffForm b p j).val x) ∧
    (∀ j, ∀ x ∈ unitaryCoframeDomain E p, (unitaryCoframeCutoffForm b p j).val x =
      ∑ k, unitaryCoframeCoeffAt b p j k x • conjCoordFormAt b p k x) ∧
    (∀ j k, ContDiffOn ℝ ∞ (fun y ↦ unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))
      (extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p)) ∧
    (∀ y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
      IsUnit (Matrix.of fun j k ↦ unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))) ∧
    (∀ m : ℕ, ∃ C, ∀ j k, ∀ l ≤ m,
      ∀ y ∈ extChartAt 𝓘(ℝ, E) p '' closure (unitaryCoframeDomain E p),
        ‖iteratedFDeriv ℝ l (fun y ↦ unitaryCoframeCoeffAt b p j k
          ((extChartAt 𝓘(ℝ, E) p).symm y)) y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ l (unitaryCoframeDualCoeffAt b p j k) y‖ ≤ C) ∧
    (∀ (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun x ↦
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        ((unitaryCoframeCutoffForm b p j).val x) (f.val x)) ∧
    (∀ f : RoughForm 𝓘(ℝ, E) M ℂ 1,
      (∀ x, (f x).IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)
        0 1) → (∀ x ∉ unitaryCoframeDomain E p, f x = 0) → ∀ x,
      f x = ∑ j, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        ((unitaryCoframeCutoffForm b p j).val x) (f x) • (unitaryCoframeCutoffForm b p j).val x ∧
      ‖toWithHermitianGram 𝓘(ℝ, E) M 1 x (f x)‖ ^ 2 =
        ∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
          ((unitaryCoframeCutoffForm b p j).val x) (f x)‖ ^ 2) := by
  have hU := unitaryCoframeDomain_subset_source (E := E) p
  have hφU : extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p ⊆
      (extChartAt 𝓘(ℝ, E) p).target :=
    (image_mono subset_closure).trans (image_closure_unitaryCoframeDomain_subset_target p)
  refine ⟨isOpen_unitaryCoframeDomain p, mem_unitaryCoframeDomain_self p,
    isCompact_closure_unitaryCoframeDomain p, closure_unitaryCoframeDomain_subset_source p,
    (unitaryCoframeCutoff E p).contMDiff, (unitaryCoframeCutoff E p).tsupport_subset_chartAt_source,
    (unitaryCoframeCutoff E p).hasCompactSupport,
    fun x hx ↦ unitaryCoframeCutoff_eventuallyEq_one p hx,
    isOfType_unitaryCoframeCutoffForm b p,
    fun j x hx ↦ unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx) j,
    fun x hx ↦ orthonormal_unitaryCoframeCutoffForm b p hx, fun x hx α hα ↦ ?_,
    fun j x hx ↦ ?_,
    fun j k ↦ (contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p j k).mono hφU, ?_, fun m ↦ ?_,
    fun f j ↦ contMDiff_inner_unitaryCoframeCutoffForm b p j f, fun f hf hfU x ↦
      ⟨eq_sum_inner_smul_unitaryCoframeCutoffForm b p (hf x) (hfU x),
        norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm b p (hf x) (hfU x)⟩⟩
  · simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx)]
    exact eq_sum_inner_smul_unitaryCoframeAt b p (hU hx) hα
  · rw [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx)]
    exact unitaryCoframeAt_eq_sum_smul b p (hU hx) j
  · rintro _ ⟨x, hx, rfl⟩
    rw [(extChartAt 𝓘(ℝ, E) p).left_inv (unitaryCoframeDomain_subset_extChartAt_source p hx)]
    exact isUnit_unitaryCoframeCoeffAt b p (hU hx)
  · obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le b p
      (isCompact_image_closure_unitaryCoframeDomain p)
      (image_closure_unitaryCoframeDomain_subset_target p) m
    obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le b p
      (isCompact_image_closure_unitaryCoframeDomain p)
      (image_closure_unitaryCoframeDomain_subset_target p) m
    exact ⟨max C₁ C₂, fun j k l hl y hy ↦ ⟨(hC₁ j k l hl y hy).trans (le_max_left _ _),
      (hC₂ j k l hl y hy).trans (le_max_right _ _)⟩⟩

open SmoothAlmostComplexStructure in
/-- **`⟪∂bar u, α⟫` in the unitary frame.** Let `φ` be the extended chart at `p`, `z` a point
of `φ '' unitaryCoframeDomain E p` and `x = φ.symm z`. Let `ω' j` be the cut-off frame and
`X j = unitaryCoframeDualAt b p j z` the dual vectors read in the chart. For
every function `u : M → ℂ` and every complex `1`-form `α` at `x` of type `(0,1)`, the Hermitian
Gram product, conjugate linear in its first argument, of `∂bar u x` with `α` is
`∑ j, conj (∂̄_{X j} (u ∘ φ.symm) z) * ⟪ω' j x, α⟫`, where `∂̄_{X j}` is the conjugate Wirtinger
derivative in the direction `X j`. -/
theorem complexAlternatingFormInner_dbarRoughForm_eq_sum_unitaryCoframeCutoffForm {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (u : M → ℂ)
    {α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
      ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 1) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm u
          ((extChartAt 𝓘(ℝ, E) p).symm z)) α =
      ∑ j, conj (conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z
          (unitaryCoframeDualAt b p j z)) *
        complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
          ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z)) α := by
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    image_closure_unitaryCoframeDomain_subset_target p (image_mono subset_closure hz)
  have hxU : (extChartAt 𝓘(ℝ, E) p).symm z ∈ unitaryCoframeDomain E p := by
    obtain ⟨y, hyU, rfl⟩ := hz
    rwa [(extChartAt 𝓘(ℝ, E) p).left_inv
      (unitaryCoframeDomain_subset_extChartAt_source p hyU)]
  have hx := unitaryCoframeDomain_subset_source p hxU
  simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hxU)]
  -- The coefficient of `∂bar u` along `ω j` is its value on the `j`-th dual vector.
  have hcoef (j : ι) : complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
      (unitaryCoframeAt b p j ((extChartAt 𝓘(ℝ, E) p).symm z))
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm u
        ((extChartAt 𝓘(ℝ, E) p).symm z)) =
      conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z
        (unitaryCoframeDualAt b p j z) := by
    rw [complexAlternatingFormInner_unitaryCoframeAt_eq_apply_unitaryCoframeDualAt b p hzt
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).isOfType_dbarRoughForm u _),
      SmoothAlmostComplexStructure.dbarRoughForm_apply, Matrix.cons_val_fin_one]
    exact dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm p hzt u _
  conv_lhs => rw [eq_sum_inner_smul_unitaryCoframeAt b p hx hα]
  rw [← inner_toWithHermitianGram, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, ← hcoef, ← inner_toWithHermitianGram,
    ← inner_toWithHermitianGram, inner_conj_symm, mul_comm]

end Cutoff

end SymplecticGeometry
