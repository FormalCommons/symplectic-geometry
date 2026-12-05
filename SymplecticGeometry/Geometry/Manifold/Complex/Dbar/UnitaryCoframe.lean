/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import SymplecticGeometry.Geometry.Manifold.Complex.ConjCoordForm
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Frame
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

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

The smoothness of the frame is the Hermitian Gram–Schmidt step of
`ContMDiffOn.gramSchmidtNormed_bundle_complex`, applied to the bundle
`SymplecticGeometry.WithHermitianGram`, whose real inner product is smooth for a smooth metric.

## Main definitions

* `SymplecticGeometry.unitaryCoframeAt b p j`: the `j`-th form of the Gram–Schmidt
  orthonormalization of the coordinate `(0,1)`-forms of the chart at `p`.
* `SymplecticGeometry.unitaryCoframeCoeffAt b p j k x`: its coefficients in the coordinate
  forms.

## Main results

* `SymplecticGeometry.contMDiffOn_unitaryCoframeAt`: the forms are smooth on the source.
* `SymplecticGeometry.orthonormal_unitaryCoframeAt`: they are orthonormal for the Hermitian Gram
  product at every point of the source.
* `SymplecticGeometry.isOfType_unitaryCoframeAt`: they have type `(0,1)` there.
* `SymplecticGeometry.eq_sum_inner_smul_unitaryCoframeAt`: every `(0,1)`-form `α` at a point `x`
  of the source is `∑ j, ⟪ω j x, α⟫ • ω j x`.
* `SymplecticGeometry.unitaryCoframeAt_eq_sum_smul`: `ω j x = ∑ k, a j k x • dz̄ₖ x`.
* `SymplecticGeometry.inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt`: the
  matrix of the products `⟪ω j x, dz̄ₖ x⟫`, with `k` indexing rows, is a left inverse of `a x`.
* `SymplecticGeometry.isUnit_unitaryCoframeCoeffAt`: the matrix `a x` is invertible.
* `SymplecticGeometry.contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm`: the coefficients are
  smooth in the chart.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set Submodule TauCeti InnerProductSpace
open scoped Manifold ContDiff InnerProductSpace TauCeti.ComplexManifold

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

end Real

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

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
  rw [unitaryCoframeCoeffAt_def, (extChartAt 𝓘(ℝ, E) p).right_inv hy, Function.comp_apply,
    ContinuousAlternatingMap.apply_apply, RoughForm.inChartAt_apply]
  congr 1
  ext i
  fin_cases i
  simp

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

end Complex

end SymplecticGeometry
