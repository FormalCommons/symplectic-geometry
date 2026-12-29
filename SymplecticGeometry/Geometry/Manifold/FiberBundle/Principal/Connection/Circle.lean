/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
public import SymplecticGeometry.Geometry.Lie.GroupLieAlgebra.Model
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.GaugeCurvature
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.MapCoeff
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle

/-!
# Circle connection forms as Lie-algebra-valued connection forms

For `G = Circle`, the Lie algebra `𝔤` of `Circle` is the line spanned by
`TauCeti.circleGroupLieAlgebraGenerator`, and the adjoint action is trivial. A real one-form `α` on
the total space of a principal `Circle`-bundle gives the `𝔤`-valued one-form `α ξ₀`, for
`ξ₀ = TauCeti.circleGroupLieAlgebraGenerator`: its image under `SmoothForm.mapCoeff` along
the inverse `r ↦ r ξ₀` of Tau Ceti's coordinate `TauCeti.circleGroupLieAlgebraEquiv : 𝔤 ≃L[ℝ] ℝ`.
`CircleConnection.lean` shows that the real circle connection forms
(`SymplecticGeometry.IsCircleConnectionForm`) are
Tau Ceti's connection forms (`TauCeti.PrincipalBundle.IsConnectionForm`) under this identification
(`SymplecticGeometry.isConnectionForm_mapCoeff_iff`). This file shows
that every connection form arises so, and that the curvatures agree: the curvature
`TauCeti.gaugeCurvature` of `α ξ₀` is the pull-back to the total space of the
curvature `hα.curvature` on the base, times `ξ₀`. In particular, the existence of circle
connection forms follows from that of connection forms.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_mapCoeff`: every `𝔤`-valued connection
  form is `α ξ₀` for a unique real form `α`, and this `α` is a circle connection form.
* `SymplecticGeometry.IsCircleConnectionForm.gaugeCurvature_mapCoeff`: for a circle
  connection form `α`, the curvature of `α ξ₀` is the pull-back of `hα.curvature` along the
  projection, times `ξ₀`.
* `SymplecticGeometry.exists_isCircleConnectionForm`: every principal `Circle`-bundle over a
  Hausdorff, σ-compact, finite-dimensional base has a circle connection form, the case
  `G = Circle` of `TauCeti.PrincipalBundle.exists_isConnectionForm`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7 and §6.3
  (connection forms on circle bundles and on principal bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.Lie
open TauCeti.PrincipalBundle (IsConnectionForm)
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

/-- Every `𝔤`-valued connection form `A` on a principal `Circle`-bundle is `α ξ₀`, for
`ξ₀ = TauCeti.circleGroupLieAlgebraGenerator`, for a unique real one-form `α`, and `α` is a circle
connection form. -/
theorem _root_.TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_mapCoeff
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    ∃! α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1,
      IsCircleConnectionForm α ∧ A = SmoothForm.mapCoeff
        (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) α := by
  have hA' : A = SmoothForm.mapCoeff (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] _)
      (SmoothForm.mapCoeff (circleGroupLieAlgebraEquiv : _ →L[ℝ] ℝ) A) := by
    rw [SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_symm_comp_coe,
      SmoothForm.mapCoeff_id, LinearMap.id_apply]
  refine ⟨SmoothForm.mapCoeff (circleGroupLieAlgebraEquiv : _ →L[ℝ] ℝ) A,
    ⟨isConnectionForm_mapCoeff_iff.mp ?_, hA'⟩, fun α hα ↦ ?_⟩
  · rwa [hA'] at hA
  · rw [hα.2, SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_comp_coe_symm,
      SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- **The curvature of a circle connection form.** For a circle connection form `α` on a
principal `Circle`-bundle over a boundaryless base, the curvature of the `𝔤`-valued form `α ξ₀`,
with `ξ₀ = TauCeti.circleGroupLieAlgebraGenerator`, is `(π^* hα.curvature) ξ₀`, where `π` is the
projection to the base: the bracket term `½ [A ∧ A]` vanishes since `𝔤` is spanned by `ξ₀`. -/
theorem IsCircleConnectionForm.gaugeCurvature_mapCoeff [IB.Boundaryless]
    {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) :
    gaugeCurvature (GroupLieAlgebra.bracketL (𝓡 1) Circle) (SmoothForm.mapCoeff
        (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) α) =
      SmoothForm.mapCoeff
        (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
          (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff hα.curvature) := by
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one
      (c := (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))),
    gaugeCurvature_mapCoeff_toSpanSingleton (GroupLieAlgebra.bracketL (𝓡 1) Circle)
      (GroupLieAlgebra.bracketL_self _), hα.mpullback_curvature]

/-! ### Existence -/

/-- **Existence of connection forms.** Every smooth principal `Circle`-bundle over a Hausdorff,
σ-compact, finite-dimensional base has a circle connection form. -/
theorem exists_isCircleConnectionForm [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] :
    ∃ α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1,
      IsCircleConnectionForm α :=
  let ⟨_, hA⟩ :=
    PrincipalBundle.exists_isConnectionForm (IB := IB) (IG := 𝓡 1) (G := Circle) (P := P)
  hA.existsUnique_eq_mapCoeff.exists.imp fun _ h ↦ h.1

/-! ### The circle bundle of a Hermitian line bundle -/

section CircleBundle

open Module TauCeti.OrthonormalFrameBundle

attribute [local instance] finrank_real_complex_fact'

variable {E' H' M F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [Fact (finrank ℂ F = 1)]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

open scoped VectorBundle.ComplexToReal

open scoped Bundle.ContMDiffHermitianMetric in
/-- The unit circle bundle of a smooth Hermitian line bundle over a Hausdorff, σ-compact,
finite-dimensional manifold has a connection form. -/
example [ContMDiffVectorBundle ∞ F V I] [Bundle.ContMDiffHermitianMetric I ∞ F V] :
    ∃ α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) ℝ 1,
      IsCircleConnectionForm α :=
  exists_isCircleConnectionForm

end CircleBundle

end SymplecticGeometry

end
