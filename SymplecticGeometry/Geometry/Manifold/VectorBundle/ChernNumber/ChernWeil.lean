/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.RealChernClass
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CurvatureIntegral
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.MomentMap
import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.EulerClass
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine

/-!
# The Chern–Weil formula for circle bundles over surfaces

Here `M` is a closed smooth surface with an orientation `o`, and `V` a smooth complex line bundle
over `M` with a smooth Hermitian metric, whose unit circle bundle `P` is the principal
`Circle`-bundle of unitary frames of `V`. Connection forms on `P` are real `1`-forms
(`SymplecticGeometry.IsCircleConnectionForm`), so their curvatures are real `2`-forms on `M`. This
file proves that the first Chern number of `V` is `-(2π)⁻¹` times the integral of the curvature
of any connection form on `P`, and that over a connected `M` every `2`-form with integral
`-2π` times the Chern number is such a curvature.

The first statement is the case of the circle acting on the line `𝕃 1` by multiplication of Tau
Ceti's rank-one Chern–Weil theorem for associated bundles,
`TauCeti.AssociatedBundle.`
`integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`,
taken along the identity of `M`. The curvature of a circle connection form is by definition Tau
Ceti's central curvature form `curvaturePairing` for the linear form
`circleLieGeneratorEquiv.symm` (`SymplecticGeometry.IsCircleConnectionForm.curvature_def`), and the
infinitesimal action of the circle on `𝕃 1` is that form times multiplication by `i`
(`TauCeti.CharacterLine.fundamentalLinearMap_smul_circleLieGenerator`). The associated line is
`SymplecticGeometry.PowerBundle P 1`, which `SymplecticGeometry.PowerBundle.powerOneEquiv`
identifies with `V`, so they have the same Chern number; its fibres have orthonormal bases
`(v, i v)` positive for the orientation of a complex line
(`SymplecticGeometry.PowerBundle.exists_orthonormalBasis_orientation_eq_complex`), and for that
orientation the Euler class is the first Chern class
(`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`). The hypotheses on the
representation are checked as in Tau Ceti's
`TauCeti.AssociatedBundle.evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_circle`.
The converse follows from the statement for one connection form and
`SymplecticGeometry.IsCircleConnectionForm.isCircleConnectionCurvature_of_integralTopForm_eq`.

## Main results

* `SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature`: the Chern number is
  `-(2π)⁻¹ ∫_M F_α` for every connection form `α`.
* `Bundle.ContMDiffRiemannianMetric.integral_realFirstChernClass`: the integral of the real first
  Chern class of `V` is its Chern number.
* `Bundle.ContMDiffRiemannianMetric.isConnectionCurvature_of_integralTopForm_eq`: over a connected
  surface, every `2`-form with integral `-2π` times the Chern number is a curvature.
* `SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature_and_exists`: the two together.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Theorem 2.7.4.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII (Chern–Weil theory).
-/

public section

noncomputable section

open Bundle Module Set TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff Real

namespace SymplecticGeometry

namespace Bundle

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

open scoped VectorBundle.ComplexToReal

variable [ContMDiffVectorBundle ∞ F V (𝓡 2)] (g : ContMDiffRiemannianMetric (𝓡 2) ∞ F V)
  (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

open scoped ContMDiffHermitianMetric in
/-- **The first Chern number as the integral of a curvature.** Let `M` be a closed smooth surface
with an orientation `o`, and `V` a smooth complex line bundle over `M` with a smooth Hermitian
metric `g`. For every connection form `α` on the circle bundle of unitary frames of `V`, the
first Chern number of `V`, for the homological orientation of `o`, is `-(2π)⁻¹` times the
integral over `M` of the curvature of `α`. -/
theorem chernNumber_eq_integral_curvature (o : Manifold.Orientation (𝓡 2) M (Fin 2)) :
    letI : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
    ∀ {α : SmoothForm ((𝓡 2).prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) ℝ 1}
      (hα : IsCircleConnectionForm α),
      (chernNumber (o.toHomologicalOrientation finrank_euclideanSpace_fin)
          finrank_euclideanSpace_fin F V : ℝ) =
        -(2 * π)⁻¹ * integralTopForm o hα.curvature.val := by
  intro α hα
  let : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
  -- The line associated to `P` by the circle acting on `𝕃 1`, with `J₀` multiplication by `i`.
  let E := PowerBundle (Fiber ℂ F V ℂ) 1
  have hJ₀ (z : Circle) (w : 𝕃 1) : ContinuousLinearMap.lsmul ℝ ℂ Complex.I (z • w) =
      z • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := by
    rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply, smul_comm z Complex.I w]
  have hJ (x : M) (v : E x) : AssociatedBundle.continuousLinearMap (P := Fiber ℂ F V ℂ)
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) hJ₀ x v = Complex.I • v := by
    obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk v
    rw [AssociatedBundle.continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply,
      AssociatedBundle.mk_smul_scalar]
  -- `ξ` acts on `𝕃 1` as `circleLieGeneratorEquiv.symm ξ` times multiplication by `i`.
  have hLJ (ξ : EuclideanSpace ℝ (Fin 1)) (v : 𝕃 1) :
      fundamentalLinearMap (𝓡 1) Circle (𝕃 1) ξ v =
        (circleLieGeneratorEquiv.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ξ •
          ContinuousLinearMap.lsmul ℝ ℂ Complex.I v := by
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle
      circleLieGenerator_ne_zero (ξ : GroupLieAlgebra (𝓡 1) Circle)
    rw [CharacterLine.fundamentalLinearMap_smul_circleLieGenerator,
      ← smul_circleLieGeneratorModel, ContinuousLinearEquiv.coe_coe,
      circleLieGeneratorEquiv_symm_smul, ContinuousLinearMap.lsmul_apply, ← Complex.coe_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  have key := open AssociatedBundle in
    integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    hJ₀ (CharacterLine.finrank_real_eq_two _) (fun a b ↦ by simp [real_inner_complex_smul_right])
    (fun a ↦ by simp [smul_smul]) GroupLieAlgebra.bracketL_apply_eq_lie
    (isConnectionForm_mapCoeff_iff.mpr hα) hLJ finrank_euclideanSpace_fin o
    (VectorBundleOrientation.reindex (finCongr (by rw [CharacterLine.finrank_eq_one]))
      (VectorBundleOrientation.complex (𝕃 1) E))
    (fun x ↦ (PowerBundle.exists_orthonormalBasis_orientation_eq_complex 1 x).imp
      fun b hb ↦ ⟨hb.1, by rw [hJ, hb.2]⟩) ContMDiffMap.id
  -- `ContMDiffMap.id` is the identity map, as a function and as a continuous map.
  rw [show ((ContMDiffMap.id : C^∞⟮𝓡 2, M; 𝓡 2, M⟯) : M → M) = id from rfl,
    show ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮𝓡 2, M; 𝓡 2, M⟯) = ContinuousMap.id M
      from rfl, TauCeti.mpullback_id, ← hα.curvature_def] at key
  rw [key, chernNumber_congr _ _
      (fun x ↦ (PowerBundle.powerOneEquiv F V x).symm.toContinuousLinearEquiv)
      PowerBundle.continuous_powerOneEquiv_symm, chernNumber_def,
    firstChernClass_eq_complexEulerClass E (CharacterLine.finrank_eq_one _), complexEulerClass_def]
  field_simp

open scoped ContMDiffHermitianMetric in
/-- **The real first Chern class integrates to the Chern number.** Let `M` be a closed smooth
surface with an orientation `o`, and `V` a smooth complex line bundle over `M` with a smooth
Hermitian metric `g`. The integral over `M` of the real first Chern class of `V` is the first
Chern number of `V`, for the homological orientation of `o`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.integral_realFirstChernClass
    (o : Manifold.Orientation (𝓡 2) M (Fin 2)) :
    deRhamCohomology.integral o (g.realFirstChernClass hI) =
      chernNumber (o.toHomologicalOrientation finrank_euclideanSpace_fin)
        finrank_euclideanSpace_fin F V := by
  rw [ContMDiffRiemannianMetric.realFirstChernClass_def]
  let : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
  obtain ⟨α, hα⟩ := exists_isCircleConnectionForm (P := Fiber ℂ F V ℂ) (IB := 𝓡 2)
  rw [hα.realFirstChernClass_eq, _root_.map_smul, deRhamCohomology.integral_mk,
    chernNumber_eq_integral_curvature g hI o hα, smul_eq_mul]

open scoped ContMDiffHermitianMetric in
/-- **Curvatures with a given integral.** Let `M` be a closed connected smooth surface with an
orientation `o`, and `V` a smooth complex line bundle over `M` with a smooth Hermitian metric `g`.
Every smooth `2`-form on `M` whose integral is `-2π` times the first Chern number of `V`, for the
homological orientation of `o`, is the curvature of a connection form on the circle bundle of
unitary frames of `V`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isConnectionCurvature_of_integralTopForm_eq
    [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 2) M (Fin 2)) {σ : SmoothForm (𝓡 2) M ℝ 2}
    (hσ : integralTopForm o σ.val = -2 * π * chernNumber
      (o.toHomologicalOrientation finrank_euclideanSpace_fin) finrank_euclideanSpace_fin F V) :
    g.IsConnectionCurvature hI σ := by
  rw [ContMDiffRiemannianMetric.isConnectionCurvature_def]
  let : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
  obtain ⟨α₀, hα₀⟩ := exists_isCircleConnectionForm (P := Fiber ℂ F V ℂ) (IB := 𝓡 2)
  refine hα₀.isCircleConnectionCurvature_of_integralTopForm_eq o ?_
  rw [hσ, chernNumber_eq_integral_curvature g hI o hα₀]
  field_simp

open scoped ContMDiffHermitianMetric in
/-- **The Chern–Weil formula for circle bundles over surfaces.** Take `M` a closed smooth
surface with an orientation `o`, and `V` a smooth complex line bundle over `M` with a smooth
Hermitian metric `g`, with circle bundle `P` of unitary frames. Write `c` for the first Chern
number of `V`, for the homological orientation of `o`.

* For every connection form `α` on `P`, `c = -(2π)⁻¹ ∫_M F_α`.
* If `M` is connected, every smooth `2`-form `σ` on `M` with `∫_M σ = -2π c` is the curvature of
  a connection form on `P`.

Connection forms and curvatures are real forms here: the curvature `F_α` is `-i` times the
`iℝ`-valued curvature, so the first statement is `c = (i / 2π) ∫_M (i F_α)`.

Milestone: *Chern–Weil formula for circle bundles over surfaces*. -/
theorem chernNumber_eq_integral_curvature_and_exists (o : Manifold.Orientation (𝓡 2) M (Fin 2)) :
    letI : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
    (∀ {α : SmoothForm ((𝓡 2).prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) ℝ 1}
      (hα : IsCircleConnectionForm α),
      (chernNumber (o.toHomologicalOrientation finrank_euclideanSpace_fin)
          finrank_euclideanSpace_fin F V : ℝ) =
        -(2 * π)⁻¹ * integralTopForm o hα.curvature.val) ∧
    (ConnectedSpace M → ∀ {σ : SmoothForm (𝓡 2) M ℝ 2},
      integralTopForm o σ.val = -2 * π * chernNumber
        (o.toHomologicalOrientation finrank_euclideanSpace_fin) finrank_euclideanSpace_fin F V →
      g.IsConnectionCurvature hI σ) :=
  ⟨chernNumber_eq_integral_curvature g hI o,
    fun _ _ hσ ↦ g.isConnectionCurvature_of_integralTopForm_eq hI o hσ⟩

end Bundle

end SymplecticGeometry

end
