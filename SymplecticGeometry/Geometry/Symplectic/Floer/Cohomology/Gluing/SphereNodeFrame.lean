/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FirstJet
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars

/-!
# The change of frame at a sphere side of a node, at the gluing parameter `0`

Let `x` be a thickened trajectory, with bundle atlases `𝒜 a` on its spheres, and let `e` be a
branch of `x.domain` whose source is a sphere `a`. On the sphere `a`, the weighted realization
`x.sobolevL` reads a Sobolev section in two ways: in a chart `i` of `𝒜 a`, through the
trivialization `(𝒜 a).triv i`, and as a vector of `E`, through the identification
`pullbackFiberEquivModel (f a)` of the fibre with the model space
(`ThickenedTrajectory.sobolevEvalL`). At a node, the norms of the glued domain read values in a
frame `Ψ : GluedCurve _ → F ≃L[ℝ] E` of the glued domain, one for both sides of the node.

This file defines, at the gluing parameter `0`, the change of frame
`GluingParam.nodeFrameChange` from the first reading to the last one: at the point of centred
coordinate `w` of `e` (`StableCurve.TreeCurve.centeredPoint`), it is the inverse of the
trivialization of the chart `i` there, followed by `pullbackFiberEquivModel (f a)` there, followed
by the inverse of `Ψ` at the image of the point in the glued domain under
`TrajectoryDomain.glueIncl`, as `GluingParam.neckSide` maps that point. Where the point lies in the
domain of the chart, the value of `sobolevEvalL` read in `Ψ` is the change of frame applied to the
reading of the section in the chart, at the chart point
(`GluingParam.symm_sobolevEvalL_centeredPoint`). When the flag point of `e` is `∞`, the chart
`i` is one whose domain contains the points near `∞`; nothing here depends on that.

Following [Pardon2016], §C.6, values at a node are read in one frame for both of its sides; this
file gives the change from the charts of the sphere side to that frame.

The change of frame is as smooth in `w` as the frame `Ψ` read through one fixed trivialization
`τ` of `TM`, at a point `y₀ : M` near the value of the map at the node
(`GluingParam.contDiffOn_nodeFrameChange`): it is that reading composed with the inverse of the
trivialization `(𝒜 a).triv i`, read in `E` and then through `τ`, which is smooth on the domain of
the chart by `SmoothAlmostComplexStructure`'s
`contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL`,
taken at the point `p_w`, which is smooth in `w`. So, when the points of centred coordinate in a
closed disc lie in the domain of the chart, it is smooth on an open set containing the disc
(`GluingParam.exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange`). This holds for a flag
point at `∞` too, as the point of centred coordinate `w` is smooth in `w` in every case
(`StableCurve.TreeCurve.contMDiff_snd_centeredPoint`).

Under the same hypothesis on the closed disc, the chart point `φ w` of `p_w` in the chart `i`
(`GluingParam.sphereNodeChartCoord`) is a chart of the disc in its own right
(`GluingParam.exists_isOpen_closedBall_subset_chart_centeredPoint`): `p_w` is the image of `w`
under the Möbius transformation `StableCurve.TreeCurve.centeredMoebius`
(`StableCurve.TreeCurve.snd_centeredPoint`), and a Möbius transformation read in a chart of
`OnePoint ℂ` is a local diffeomorphism at each point that it sends into the source of the chart
(`OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`), and injective there
(`OnePoint.injOn_chartAt_smul_coe`). So on an open set containing the disc, `φ` is smooth, with
derivative of nonzero determinant, and injective; and it sends the disc into the chart image
`(𝒜 a).image i`. These are the hypotheses that
`TauCeti.SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball` asks of the
coordinate in which a sphere component is read.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.nodeFrameChange`: the change of frame
  from the chart `i` of `𝒜 a` to the frame `Ψ`, at the point of centred coordinate `w` of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeChartCoord`: the chart point
  `φ w` of the point of centred coordinate `w` of `e`, in the chart `i`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.symm_sobolevEvalL_centeredPoint`: the
  value of `sobolevEvalL` read in `Ψ` is the change of frame applied to the reading in the chart.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.contDiffOn_nodeFrameChange`: the
  change of frame is as smooth as the frame `Ψ` read through a trivialization of `TM`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange`: the change of frame
  is smooth on an open set containing a closed disc of centred coordinates.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_isOpen_closedBall_subset_chart_centeredPoint`: the chart point of the centred
  coordinate is smooth, with invertible derivative, and injective on an open set containing a
  closed disc of centred coordinates, and sends the disc into the chart image.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)

namespace GluingParam

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  (e : x.domain.Flag × Bool)
  (he : (flagPoint (0 : x.GluingParam).deformDomain.data e).1 ∉ range x.domain.cylinders)
  (i : Fin (𝒜 ⟨_, he⟩).n)

/-- **The change of frame at a sphere side of a node**, at the gluing parameter `0`. Let `e` be a
branch whose source `a` is a sphere (`he`), `i` a chart of the bundle atlas `𝒜 a`, and `Ψ` a frame
of the glued domain. At the point `p` of centred coordinate `w` of `e`
(`StableCurve.TreeCurve.centeredPoint`), with image `z` in the glued domain under
`TrajectoryDomain.glueIncl`, it is the map `G → F` that sends a vector of the chart `i` to the
vector of the fibre at `p` that the inverse of the trivialization `(𝒜 a).triv i` gives, read in `E`
by `pullbackFiberEquivModel (f a)`, and then in `F` by the inverse of `Ψ z`. -/
def nodeFrameChange (w : ℂ) : G →L[ℝ] F :=
  ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
      ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
    ((σ.J ((x.flowLine (x.domain.attachedIndex (flagPoint
      (0 : x.GluingParam).deformDomain.data e).1)).curve (OnePoint.cylinderCoord
        (x.domain.attachmentPoint (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)
          ).pullbackFiberEquivModel (f ⟨_, he⟩)
            ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 : _ →L[ℝ] E) ∘L
      ((𝒜 ⟨_, he⟩).triv i).symmL ℝ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2

theorem nodeFrameChange_def (w : ℂ) :
    nodeFrameChange 𝒜 hr Ψ e he i w =
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        ((σ.J ((x.flowLine (x.domain.attachedIndex (flagPoint
          (0 : x.GluingParam).deformDomain.data e).1)).curve (OnePoint.cylinderCoord
            (x.domain.attachmentPoint (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)
              ).pullbackFiberEquivModel (f ⟨_, he⟩)
                ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 : _ →L[ℝ] E) ∘L
          ((𝒜 ⟨_, he⟩).triv i).symmL ℝ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 :=
  (rfl)

/-- **The change of frame at a sphere side of a node is as smooth as the frame of the node, read
in a trivialization of `TM`.** Let `τ = trivializationAt E (TangentSpace I) y₀` be the
trivialization of `TM` at a point `y₀ : M`, and write `p_w` for the point of centred coordinate
`w` of `e` and `z_w` for its image in the glued domain under `TrajectoryDomain.glueIncl`. Let `U`
be a set of coordinates `w` at which `f a p_w` lies in the base set of `τ`. If the map sending `w`
to the inverse of `Ψ z_w` composed with the inverse of `τ` at `f a p_w` is `C^n` on `U`, then the
change of frame `nodeFrameChange` is `C^n` on the points `w` of `U` at which `p_w` lies in the
domain of the chart `i` of `𝒜 a`. -/
theorem contDiffOn_nodeFrameChange {n : ℕ∞} (y₀ : M) {U : Set ℂ}
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ n (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U) :
    ContDiffOn ℝ n (nodeFrameChange 𝒜 hr Ψ e he i)
      (U ∩ (fun w ↦ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2) ⁻¹'
        (𝒜 ⟨_, he⟩).dom i) := by
  -- The trivialization of the chart `i`, read in `E` and then through `τ`, is smooth on the
  -- domain of the chart; so it is at `p_w`, which is smooth in `w`.
  have hL := contMDiffOn_iff_contDiffOn.1
    (((σ.J _).contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL
      G (f ⟨_, he⟩).contMDiff ((𝒜 ⟨_, he⟩).center i) y₀).comp
      ((0 : x.GluingParam).deformDomain.contMDiff_snd_centeredPoint e).contMDiffOn
      (s := U ∩ (fun w ↦ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2) ⁻¹'
        (𝒜 ⟨_, he⟩).dom i)
      fun w hw ↦ ⟨(𝒜 ⟨_, he⟩).dom_subset_baseSet i hw.2, hfU w hw.1⟩)
  refine ((hΨ.mono inter_subset_left).clm_comp
    (hL.of_le (WithTop.coe_le_coe.2 le_top))).congr fun w hw ↦ ?_
  -- At such a point, the inverse of `τ` cancels `τ`.
  ext v
  rw [nodeFrameChange_def]
  -- `ContinuousLinearMap.comp_apply` does not rewrite the right side: there `glueIncl` takes the
  -- node parameter of `x.domain` where that of the moved domain is expected, the same only up to
  -- unfolding. The two sides agree once the compositions are applied.
  exact congrArg _ (Bundle.Trivialization.symmL_continuousLinearMapAt _ (hfU w hw.1) _).symm

/-- **The change of frame at a sphere side of a node is smooth near a closed disc.** Suppose that
the points `p_w` of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart
`i` of `𝒜 a`, and that `U` is an open set containing the closed disc `closedBall 0 ρ₀` that
satisfies the hypotheses of `contDiffOn_nodeFrameChange`: `f a` sends `p_w` into the base set of
the trivialization `τ` of `TM` at `y₀` for `w ∈ U`, and the frame `Ψ` read through `τ` is `C^n`
on `U`. Then the change of frame `nodeFrameChange` is `C^n` on an open set containing the closed
disc. -/
theorem exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange {n : ℕ∞} (y₀ : M) {ρ₀ : ℝ}
    (hdom : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : Metric.closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ n (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U) :
    ∃ V, IsOpen V ∧ Metric.closedBall 0 ρ₀ ⊆ V ∧
      ContDiffOn ℝ n (nodeFrameChange 𝒜 hr Ψ e he i) V :=
  ⟨_, hU.inter (((𝒜 ⟨_, he⟩).isOpen_dom i).preimage
      ((0 : x.GluingParam).deformDomain.contMDiff_snd_centeredPoint e (n := 0)).continuous),
    fun w hw ↦ ⟨hρU hw, hdom w hw⟩, contDiffOn_nodeFrameChange 𝒜 hr Ψ e he i y₀ hfU hΨ⟩

/-- **The chart coordinate at a sphere side of a node**: for a branch `e` whose source `a` is a
sphere and a chart `i` of `𝒜 a`, the coordinate in the chart `i` of the point of centred
coordinate `w` of `e`. -/
def sphereNodeChartCoord (w : ℂ) : ℂ :=
  (𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2

theorem sphereNodeChartCoord_def (w : ℂ) :
    sphereNodeChartCoord 𝒜 e he i w =
      (𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 :=
  (rfl)

/-- **The chart point of the centred coordinate is a chart near a closed disc.** Suppose that the
points `p_w` of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i`
of `𝒜 a`, and let `φ = sphereNodeChartCoord` send `w` to the chart point of `p_w` in that
chart. Then there is an open set `W`
containing the closed disc `closedBall 0 ρ₀` on which `φ` is `C^n` for every `n`, has a derivative
of nonzero determinant and is injective, and `φ` sends the closed disc into the chart image
`(𝒜 a).image i`. The set `W` is that of the `w` with `p_w` in the source of the chart. -/
theorem exists_isOpen_closedBall_subset_chart_centeredPoint {ρ₀ : ℝ}
    (hdom : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    ∃ W, IsOpen W ∧ Metric.closedBall 0 ρ₀ ⊆ W ∧
      (∀ n : WithTop ℕ∞, ContDiffOn ℝ n (sphereNodeChartCoord 𝒜 e he i) W) ∧
      (∀ w ∈ W, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0) ∧
      InjOn (sphereNodeChartCoord 𝒜 e he i) W ∧
      MapsTo (sphereNodeChartCoord 𝒜 e he i) (Metric.closedBall 0 ρ₀) ((𝒜 ⟨_, he⟩).image i) := by
  set C := (0 : x.GluingParam).deformDomain
  -- The point of centred coordinate `w` is the image of `w` under a Möbius transformation, so the
  -- chart point is that transformation read in the chart.
  have hp : (fun w ↦ (C.centeredPoint e w).2) =
      fun w : ℂ ↦ C.centeredMoebius e • (w : OnePoint ℂ) :=
    funext (C.snd_centeredPoint e)
  have hφ : sphereNodeChartCoord 𝒜 e he i =
      fun w : ℂ ↦ (𝒜 ⟨_, he⟩).chart i (C.centeredMoebius e • (w : OnePoint ℂ)) :=
    funext fun w ↦ (sphereNodeChartCoord_def 𝒜 e he i w).trans (congrArg _ (congrFun hp w))
  have hW : ∀ w ∈ (fun w ↦ (C.centeredPoint e w).2) ⁻¹' ((𝒜 ⟨_, he⟩).chart i).source,
      C.centeredMoebius e • (w : OnePoint ℂ) ∈ ((𝒜 ⟨_, he⟩).chart i).source := by
    rw [hp]; exact fun _ hw ↦ mem_preimage.1 hw
  -- On the reals, it is a local diffeomorphism at each point of `W`.
  have hL : ∀ w ∈ (fun w ↦ (C.centeredPoint e w).2) ⁻¹' ((𝒜 ⟨_, he⟩).chart i).source,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω
        (sphereNodeChartCoord 𝒜 e he i) w := fun w hw ↦ by
    rw [hφ]
    exact (OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe _ _ (hW w hw)).restrictScalars ℝ
  refine ⟨_, ((𝒜 ⟨_, he⟩).chart i).open_source.preimage
      (C.contMDiff_snd_centeredPoint e (n := 0)).continuous,
    fun w hw ↦ (𝒜 ⟨_, he⟩).dom_subset_chart_source i (hdom w hw),
    fun n w hw ↦ ((contMDiffAt_iff_contDiffAt.1 (hL w hw).contMDiffAt).of_le le_top
      ).contDiffWithinAt,
    fun w hw ↦ ?_, fun w hw w' hw' h ↦ ?_,
    fun w hw ↦ (𝒜 ⟨_, he⟩).mem_image.2
      ⟨_, hdom w hw, (sphereNodeChartCoord_def 𝒜 e he i w).symm⟩⟩
  · have h := (hL w hw).isInvertible_mfderiv (by simp)
    rw [mfderiv_eq_fderiv] at h
    exact ContinuousLinearMap.isInvertible_iff_det_ne_zero.1 h
  · rw [hφ] at h
    exact OnePoint.injOn_chartAt_smul_coe _ _ (hW w hw) (hW w' hw') h

variable [CompleteSpace F] (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
  [Fact (2 < r)]

/-- **The value at a sphere side of a node, read in the frame of the node.** Let `p` be the point
of centred coordinate `w` of a branch `e` whose source `a` is a sphere, and `z` its image in the
glued domain of the gluing parameter `0`. If `p` lies in the domain of the chart `i` of `𝒜 a`, then
for every element `u` of the product of the weighted spaces, the value `sobolevEvalL Φ 𝒜 κ r p u`
read in the frame `Ψ z` is the change of frame `nodeFrameChange` at `w` applied to the reading of
the continuous representative of the sphere component `u.2.1 a` in the chart `i`, at the chart
point of `p`. -/
theorem symm_sobolevEvalL_centeredPoint (u : SobolevProduct F 𝒜 r) {w : ℂ}
    (hw : ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    (Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm
        (sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) u) =
      nodeFrameChange 𝒜 hr Ψ e he i w ((𝒜 ⟨_, he⟩).coord i
        (SobolevSection.toSection (u.2.1 ⟨_, he⟩))
        ((𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) := by
  -- The point of centred coordinate `w` lies on the component of the flag point of `e`.
  have hp : (0 : x.GluingParam).deformDomain.centeredPoint e w =
      ⟨(flagPoint (0 : x.GluingParam).deformDomain.data e).1,
        ((0 : x.GluingParam).deformDomain.centeredPoint e w).2⟩ :=
    Sigma.ext ((0 : x.GluingParam).deformDomain.fst_centeredPoint e w) HEq.rfl
  rw [nodeFrameChange_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (𝒜 ⟨_, he⟩).symmL_coord_chart ((𝒜 ⟨_, he⟩).dom_subset_chart_source i hw)
      ((𝒜 ⟨_, he⟩).dom_subset_baseSet i hw),
    (congrArg (fun z ↦ sobolevEvalL Φ 𝒜 κ r z u) hp).trans
      (sobolevEvalL_of_notMem_range Φ 𝒜 κ r
        (z := ⟨_, ((0 : x.GluingParam).deformDomain.centeredPoint e w).2⟩) he u),
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
