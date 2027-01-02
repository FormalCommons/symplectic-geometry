/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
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
by the inverse of `Ψ` at the point `GluingParam.centeredIncl` of the glued domain over `w`, the
image of that point under `TrajectoryDomain.glueIncl` (`GluingParam.glueIncl_centeredPoint`), which
is also how `GluingParam.neckSide` and `Gluing/CylinderNodeForm.lean` write it. Where the point
lies in the domain of the chart, the value of `sobolevEvalL` read in `Ψ` is the change of frame
applied to the reading of the section in the chart, at the chart point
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
(`GluingParam.sphereNodeChartCoord`) is a chart of the disc in its own right, on the open set
`GluingParam.sphereNodeChartDomain` of the `w` with `p_w` in the source of the chart: `p_w` is the
image of `w` under the Möbius transformation `StableCurve.TreeCurve.centeredMoebius`
(`StableCurve.TreeCurve.snd_centeredPoint`), and a Möbius transformation read in a chart of
`OnePoint ℂ` is a local diffeomorphism at each point that it sends into the source of the chart
(`OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`), and injective there
(`OnePoint.injOn_chartAt_smul_coe`). So on an open set containing the disc, `φ` is smooth, with
derivative of nonzero determinant, and injective; and it sends the disc into the chart image
`(𝒜 a).image i`. These are the hypotheses that
`TauCeti.SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball` asks of the
coordinate in which a sphere component is read.

By the chain rule, the derivative of `φ` is the derivative of the chart at `p_w` composed with
that of the Möbius transformation (`GluingParam.fderiv_sphereNodeChartCoord`). So a one-form `ψ`
of the sphere, read in the chart `i` at `φ w`, composed with the derivative of `φ` and followed by
the change of frame, is `ψ p_w` composed with the derivative of the Möbius transformation and read
in the frame `Ψ` (`GluingParam.nodeFrameChange_comp_coord_tangentHom_comp_fderiv`): the
trivializations of the chart cancel against their inverses, which makes the result independent
of the chart. The cancellation follows the steps of Tau Ceti's
`TauCeti.FiniteBundleAtlas.coord_tangentHom_comp_mfderiv`.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.nodeFrameChange`: the change of frame
  from the chart `i` of `𝒜 a` to the frame `Ψ`, at the point of centred coordinate `w` of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeChartCoord`: the chart point
  `φ w` of the point of centred coordinate `w` of `e`, in the chart `i`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeChartDomain`: the open set
  of the `w` whose point lies in the source of the chart `i`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.symm_sobolevEvalL_centeredPoint`: the
  value of `sobolevEvalL` read in `Ψ` is the change of frame applied to the reading in the chart.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.contDiffOn_nodeFrameChange`: the
  change of frame is as smooth as the frame `Ψ` read through a trivialization of `TM`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange`: the change of frame
  is smooth on an open set containing a closed disc of centred coordinates.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.contDiffOn_sphereNodeChartCoord`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `det_fderiv_sphereNodeChartCoord_ne_zero`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.injOn_sphereNodeChartCoord`: the
  chart coordinate is smooth, with invertible derivative, and injective on its domain;
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `closedBall_subset_sphereNodeChartDomain`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `mapsTo_sphereNodeChartCoord_closedBall`: that domain contains a closed disc of centred
  coordinates in the domain of the chart, and the chart coordinate sends the disc into the chart
  image.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.fderiv_sphereNodeChartCoord`: the
  derivative of the chart coordinate, by the chain rule through the Möbius transformation.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `nodeFrameChange_comp_coord_tangentHom_comp_fderiv`: a one-form read in the chart `i`, pulled
  back by the chart coordinate and read in the frame `Ψ`, does not depend on the chart.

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
(`StableCurve.TreeCurve.centeredPoint`), with image `z` in the glued domain
(`GluingParam.centeredIncl`), it is the map `G → F` that sends a vector of the chart `i` to the
vector of the fibre at `p` that the inverse of the trivialization `(𝒜 a).triv i` gives, read in `E`
by `pullbackFiberEquivModel (f a)`, and then in `F` by the inverse of `Ψ z`. -/
def nodeFrameChange (w : ℂ) : G →L[ℝ] F :=
  ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
    ((σ.J ((x.flowLine (x.domain.attachedIndex (flagPoint
      (0 : x.GluingParam).deformDomain.data e).1)).curve (OnePoint.cylinderCoord
        (x.domain.attachmentPoint (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)
          ).pullbackFiberEquivModel (f ⟨_, he⟩)
            ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 : _ →L[ℝ] E) ∘L
      ((𝒜 ⟨_, he⟩).triv i).symmL ℝ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2

theorem nodeFrameChange_def (w : ℂ) :
    nodeFrameChange 𝒜 hr Ψ e he i w =
      ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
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
`w` of `e` and `z_w` for its image in the glued domain (`GluingParam.centeredIncl`). Let `U`
be a set of coordinates `w` at which `f a p_w` lies in the base set of `τ`. If the map sending `w`
to the inverse of `Ψ z_w` composed with the inverse of `τ` at `f a p_w` is `C^n` on `U`, then the
change of frame `nodeFrameChange` is `C^n` on the points `w` of `U` at which `p_w` lies in the
domain of the chart `i` of `𝒜 a`. -/
theorem contDiffOn_nodeFrameChange {n : ℕ∞} (y₀ : M) {U : Set ℂ}
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ n (fun w ↦
      ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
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
  -- The trivialization lemma does not rewrite after `ContinuousLinearMap.comp_apply`: there the
  -- branch `e` of `x.domain` stands where a branch of the moved domain is expected, the same only
  -- up to unfolding. The two sides agree once the compositions are applied.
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
      ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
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

/-- **The domain of the chart coordinate at a sphere side of a node**: the set of centred
coordinates `w` of `e` whose point lies in the source of the chart `i` of `𝒜 a`. -/
def sphereNodeChartDomain : Set ℂ :=
  (fun w ↦ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2) ⁻¹'
    ((𝒜 ⟨_, he⟩).chart i).source

theorem sphereNodeChartDomain_def :
    sphereNodeChartDomain 𝒜 e he i =
      (fun w ↦ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2) ⁻¹'
        ((𝒜 ⟨_, he⟩).chart i).source :=
  (rfl)

theorem mem_sphereNodeChartDomain_iff {w : ℂ} :
    w ∈ sphereNodeChartDomain 𝒜 e he i ↔
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ ((𝒜 ⟨_, he⟩).chart i).source := by
  rw [sphereNodeChartDomain_def, mem_preimage]

theorem isOpen_sphereNodeChartDomain : IsOpen (sphereNodeChartDomain 𝒜 e he i) := by
  rw [sphereNodeChartDomain_def]
  exact ((𝒜 ⟨_, he⟩).chart i).open_source.preimage
    ((0 : x.GluingParam).deformDomain.contMDiff_snd_centeredPoint e (n := 0)).continuous

/-- If the points of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart
`i` of `𝒜 a`, then the closed disc of radius `ρ₀` lies in the domain of the chart coordinate. -/
theorem closedBall_subset_sphereNodeChartDomain {ρ₀ : ℝ}
    (hdom : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    Metric.closedBall 0 ρ₀ ⊆ sphereNodeChartDomain 𝒜 e he i := fun w hw ↦
  (mem_sphereNodeChartDomain_iff 𝒜 e he i).2 ((𝒜 ⟨_, he⟩).dom_subset_chart_source i (hdom w hw))

/-- The chart coordinate is the Möbius transformation `StableCurve.TreeCurve.centeredMoebius` of
`e` read in the chart `i`. -/
theorem sphereNodeChartCoord_eq_chart_smul (w : ℂ) :
    sphereNodeChartCoord 𝒜 e he i w =
      (𝒜 ⟨_, he⟩).chart i
        ((0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ)) := by
  rw [sphereNodeChartCoord_def, (0 : x.GluingParam).deformDomain.snd_centeredPoint e w]

theorem centeredMoebius_smul_mem_chart_source {w : ℂ} (hw : w ∈ sphereNodeChartDomain 𝒜 e he i) :
    (0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ) ∈
      ((𝒜 ⟨_, he⟩).chart i).source := by
  rw [← (0 : x.GluingParam).deformDomain.snd_centeredPoint e w]
  exact (mem_sphereNodeChartDomain_iff 𝒜 e he i).1 hw

/-- On the reals, the chart coordinate is a local diffeomorphism at each point of its domain. -/
theorem isLocalDiffeomorphAt_sphereNodeChartCoord {w : ℂ}
    (hw : w ∈ sphereNodeChartDomain 𝒜 e he i) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (sphereNodeChartCoord 𝒜 e he i) w := by
  rw [funext (sphereNodeChartCoord_eq_chart_smul 𝒜 e he i)]
  exact (OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe _ _
    (centeredMoebius_smul_mem_chart_source 𝒜 e he i hw)).restrictScalars ℝ

/-- The chart coordinate is `C^n` for every `n` on its domain. -/
theorem contDiffOn_sphereNodeChartCoord (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (sphereNodeChartCoord 𝒜 e he i) (sphereNodeChartDomain 𝒜 e he i) :=
  fun _ hw ↦ ((contMDiffAt_iff_contDiffAt.1
    (isLocalDiffeomorphAt_sphereNodeChartCoord 𝒜 e he i hw).contMDiffAt).of_le le_top
      ).contDiffWithinAt

/-- The derivative of the chart coordinate has nonzero determinant at each point of its domain. -/
theorem det_fderiv_sphereNodeChartCoord_ne_zero {w : ℂ}
    (hw : w ∈ sphereNodeChartDomain 𝒜 e he i) :
    (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0 := by
  have h := (isLocalDiffeomorphAt_sphereNodeChartCoord 𝒜 e he i hw).isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at h
  exact ContinuousLinearMap.isInvertible_iff_det_ne_zero.1 h

/-- **The derivative of the chart coordinate, by the chain rule.** At a point `w` of its domain,
the derivative of the chart coordinate is the derivative of the chart `i` at the image of `w`
under the Möbius transformation `StableCurve.TreeCurve.centeredMoebius` of `e`, composed with the
derivative of that transformation at `w`. -/
theorem fderiv_sphereNodeChartCoord {w : ℂ} (hw : w ∈ sphereNodeChartDomain 𝒜 e he i) :
    fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((𝒜 ⟨_, he⟩).chart i)
          ((0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ)) ∘L
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (fun w : ℂ ↦ (0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ))
          w := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun w : ℂ ↦ (0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ)) w := by
    simpa only [(0 : x.GluingParam).deformDomain.snd_centeredPoint e] using
      ((0 : x.GluingParam).deformDomain.contMDiff_snd_centeredPoint e (n := 1)).mdifferentiable
        one_ne_zero w
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) w
    (mdifferentiableAt_atlas (chart_mem_atlas _ _)
      (centeredMoebius_smul_mem_chart_source 𝒜 e he i hw)) hm
  rw [mfderiv_eq_fderiv] at hc
  rw [funext (sphereNodeChartCoord_eq_chart_smul 𝒜 e he i)]
  -- `mfderiv_eq_fderiv` writes the derivative between the identifications
  -- `NormedSpace.fromTangentSpace` of `ℂ` with its tangent spaces, which are the identity.
  exact hc

/-- The chart coordinate is injective on its domain. -/
theorem injOn_sphereNodeChartCoord :
    InjOn (sphereNodeChartCoord 𝒜 e he i) (sphereNodeChartDomain 𝒜 e he i) := fun w hw w' hw' h ↦ by
  rw [sphereNodeChartCoord_eq_chart_smul, sphereNodeChartCoord_eq_chart_smul] at h
  exact OnePoint.injOn_chartAt_smul_coe _ _ (centeredMoebius_smul_mem_chart_source 𝒜 e he i hw)
    (centeredMoebius_smul_mem_chart_source 𝒜 e he i hw') h

/-- If the points of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart
`i` of `𝒜 a`, then the chart coordinate sends the closed disc of radius `ρ₀` into the chart image
`(𝒜 a).image i`. -/
theorem mapsTo_sphereNodeChartCoord_closedBall {ρ₀ : ℝ}
    (hdom : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    MapsTo (sphereNodeChartCoord 𝒜 e he i) (Metric.closedBall 0 ρ₀) ((𝒜 ⟨_, he⟩).image i) :=
  fun w hw ↦ (𝒜 ⟨_, he⟩).mem_image.2 ⟨_, hdom w hw, (sphereNodeChartCoord_def 𝒜 e he i w).symm⟩

/-- **A one-form of the sphere, read in the chart `i` and then in the frame of the node.** Let the
point `p` of centred coordinate `w` of `e` lie in the domain of the chart `i` of `𝒜 a`, and let
`ψ` be a one-form of the sphere `a` with values in the fibres of `𝒜 a`. The reading of `ψ` in the
chart `i` of the one-form atlas, at the chart coordinate `φ w` of `p`, composed with the
derivative of `φ` at `w` and followed by the change of frame `nodeFrameChange` at `w`, is `ψ p`
composed with the derivative at `w` of the Möbius transformation
`StableCurve.TreeCurve.centeredMoebius` of `e`, read in `E` by `pullbackFiberEquivModel (f a)` at
`p` and then in `F` by the inverse of `Ψ` at the point `GluingParam.centeredIncl` over `w`. So it
does not depend on the chart `i`. -/
theorem nodeFrameChange_comp_coord_tangentHom_comp_fderiv {w : ℂ}
    (hw : ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (ψ : ∀ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      ((σ.J ((x.flowLine (x.domain.attachedIndex
        (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint
            (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)).pullbackComplexStructure
              (f ⟨_, he⟩)).Fiber z) :
    nodeFrameChange 𝒜 hr Ψ e he i w ∘L
        ((𝒜 ⟨_, he⟩).tangentHom.coord i ψ (sphereNodeChartCoord 𝒜 e he i w) ∘L
          fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w) =
      ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
        ((σ.J ((x.flowLine (x.domain.attachedIndex (flagPoint
          (0 : x.GluingParam).deformDomain.data e).1)).curve (OnePoint.cylinderCoord
            (x.domain.attachmentPoint (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)
              ).pullbackFiberEquivModel (f ⟨_, he⟩)
                ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 : _ →L[ℝ] E) ∘L
          ψ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∘L
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
              (fun w : ℂ ↦ (0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ))
              w := by
  have hsrc := (𝒜 ⟨_, he⟩).dom_subset_chart_source i hw
  have hsymm : ((𝒜 ⟨_, he⟩).chart i).symm (sphereNodeChartCoord 𝒜 e he i w) =
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 := by
    rw [sphereNodeChartCoord_def]
    exact ((𝒜 ⟨_, he⟩).chart i).left_inv hsrc
  -- The derivative of the chart is the trivialization of the tangent bundle at its centre.
  have hchart : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((𝒜 ⟨_, he⟩).chart i)
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 =
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) ((𝒜 ⟨_, he⟩).center i)).continuousLinearMapAt ℝ
        ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc, extChartAt_coe,
      modelWithCornersSelf_coe, Function.id_comp]
  have hb : ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) ((𝒜 ⟨_, he⟩).center i)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [FiniteBundleAtlas.coord_tangentHom, fderiv_sphereNodeChartCoord 𝒜 e he i
      ((mem_sphereNodeChartDomain_iff 𝒜 e he i).2 hsrc), nodeFrameChange_def, hsymm,
    ← (0 : x.GluingParam).deformDomain.snd_centeredPoint e w, hchart]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply]
  -- The trivializations of the chart `i`, of the fibres and of the tangent bundle, cancel against
  -- their inverses. As in `contDiffOn_nodeFrameChange`, the lemma does not rewrite here, where a
  -- branch of `x.domain` stands for one of the moved domain; the two sides agree once applied.
  exact congrArg _ (congrArg _
    ((Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) _
      ((𝒜 ⟨_, he⟩).dom_subset_baseSet i hw) _).trans
      (congrArg _ (Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hb _))))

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
    (Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm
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
