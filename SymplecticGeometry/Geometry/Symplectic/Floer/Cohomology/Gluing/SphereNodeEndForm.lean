/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEndForm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ChartOneForm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereNodeFrame
public import SymplecticGeometry.MeasureTheory.Function.LpSpace.LinearLift
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# The end component at the sphere side of a bubble node, at the gluing parameter `0`

Let `x` be a thickened trajectory, with bundle atlases `𝒜 a` on its spheres, and let `e` be a
branch whose source is a sphere `a`. An element `η` of the codomain
`ThickenedTrajectory.SobolevFormProduct F 𝒜 r` of the weighted realization `x.sobolevL Φ 𝒜 κ r`
has a `(0,1)`-form `η.2 a` on `a`, in `TauCeti.zeroOneSobolevSections (𝒜 a) volume r 0`. This
file turns it into a one-form on the end `[0, ∞) × [0, 1]`, measured by the weighted end norm
`SymplecticGeometry.endFormENorm r δ` with `δ = 1 - 2 / r`, linearly in `η`, and bounds it by the
norm of `η`.

Fix a radius `ρ₀ > 0` and a chart `i` of `𝒜 a` whose domain contains the points of centred
coordinate `w` of `e` (`StableCurve.TreeCurve.centeredPoint`) for `‖w‖ ≤ ρ₀`. The construction
has three steps.

* The chart coordinate `φ = GluingParam.sphereNodeChartCoord` of the point of centred coordinate
  `w` is a chart on the open set `GluingParam.sphereNodeChartDomain`, which contains the closed
  disc.
  Pulling the chart value of a `(0,1)`-form back along it gives an `Lʳ` one-form on the disc
  (`TauCeti.SobolevSection.chartValueCompFDerivL`); this is `GluingParam.sphereNodeChartPullbackL`.
* A representative of that class is chosen linearly (`MeasureTheory.Lp.linearLift`), and its
  values are read in the frame `Ψ` of the node through the change of frame
  `GluingParam.nodeFrameChange` of `Gluing/SphereNodeFrame.lean`. This is the framed disc form
  `GluingParam.sphereNodeDiscForm`.
* The framed disc form is pulled back along the neck coordinates `Complex.neckExp ρ₀` by
  `SymplecticGeometry.neckExpPullback`, giving `q ↦ ζ (neckExp ρ₀ q) ∘L D neckExp ρ₀ q`; this is
  `GluingParam.sphereNodeEndForm`.

The bound follows the three steps: the pull-back to the disc, a continuous linear map, is bounded
by its operator norm; the change of frame, if it is continuous on the compact disc, multiplies the
`Lʳ` norm there by at most its supremum; and
`SymplecticGeometry.endFormENorm_neckExpPullback_le` passes from the disc to the end.

When a one-form `ψ` of the sphere represents the `(0,1)`-form (`TauCeti.SobolevSection.Represents`),
its chart value agrees with the reading of `ψ` almost everywhere on the chart image. The chart
coordinate pushes the measure of the disc forward to at most a multiple of the measure of the
chart image (`MeasureTheory.exists_map_restrict_le_smul_restrict_of_isCompact`), so that agreement
pulls back to almost every point of the disc, and the framed disc form is then `ψ` read in the
frame `Ψ` (`GluingParam.sphereNodeDiscForm_ae_eq_of_represents`).

Following [Pardon2016], §C.4 and §C.6, each old component is measured at its own scale, and the
two sides of a node are read in one frame.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeChartPullbackL`: the
  pull-back of `(0,1)`-forms of the sphere to `Lʳ` of the disc along the chart coordinate.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeDiscForm`: the framed disc
  form of a `(0,1)`-form of the sphere, linear in it.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeEndForm`: the end component,
  a linear map from the codomain of `x.sobolevL` to `endFormSpace F r (1 - 2 / r)`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coeFn_sphereNodeChartPullbackL`: the
  pull-back to the disc is `w ↦ c (φ w) ∘L Dφ(w)` almost everywhere.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeDiscForm_ae_eq`: the framed
  disc form is `w ↦ T w ∘L c (φ w) ∘L Dφ(w)` almost everywhere on the disc.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `sphereNodeDiscForm_ae_eq_of_represents`: if a one-form `ψ` represents `θ`, the framed disc form
  is almost everywhere `ψ` at the point of centred coordinate `w`, composed with the derivative of
  the Möbius transformation of `e` and read in the frame `Ψ`; it does not depend on the chart.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_eLpNorm_sphereNodeDiscForm_le`: the bound of the `Lʳ` norm of the framed disc form on
  the disc by `C ‖θ‖`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_endFormENorm_sphereNodeDiscForm_le`: the bound of the weighted end norm by `C ‖θ‖`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_endFormSeminorm_sphereNodeEndForm_le`:
  the bound `endFormSeminorm r δ (sphereNodeEndForm η) ≤ C ‖η‖`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing MeasureTheory Metric
open StripSobolev (stripMeasure)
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

variable (e : x.domain.Flag × Bool)
  (he : (flagPoint (0 : x.GluingParam).deformDomain.data e).1 ∉ range x.domain.cylinders)
  (i : Fin (𝒜 ⟨_, he⟩).n)
  (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  (r : ℝ≥0∞) [Fact (1 ≤ r)] {ρ₀ : ℝ}

/-! ### The pull-back to the disc -/

/-- **The pull-back of `(0,1)`-forms of a sphere to a disc about a node.** Let the points of centred
coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`. This is the
continuous linear map sending a `(0,1)`-form `θ` of order `0` of the sphere to the class in `Lʳ`
of the closed disc of radius `ρ₀` of `w ↦ c (φ w) ∘L Dφ(w)`, where `c` is the chart value of `θ`
in the chart `i` and `φ` the chart coordinate `sphereNodeChartCoord`
(`coeFn_sphereNodeChartPullbackL`). -/
def sphereNodeChartPullbackL
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0 →L[ℝ]
      Lp (ℂ →L[ℝ] G) r (volume.restrict (closedBall (0 : ℂ) ρ₀)) :=
  (SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i
    (isOpen_sphereNodeChartDomain 𝒜 e he i) (contDiffOn_sphereNodeChartCoord 𝒜 e he i 1)
    (isCompact_closedBall _ _) (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom)
    ((injOn_sphereNodeChartCoord 𝒜 e he i).mono
      (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom))
    (fun _ hw ↦ det_fderiv_sphereNodeChartCoord_ne_zero 𝒜 e he i
      (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom hw))
    (mapsTo_sphereNodeChartCoord_closedBall 𝒜 e he i hdom).image_subset).comp
    (zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0).subtypeL

theorem sphereNodeChartPullbackL_def
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    sphereNodeChartPullbackL 𝒜 e he i r hdom =
      ((SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i
        (isOpen_sphereNodeChartDomain 𝒜 e he i) (contDiffOn_sphereNodeChartCoord 𝒜 e he i 1)
        (isCompact_closedBall _ _) (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom)
        ((injOn_sphereNodeChartCoord 𝒜 e he i).mono
          (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom))
        (fun _ hw ↦ det_fderiv_sphereNodeChartCoord_ne_zero 𝒜 e he i
          (closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom hw))
        (mapsTo_sphereNodeChartCoord_closedBall 𝒜 e he i hdom).image_subset).comp
        (zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0).subtypeL :
          zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0 →L[ℝ]
            Lp (ℂ →L[ℝ] G) r (volume.restrict (closedBall (0 : ℂ) ρ₀))) :=
  (rfl)

variable {𝒜 e he i r}

/-- The pull-back of `θ` to the disc is `w ↦ c (φ w) ∘L Dφ(w)` almost everywhere on the disc, where
`c` is the chart value of `θ` in the chart `i` and `φ` the chart coordinate. -/
theorem coeFn_sphereNodeChartPullbackL
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) :
    sphereNodeChartPullbackL 𝒜 e he i r hdom θ =ᵐ[volume.restrict (closedBall 0 ρ₀)]
      fun w ↦ (𝒜 ⟨_, he⟩).tangentHom.sectionChartData.chartValueL volume r 0 i
        (θ : SobolevSection (𝒜 ⟨_, he⟩).tangentHom volume r 0)
          (sphereNodeChartCoord 𝒜 e he i w) ∘L fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w := by
  rw [sphereNodeChartPullbackL_def]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact SobolevSection.coeFn_chartValueCompFDerivL _ _ _ _ _ _ _ _

/-! ### The framed disc form -/

variable (𝒜 e he i r)

/-- **The framed disc form of a `(0,1)`-form of a sphere at a node.** Let the points of centred
coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`. For `θ` in
`zeroOneSobolevSections (𝒜 a) volume r 0`, this is the linear representative
`MeasureTheory.Lp.linearLift` of its pull-back `sphereNodeChartPullbackL` to the closed disc of
radius `ρ₀`, read in the frame `Ψ` through the change of frame `nodeFrameChange` at each `w`. -/
def sphereNodeDiscForm
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0 →ₗ[ℝ] ℂ → ℂ →L[ℝ] F :=
  (LinearMap.pi fun w ↦
      (ContinuousLinearMap.compL ℝ ℂ G F (nodeFrameChange 𝒜 hr Ψ e he i w)).toLinearMap ∘ₗ
        LinearMap.proj w) ∘ₗ
    Lp.linearLift (E := ℂ →L[ℝ] G) (p := r) (μ := volume.restrict (closedBall (0 : ℂ) ρ₀)) ℝ ∘ₗ
    (sphereNodeChartPullbackL 𝒜 e he i r hdom).toLinearMap

variable {𝒜 e he i hr Ψ r}

theorem sphereNodeDiscForm_apply
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) (w : ℂ) :
    sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ w =
      nodeFrameChange 𝒜 hr Ψ e he i w ∘L
        Lp.linearLift ℝ (sphereNodeChartPullbackL 𝒜 e he i r hdom θ) w :=
  (rfl)

/-- **The framed disc form is the framed pull-back of the chart value**: almost everywhere on the
closed disc of radius `ρ₀`, the framed disc form of `θ` is `w ↦ T w ∘L c (φ w) ∘L Dφ(w)`, where `T`
is the change of frame `nodeFrameChange`, `φ` the chart coordinate `sphereNodeChartCoord` and `c`
the chart value of `θ` in the chart `i`. -/
theorem sphereNodeDiscForm_ae_eq
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) :
    sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ =ᵐ[volume.restrict (closedBall 0 ρ₀)]
      fun w ↦ nodeFrameChange 𝒜 hr Ψ e he i w ∘L
        ((𝒜 ⟨_, he⟩).tangentHom.sectionChartData.chartValueL volume r 0 i
          (θ : SobolevSection (𝒜 ⟨_, he⟩).tangentHom volume r 0)
            (sphereNodeChartCoord 𝒜 e he i w) ∘L fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w) := by
  filter_upwards [Lp.linearLift_ae_eq ℝ (sphereNodeChartPullbackL 𝒜 e he i r hdom θ),
    coeFn_sphereNodeChartPullbackL hdom θ]
    with w h₁ h₂
  rw [sphereNodeDiscForm_apply, h₁, h₂]

/-- **The framed disc form of a represented `(0,1)`-form.** Let the points `p_w` of centred
coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, and let the
one-form `ψ` of the sphere represent `θ` (`TauCeti.SobolevSection.Represents`). Then, almost
everywhere on the closed disc of radius `ρ₀`, the framed disc form of `θ` at `w` is `ψ p_w`
composed with the derivative at `w` of the Möbius transformation
`StableCurve.TreeCurve.centeredMoebius` of `e`, read in `E` by `pullbackFiberEquivModel (f a)` at
`p_w` and then in `F` by the inverse of `Ψ` at the point `GluingParam.centeredIncl` over `w`. So
it does not depend on the chart `i`. -/
theorem sphereNodeDiscForm_ae_eq_of_represents
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0)
    {ψ : ∀ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      ((σ.J ((x.flowLine (x.domain.attachedIndex
        (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint
            (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)).pullbackComplexStructure
              (f ⟨_, he⟩)).Fiber z}
    (hψ : (θ : SobolevSection (𝒜 ⟨_, he⟩).tangentHom volume r 0).Represents ψ) :
    sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ =ᵐ[volume.restrict (closedBall 0 ρ₀)]
      fun w ↦ ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
        ((σ.J ((x.flowLine (x.domain.attachedIndex (flagPoint
          (0 : x.GluingParam).deformDomain.data e).1)).curve (OnePoint.cylinderCoord
            (x.domain.attachmentPoint (flagPoint (0 : x.GluingParam).deformDomain.data e).1)).1)
              ).pullbackFiberEquivModel (f ⟨_, he⟩)
                ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 : _ →L[ℝ] E) ∘L
          ψ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∘L
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
              (fun w : ℂ ↦ (0 : x.GluingParam).deformDomain.centeredMoebius e • (w : OnePoint ℂ))
              w := by
  have hK := closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom
  obtain ⟨C, -, hle⟩ := exists_map_restrict_le_smul_restrict_of_isCompact volume
    (isOpen_sphereNodeChartDomain 𝒜 e he i) (contDiffOn_sphereNodeChartCoord 𝒜 e he i 1)
    (isCompact_closedBall (0 : ℂ) ρ₀) hK ((injOn_sphereNodeChartCoord 𝒜 e he i).mono hK)
    (fun _ hw ↦ det_fderiv_sphereNodeChartCoord_ne_zero 𝒜 e he i (hK hw))
    (mapsTo_sphereNodeChartCoord_closedBall 𝒜 e he i hdom).image_subset
  -- The representing identity holds almost everywhere on the chart image. The push-forward of
  -- the measure of the disc by the chart coordinate is at most a multiple of the measure of the
  -- chart image, so the identity holds at `φ w` for almost every `w` of the disc.
  have hψi := hψ i
  rw [FiniteBundleAtlas.image_tangentHom] at hψi
  have hψ' := ae_comp_of_map_absolutelyContinuous
    (((contDiffOn_sphereNodeChartCoord 𝒜 e he i 1).continuousOn.mono hK).aemeasurable
      measurableSet_closedBall) (Measure.absolutelyContinuous_of_le_smul hle) hψi
  filter_upwards [sphereNodeDiscForm_ae_eq (hr := hr) (Ψ := Ψ) hdom θ, hψ',
    ae_restrict_mem measurableSet_closedBall] with w h₁ h₂ hw
  rw [h₁, h₂]
  -- The goal is the statement of this lemma up to unfolding of implicit arguments, which the
  -- closing `rfl` of `rw` does not do.
  exact nodeFrameChange_comp_coord_tangentHom_comp_fderiv 𝒜 hr Ψ e he i (hdom w hw) ψ

/-! ### The end component and its bound -/

/-- If the change of frame `nodeFrameChange` is continuous on the closed disc of radius `ρ₀`, the
framed disc form of `θ` is almost everywhere strongly measurable on that disc. -/
theorem aestronglyMeasurable_sphereNodeDiscForm
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀))
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) :
    AEStronglyMeasurable (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ)
      (volume.restrict (closedBall 0 ρ₀)) := by
  rw [show sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ = fun w ↦ nodeFrameChange 𝒜 hr Ψ e he i w ∘L
      Lp.linearLift ℝ (sphereNodeChartPullbackL 𝒜 e he i r hdom θ) w from
    funext (sphereNodeDiscForm_apply hdom θ)]
  exact (ContinuousLinearMap.compL ℝ ℂ G F).aestronglyMeasurable_comp₂
    (hT.aestronglyMeasurable measurableSet_closedBall) (Lp.aestronglyMeasurable_linearLift ℝ _)

/-- **The `Lʳ` norm of the framed disc form is bounded.** Let the points of centred coordinate
`w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, and let the change of
frame `nodeFrameChange` be continuous on the closed disc of radius `ρ₀`. Then there is a constant
`C ≥ 0` such that for every `(0,1)`-form `θ` of the sphere, the `Lʳ` norm on that disc of the
framed disc form of `θ` is at most `C ‖θ‖`. -/
theorem exists_eLpNorm_sphereNodeDiscForm_le
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0,
      eLpNorm (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ) r
        (volume.restrict (closedBall 0 ρ₀)) ≤ ENNReal.ofReal (C * ‖θ‖) := by
  obtain ⟨CT, hCT⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn hT
  set P := sphereNodeChartPullbackL 𝒜 e he i r hdom
  refine ⟨max CT 0 * ‖P‖, by positivity, fun θ ↦ ?_⟩
  -- The change of frame multiplies the `Lʳ` norm on the disc by at most its supremum.
  have h₁ : eLpNorm (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ) r
      (volume.restrict (closedBall 0 ρ₀)) ≤
        ENNReal.ofReal (max CT 0) *
          eLpNorm (Lp.linearLift ℝ (P θ)) r (volume.restrict (closedBall 0 ρ₀)) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_sphereNodeDiscForm hdom hT θ)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun w hw ↦ ?_) r
    rw [sphereNodeDiscForm_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hCT w hw).trans (le_max_left _ _)) (norm_nonneg _))
  have h₂ : eLpNorm (Lp.linearLift ℝ (P θ)) r (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal (‖P‖ * ‖θ‖) := by
    rw [Lp.eLpNorm_linearLift, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (P.le_opNorm θ)
  refine h₁.trans ((mul_le_mul_right h₂ _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]

/-- **The weighted end norm of the pulled-back framed disc form is bounded.** Let the points of
centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, let
`0 < ρ₀` and `r ≠ ∞`, and let the change of frame `nodeFrameChange` be continuous on the closed
disc of radius `ρ₀`. Then there is a constant `C ≥ 0` such that for every `(0,1)`-form `θ` of the
sphere, the weighted end norm `endFormENorm r (1 - 2 / r)` of the pull-back
`neckExpPullback F ρ₀ ζ` along the neck coordinates of the framed disc form `ζ` of `θ` is at most
`C ‖θ‖`. -/
theorem exists_endFormENorm_sphereNodeDiscForm_le (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0,
      endFormENorm r (1 - 2 / r.toReal)
        (neckExpPullback F ρ₀ (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom θ)) ≤
          ENNReal.ofReal (C * ‖θ‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sphereNodeDiscForm_le (r := r) hdom hT
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  refine ⟨ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹ * C, by positivity, fun θ ↦ ?_⟩
  refine (endFormENorm_neckExpPullback_le hρ₀ hr0 hrtop
    (aestronglyMeasurable_sphereNodeDiscForm hdom hT θ)).trans ?_
  rw [mul_assoc (ρ₀ / _), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (hC θ) _

/-- **The end component at the sphere side of a bubble node**, at the gluing parameter `0`: under
the hypotheses of `exists_endFormENorm_sphereNodeDiscForm_le`, the linear map from the codomain
`SobolevFormProduct F 𝒜 r` of `x.sobolevL Φ 𝒜 κ r` to `endFormSpace F r (1 - 2 / r)` sending `η`
to the pull-back `neckExpPullback F ρ₀ ζ` along the neck coordinates of the framed disc form `ζ`
of the `(0,1)`-form `η.2 a` of the sphere `a`. -/
def sphereNodeEndForm (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    SobolevFormProduct F 𝒜 r →ₗ[ℝ] endFormSpace F r (1 - 2 / r.toReal) where
  toFun η := ⟨neckExpPullback F ρ₀ (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom (η.2 ⟨_, he⟩)),
    neckExpPullback_mem_endFormSpace hρ₀ hrtop (aestronglyMeasurable_sphereNodeDiscForm hdom hT _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((exists_eLpNorm_sphereNodeDiscForm_le (r := r) hdom hT).choose_spec.2 _))⟩
  map_add' η η' := Subtype.ext <| by
    simp only [SobolevFormProduct.snd_add, SphereFormProduct.add_apply, map_add,
      Submodule.coe_add]
  map_smul' c η := Subtype.ext <| by
    simp only [SobolevFormProduct.snd_smul, SphereFormProduct.smul_apply, map_smul,
      Submodule.coe_smul, RingHom.id_apply]

/-- The end component of `η` is the pull-back along the neck coordinates of the framed disc form
of `η.2 a`. -/
theorem coe_sphereNodeEndForm_apply (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀))
    (η : SobolevFormProduct F 𝒜 r) :
    (sphereNodeEndForm hρ₀ hrtop hdom hT η : ℝ × ℝ → ℝ × ℝ →L[ℝ] F) =
      neckExpPullback F ρ₀ (sphereNodeDiscForm 𝒜 e he i hr Ψ r hdom (η.2 ⟨_, he⟩)) :=
  (rfl)

/-- **The bound of the end component at the sphere side of a bubble node**: there is a constant
`C`, depending only on `x`, `𝒜`, the chart `i`, the frame `Ψ`, `r` and `ρ₀`, such that for every
`η` in the codomain `SobolevFormProduct F 𝒜 r` of `x.sobolevL Φ 𝒜 κ r`, the weighted end
seminorm `endFormSeminorm r (1 - 2 / r)` of `sphereNodeEndForm η` is at most `C ‖η‖`. -/
theorem exists_endFormSeminorm_sphereNodeEndForm_le (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ∃ C : ℝ, ∀ η : SobolevFormProduct F 𝒜 r,
      endFormSeminorm r (1 - 2 / r.toReal) (sphereNodeEndForm hρ₀ hrtop hdom hT η) ≤
        C * ‖η‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_endFormENorm_sphereNodeDiscForm_le hρ₀ hrtop hdom hT
  refine ⟨C, fun η ↦ ?_⟩
  rw [endFormSeminorm_apply, coe_sphereNodeEndForm_apply]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hC _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (η.norm_snd_apply_le _) hC0)))

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
