/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEndForm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ChartOneForm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereNodeFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import SymplecticGeometry.MeasureTheory.Function.LpSpace.LinearRepresentative

/-!
# The end component at the sphere side of a bubble node, at the gluing parameter `0`

Let `x` be a thickened trajectory, with bundle atlases `𝒜 a` on its spheres, and let `e` be a
branch whose source is a sphere `a`. An element `η` of the codomain of the weighted realization
`x.sobolevL Φ 𝒜 κ r` has a `(0,1)`-form `η.2 a` on `a`, in
`TauCeti.zeroOneSobolevSections (𝒜 a) volume r 0`. This file turns it into a one-form on the end
`[0, ∞) × [0, 1]`, measured by the weighted end norm `SymplecticGeometry.endFormENorm r δ` with
`δ = 1 - 2 / r`, linearly in `η`, and bounds it by the norm of `η.2 a`.

Fix a radius `ρ₀ > 0` and a chart `i` of `𝒜 a` whose domain contains the points of centred
coordinate `w` of `e` (`StableCurve.TreeCurve.centeredPoint`) for `‖w‖ ≤ ρ₀`. The construction
has three steps.

* The chart coordinate of the point of centred coordinate `w` is
  `GluingParam.sphereNodeChartCoord`. Under the hypothesis on the chart, it is injective on the
  closed disc and sends it into the image of the chart. Its smoothness near the disc and the
  invertibility of its derivative there are hypotheses.
* The chart value of `η.2 a` is pulled back along the chart coordinate to an `Lʳ` one-form on the
  disc (`TauCeti.SobolevSection.chartValueCompFDerivL`), a representative of it is chosen linearly
  (`MeasureTheory.Lp.exists_linearMap_ae_eq_coeFn`), and its values are read in the frame `Ψ` of
  the node through the change of frame `GluingParam.nodeFrameChange` of
  `Gluing/SphereNodeFrame.lean`. This is the framed disc form `GluingParam.sphereNodeDiscForm`.
* The framed disc form is pulled back along the neck coordinates `Complex.neckExp ρ₀`, giving
  `q ↦ ζ (neckExp ρ₀ q) ∘L D neckExp ρ₀ q`; this is `GluingParam.sphereNodeEndForm`.

The bound follows the three steps: the pull-back to the disc is a continuous linear map; the
change of frame is continuous on the compact disc, so it multiplies the `Lʳ` norm there by at
most its supremum; and `SymplecticGeometry.endFormENorm_comp_fderiv_neckExp_le` passes from the
disc to the end. The bound is stated through the norm of the component `η.2 a`, which is at most
that of `η`.

Following [Pardon2016], §C.4 and §C.6, each old component is measured at its own scale, and the
two sides of a node are read in one frame.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeChartCoord`: the chart
  coordinate of the point of centred coordinate `w` of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeDiscForm`: the framed disc
  form of a `(0,1)`-form of the sphere, linear in it.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeEndForm`: the end component,
  a linear map from the codomain of `x.sobolevL` to `endFormSpace F r (1 - 2 / r)`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeDiscForm_ae_eq`: the framed
  disc form is `w ↦ T w ∘L c (φ w) ∘L Dφ(w)` almost everywhere on the disc.
* `TauCeti.SobolevSection.exists_eLpNorm_chartValueCompFDerivL_le_norm_zeroOne`: the bound of
  the pull-back to the disc by the norm of `zeroOneSobolevSections`. It is stated for any atlas
  over `OnePoint ℂ`, where the norm of the Sobolev space is found quickly; with the atlas of a
  sphere of `x`, the search for that norm does not end within the default limits.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_endFormENorm_sphereNodeDiscForm_le`: the bound of the weighted end norm.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_endFormSeminorm_sphereNodeEndForm_le`:
  the bound `endFormSeminorm r δ (sphereNodeEndForm η) ≤ C ‖η.2 a‖`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing MeasureTheory Metric
open StripSobolev (stripMeasure)
open scoped ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace TauCeti

namespace SobolevSection

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : OnePoint ℂ → Type*} [TopologicalSpace (Bundle.TotalSpace G W)] [∀ z, AddCommGroup (W z)]
  [∀ z, Module ℂ (W z)] [∀ z, TopologicalSpace (W z)] [∀ z, IsTopologicalAddGroup (W z)]
  [∀ z, ContinuousSMul ℂ (W z)] [FiberBundle G W] [VectorBundle ℂ G W]
  {B : FiniteBundleAtlas ℂ (OnePoint ℂ) G W} {q : ℝ≥0∞} [Fact (1 ≤ q)] {j : Fin B.n}
  {ψ : ℂ → ℂ} {U L : Set ℂ}

/-- **The `Lᵖ` bound for `(0,1)`-forms.** For a `(0,1)`-form `θ` of order `0` of a finite bundle
atlas over `OnePoint ℂ`, the `Lᵖ(L)` seminorm of the pull-back `chartValueCompFDerivL` of `θ`
through chart `j` is at most `C ‖θ‖`, measured with the norm of `zeroOneSobolevSections`, where
the constant `C` is the same for all `θ`. -/
theorem exists_eLpNorm_chartValueCompFDerivL_le_norm_zeroOne (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) (hL : IsCompact L) (hLU : L ⊆ U) (hinj : InjOn ψ L)
    (hdet : ∀ x ∈ L, (fderiv ℝ ψ x).det ≠ 0) (hψL : ψ '' L ⊆ B.image j) :
    ∃ C : ℝ, ∀ θ : zeroOneSobolevSections B volume q 0,
      eLpNorm (chartValueCompFDerivL B volume q 0 j hU hψ hL hLU hinj hdet hψL θ) q
        (volume.restrict L) ≤ ENNReal.ofReal (C * ‖θ‖) :=
  ⟨_, fun θ ↦ by
    rw [← Submodule.norm_coe, eLpNorm_congr_ae (coeFn_chartValueCompFDerivL hU hψ hL hLU hinj hdet
      hψL (θ : SobolevSection B.tangentHom volume q 0))]
    exact eLpNorm_chartValue_comp_fderiv_le hU hψ hL hLU hinj hdet hψL _⟩

end SobolevSection

end TauCeti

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

/-! ### The chart coordinate of the centred coordinate -/

/-- **The chart coordinate at a sphere side of a node**: for a branch `e` whose source `a` is a
sphere and a chart `i` of `𝒜 a`, the coordinate in the chart `i` of the point of centred
coordinate `w` of `e`. -/
def sphereNodeChartCoord (w : ℂ) : ℂ :=
  (𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2

theorem sphereNodeChartCoord_def (w : ℂ) :
    sphereNodeChartCoord 𝒜 e he i w =
      (𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 :=
  (rfl)

variable {𝒜 e he i}

/-- The chart coordinate is injective on a set of centred coordinates whose points lie in the
domain of the chart. -/
theorem injOn_sphereNodeChartCoord {s : Set ℂ}
    (hdom : ∀ w ∈ s, ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    InjOn (sphereNodeChartCoord 𝒜 e he i) s := fun w hw w' hw' hww' ↦
  (0 : x.GluingParam).deformDomain.centeredPoint_injective e <|
    Sigma.ext (((0 : x.GluingParam).deformDomain.fst_centeredPoint e w).trans
      ((0 : x.GluingParam).deformDomain.fst_centeredPoint e w').symm) <| heq_of_eq <|
    ((𝒜 ⟨_, he⟩).chart i).injOn ((𝒜 ⟨_, he⟩).dom_subset_chart_source i (hdom w hw))
      ((𝒜 ⟨_, he⟩).dom_subset_chart_source i (hdom w' hw')) hww'

/-- The chart coordinate sends a set of centred coordinates whose points lie in the domain of the
chart into the image of the chart. -/
theorem image_sphereNodeChartCoord_subset {s : Set ℂ}
    (hdom : ∀ w ∈ s, ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    sphereNodeChartCoord 𝒜 e he i '' s ⊆ (𝒜 ⟨_, he⟩).image i := by
  rintro _ ⟨w, hw, rfl⟩
  exact (𝒜 ⟨_, he⟩).mem_image.2 ⟨_, hdom w hw, rfl⟩

/-! ### The framed disc form -/

variable (𝒜 e he i)
variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  (r : ℝ≥0∞) [Fact (1 ≤ r)] {ρ₀ : ℝ} {Ω : Set ℂ}

/-- **The framed disc form of a `(0,1)`-form of a sphere at a node.** Let the points of centred
coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, and let the
chart coordinate `φ = sphereNodeChartCoord` be `C¹` on an open set `Ω` containing the closed disc,
with invertible derivative on the disc. For `θ` in `zeroOneSobolevSections (𝒜 a) volume r 0`, with
chart value `c` in the chart `i`, this is a representative of the class in `Lʳ` of the disc of
`w ↦ c (φ w) ∘L Dφ(w)`, chosen linearly in `θ`, read in the frame `Ψ` through the change of frame
`nodeFrameChange` at `w`. -/
def sphereNodeDiscForm (hΩ : IsOpen Ω) (hKΩ : closedBall 0 ρ₀ ⊆ Ω)
    (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0 →ₗ[ℝ] ℂ → ℂ →L[ℝ] F :=
  (LinearMap.pi fun w ↦
      (ContinuousLinearMap.compL ℝ ℂ G F (nodeFrameChange 𝒜 hr Ψ e he i w)).toLinearMap ∘ₗ
        LinearMap.proj w) ∘ₗ
    (Lp.exists_linearMap_ae_eq_coeFn ℝ (ℂ →L[ℝ] G) r (volume.restrict (closedBall 0 ρ₀))).choose ∘ₗ
    ((SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i hΩ hφ (isCompact_closedBall _ _)
      hKΩ (injOn_sphereNodeChartCoord hdom) hdet (image_sphereNodeChartCoord_subset hdom)).comp
      (zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0).subtypeL).toLinearMap

variable {𝒜 e he i hr Ψ r}

theorem sphereNodeDiscForm_apply (hΩ : IsOpen Ω) (hKΩ : closedBall 0 ρ₀ ⊆ Ω)
    (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) (w : ℂ) :
    sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom θ w =
      nodeFrameChange 𝒜 hr Ψ e he i w ∘L
        (Lp.exists_linearMap_ae_eq_coeFn ℝ (ℂ →L[ℝ] G) r
          (volume.restrict (closedBall 0 ρ₀))).choose
          (SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i hΩ hφ
            (isCompact_closedBall _ _) hKΩ (injOn_sphereNodeChartCoord hdom) hdet
            (image_sphereNodeChartCoord_subset hdom) θ) w :=
  (rfl)


/-- **The framed disc form is the framed pull-back of the chart value**: almost everywhere on the
closed disc of radius `ρ₀`, the framed disc form of `θ` is `w ↦ T w ∘L c (φ w) ∘L Dφ(w)`, where `T`
is the change of frame `nodeFrameChange`, `φ` the chart coordinate `sphereNodeChartCoord` and `c`
the chart value of `θ` in the chart `i`. -/
theorem sphereNodeDiscForm_ae_eq (hΩ : IsOpen Ω) (hKΩ : closedBall 0 ρ₀ ⊆ Ω)
    (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (θ : zeroOneSobolevSections (𝒜 ⟨_, he⟩) volume r 0) :
    sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom θ =ᵐ[volume.restrict (closedBall 0 ρ₀)]
      fun w ↦ nodeFrameChange 𝒜 hr Ψ e he i w ∘L
        ((𝒜 ⟨_, he⟩).tangentHom.sectionChartData.chartValueL volume r 0 i
          (θ : SobolevSection (𝒜 ⟨_, he⟩).tangentHom volume r 0)
            (sphereNodeChartCoord 𝒜 e he i w) ∘L fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w) := by
  filter_upwards [(Lp.exists_linearMap_ae_eq_coeFn ℝ (ℂ →L[ℝ] G) r
      (volume.restrict (closedBall 0 ρ₀))).choose_spec
      (SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i hΩ hφ
        (isCompact_closedBall _ _) hKΩ (injOn_sphereNodeChartCoord hdom) hdet
        (image_sphereNodeChartCoord_subset hdom) θ),
    SobolevSection.coeFn_chartValueCompFDerivL hΩ hφ (isCompact_closedBall _ _) hKΩ
      (injOn_sphereNodeChartCoord hdom) hdet (image_sphereNodeChartCoord_subset hdom)
      (θ : SobolevSection (𝒜 ⟨_, he⟩).tangentHom volume r 0)] with w h₁ h₂
  rw [sphereNodeDiscForm_apply, h₁, h₂]

/-! ### The end component and its bound -/

/-- **The weighted end norm of the pulled-back framed disc form is bounded.** Under the
hypotheses of `sphereNodeDiscForm`, for `0 < ρ₀`, `r ≠ ∞`, and a change of frame
`nodeFrameChange` that is continuous on the closed disc of radius `ρ₀`, there is a constant
`C ≥ 0` such that for every `η` in the codomain of `x.sobolevL`, the weighted end norm
`endFormENorm r (1 - 2 / r)` of the
pull-back `q ↦ ζ (neckExp ρ₀ q) ∘L D neckExp ρ₀ q` of the framed disc form `ζ` of `η.2 a` is at most
`C ‖η.2 a‖`. -/
theorem exists_endFormENorm_sphereNodeDiscForm_le (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hΩ : IsOpen Ω) (hKΩ : closedBall 0 ρ₀ ⊆ Ω)
    (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0),
      endFormENorm r (1 - 2 / r.toReal) (fun q ↦
        sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩)
          (Complex.neckExp ρ₀ q) ∘L
          fderiv ℝ (Complex.neckExp ρ₀) q) ≤ ENNReal.ofReal (C * ‖η.2 ⟨_, he⟩‖) := by
  obtain ⟨CT, hCT⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn hT
  let P := SobolevSection.chartValueCompFDerivL (𝒜 ⟨_, he⟩) volume r 0 i hΩ hφ
    (isCompact_closedBall _ _) hKΩ (injOn_sphereNodeChartCoord hdom) hdet
    (image_sphereNodeChartCoord_subset hdom)
  let L := (Lp.exists_linearMap_ae_eq_coeFn ℝ (ℂ →L[ℝ] G) r
    (volume.restrict (closedBall (0 : ℂ) ρ₀))).choose
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  obtain ⟨CP, hCP⟩ := SobolevSection.exists_eLpNorm_chartValueCompFDerivL_le_norm_zeroOne
    (B := 𝒜 ⟨_, he⟩) (q := r) (j := i) hΩ hφ (isCompact_closedBall _ _) hKΩ
    (injOn_sphereNodeChartCoord hdom) hdet (image_sphereNodeChartCoord_subset hdom)
  refine ⟨ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹ * (max CT 0 * max CP 0), by positivity,
    fun η ↦ ?_⟩
  have hL := (Lp.exists_linearMap_ae_eq_coeFn ℝ (ℂ →L[ℝ] G) r
    (volume.restrict (closedBall (0 : ℂ) ρ₀))).choose_spec (P (η.2 ⟨_, he⟩))
  have hζ : sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩) =
      fun w ↦ nodeFrameChange 𝒜 hr Ψ e he i w ∘L L (P (η.2 ⟨_, he⟩)) w :=
    funext fun w ↦ sphereNodeDiscForm_apply hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩) w
  -- The framed disc form is almost everywhere strongly measurable on the disc.
  have hm : AEStronglyMeasurable
      (sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩))
      (volume.restrict (closedBall 0 ρ₀)) := by
    rw [hζ]
    exact (ContinuousLinearMap.compL ℝ ℂ G F).aestronglyMeasurable_comp₂
      (hT.aestronglyMeasurable measurableSet_closedBall)
      ((Lp.aestronglyMeasurable _).congr hL.symm)
  -- The change of frame multiplies the `Lʳ` norm on the disc by at most its supremum.
  have h₁ : eLpNorm (sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩)) r
      (volume.restrict (closedBall 0 ρ₀)) ≤
        ENNReal.ofReal (max CT 0) *
          eLpNorm (L (P (η.2 ⟨_, he⟩))) r (volume.restrict (closedBall 0 ρ₀)) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
      (ae_restrict_of_forall_mem measurableSet_closedBall fun w hw ↦ ?_) r
    rw [sphereNodeDiscForm_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hCT w hw).trans (le_max_left _ _)) (norm_nonneg _))
  have h₂ : eLpNorm (L (P (η.2 ⟨_, he⟩))) r (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal (max CP 0 * ‖η.2 ⟨_, he⟩‖) := by
    rw [eLpNorm_congr_ae hL]
    exact (hCP (η.2 ⟨_, he⟩)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  refine (endFormENorm_comp_fderiv_neckExp_le hρ₀ hr0 hrtop hm).trans ?_
  calc _ ≤ ENNReal.ofReal (ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹) *
        (ENNReal.ofReal (max CT 0) * ENNReal.ofReal (max CP 0 * ‖η.2 ⟨_, he⟩‖)) := by
        gcongr
        exact h₁.trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- **The end component at the sphere side of a bubble node**, at the gluing parameter `0`: under
the hypotheses of `exists_endFormENorm_sphereNodeDiscForm_le`, the linear map from the codomain of
`x.sobolevL Φ 𝒜 κ r` to `endFormSpace F r (1 - 2 / r)` sending `η` to the pull-back
`q ↦ ζ (neckExp ρ₀ q) ∘L D neckExp ρ₀ q` of the framed disc form `ζ` of the `(0,1)`-form `η.2 a`
of the sphere `a`. -/
def sphereNodeEndForm (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞)) (hΩ : IsOpen Ω)
    (hKΩ : closedBall 0 ρ₀ ⊆ Ω) (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ((∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) →ₗ[ℝ]
      endFormSpace F r (1 - 2 / r.toReal) where
  toFun η := ⟨fun q ↦ sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩)
      (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q,
    mem_endFormSpace_iff.2 <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (exists_endFormENorm_sphereNodeDiscForm_le hρ₀ hrtop hΩ hKΩ hφ hdet hdom hT).choose_spec.2
        η⟩
  map_add' η η' := Subtype.ext <| funext fun q ↦ by
    simp only [Prod.snd_add, Pi.add_apply, map_add, ContinuousLinearMap.add_comp,
      Submodule.coe_add]
  map_smul' c η := Subtype.ext <| funext fun q ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, map_smul, ContinuousLinearMap.smul_comp,
      Submodule.coe_smul, RingHom.id_apply]

/-- The end component of `η` is the pull-back along the neck coordinates of the framed disc form
of `η.2 a`. -/
theorem coe_sphereNodeEndForm_apply (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞)) (hΩ : IsOpen Ω)
    (hKΩ : closedBall 0 ρ₀ ⊆ Ω) (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀))
    (η : (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) :
    (sphereNodeEndForm hρ₀ hrtop hΩ hKΩ hφ hdet hdom hT η : ℝ × ℝ → ℝ × ℝ →L[ℝ] F) =
      fun q ↦ sphereNodeDiscForm 𝒜 e he i hr Ψ r hΩ hKΩ hφ hdet hdom (η.2 ⟨_, he⟩)
        (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q :=
  (rfl)

/-- **The bound of the end component at the sphere side of a bubble node**: there is a constant
`C`, depending only on `x`, `𝒜`, the chart `i`, the frame `Ψ`, `r` and `ρ₀`, such that for every
`η` in the codomain of `x.sobolevL Φ 𝒜 κ r`, the weighted end seminorm
`endFormSeminorm r (1 - 2 / r)` of `sphereNodeEndForm η` is at most `C ‖η.2 a‖`. -/
theorem exists_endFormSeminorm_sphereNodeEndForm_le (hρ₀ : 0 < ρ₀) (hrtop : r ≠ (∞ : ℝ≥0∞))
    (hΩ : IsOpen Ω) (hKΩ : closedBall 0 ρ₀ ⊆ Ω)
    (hφ : ContDiffOn ℝ 1 (sphereNodeChartCoord 𝒜 e he i) Ω)
    (hdet : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ (sphereNodeChartCoord 𝒜 e he i) w).det ≠ 0)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (hT : ContinuousOn (nodeFrameChange 𝒜 hr Ψ e he i) (closedBall 0 ρ₀)) :
    ∃ C : ℝ, ∀ η : (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0),
      endFormSeminorm r (1 - 2 / r.toReal)
          (sphereNodeEndForm hρ₀ hrtop hΩ hKΩ hφ hdet hdom hT η) ≤ C * ‖η.2 ⟨_, he⟩‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_endFormENorm_sphereNodeDiscForm_le hρ₀ hrtop hΩ hKΩ hφ hdet hdom hT
  refine ⟨C, fun η ↦ ?_⟩
  rw [endFormSeminorm_apply, coe_sphereNodeEndForm_apply]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hC η)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
