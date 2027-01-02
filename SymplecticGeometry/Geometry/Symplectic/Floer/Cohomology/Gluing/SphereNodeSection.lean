/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNodeSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereNodeReading
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A sphere component read in the centred coordinate of a node, and its anchored end bound

Let `x` be a thickened trajectory, `Ψ` a frame of the glued domain of the gluing parameter `0`,
and `e` a branch of `x.domain`. For an element `u` of the product of the weighted spaces, this file
reads the value `sobolevEvalL Φ 𝒜 κ r p_w u` of `u` at the point `p_w` of centred coordinate `w`
of `e` in the frame `Ψ` at the image of `p_w` in the glued domain under
`TrajectoryDomain.glueIncl` (`GluingParam.sphereNodeSection`). This is linear in `u` and needs no
chart.

The reading agrees on the end `s ≥ 0`, in the coordinates `w = ρ₀ e^{-s - 2π i t}`, with the
framed read-back `GluingParam.neckFrameSection` of any function `ξ` on the glued domain whose
value at the image of each `p_w`, `0 < ‖w‖ ≤ ρ₀`, is the value of `u` at `p_w`
(`GluingParam.neckFrameSection_eq_sphereNodeSection_comp_neckExp`,
`GluingParam.neckFrameSection_ae_eq_sphereNodeSection_comp_neckExp`), the form in which
`Gluing/ZeroRepresentative.lean` takes its hypothesis on `ξ`. Its value at `w = 0` is the value of
`u` at the flag point of `e`, read in `Ψ` at the node point `GluingParam.endNode`
(`GluingParam.sphereNodeSection_zero`).

When the source of `e` is a sphere `a` and `p_w` lies in the domain of a chart `i` of `𝒜 a`, the
reading is
`GluingParam.sphereNodeFrameReading` (`GluingParam.sphereNodeSection_eq_sphereNodeFrameReading`).
So, when the points of centred coordinate in the closed disc lie in the domain of the chart and
`Ψ`, read through a trivialization of `TM`, is `C¹` near the disc, the bounds of
`GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeFrameReading` pass to it
(`GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeSection`). With
`SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn`, the anchored end norm,
with weight `e^{(1 - 2/r) s}` and anchor the value at the node, of the reading on the end is at most
`C ‖u‖` for `2 < r < ∞` (`GluingParam.exists_anchoredEndENorm_sphereNodeSection_le`); the reading
on the end is continuous there and differentiable almost everywhere
(`GluingParam.continuousOn_sphereNodeSection_comp_neckExp`,
`GluingParam.ae_differentiableAt_sphereNodeSection_comp_neckExp`). Outside the end it need not be
continuous, since the hypotheses concern only a neighbourhood of the disc. Read in the neck
coordinates clamped to `s ≥ 0`, `(s, t) ↦ Complex.neckExp ρ₀ (max s 0, t)`, which changes nothing
on the end, it is continuous everywhere, and with the anchor at the node it lies in
`SymplecticGeometry.anchoredEndSpace`
(`GluingParam.mem_anchoredEndSpace_sphereNodeSection_comp_neckExp_max`). This is the sphere side
of a bubble node, as `Gluing/CylinderNodeSection.lean` gives the cylinder side.

Following [Pardon2016], §C.4 and §C.6, the norm of the glued domain near a node measures each side
of the node on its end, in one frame for both sides, with an anchor at the node.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeSection`: the value of `u`
  at the point of centred coordinate `w` of `e`, read in the frame `Ψ`, linear in `u`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `neckFrameSection_ae_eq_sphereNodeSection_comp_neckExp`: agreement with the framed read-back on
  the end.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeSection_zero`: the value at
  the node.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_anchoredEndENorm_sphereNodeSection_le`: the anchored end bound by `C ‖u‖`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `mem_anchoredEndSpace_sphereNodeSection_comp_neckExp_max`: the clamped reading, with its anchor,
  in the anchored end space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing MeasureTheory Metric
open scoped ENNReal NNReal Manifold TauCeti.ComplexManifold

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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (2 < r)]

namespace GluingParam

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  (e : x.domain.Flag × Bool)

/-- **A sphere component read in the centred coordinate of a node.** For `u` in the product of
the weighted spaces, the function of the centred coordinate `w` of the branch `e` whose value at
`w` is `(Ψ z)⁻¹` of the value `sobolevEvalL Φ 𝒜 κ r p u` of `u` at the point `p` of centred
coordinate `w` of `e`, where `z` is the image of `p` under `TrajectoryDomain.glueIncl` in
the glued domain of the gluing parameter `0`. It is linear in `u`. -/
def sphereNodeSection : SobolevProduct F 𝒜 r →ₗ[ℝ] ℂ → F :=
  LinearMap.pi fun w ↦
    (((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
      sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) :
        SobolevProduct F 𝒜 r →ₗ[ℝ] F)

@[simp]
theorem sphereNodeSection_apply (u : SobolevProduct F 𝒜 r) (w : ℂ) :
    sphereNodeSection 𝒜 Φ κ r hr Ψ e u w =
      (Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm
        (sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) u) :=
  (rfl)

/-- **The value at the node.** At `w = 0`, the reading of `u` is the value of `u` at the flag
point of `e`, read in the frame `Ψ` at the node point `GluingParam.endNode` of the side of `e`. -/
theorem sphereNodeSection_zero (u : SobolevProduct F 𝒜 r) :
    sphereNodeSection 𝒜 Φ κ r hr Ψ e u 0 =
      (Ψ ((0 : x.GluingParam).endNode hr e)).symm
        (sobolevEvalL Φ 𝒜 κ r (flagPoint (0 : x.GluingParam).deformDomain.data e) u) := by
  rw [sphereNodeSection_apply, endNode_def]
  -- `rw` cannot put the flag point in place of the centred point under `glueIncl`, whose node
  -- parameter is stated for `x.domain`; `congrArg` with the explicit function does.
  exact congrArg (fun z ↦ (Ψ (TrajectoryDomain.glueIncl hr
      (0 : x.GluingParam).glueBreakParam_nonneg z)).symm (sobolevEvalL Φ 𝒜 κ r z u))
    ((0 : x.GluingParam).deformDomain.centeredPoint_zero e)

variable (he : (flagPoint (0 : x.GluingParam).deformDomain.data e).1 ∉ range x.domain.cylinders)
  (i : Fin (𝒜 ⟨_, he⟩).n)

/-- Where the point of centred coordinate `w` of `e` lies in the domain of the chart `i` of
`𝒜 a`, the reading of `u` is `sphereNodeFrameReading`: the chart reading of the sphere component
`u.2.1 a`, moved to the frame `Ψ`. -/
theorem sphereNodeSection_eq_sphereNodeFrameReading (u : SobolevProduct F 𝒜 r) {w : ℂ}
    (hw : ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    sphereNodeSection 𝒜 Φ κ r hr Ψ e u w = sphereNodeFrameReading 𝒜 r hr Ψ e he i u w := by
  rw [sphereNodeSection_apply]
  exact symm_sobolevEvalL_centeredPoint_eq_sphereNodeFrameReading 𝒜 r hr Ψ e he i Φ κ u hw

/-- **The reading agrees with the framed read-back on the end.** Let `ρ₀ > 0` and let `ξ` be a
function on the glued domain of the gluing parameter `0` whose value at the image of each point
`p_w` of centred coordinate `w ≠ 0` of `e`, `‖w‖ ≤ ρ₀`, is the value
`sobolevEvalL Φ 𝒜 κ r p_w u` of `u` there. Then at each point `(s, t)` with `s ≥ 0`, the framed
read-back `neckFrameSection` of `ξ` is the reading of `u` at `w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckFrameSection_eq_sphereNodeSection_comp_neckExp {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {u : SobolevProduct F 𝒜 r}
    {ξ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}
    (hξ : ∀ w ∈ closedBall (0 : ℂ) ρ₀, w ≠ 0 →
      ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w)) =
        sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) u)
    {st : ℝ × ℝ} (hst : 0 ≤ st.1) :
    (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ξ st =
      (sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀) st := by
  have hw : Complex.neckExp ρ₀ st ≠ 0 := by
    rw [← norm_pos_iff, Complex.norm_neckExp, abs_of_pos hρ₀]
    exact mul_pos hρ₀ (Real.exp_pos _)
  -- The side map at `(s, t)` is the image of the point of centred coordinate
  -- `ρ₀ e^{-s - 2π i t}`, which lies on the source of `e`.
  have hz : (0 : x.GluingParam).neckSide hr ρ₀ e st.1 st.2 =
      TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ((0 : x.GluingParam).deformDomain.centeredPoint e (Complex.neckExp ρ₀ st)) := by
    rw [neckSide_def, neckSidePoint_def]
    exact congrArg _ (Sigma.ext
      (((0 : x.GluingParam).deformDomain.fst_centeredPoint e _).trans (serreGraph_src e).symm).symm
      HEq.rfl)
  rw [neckFrameSection_apply, hz, Function.comp_apply, sphereNodeSection_apply,
    hξ _ (Complex.neckExp_mem_closedBall hρ₀.le hst) hw]

/-- Under the hypotheses of `GluingParam.neckFrameSection_eq_sphereNodeSection_comp_neckExp`, the
framed read-back of `ξ` and the reading of `u` composed with `Complex.neckExp ρ₀` agree almost
everywhere on the end. -/
theorem neckFrameSection_ae_eq_sphereNodeSection_comp_neckExp {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {u : SobolevProduct F 𝒜 r}
    {ξ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}
    (hξ : ∀ w ∈ closedBall (0 : ℂ) ρ₀, w ≠ 0 →
      ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w)) =
        sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) u) :
    (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ξ =ᵐ[cylinderEndMeasure]
      sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀ := by
  rw [cylinderEndMeasure_def]
  exact ae_restrict_of_forall_mem (measurableSet_Ici.prod measurableSet_Icc) fun st hst ↦
    neckFrameSection_eq_sphereNodeSection_comp_neckExp 𝒜 Φ κ r hr Ψ e hρ₀ hξ hst.1

/-- **The reading of a sphere component on a closed disc.** Under the hypotheses of
`GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeFrameReading`: the points of centred
coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, and on an open
set `U` containing the closed disc, `f a` sends them into the base set of the trivialization of
`TM` at `y₀`, through which `Ψ` is `C¹`. Then there are a constant `C` and, for each `u`, a
function `D u` such that the reading `sphereNodeSection` of `u` is continuous on the closed disc,
has on the open disc the weak derivative `D u`, which lies in `Lʳ` there with norm at most
`C ‖u‖`, and is bounded by `C ‖u‖` on the closed disc. -/
theorem exists_forall_hasWeakFDerivOn_sphereNodeSection (y₀ : M) {ρ₀ : ℝ}
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ 1 (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U) :
    ∃ (C : ℝ≥0) (D : SobolevProduct F 𝒜 r → ℂ → ℂ →L[ℝ] F), ∀ u,
      ContinuousOn (sphereNodeSection 𝒜 Φ κ r hr Ψ e u) (closedBall 0 ρ₀) ∧
      HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ (sphereNodeSection 𝒜 Φ κ r hr Ψ e u)
        (D u) ∧
      MemLp (D u) r (volume.restrict (ball 0 ρ₀)) ∧
      eLpNorm (D u) r (volume.restrict (ball 0 ρ₀)) ≤ C * ‖u‖ₑ ∧
      ∀ w ∈ closedBall 0 ρ₀, ‖sphereNodeSection 𝒜 Φ κ r hr Ψ e u w‖ ≤ C * ‖u‖ := by
  obtain ⟨C, D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeFrameReading 𝒜 r hr Ψ e he i y₀
    hdom hU hρU hfU hΨ
  refine ⟨C, D, fun u ↦ ?_⟩
  obtain ⟨hc, hD, hDm, hDn, hb⟩ := hCD u
  have heq : EqOn (sphereNodeSection 𝒜 Φ κ r hr Ψ e u)
      (sphereNodeFrameReading 𝒜 r hr Ψ e he i u) (closedBall 0 ρ₀) := fun w hw ↦
    sphereNodeSection_eq_sphereNodeFrameReading 𝒜 Φ κ r hr Ψ e he i u (hdom w hw)
  refine ⟨hc.congr heq, hD.congr_ae ?_, hDm, hDn, fun w hw ↦ heq hw ▸ hb w hw⟩
  exact ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
    (heq (ball_subset_closedBall hw)).symm

/-- Under the hypotheses of `GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeSection`, for
`ρ₀ ≥ 0`, the reading of `u` composed with `Complex.neckExp ρ₀` is continuous on the end
`s ≥ 0`, `t ∈ [0, 1]`. -/
theorem continuousOn_sphereNodeSection_comp_neckExp (y₀ : M) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ 1 (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U)
    (u : SobolevProduct F 𝒜 r) :
    ContinuousOn (sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨C, D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeSection 𝒜 Φ κ r hr Ψ e he i y₀
    hdom hU hρU hfU hΨ
  exact continuousOn_comp_neckExp hρ₀ (hCD u).1

/-- Under the hypotheses of `GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeSection`, for
`ρ₀ > 0`, the reading of `u` composed with `Complex.neckExp ρ₀` is differentiable at almost every
point of the end. -/
theorem ae_differentiableAt_sphereNodeSection_comp_neckExp (y₀ : M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ 1 (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U)
    (u : SobolevProduct F 𝒜 r) :
    ∀ᵐ q ∂cylinderEndMeasure,
      DifferentiableAt ℝ (sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀) q := by
  obtain ⟨C, D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeSection 𝒜 Φ κ r hr Ψ e he i y₀
    hdom hU hρU hfU hΨ
  obtain ⟨hc, hD, hDm, -⟩ := hCD u
  exact ae_differentiableAt_comp_neckExp_of_hasWeakFDerivOn hρ₀ (Fact.out : 2 < r)
    (hc.mono ball_subset_closedBall) hD hDm.memLpLoc

/-- **The anchored end bound of a sphere component at a node.** Let `2 < r < ∞`, `ρ₀ > 0`, and
suppose the hypotheses of `GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeSection`: the points
of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of `𝒜 a`, and
`Ψ` read through the trivialization of `TM` at `y₀` is `C¹` on an open set `U` containing the
closed disc, which `f a` sends into its base set. Then there is `C < ∞` such that, for every `u`,
the anchored end norm with weight `e^{(1 - 2/r) s}` of the reading of `u` composed with
`Complex.neckExp ρ₀`, with anchor the value of `u` at the flag point of `e` read in `Ψ` at the node
point `GluingParam.endNode`, is at most `C ‖u‖`. -/
theorem exists_anchoredEndENorm_sphereNodeSection_le (hrt : r ≠ ⊤) (y₀ : M) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ 1 (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SobolevProduct F 𝒜 r,
      anchoredEndENorm r (1 - 2 / r.toReal)
        ((Ψ ((0 : x.GluingParam).endNode hr e)).symm
          (sobolevEvalL Φ 𝒜 κ r (flagPoint (0 : x.GluingParam).deformDomain.data e) u))
        (sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeSection 𝒜 Φ κ r hr Ψ e he i y₀
    hdom hU hρU hfU hΨ
  set K := ENNReal.ofReal (((1 - 2 / r.toReal)⁻¹ + 1 + 2 * Real.pi) * ρ₀ /
    (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹)
  refine ⟨C + K * C, by finiteness, fun u ↦ ?_⟩
  obtain ⟨hc, hD, hDm, hDn, hb⟩ := hCD u
  rw [← sphereNodeSection_zero]
  calc _ ≤ ‖sphereNodeSection 𝒜 Φ κ r hr Ψ e u 0‖ₑ +
          K * eLpNorm (D u) r (volume.restrict (closedBall 0 ρ₀)) :=
        anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn hρ₀ (Fact.out : 2 < r) hrt hc hD hDm
    _ ≤ C * ‖u‖ₑ + K * (C * ‖u‖ₑ) := by
        rw [Measure.restrict_closedBall_eq_restrict_ball]
        gcongr
        exact (enorm_le_coe_mul_enorm_iff _ _ _).2 (hb 0 (mem_closedBall_self hρ₀.le))
    _ = (C + K * C) * ‖u‖ₑ := by ring

/-- **The reading of a sphere component as an element of the anchored end space.** Under the
hypotheses of `GluingParam.exists_anchoredEndENorm_sphereNodeSection_le`, the anchor value `m 0`,
which is the value of `u` at the flag point of `e` read in `Ψ` at the node point
(`GluingParam.sphereNodeSection_zero`), and the reading `m = sphereNodeSection 𝒜 Φ κ r hr Ψ e u`
in the neck coordinates clamped to `s ≥ 0`, `(s, t) ↦ m (Complex.neckExp ρ₀ (max s 0, t))`, lie in
the anchored end space with weight `e^{(1 - 2/r) s}`. On the end `s ≥ 0` the second map is
`m ∘ Complex.neckExp ρ₀` (`SymplecticGeometry.eqOn_comp_neckExp_max`). -/
theorem mem_anchoredEndSpace_sphereNodeSection_comp_neckExp_max (hrt : r ≠ ⊤) (y₀ : M) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
    (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
      (trivializationAt E (TangentSpace I) y₀).baseSet)
    (hΨ : ContDiffOn ℝ 1 (fun w ↦
      ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
        (trivializationAt E (TangentSpace I) y₀).symmL ℝ
          (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U)
    (u : SobolevProduct F 𝒜 r) :
    (sphereNodeSection 𝒜 Φ κ r hr Ψ e u 0,
      sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘
        fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2)) ∈
      anchoredEndSpace F r (1 - 2 / r.toReal) := by
  obtain ⟨C, D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeSection 𝒜 Φ κ r hr Ψ e he i y₀
    hdom hU hρU hfU hΨ
  obtain ⟨hc, hD, hDm, -⟩ := hCD u
  exact mem_anchoredEndSpace_comp_neckExp_max_of_hasWeakFDerivOn hρ₀ (Fact.out : 2 < r) hrt hc hD
    hDm

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
