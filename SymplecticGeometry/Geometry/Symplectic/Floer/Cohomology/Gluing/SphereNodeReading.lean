/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereNodeFrame
import SymplecticGeometry.Analysis.Sobolev.Leibniz
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.CoordComp
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm

/-!
# The sphere side of a node read in the frame of the node, on a closed disc

Let `x` be a thickened trajectory, `e` a branch of `x.domain` whose source is a sphere `a`, `i` a
chart of the bundle atlas `𝒜 a`, and `Ψ` a frame of the glued domain of the gluing parameter `0`.
For an element `u` of the product of the weighted spaces, this file reads the continuous
representative of the sphere component `u.2.1 a` in the chart `i`, at the chart point `φ w` of the
point of centred coordinate `w` of `e`, and moves it to the frame `Ψ` by the change of frame
`GluingParam.nodeFrameChange`: the result is `GluingParam.sphereNodeFrameReading`, a function of
`w ∈ ℂ`. Where the point of centred coordinate `w` lies in the domain of the chart, it is the value
of `sobolevEvalL` read in `Ψ`
(`GluingParam.symm_sobolevEvalL_centeredPoint_eq_sphereNodeFrameReading`); on a set of such `w`,
the reading is linear in `u` (`GluingParam.sphereNodeFrameReadingₗ`).

When the points of centred coordinate in the closed disc `closedBall 0 ρ₀` lie in the domain of
the chart, and `Ψ` read through a trivialization of `TM` is `C¹` near the disc, there is a constant
`C` such that, for every `u`, the reading is continuous on the closed disc, has on the open disc a
weak derivative in `Lʳ` of norm at most `C ‖u‖`, and is bounded by `C ‖u‖` on the closed disc
(`GluingParam.exists_forall_hasWeakFDerivOn_sphereNodeFrameReading`). These are the hypotheses of
`anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn`, which passes from the disc to the end of a
cylinder. The proof puts together three results: the chart point `φ`
(`GluingParam.sphereNodeChartCoord`) is a chart of the disc, so the reading in the chart
has the bounds of `TauCeti.SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball`;
the change of frame is `C¹` near the disc
(`GluingParam.exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange`); and the product with a
`C¹` operator-valued factor keeps these bounds (`exists_hasWeakFDerivOn_clm_apply_eLpNorm_le`).
The Sobolev norm of `u.2.1 a` is at most `‖u‖`.

Following [Pardon2016], §C.4 and §C.6, the norm of the glued domain near a node is that of a
function on a disc, read in one frame for both sides of the node; this file gives the sphere side
of that reading at the gluing parameter `0`.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeFrameReading`: the sphere
  component read in the chart `i` at the centred coordinate `w`, and moved to the frame `Ψ`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereNodeFrameReadingₗ`: the same
  reading, as a linear map to the functions on a set of coordinates in the domain of the chart.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `symm_sobolevEvalL_centeredPoint_eq_sphereNodeFrameReading`: where the point of centred
  coordinate lies in the domain of the chart, the reading is the value of `sobolevEvalL` read in
  the frame `Ψ`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.`
  `exists_forall_hasWeakFDerivOn_sphereNodeFrameReading`: on a closed disc, the reading is
  continuous, has a weak derivative in `Lʳ`, and it and its derivative are bounded by `C ‖u‖`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing MeasureTheory Metric
open scoped ENNReal NNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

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
  (r : ℝ≥0∞) [Fact (1 ≤ r)]

namespace GluingParam

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  (e : x.domain.Flag × Bool)
  (he : (flagPoint (0 : x.GluingParam).deformDomain.data e).1 ∉ range x.domain.cylinders)
  (i : Fin (𝒜 ⟨_, he⟩).n)

/-- **The sphere side of a node read in the frame of the node.** For an element `u` of the
product of the weighted spaces, a branch `e` whose source `a` is a sphere, a chart `i` of `𝒜 a` and
a frame `Ψ` of the glued domain of the gluing parameter `0`: the function of `w ∈ ℂ` that reads the
continuous representative of the sphere component `u.2.1 a` in the chart `i`, at the chart point of
the point of centred coordinate `w` of `e`, and applies to it the change of frame
`nodeFrameChange` at `w`. -/
def sphereNodeFrameReading (u : SobolevProduct F 𝒜 r) (w : ℂ) : F :=
  nodeFrameChange 𝒜 hr Ψ e he i w ((𝒜 ⟨_, he⟩).coord i
    (SobolevSection.toSection (u.2.1 ⟨_, he⟩))
    ((𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2))

theorem sphereNodeFrameReading_def (u : SobolevProduct F 𝒜 r) (w : ℂ) :
    sphereNodeFrameReading 𝒜 r hr Ψ e he i u w =
      nodeFrameChange 𝒜 hr Ψ e he i w ((𝒜 ⟨_, he⟩).coord i
        (SobolevSection.toSection (u.2.1 ⟨_, he⟩))
        ((𝒜 ⟨_, he⟩).chart i ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) :=
  (rfl)

variable [Fact (2 < r)]

/-- **The reading of the sphere side of a node is the value in the frame of the node.** If the
point `p` of centred coordinate `w` of `e` lies in the domain of the chart `i` of `𝒜 a`, then for
every element `u` of the product of the weighted spaces, the value `sobolevEvalL Φ 𝒜 κ r p u`, read
in the frame `Ψ` at the image of `p` in the glued domain, is `sphereNodeFrameReading` of `u` at
`w`. -/
theorem symm_sobolevEvalL_centeredPoint_eq_sphereNodeFrameReading [CompleteSpace F]
    (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (u : SobolevProduct F 𝒜 r) {w : ℂ}
    (hw : ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    (Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm
        (sobolevEvalL Φ 𝒜 κ r ((0 : x.GluingParam).deformDomain.centeredPoint e w) u) =
      sphereNodeFrameReading 𝒜 r hr Ψ e he i u w :=
  (symm_sobolevEvalL_centeredPoint 𝒜 hr Ψ e he i Φ κ r u hw).trans
    (sphereNodeFrameReading_def 𝒜 r hr Ψ e he i u w).symm

/-- **The reading of the sphere side of a node is linear.** On a set `s` of coordinates `w`
whose points of centred coordinate lie in the domain of the chart `i`, the reading
`sphereNodeFrameReading` as a linear map from the product of the weighted spaces to the functions
on `s`: the projection to the sphere component `u.2.1 a`, followed by its reading in the chart
along the chart point (`TauCeti.SobolevSection.coordCompₗ`), followed by the change of frame at
each point. -/
def sphereNodeFrameReadingₗ {s : Set ℂ}
    (hs : ∀ w ∈ s, ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i) :
    SobolevProduct F 𝒜 r →ₗ[ℝ] s → F :=
  (LinearMap.pi fun w : s ↦ (nodeFrameChange 𝒜 hr Ψ e he i w).toLinearMap ∘ₗ LinearMap.proj w) ∘ₗ
    SobolevSection.coordCompₗ (.of_finrank_lt (by
        rw [Complex.finrank_real_complex]; exact_mod_cast (Fact.out : 2 < r))) i
      (fun w hw ↦ (𝒜 ⟨_, he⟩).mem_image.2 ⟨_, hs w hw, rfl⟩) ∘ₗ
    (LinearMap.proj (⟨_, he⟩ : {a : x.domain.V // a ∉ range x.domain.cylinders}) ∘ₗ
      LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)

@[simp]
theorem sphereNodeFrameReadingₗ_apply {s : Set ℂ}
    (hs : ∀ w ∈ s, ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
    (u : SobolevProduct F 𝒜 r) (w : s) :
    sphereNodeFrameReadingₗ 𝒜 r hr Ψ e he i hs u w =
      sphereNodeFrameReading 𝒜 r hr Ψ e he i u w := by
  delta sphereNodeFrameReadingₗ
  rw [sphereNodeFrameReading_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe]
  -- `rw` cannot match `coordCompₗ_apply` here, as the flag point of `e` is stated for the moved
  -- domain; the lemma closes the goal once the projections of `u` are applied.
  exact congrArg _ (SobolevSection.coordCompₗ_apply _ i _ _ w)

/-- **The sphere side of a node read in the frame of the node, on a closed disc.** Suppose that
the points of centred coordinate `w` of `e` with `‖w‖ ≤ ρ₀` lie in the domain of the chart `i` of
`𝒜 a`, and that `U` is an open set containing the closed disc `closedBall 0 ρ₀` on which `f a`
sends the point of centred coordinate into the base set of the trivialization `τ` of `TM` at
`y₀`, and on which the frame `Ψ` read through `τ` is `C¹`. Then there are a constant `C` and, for
each `u` of the product of the weighted spaces, a function `D u` such that the reading
`sphereNodeFrameReading` of `u` is continuous on the closed disc, has on the open disc the weak
derivative `D u`, which lies in `Lʳ` there with norm at most `C ‖u‖`, and is bounded by `C ‖u‖`
on the closed disc. -/
theorem exists_forall_hasWeakFDerivOn_sphereNodeFrameReading (y₀ : M) {ρ₀ : ℝ}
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
      ContinuousOn (sphereNodeFrameReading 𝒜 r hr Ψ e he i u) (closedBall 0 ρ₀) ∧
      HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩
        (sphereNodeFrameReading 𝒜 r hr Ψ e he i u) (D u) ∧
      MemLp (D u) r (volume.restrict (ball 0 ρ₀)) ∧
      eLpNorm (D u) r (volume.restrict (ball 0 ρ₀)) ≤ C * ‖u‖ₑ ∧
      ∀ w ∈ closedBall 0 ρ₀, ‖sphereNodeFrameReading 𝒜 r hr Ψ e he i u w‖ ≤ C * ‖u‖ := by
  -- `F` is finite-dimensional, as `Ψ` identifies it with `E`.
  have : FiniteDimensional ℝ F := (Ψ (TrajectoryDomain.glueIncl hr
    (0 : x.GluingParam).glueBreakParam_nonneg
      ((0 : x.GluingParam).deformDomain.centeredPoint e 0))).symm.toLinearEquiv.finiteDimensional
  set φ := sphereNodeChartCoord 𝒜 e he i with hφ
  set T := nodeFrameChange 𝒜 hr Ψ e he i
  -- The reading in the chart, along the chart point `φ`, which is a chart of the disc.
  have hBW := closedBall_subset_sphereNodeChartDomain 𝒜 e he i hdom
  obtain ⟨C₁, hC₁⟩ := SobolevSection.exists_forall_hasWeakFDerivOn_coord_toSection_comp_ball
    (μ := volume) (p := r) (A := 𝒜 ⟨_, he⟩)
    (by rw [Complex.finrank_real_complex]; exact_mod_cast (Fact.out : 2 < r)) i
    (isOpen_sphereNodeChartDomain 𝒜 e he i) hBW (contDiffOn_sphereNodeChartCoord 𝒜 e he i 1)
    (fun w hw ↦ det_fderiv_sphereNodeChartCoord_ne_zero 𝒜 e he i (hBW hw))
    ((injOn_sphereNodeChartCoord 𝒜 e he i).mono (ball_subset_closedBall.trans hBW))
    (mapsTo_sphereNodeChartCoord_closedBall 𝒜 e he i hdom)
  -- The change of frame is `C¹` near the disc, and the product with it keeps the bounds.
  obtain ⟨V, hVo, hBV, hT⟩ :=
    exists_isOpen_closedBall_subset_contDiffOn_nodeFrameChange 𝒜 hr Ψ e he i y₀ hdom hU hρU hfU hΨ
  obtain ⟨A₀, B₀, hAB⟩ := exists_hasWeakFDerivOn_clm_apply_eLpNorm_le (μ := volume)
    (Fact.out : 1 ≤ r) (isCompact_closedBall 0 ρ₀) hVo hBV
    (Ω := ⟨ball 0 ρ₀, isOpen_ball⟩) ball_subset_closedBall hT
  refine ⟨A₀ * C₁ + B₀ * C₁, fun (u : SobolevProduct F 𝒜 r) w ↦ (T w).comp
      (((𝒜 ⟨_, he⟩).sectionChartData.chartDerivL volume r i (u.2.1 ⟨_, he⟩) (φ w)).comp
        (fderiv ℝ φ w)) + (fderiv ℝ T w).flip
      ((𝒜 ⟨_, he⟩).coord i (SobolevSection.toSection (u.2.1 ⟨_, he⟩)) (φ w)), fun u ↦ ?_⟩
  obtain ⟨hc, hD, hDm, hDn, hb⟩ := hC₁ (u.2.1 ⟨_, he⟩)
  obtain ⟨hc', hD', hDm', hbound, hpt⟩ := hAB _ _ hc hD hDm
  -- The Sobolev norm of the sphere component is at most `‖u‖`.
  have hu : ‖u.2.1 ⟨_, he⟩‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.2.1 _).trans ((norm_fst_le u.2).trans (norm_snd_le u))
  have hue : ‖u.2.1 ⟨_, he⟩‖ₑ ≤ ‖u‖ₑ := eNorm_le_iff_norm_le.2 hu
  have hv : sphereNodeFrameReading 𝒜 r hr Ψ e he i u =
      fun w ↦ T w ((𝒜 ⟨_, he⟩).coord i (SobolevSection.toSection (u.2.1 ⟨_, he⟩)) (φ w)) :=
    funext fun w ↦ by rw [hφ, sphereNodeChartCoord_def, sphereNodeFrameReading_def]
  rw [hv]
  refine ⟨hc', hD', hDm', ?_, fun w hw ↦ ?_⟩
  · refine (hbound (C₁ * ‖u.2.1 ⟨_, he⟩‖ₑ) fun w hw ↦ ?_).trans ?_
    · exact (enorm_le_coe_mul_enorm_iff _ _ _).2 (hb w (ball_subset_closedBall hw))
    · calc (A₀ : ℝ≥0∞) * eLpNorm _ r _ + B₀ * (C₁ * ‖u.2.1 ⟨_, he⟩‖ₑ)
          ≤ A₀ * (C₁ * ‖u‖ₑ) + B₀ * (C₁ * ‖u‖ₑ) :=
            add_le_add (mul_le_mul_right (hDn.trans (mul_le_mul_right hue _)) _)
              (mul_le_mul_right (mul_le_mul_right hue _) _)
        _ = ((A₀ * C₁ + B₀ * C₁ : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by push_cast; ring
  · have h₁ := (enorm_le_coe_mul_enorm_iff _ _ _).1 (hpt w hw)
    have h₂ := hb w hw
    calc _ ≤ A₀ * ‖(𝒜 ⟨_, he⟩).coord i (SobolevSection.toSection (u.2.1 ⟨_, he⟩)) (φ w)‖ := h₁
      _ ≤ A₀ * (C₁ * ‖u‖) := by gcongr; exact h₂.trans (by gcongr)
      _ ≤ ((A₀ * C₁ + B₀ * C₁ : ℝ≥0) : ℝ) * ‖u‖ := by
        push_cast
        nlinarith [norm_nonneg u, mul_nonneg B₀.coe_nonneg C₁.coe_nonneg]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
