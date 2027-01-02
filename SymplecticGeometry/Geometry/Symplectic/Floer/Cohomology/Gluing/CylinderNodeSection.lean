/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ZeroRepresentative
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ChartW1p
import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.VectorField

/-!
# A cylinder component read in the centred coordinate of a node

Let `x` be a thickened trajectory with frames `Φ` on its cylinders, `g : x.GluingParam` a gluing
parameter with radii `hr` that fit the necks, `Ψ` a frame of the glued domain `g.glueDomain hr`,
and `e` a branch of `x.domain`. Write `q = (g.sideMoebius e).cylinderChart` for the cylinder
coordinates of the centred coordinate `w` of `e` (`Analysis/SpecialFunctions/Complex/MoebiusLog`),
and `z w = g.centeredIncl hr e w` for the point of the glued domain over `w`
(`GluingParam.centeredIncl`), the point `g.sideMoebius e • w` of the class of the source of `e`
(`GluingParam.centeredIncl_eq_mk`) that the side map `g.neckSide hr ρ₀ e` reaches at `(s, t)` for
`w = Complex.neckExp ρ₀ (s, t)` (`GluingParam.neckSide_eq_centeredIncl`).

This file reads the component `ζ = u.1 i` on the cylinder `i` of an element `u` of the weighted
product `SobolevProduct F 𝒜 r` in the coordinate `w`, in the frame `Ψ`
(`GluingParam.cylinderNodeSection`): at `w` it is `(Ψ (z w))⁻¹` of the weighted value
`(Φ i).weightedEvalL κ r (q w) ζ` at the point `q w` of the cylinder, linearly in `u`. It is
`M w` applied to the continuous representative of `ζ` at `q w`, for the change of frame
`M w = e^{-κ(s)} (Ψ (z w))⁻¹ ∘ Φ i (q w)`, `(s, t) = q w` (`GluingParam.cylinderNodeFrameChange`,
`GluingParam.cylinderNodeSection_apply_eq`).

For the gluing parameter `0` and a branch `e` over a bubble node whose source is the cylinder `i`,
where `g.sideMoebius e` sends the closed disc of radius `ρ₀` into `ℂ \ {0}`, the point `z w` is the
point `exp (2π (q w))` of the cylinder `i` (`GluingParam.neckSide_eq_mk_cylinderExp`), and the map
reads the value of `u` there in the frame `Ψ` (`ThickenedTrajectory.sobolevEvalL_cylinderExp`). For
other `g` and `e` it is only the formula; the results below hold for all of them.

On the closed disc of radius `ρ₀`, if `M` is `C¹` on an open set that contains it, the reading is
a Sobolev map on the disc, with constants independent of `u`
(`GluingParam.exists_cylinderNodeSection_le`): it has a weak derivative on the open disc in `Lʳ`,
and the `Lʳ` norm of the derivative on the closed disc, the value at `0` and the anchored end norm
of the reading on the end `s ≥ 0` in the coordinates `w = ρ₀ e^{-s - 2π i t}` are at most
`C ‖u‖`. This is `SymplecticGeometry.exists_clm_apply_continuousValue_comp_anchoredEndENorm_le`
(`Analysis/Sobolev/Cylinder/ChartW1p.lean`) for the chart `q`. The reading on the end is
continuous on the end and differentiable almost everywhere there
(`GluingParam.continuousOn_cylinderNodeSection_comp_neckExp`,
`GluingParam.ae_differentiableAt_cylinderNodeSection_comp_neckExp`). It need not be continuous
on all of `ℝ × ℝ`, as `SymplecticGeometry.mem_anchoredEndSpace_iff` asks: for `s < 0` the point
`Complex.neckExp ρ₀ (s, t)` lies outside the disc, where nothing is assumed of the frames. Read in
the neck coordinates clamped to `s ≥ 0`, `(s, t) ↦ Complex.neckExp ρ₀ (max s 0, t)`, which changes
nothing on the end, it is continuous everywhere, and with the anchor, its value at `0`, it lies in
`SymplecticGeometry.anchoredEndSpace`
(`GluingParam.mem_anchoredEndSpace_cylinderNodeSection_comp_neckExp_max`).

At the gluing parameter `0`, let `e` be a branch whose source is the cylinder `i`, and `ξ` a
function on the glued domain whose values at the points of the cylinder `i` are those of `u`
(`ThickenedTrajectory.sobolevEvalL`, in the form of `Gluing/ZeroRepresentative.lean`). Write
`m = GluingParam.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i`. Then the framed read-back
`GluingParam.neckFrameSection hr Ψ ρ₀ e ξ` is `m u ∘ Complex.neckExp ρ₀` at every point `(s, t)`
with `s ≥ 0` (`GluingParam.neckFrameSection_zero_eqOn_cylinderNodeSection`), and the value of `ξ`
at the node point `GluingParam.endNode`, read in `Ψ`, is `m u 0`
(`GluingParam.symm_apply_endNode_eq_cylinderNodeSection`). So the bound above bounds the anchored
end norm of the framed read-back with that anchor
(`GluingParam.exists_anchoredEndENorm_neckFrameSection_zero_le`), in particular for the function
`GluingParam.sobolevGluedFieldZeroL` with the values of `u`.

Following [Pardon2016], §C.4 and §C.6, the later steps use this to bound the cylinder side of a
node of the glued domain.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderNodeFrameChange`: the change
  of frame `M` from the weighted frame of the cylinder `i` to the frame `Ψ`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderNodeSection`: the reading of
  the cylinder component in the centred coordinate, in the frame `Ψ`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderNodeSection_apply_eq`: the
  reading is the change of frame applied to the continuous representative.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.exists_cylinderNodeSection_le`: the
  weak derivative on the disc and the bounds by `C ‖u‖`.
* `GluingParam.mem_anchoredEndSpace_cylinderNodeSection_comp_neckExp_max`: the clamped reading,
  with its anchor, in the anchored end space.
* `GluingParam.neckFrameSection_zero_eqOn_cylinderNodeSection`:
  at the gluing parameter `0`, the framed read-back agrees with the reading on the end.
* `GluingParam.exists_anchoredEndENorm_neckFrameSection_zero_le`:
  the anchored end bound of the framed read-back, anchored at the framed value at the node.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti NodalGluing
open scoped ENNReal Manifold TauCeti.ComplexManifold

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

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
    (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E) (κ : ℝ → ℝ) (e : x.domain.Flag × Bool)

/-- **The change of frame at a cylinder side of a node.** For a frame `Φ` of the cylinder `i` and
a weight `κ`, at the centred coordinate `w` of the branch `e`, with cylinder coordinates
`(s, t) = q w`, `q = (g.sideMoebius e).cylinderChart`, it is `e^{-κ(s)} (Ψ z)⁻¹ ∘ Φ (s, t)`, where
`z = g.centeredIncl hr e w` is the point of the glued domain over `w`. -/
def cylinderNodeFrameChange {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) (w : ℂ) :
    F →L[ℝ] F :=
  Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
    ((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L Φ ((g.sideMoebius e).cylinderChart w)

theorem cylinderNodeFrameChange_def {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)
    (w : ℂ) :
    g.cylinderNodeFrameChange hr Ψ κ e Φ w =
      Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
        ((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L Φ ((g.sideMoebius e).cylinderChart w) :=
  (rfl)

variable [CompleteSpace F] (Φ : ∀ i, x.CylinderFrame i F) (r : ℝ≥0∞) [Fact (1 ≤ r)]
  (i : Fin (x.domain.length + 1))

/-- **A cylinder component read in the centred coordinate of a node.** For `u` in the weighted
product, the function of the centred coordinate `w` of the branch `e` whose value at `w` is
`(Ψ z)⁻¹` of the weighted value `(Φ i).weightedEvalL κ r (q w) (u.1 i)` of the component of `u` on
the cylinder `i` at the point `q w = (g.sideMoebius e).cylinderChart w`, where
`z = g.centeredIncl hr e w` is the point of the glued domain over `w`. It is linear in `u`.
For `g = 0` and a branch over a bubble node whose source is the cylinder `i`, it reads the value of
`u` at `z` in the frame `Ψ`; otherwise it is just this formula. -/
def cylinderNodeSection : SobolevProduct F 𝒜 r →ₗ[ℝ] ℂ → F :=
  LinearMap.pi fun w ↦
    (((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F) ∘L
        (Φ i).weightedEvalL κ r ((g.sideMoebius e).cylinderChart w) :
          CylinderSobolev.W1p F r →ₗ[ℝ] F) ∘ₗ
      LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _

@[simp]
theorem cylinderNodeSection_apply (u : SobolevProduct F 𝒜 r) (w : ℂ) :
    g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u w =
      (Ψ (g.centeredIncl hr e w)).symm
        ((Φ i).weightedEvalL κ r ((g.sideMoebius e).cylinderChart w) (u.1 i)) :=
  (rfl)

/-- The reading of the cylinder component at `w` is the change of frame
`GluingParam.cylinderNodeFrameChange` at `w` applied to the value of the continuous representative
of `u.1 i` at the cylinder coordinates `(g.sideMoebius e).cylinderChart w`. -/
theorem cylinderNodeSection_apply_eq (u : SobolevProduct F 𝒜 r) (w : ℂ) :
    g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u w =
      g.cylinderNodeFrameChange hr Ψ κ e (Φ i) w
        (CylinderSobolev.continuousValue r (u.1 i) ((g.sideMoebius e).cylinderChart w)) := by
  rw [cylinderNodeSection_apply, cylinderNodeFrameChange_def, CylinderFrame.weightedEvalL_apply]
  simp

variable {ρ₀ : ℝ}
  (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀, g.sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
    g.sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))

include he in
/-- If `g.sideMoebius e` sends the closed disc of radius `ρ₀` into `ℂ \ {0}` and the change of
frame is continuous on it, then the reading of the cylinder component is continuous on it. -/
theorem continuousOn_cylinderNodeSection
    (hM : ContinuousOn (g.cylinderNodeFrameChange hr Ψ κ e (Φ i)) (closedBall 0 ρ₀))
    (u : SobolevProduct F 𝒜 r) :
    ContinuousOn (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u) (closedBall 0 ρ₀) := by
  simp_rw [funext (g.cylinderNodeSection_apply_eq 𝒜 hr Ψ κ e Φ r i u)]
  exact hM.clm_apply ((CylinderSobolev.continuousValue r (u.1 i)).continuous.comp_continuousOn
    (((g.sideMoebius e).contDiffOn_cylinderChart (n := 0)).continuousOn.mono
      (Matrix.GeneralLinearGroup.closedBall_subset_moebiusLogDomain he)))

include he in
/-- Under the hypotheses of `GluingParam.continuousOn_cylinderNodeSection`, for `ρ₀ ≥ 0`, the
reading of the cylinder component on the end, in the coordinates `w = ρ₀ e^{-s - 2π i t}`, is
continuous on the end `s ≥ 0`, `t ∈ [0, 1]`. -/
theorem continuousOn_cylinderNodeSection_comp_neckExp (hρ₀ : 0 ≤ ρ₀)
    (hM : ContinuousOn (g.cylinderNodeFrameChange hr Ψ κ e (Φ i)) (closedBall 0 ρ₀))
    (u : SobolevProduct F 𝒜 r) :
    ContinuousOn (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  continuousOn_comp_neckExp hρ₀ (g.continuousOn_cylinderNodeSection 𝒜 hr Ψ κ e Φ r i he hM u)

include he in
/-- **The reading of a cylinder component on a disc, and its anchored end bound.** Let
`2 < r < ∞`, `ρ₀ > 0`, let `g.sideMoebius e` send the closed disc of radius `ρ₀` into `ℂ \ {0}`,
and let the change of frame `M = g.cylinderNodeFrameChange hr Ψ κ e (Φ i)` be `C¹` on an open set
`U` that contains the disc. Then there is `C < ∞` such that for every `u` in the weighted product,
the reading `m = g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u` has a weak derivative `D` on the open
disc, in `Lʳ` there, with `Lʳ` norm on the closed disc at most `C ‖u‖`; `‖m 0‖ ≤ C ‖u‖`; and the
anchored end norm with weight `e^{(1 - 2/r) s}` of `m ∘ Complex.neckExp ρ₀`, with anchor value
`m 0`, is at most `C ‖u‖`. -/
theorem exists_cylinderNodeSection_le [FiniteDimensional ℝ F] (hr2 : 2 < r) (hrt : r ≠ ⊤)
    (hρ₀ : 0 < ρ₀) {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U)
    (hM : ContDiffOn ℝ 1 (g.cylinderNodeFrameChange hr Ψ κ e (Φ i)) U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SobolevProduct F 𝒜 r,
      (∃ D : ℂ → ℂ →L[ℝ] F,
        HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u)
          D ∧
        MemLp D r (volume.restrict (ball 0 ρ₀)) ∧
        eLpNorm D r (volume.restrict (closedBall 0 ρ₀)) ≤ C * ‖u‖ₑ) ∧
      ‖g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u 0‖ₑ ≤ C * ‖u‖ₑ ∧
      anchoredEndENorm r (1 - 2 / r.toReal) (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u 0)
        (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀) ≤ C * ‖u‖ₑ := by
  set A := g.sideMoebius e
  have hinv : ∀ w ∈ closedBall (0 : ℂ) ρ₀, (fderiv ℝ A.cylinderChart w).IsInvertible := fun w hw ↦
    ((A.hasFDerivAt_cylinderChart
      (Matrix.GeneralLinearGroup.closedBall_subset_moebiusLogDomain he hw)).fderiv) ▸
      A.isInvertible_cylinderChartDeriv he hw
  obtain ⟨C, hC, hbd⟩ := exists_clm_apply_continuousValue_comp_anchoredEndENorm_le hr2 hrt hρ₀
    A.isOpen_moebiusLogDomain (Matrix.GeneralLinearGroup.closedBall_subset_moebiusLogDomain he)
    A.contDiffOn_cylinderChart (A.injOn_cylinderChart he) hinv hU hsub hM
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hu : ‖u.1 i‖ₑ ≤ ‖u‖ₑ := SobolevProduct.enorm_fst_apply_le u i
  have hm : (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u) = fun w ↦
      g.cylinderNodeFrameChange hr Ψ κ e (Φ i) w
        (CylinderSobolev.continuousValue r (u.1 i) (A.cylinderChart w)) :=
    funext (g.cylinderNodeSection_apply_eq 𝒜 hr Ψ κ e Φ r i u)
  obtain ⟨-, ⟨D, hD, hDp, hDle⟩, h0, hend⟩ := hbd (u.1 i)
  rw [hm]
  exact ⟨⟨D, hD, hDp, hDle.trans (by gcongr)⟩, h0.trans (by gcongr), hend.trans (by gcongr)⟩

include he in
/-- Under the hypotheses of `GluingParam.exists_cylinderNodeSection_le`, the reading of the
cylinder component on the end, in the coordinates `w = ρ₀ e^{-s - 2π i t}`, is differentiable at
almost every point of the end. -/
theorem ae_differentiableAt_cylinderNodeSection_comp_neckExp [FiniteDimensional ℝ F]
    (hr2 : 2 < r) (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U)
    (hM : ContDiffOn ℝ 1 (g.cylinderNodeFrameChange hr Ψ κ e (Φ i)) U)
    (u : SobolevProduct F 𝒜 r) :
    ∀ᵐ q ∂cylinderEndMeasure,
      DifferentiableAt ℝ (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀) q := by
  obtain ⟨C, -, hbd⟩ := g.exists_cylinderNodeSection_le 𝒜 hr Ψ κ e Φ r i he hr2 hrt hρ₀ hU hsub hM
  obtain ⟨⟨D, hD, hDp, -⟩, -⟩ := hbd u
  exact ae_differentiableAt_comp_neckExp_of_hasWeakFDerivOn hρ₀ hr2
    ((g.continuousOn_cylinderNodeSection 𝒜 hr Ψ κ e Φ r i he
      (hM.continuousOn.mono hsub) u).mono ball_subset_closedBall) hD hDp.memLpLoc

include he in
/-- **The reading of a cylinder component as an element of the anchored end space.** Under the
hypotheses of `GluingParam.exists_cylinderNodeSection_le`, the anchor value `m 0` and the reading
`m = g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u` in the neck coordinates clamped to `s ≥ 0`,
`(s, t) ↦ m (Complex.neckExp ρ₀ (max s 0, t))`, lie in the anchored end space with weight
`e^{(1 - 2/r) s}`. On the end `s ≥ 0` the second map is `m ∘ Complex.neckExp ρ₀`
(`SymplecticGeometry.eqOn_comp_neckExp_max`). -/
theorem mem_anchoredEndSpace_cylinderNodeSection_comp_neckExp_max [FiniteDimensional ℝ F]
    (hr2 : 2 < r) (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U)
    (hM : ContDiffOn ℝ 1 (g.cylinderNodeFrameChange hr Ψ κ e (Φ i)) U)
    (u : SobolevProduct F 𝒜 r) :
    (g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u 0,
      g.cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘
        fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2)) ∈
      anchoredEndSpace F r (1 - 2 / r.toReal) := by
  obtain ⟨C, -, hbd⟩ := g.exists_cylinderNodeSection_le 𝒜 hr Ψ κ e Φ r i he hr2 hrt hρ₀ hU hsub hM
  obtain ⟨⟨D, hD, hDp, -⟩, -⟩ := hbd u
  exact mem_anchoredEndSpace_comp_neckExp_max_of_hasWeakFDerivOn hρ₀ hr2 hrt
    (g.continuousOn_cylinderNodeSection 𝒜 hr Ψ κ e Φ r i he (hM.continuousOn.mono hsub) u) hD hDp

end GluingParam

/-! ### The framed read-back at the gluing parameter `0` -/

namespace GluingParam

variable {𝒜} [CompleteSpace F] {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {r : ℝ≥0∞}
  [Fact (1 ≤ r)] [Fact (2 < r)]
  (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E)
  {i : Fin (x.domain.length + 1)} {e : x.domain.Flag × Bool} {ρ₀ : ℝ}
  {u : SobolevProduct F 𝒜 r} {ξ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}

/-- **At the gluing parameter `0`, a function with the values of `u`, read in the frame `Ψ` over a
centred coordinate, is the cylinder component read there**: let `e` be a branch whose source is
the cylinder `x.domain.cylinders i`, and suppose that `(0 : x.GluingParam).sideMoebius e` sends
the closed disc of radius `ρ₀` into `ℂ \ {0}`. Let `ξ` be a function on the glued domain whose
value at each point `e^{2π(s + i t)}` of the cylinder `i` is the value of `u` there
(`ThickenedTrajectory.sobolevEvalL`). Then at each point `z` over a centred coordinate `w` of the
disc (`GluingParam.centeredIncl`), `(Ψ z)⁻¹ (ξ z)` is the reading
`GluingParam.cylinderNodeSection` of the cylinder component of `u` at `w`. -/
theorem symm_apply_centeredIncl_eq_cylinderNodeSection
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ₀) :
    (Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm
        (ξ ((0 : x.GluingParam).centeredIncl hr e w)) =
      (0 : x.GluingParam).cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u w := by
  have hz : (0 : x.GluingParam).centeredIncl hr e w =
      TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i, ((Complex.cylinderExp
          ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).1,
            ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).2 : AddCircle (1 : ℝ))) : ℂ) :
              OnePoint ℂ)⟩ := by
    rw [centeredIncl_eq_mk, Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart he hw,
      glueIncl_cylinders_cylinderExp_zero, hsrc]
  rw [cylinderNodeSection_apply, hz, hξ, sobolevEvalL_cylinderExp]

/-- **At the gluing parameter `0`, the framed read-back to the side of a cylinder is the cylinder
component**: under the hypotheses of
`GluingParam.symm_apply_centeredIncl_eq_cylinderNodeSection`, with `0 ≤ ρ₀`, at every point
`p = (s, t)` with `s ≥ 0` the framed read-back `GluingParam.neckFrameSection hr Ψ ρ₀ e ξ` is the
reading `GluingParam.cylinderNodeSection` of the cylinder component of `u` at the centred
coordinate `Complex.neckExp ρ₀ p`. -/
theorem neckFrameSection_zero_eqOn_cylinderNodeSection (hρ₀ : 0 ≤ ρ₀)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) :
    EqOn ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ξ)
      ((0 : x.GluingParam).cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀)
      {p | 0 ≤ p.1} := by
  intro p hp
  rw [neckFrameSection_apply, neckSide_eq_centeredIncl, Function.comp_apply]
  exact symm_apply_centeredIncl_eq_cylinderNodeSection hr Ψ hsrc he hξ
    (Complex.neckExp_mem_closedBall hρ₀ hp)

/-- The framed read-back to the side of a cylinder at the gluing parameter `0` agrees
`cylinderEndMeasure`-almost everywhere with the reading of the cylinder component on the end
(`GluingParam.neckFrameSection_zero_eqOn_cylinderNodeSection`). -/
theorem neckFrameSection_zero_ae_eq_cylinderNodeSection (hρ₀ : 0 ≤ ρ₀)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) :
    (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ξ =ᵐ[cylinderEndMeasure]
      (0 : x.GluingParam).cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀ := by
  rw [cylinderEndMeasure_def]
  filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Icc)] with p hp
  exact neckFrameSection_zero_eqOn_cylinderNodeSection hr Ψ hρ₀ hsrc he hξ hp.1

/-- **The anchor of the framed read-back is the reading at the node**: under the hypotheses of
`GluingParam.symm_apply_centeredIncl_eq_cylinderNodeSection`, with `0 ≤ ρ₀`, the value of `ξ` at
the node point `GluingParam.endNode` of the side of `e`, read in the frame `Ψ`, is the reading of
the cylinder component of `u` at the centred coordinate `0`. -/
theorem symm_apply_endNode_eq_cylinderNodeSection (hρ₀ : 0 ≤ ρ₀)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) :
    (Ψ ((0 : x.GluingParam).endNode hr e)).symm (ξ ((0 : x.GluingParam).endNode hr e)) =
      (0 : x.GluingParam).cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u 0 := by
  rw [endNode_eq_centeredIncl]
  exact symm_apply_centeredIncl_eq_cylinderNodeSection hr Ψ hsrc he hξ (mem_closedBall_self hρ₀)

/-- **The anchored end bound of the framed read-back to the side of a cylinder at the gluing
parameter `0`**: let `2 < r < ∞`, `ρ₀ > 0`, let `e` be a branch whose source is the cylinder
`x.domain.cylinders i`, let `(0 : x.GluingParam).sideMoebius e` send the closed disc of radius
`ρ₀` into `ℂ \ {0}`, and let the change of frame `GluingParam.cylinderNodeFrameChange` be `C¹` on
an open set that contains the disc. Then there is `C < ∞` such that for every `u` of the weighted
product and every function `ξ` on the glued domain whose value at each point `e^{2π(s + i t)}` of
the cylinder `i` is the value of `u` there, the anchored end norm with weight `e^{(1 - 2/r) s}`
of the framed read-back `GluingParam.neckFrameSection hr Ψ ρ₀ e ξ`, anchored at the value of `ξ`
at the node point `GluingParam.endNode` read in `Ψ`, is at most `C ‖u‖`. -/
theorem exists_anchoredEndENorm_neckFrameSection_zero_le [FiniteDimensional ℝ F] (hrt : r ≠ ⊤)
    (hρ₀ : 0 < ρ₀)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U)
    (hM : ContDiffOn ℝ 1 ((0 : x.GluingParam).cylinderNodeFrameChange hr Ψ κ e (Φ i)) U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SobolevProduct F 𝒜 r)
      (ξ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E),
      (∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ⟨x.domain.cylinders i,
            ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
        sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) →
      anchoredEndENorm r (1 - 2 / r.toReal)
        ((Ψ ((0 : x.GluingParam).endNode hr e)).symm (ξ ((0 : x.GluingParam).endNode hr e)))
        ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ξ) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, hbd⟩ := (0 : x.GluingParam).exists_cylinderNodeSection_le 𝒜 hr Ψ κ e Φ r i he
    Fact.out hrt hρ₀ hU hsub hM
  refine ⟨C, hC, fun u ξ hξ ↦ ?_⟩
  rw [symm_apply_endNode_eq_cylinderNodeSection hr Ψ hρ₀.le hsrc he hξ,
    anchoredEndENorm_congr_of_eqOn _ fun _ hp ↦
      neckFrameSection_zero_eqOn_cylinderNodeSection hr Ψ hρ₀.le hsrc he hξ
        (mem_ofPred.2 (mem_ofPred.1 hp).le)]
  exact (hbd u).2.2

/-- **The anchored end bound for the function with the values of `u`**:
`GluingParam.exists_anchoredEndENorm_neckFrameSection_zero_le` for the function
`GluingParam.sobolevGluedFieldZeroL` of `u` in `x.sobolevDomain Φ 𝒜 κ r`, which has the values of
`u` at the points of the cylinders with no further hypothesis. -/
theorem exists_anchoredEndENorm_neckFrameSection_sobolevGluedFieldZeroL_le [FiniteDimensional ℝ F]
    (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U)
    (hM : ContDiffOn ℝ 1 ((0 : x.GluingParam).cylinderNodeFrameChange hr Ψ κ e (Φ i)) U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u ∈ sobolevDomain Φ 𝒜 κ r,
      anchoredEndENorm r (1 - 2 / r.toReal)
        ((Ψ ((0 : x.GluingParam).endNode hr e)).symm
          (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u ((0 : x.GluingParam).endNode hr e)))
        ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u)) ≤
          C * ‖u‖ₑ := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_anchoredEndENorm_neckFrameSection_zero_le (𝒜 := 𝒜) hr Ψ hrt hρ₀ hsrc he hU hsub hM
  exact ⟨C, hC, fun u hu ↦ hbd u _ fun _ ↦ sobolevGluedFieldZeroL_glueIncl hr hu
    (x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _))⟩

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
