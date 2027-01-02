/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.ChartLp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckReadBack
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic

/-!
# The one-form of a cylinder component read in the centred coordinate of a node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, and `e` a branch of `x.domain` whose source is a cylinder `x.domain.cylinders i`. An
element of the codomain of the weighted realization `x.sobolevL Φ 𝒜 κ r` has on this cylinder a
component `f : ℝ × ℝ → F`, read with period one in `t`, which stands for the `(0,1)`-form on the
cylinder whose value on `∂_s` at `(s, t)` is `e^{-κ(s)} Φ i (s, t) (f (s, t))`; its value on `∂_t`
is then `-i` times that, the complex structure being carried by the frame `Φ i`
(`CylinderFrame.apply_I_smul`), as for the read-backs of `(0,1)`-forms in
`GluingParam.cylinderCoreForm_apply_zero_one`. This file reads that one-form in the coordinate `w`
centred at the moved flag point of `e`, as `Gluing/BubbleNodeSeminorm.lean` reads the one-forms
of the glued domain, and bounds it on a closed disc `‖w‖ ≤ ρ₀`.

If the Möbius transformation `g.sideMoebius e` sends that disc into `ℂ \ {0}`, the cylinder
coordinates `q w = (s, t)` of the point of centred coordinate `w` are given on the disc by the
chart `Matrix.GeneralLinearGroup.cylinderChart` of
`Analysis/SpecialFunctions/Complex/MoebiusLog.lean` (`GluingParam.neckSide_eq_mk_cylinderExp`).
The one-form `GluingParam.cylinderNodeForm` is, at `w`, the `(0,1)`-form above at `q w`, composed
with the derivative of `q` at `w` and followed by `(Ψ z)⁻¹`, where `Ψ` is a frame of the glued
domain and `z = GluingParam.centeredIncl hr e w` is the point of the glued domain over `w`. It is
linear in `f`.

`w ↦ f ((q w).1, Int.fract (q w).2)` is controlled by `f`
(`Analysis/Sobolev/Cylinder/ChartLp.lean`).
`w ↦ f ((q w).1, Int.fract (q w).2)` is controlled by `f`
(`Analysis/Sobolev/Cylinder/ChartLp.lean`).
When the weight `κ` is continuous and the change of frame `w ↦ (Ψ z)⁻¹ ∘ Φ i (q w)` is continuous
on the disc, the rest of the one-form is a continuous factor on a compact set, which gives its
measurability, a pointwise bound by that reading and the `Lʳ` bound on the disc by the `Lʳ` norm
of `f`. The change of frame is asked to be continuous rather than each frame: a frame of the
tangent bundle is continuous as a map into the bundle, not as a map with values in its model
space `E`, while two frames at the same points of `M` differ by a map that is continuous when both
are.

The statements hold for every gluing parameter; the case used in the gluing construction is the
parameter `0`, where the cylinder `i` is a component of the glued domain.

## Main definitions

* `SymplecticGeometry.cylinderZeroOneFormL`: the `(0,1)`-form on `ℝ × ℝ` with values in a complex
  space whose value on `(1, 0)` is a given vector.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl`: the point of the glued
  domain of a given coordinate centred at the moved flag point of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderNodeForm`: the one-form of a
  cylinder component read in the centred coordinate of `e`, linear in the component.

## Main results

* `GluingParam.aestronglyMeasurable_cylinderNodeForm`: it is almost everywhere strongly measurable
  on the closed disc when the component is so for the strip measure.
* `GluingParam.exists_norm_cylinderNodeForm_le`: a pointwise bound on the closed disc by the
  reading of the component through the chart.
* `GluingParam.exists_eLpNorm_cylinderNodeForm_le`: its `Lʳ` norm on the closed disc is at most a
  constant times the `Lʳ` norm of the component for the strip measure.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6: the weighted norms of
  one-forms near the nodes of the glued domain.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti NodalGluing
open TauCeti.StripSobolev (stripMeasure)
open Matrix.GeneralLinearGroup (closedBall_subset_moebiusLogDomain continuousOn_cylinderChartDeriv
  hasFDerivWithinAt_cylinderChart injOn_cylinderChart isInvertible_cylinderChartDeriv)
open scoped ENNReal Manifold

namespace SymplecticGeometry

section ZeroOneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The `(0,1)`-form on `ℝ × ℝ` with a given value on `(1, 0)`**: the real-linear map
`a ↦ a.1 • v - a.2 • (i • v)`, whose value on `(0, 1)` is `-i` times its value `v` on `(1, 0)`.
It is continuous and real-linear in `v`. -/
def cylinderZeroOneFormL : F →L[ℝ] ℝ × ℝ →L[ℝ] F :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) F (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) F (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

@[simp]
theorem cylinderZeroOneFormL_apply (v : F) (a : ℝ × ℝ) :
    cylinderZeroOneFormL v a = a.1 • v - a.2 • (Complex.I • v) := by
  simp [cylinderZeroOneFormL]

theorem cylinderZeroOneFormL_apply_one_zero (v : F) : cylinderZeroOneFormL v (1, 0) = v := by
  simp

theorem cylinderZeroOneFormL_apply_zero_one (v : F) :
    cylinderZeroOneFormL v (0, 1) = -(Complex.I • cylinderZeroOneFormL v (1, 0)) := by
  simp

end ZeroOneForm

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

namespace GluingParam

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-! ### The point of the glued domain over a centred coordinate -/

/-- **The point of the glued domain over a centred coordinate**: the image in the glued domain
of the point of the source of `e` whose coordinate centred at the moved flag point of `e` is
`w`. -/
def centeredIncl (e : x.domain.Flag × Bool) (w : ℂ) : GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
    ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩

theorem centeredIncl_def (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩ :=
  (rfl)

/-- The point of the glued domain over the centred coordinate `w` is the point
`g.sideMoebius e • w` of the class of the source of `e`. -/
theorem centeredIncl_eq_mk (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • (w : OnePoint ℂ)⟩ : Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [centeredIncl_def, sideMoebius_def, mul_smul, ← g.deformDomain.snd_centeredPoint e w]
  exact g.glueIncl_eq_mk hr _ _

/-- The side map of `e` at `(s, t)` is the point of the glued domain over the centred coordinate
`ρ₀ e^{-s - 2π i t}`. -/
theorem neckSide_eq_centeredIncl (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t = g.centeredIncl hr e (Complex.neckExp ρ₀ (s, t)) := by
  rw [neckSide_def, neckSidePoint_def, centeredIncl_def]

/-! ### The one-form -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E)
  {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) (κ : ℝ → ℝ)

/-- **The one-form of a cylinder component in the centred coordinate of a node**: for a function
`f : ℝ × ℝ → F`, read with period one in `t`, the one-form on `ℂ` whose value at `w` is
`e^{-κ(s)} (Ψ z)⁻¹ ∘ Φ (s, t) ∘ cylinderZeroOneFormL (f (s, t')) ∘ Dq w`, where
`q = (g.sideMoebius e).cylinderChart` gives the cylinder coordinates `(s, t) = q w`,
`t' = Int.fract t`, and `z = g.centeredIncl hr e w` is the point of the glued domain over `w`. It
is linear in `f`. -/
def cylinderNodeForm (e : x.domain.Flag × Bool) : (ℝ × ℝ → F) →ₗ[ℝ] ℂ → ℂ →L[ℝ] F where
  toFun f w := Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
    ((((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
        (Φ ((g.sideMoebius e).cylinderChart w))).comp
      ((cylinderZeroOneFormL (f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2))).comp
        ((g.sideMoebius e).cylinderChartDeriv w)))
  map_add' f f' := by
    funext w
    simp only [Pi.add_apply, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      smul_add]
  map_smul' a f := by
    funext w
    simp only [Pi.smul_apply, map_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, RingHom.id_apply, smul_comm a]

theorem cylinderNodeForm_apply (e : x.domain.Flag × Bool) (f : ℝ × ℝ → F) (w : ℂ) :
    g.cylinderNodeForm hr Ψ Φ κ e f w = Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
      ((((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
          (Φ ((g.sideMoebius e).cylinderChart w))).comp
        ((cylinderZeroOneFormL (f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2))).comp
          ((g.sideMoebius e).cylinderChartDeriv w))) :=
  (rfl)

/-- The value of the one-form at `w` on a vector `u`. -/
theorem cylinderNodeForm_apply_apply (e : x.domain.Flag × Bool) (f : ℝ × ℝ → F) (w u : ℂ) :
    g.cylinderNodeForm hr Ψ Φ κ e f w u = Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
      (Ψ (g.centeredIncl hr e w)).symm (Φ ((g.sideMoebius e).cylinderChart w)
        (cylinderZeroOneFormL (f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2))
          ((g.sideMoebius e).cylinderChartDeriv w u))) :=
  (rfl)

/-! ### Measurability and bounds on the closed disc -/

variable {g hr Ψ Φ κ} {ρ₀ : ℝ} {e : x.domain.Flag × Bool}

section Disc

variable (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀, g.sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
      g.sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
  (hκ : Continuous κ)
  (hΦΨ : ContinuousOn (fun w ↦ ((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
    (Φ ((g.sideMoebius e).cylinderChart w))) (closedBall (0 : ℂ) ρ₀))

include he hκ hΦΨ in
/-- The factor of the one-form that does not depend on the component, as a real function on
the disc: it is continuous there. -/
private theorem continuousOn_factor :
    ContinuousOn (fun w ↦ Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) *
      ‖((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
        (Φ ((g.sideMoebius e).cylinderChart w))‖ *
      ‖(g.sideMoebius e).cylinderChartDeriv w‖) (closedBall (0 : ℂ) ρ₀) := by
  have hq : ContinuousOn (g.sideMoebius e).cylinderChart (closedBall (0 : ℂ) ρ₀) :=
    fun w hw ↦ (hasFDerivWithinAt_cylinderChart he hw).continuousWithinAt
  have hD := continuousOn_cylinderChartDeriv.mono
    (closedBall_subset_moebiusLogDomain he)
  exact ((Real.continuous_exp.comp_continuousOn
    (hκ.comp_continuousOn (continuous_fst.comp_continuousOn hq)).neg).mul hΦΨ.norm).mul hD.norm

include he hκ hΦΨ in
/-- **The one-form of a cylinder component in the centred coordinate is measurable on the closed
disc**: if `g.sideMoebius e` sends the closed disc of radius `ρ₀` into `ℂ \ {0}`, the weight `κ`
is continuous, the change of frame `w ↦ (Ψ z)⁻¹ ∘ Φ (q w)` is continuous on the disc and `f` is
almost everywhere strongly measurable for the strip measure, then
`g.cylinderNodeForm hr Ψ Φ κ e f` is almost everywhere strongly measurable on the disc. -/
theorem aestronglyMeasurable_cylinderNodeForm {f : ℝ × ℝ → F}
    (hf : AEStronglyMeasurable f stripMeasure) :
    AEStronglyMeasurable (g.cylinderNodeForm hr Ψ Φ κ e f)
      (volume.restrict (closedBall (0 : ℂ) ρ₀)) := by
  have hK : IsCompact (closedBall (0 : ℂ) ρ₀) := isCompact_closedBall 0 ρ₀
  have hD := continuousOn_cylinderChartDeriv.mono
    (closedBall_subset_moebiusLogDomain he)
  have hq : ContinuousOn (g.sideMoebius e).cylinderChart (closedBall (0 : ℂ) ρ₀) :=
    fun w hw ↦ (hasFDerivWithinAt_cylinderChart he hw).continuousWithinAt
  have hv := aestronglyMeasurable_comp_fract hK
    (fun _ ↦ hasFDerivWithinAt_cylinderChart he) hD
    (injOn_cylinderChart he)
    (fun w hw ↦ isInvertible_cylinderChartDeriv he hw) hf
  have hexp : ContinuousOn (fun w ↦ Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1))
      (closedBall (0 : ℂ) ρ₀) :=
    Real.continuous_exp.comp_continuousOn
      (hκ.comp_continuousOn (continuous_fst.comp_continuousOn hq)).neg
  have h₁ := Continuous.comp_aestronglyMeasurable₂
    (g := fun (a : ℝ × ℝ →L[ℝ] F) (b : ℂ →L[ℝ] ℝ × ℝ) ↦ a.comp b)
    (continuous_fst.clm_comp continuous_snd)
    (cylinderZeroOneFormL.continuous.comp_aestronglyMeasurable hv)
    (hD.aestronglyMeasurable measurableSet_closedBall)
  have h₂ := Continuous.comp_aestronglyMeasurable₂
    (g := fun (a : F →L[ℝ] F) (b : ℂ →L[ℝ] F) ↦ a.comp b)
    (continuous_fst.clm_comp continuous_snd)
    (hΦΨ.aestronglyMeasurable measurableSet_closedBall) h₁
  exact (hexp.aestronglyMeasurable measurableSet_closedBall).smul h₂

include he hκ hΦΨ in
/-- **A pointwise bound on the closed disc**: under the hypotheses of
`GluingParam.aestronglyMeasurable_cylinderNodeForm` on `g.sideMoebius e`, `κ`, `Φ` and `Ψ`, there
is a constant `K ≥ 0` such that for every `f` and every `w` in the closed disc of radius `ρ₀`, the
norm of `g.cylinderNodeForm hr Ψ Φ κ e f w` is at most `K ‖f ((q w).1, Int.fract (q w).2)‖`, where
`q = (g.sideMoebius e).cylinderChart`. -/
theorem exists_norm_cylinderNodeForm_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × ℝ → F), ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      ‖g.cylinderNodeForm hr Ψ Φ κ e f w‖ ≤
        K * ‖f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
    (continuousOn_factor he hκ hΦΨ)
  refine ⟨max C 0 * ‖(cylinderZeroOneFormL : F →L[ℝ] ℝ × ℝ →L[ℝ] F)‖,
    mul_nonneg (le_max_right _ _) (ContinuousLinearMap.opNorm_nonneg _), fun f w hw ↦ ?_⟩
  have hCw := (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans ((hC w hw).trans (le_max_left C 0)))
  rw [cylinderNodeForm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) *
        (‖((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
          (Φ ((g.sideMoebius e).cylinderChart w))‖ *
        ((‖(cylinderZeroOneFormL : F →L[ℝ] ℝ × ℝ →L[ℝ] F)‖ *
          ‖f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2)‖) *
          ‖(g.sideMoebius e).cylinderChartDeriv w‖)) := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = (Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) *
        ‖((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
          (Φ ((g.sideMoebius e).cylinderChart w))‖ *
        ‖(g.sideMoebius e).cylinderChartDeriv w‖) *
        ‖(cylinderZeroOneFormL : F →L[ℝ] ℝ × ℝ →L[ℝ] F)‖ *
        ‖f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)‖ := by ring
    _ ≤ _ := by gcongr

include he hκ hΦΨ in
/-- **The `Lʳ` norm on the closed disc**: under the hypotheses of
`GluingParam.aestronglyMeasurable_cylinderNodeForm` on `g.sideMoebius e`, `κ`, `Φ` and `Ψ`, for
every `r` there is a finite constant `C` such that for every `f`, the `Lʳ` norm of
`g.cylinderNodeForm hr Ψ Φ κ e f` on the closed disc of radius `ρ₀` is at most `C` times the `Lʳ`
norm of `f` for the strip measure. -/
theorem exists_eLpNorm_cylinderNodeForm_le (r : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → F, AEStronglyMeasurable f stripMeasure →
      eLpNorm (g.cylinderNodeForm hr Ψ Φ κ e f) r (volume.restrict (closedBall (0 : ℂ) ρ₀)) ≤
        C * eLpNorm f r stripMeasure := by
  have hK : IsCompact (closedBall (0 : ℂ) ρ₀) := isCompact_closedBall 0 ρ₀
  have hD := continuousOn_cylinderChartDeriv.mono
    (closedBall_subset_moebiusLogDomain he)
  obtain ⟨K, hK0, hle⟩ := exists_norm_cylinderNodeForm_le he hκ hΦΨ
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_comp_fract_le hK
    (fun _ ↦ hasFDerivWithinAt_cylinderChart he) hD (injOn_cylinderChart he)
    (fun w hw ↦ isInvertible_cylinderChartDeriv he hw) (F := F) r
  refine ⟨ENNReal.ofReal K * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun f hf ↦ ?_⟩
  have hae : ∀ᵐ w ∂volume.restrict (closedBall (0 : ℂ) ρ₀),
      ‖g.cylinderNodeForm hr Ψ Φ κ e f w‖ ≤
        ‖K • f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)‖ := by
    refine ae_restrict_of_forall_mem measurableSet_closedBall fun w hw ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hK0]
    exact hle f w hw
  calc _ ≤ eLpNorm (K • fun w ↦ f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)) r
          (volume.restrict (closedBall (0 : ℂ) ρ₀)) :=
        eLpNorm_mono_ae (aestronglyMeasurable_cylinderNodeForm he hκ hΦΨ hf) hae
    _ = ENNReal.ofReal K * eLpNorm (fun w ↦ f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)) r
          (volume.restrict (closedBall (0 : ℂ) ρ₀)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK0]
    _ ≤ ENNReal.ofReal K * (C * eLpNorm f r stripMeasure) := by gcongr; exact hCle f
    _ = _ := (mul_assoc _ _ _).symm

end Disc

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
