/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.ChartLp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckReadBack
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.Complex.OperatorNorm

/-!
# The one-form of a cylinder component read in the centred coordinate of a node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, and `e` a branch of `x.domain` whose source is a cylinder `x.domain.cylinders i`. An
element of the codomain of the weighted realization `x.sobolevL Φ 𝒜 κ r` has on this cylinder a
component `f : ℝ × ℝ → F`, read with period one in `t`, which stands for the `(0,1)`-form on the
cylinder whose value on `∂_s` at `(s, t)` is `e^{-κ(s)} Φ i (s, t) (f (s, t))`; its value on `∂_t`
is then `-i` times that, the complex structure being carried by the frame `Φ i`
(`CylinderFrame.apply_I_smul`), as for the read-backs of `(0,1)`-forms in
`GluingParam.cylinderCoreForm_apply_zero_one`. In the coordinates `(s, t)` this is Tau Ceti's
antilinear map `ContinuousLinearMap.antilinearOfOneL`, `w ↦ conj w • v`, read on `ℝ × ℝ` through
`Complex.equivRealProdCLM`. This file reads that one-form in the coordinate `w` centred at the
moved flag point of `e`, as `Gluing/BubbleNodeSeminorm.lean` reads the one-forms of the glued
domain, and bounds it on a closed disc `‖w‖ ≤ ρ₀`.

Let `q = (g.sideMoebius e).cylinderChart`, the chart
`Matrix.GeneralLinearGroup.cylinderChart` of `Analysis/SpecialFunctions/Complex/MoebiusLog.lean`.
The one-form `GluingParam.cylinderNodeForm` is, at `w`, the formula above at `q w`, composed with
the derivative of `q` at `w` and followed by `(Ψ z)⁻¹`, where `Ψ` is a frame of the glued domain
and `z = GluingParam.centeredIncl hr e w` is the point of the glued domain over `w`. It is linear
in `f`. If `g.sideMoebius e` sends the disc into `ℂ \ {0}`, then `q w` are cylinder coordinates
of `z` in the coordinate of the class of the glued domain that contains the source of `e`
(`GluingParam.neckSide_eq_mk_cylinderExp`). These are the coordinates of the cylinder
`x.domain.cylinders i` only for the gluing parameter `g = 0` and a branch `e` whose source is that
cylinder, and only then is `Φ i (q w)` a frame at the point of `M` over `z`: in that case, and
only in that case, `GluingParam.cylinderNodeForm` is the one-form of the cylinder component. For
other `g` and `e` it is just the formula.

`w ↦ f ((q w).1, Int.fract (q w).2)` is controlled by `f`
(`Analysis/Sobolev/Cylinder/ChartLp.lean`).
When the weight `κ` is continuous and the change of frame `w ↦ (Ψ z)⁻¹ ∘ Φ i (q w)` is continuous
on the disc, the rest of the one-form is a continuous factor on a compact set, which gives its
measurability, a pointwise bound by that reading and the `Lʳ` bound on the disc by the `Lʳ` norm
of `f`. The change of frame is asked to be continuous rather than each frame: a frame of the
tangent bundle is continuous as a map into the bundle, not as a map with values in its model
space `E`, while two frames at the same points of `M` differ by a map that is continuous when both
are. These statements hold for every gluing parameter and every branch.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderNodeForm`: the formula of the
  one-form of a cylinder component in the centred coordinate of `e`, linear in the component.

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
open ContinuousLinearMap (antilinearOfOneL)
open TauCeti.StripSobolev (stripMeasure)
open Matrix.GeneralLinearGroup (closedBall_subset_moebiusLogDomain continuousOn_cylinderChartDeriv
  hasFDerivWithinAt_cylinderChart injOn_cylinderChart isInvertible_cylinderChartDeriv)
open scoped ENNReal Manifold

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

namespace GluingParam

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-! ### The one-form -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E)
  {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) (κ : ℝ → ℝ)
/-- **The one-form of a cylinder component in the centred coordinate of a node**: for a function
`f : ℝ × ℝ → F`, read with period one in `t`, the one-form on `ℂ` whose value at `w` is
`e^{-κ(s)} (Ψ z)⁻¹ ∘ Φ (s, t) ∘ antilinearOfOneL F (f (s, t')) ∘ P ∘ Dq w`, where
`q = (g.sideMoebius e).cylinderChart`, `(s, t) = q w`, `t' = Int.fract t`,
`P = Complex.equivRealProdCLM.symm` sends `(a, b)` to `a + b i`, and `z = g.centeredIncl hr e w`
is the point of the glued domain over `w`. It is linear in `f`.

For the gluing parameter `0` and a branch `e` whose source is the cylinder `x.domain.cylinders i`,
`q w` are the coordinates of `z` on that cylinder, and this is the one-form of the component `f`
read in the centred coordinate. For other `g` and `e`, `Φ (q w)` is a frame at another point of
`M`, and the definition is only the formula. -/
def cylinderNodeForm (e : x.domain.Flag × Bool) : (ℝ × ℝ → F) →ₗ[ℝ] ℂ → ℂ →L[ℝ] F where
  toFun f w := Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
    ((((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
        (Φ ((g.sideMoebius e).cylinderChart w))).comp
      ((antilinearOfOneL F (f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2))).comp
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
          ((g.sideMoebius e).cylinderChartDeriv w))))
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
        ((antilinearOfOneL F (f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2))).comp
          ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
            ((g.sideMoebius e).cylinderChartDeriv w)))) :=
  (rfl)

/-- The value of the one-form at `w` on a vector `u`: with `(a, b) = Dq w u`, it is
`e^{-κ(s)} (Ψ z)⁻¹ (Φ (s, t) ((a - b i) • f (s, t')))`. -/
theorem cylinderNodeForm_apply_apply (e : x.domain.Flag × Bool) (f : ℝ × ℝ → F) (w u : ℂ) :
    g.cylinderNodeForm hr Ψ Φ κ e f w u = Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) •
      (Ψ (g.centeredIncl hr e w)).symm (Φ ((g.sideMoebius e).cylinderChart w)
        ((starRingEnd ℂ) (Complex.equivRealProdCLM.symm
            ((g.sideMoebius e).cylinderChartDeriv w u)) •
          f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2))) := by
  rw [cylinderNodeForm_apply]
  simp only [IsSMulApply.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.antilinearOfOneL_apply_apply, ContinuousLinearEquiv.coe_coe]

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
  have hPD := ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℂ)
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).continuous.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable (μ := volume) measurableSet_closedBall)
  have h₁ := (ContinuousLinearMap.compL ℝ ℂ ℂ F).aestronglyMeasurable_comp₂
    ((antilinearOfOneL F).continuous.comp_aestronglyMeasurable hv) hPD
  have h₂ := (ContinuousLinearMap.compL ℝ ℂ F F).aestronglyMeasurable_comp₂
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
  set L : F →L[ℝ] ℂ →L[ℝ] F := antilinearOfOneL F
  set P : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  refine ⟨max C 0 * (‖L‖ * ‖P‖), by positivity, fun f w hw ↦ ?_⟩
  have hCw := (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans ((hC w hw).trans (le_max_left C 0)))
  rw [cylinderNodeForm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) *
        (‖((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
          (Φ ((g.sideMoebius e).cylinderChart w))‖ *
        ((‖L‖ * ‖f (((g.sideMoebius e).cylinderChart w).1,
            Int.fract ((g.sideMoebius e).cylinderChart w).2)‖) *
          (‖P‖ * ‖(g.sideMoebius e).cylinderChartDeriv w‖))) := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = (Real.exp (-κ ((g.sideMoebius e).cylinderChart w).1) *
        ‖((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
          (Φ ((g.sideMoebius e).cylinderChart w))‖ *
        ‖(g.sideMoebius e).cylinderChartDeriv w‖) * (‖L‖ * ‖P‖) *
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
  obtain ⟨K, -, hle⟩ := exists_norm_cylinderNodeForm_le he hκ hΦΨ
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_comp_fract_le hK
    (fun _ ↦ hasFDerivWithinAt_cylinderChart he) hD (injOn_cylinderChart he)
    (fun w hw ↦ isInvertible_cylinderChartDeriv he hw) (F := F) r
  refine ⟨ENNReal.ofReal K * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun f hf ↦ ?_⟩
  calc _ ≤ ENNReal.ofReal K * eLpNorm (fun w ↦ f (((g.sideMoebius e).cylinderChart w).1,
          Int.fract ((g.sideMoebius e).cylinderChart w).2)) r
          (volume.restrict (closedBall (0 : ℂ) ρ₀)) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_cylinderNodeForm he hκ hΦΨ hf)
          (ae_restrict_of_forall_mem measurableSet_closedBall fun w hw ↦ hle f w hw) r
    _ ≤ ENNReal.ofReal K * (C * eLpNorm f r stripMeasure) := by gcongr; exact hCle f
    _ = _ := (mul_assoc _ _ _).symm

end Disc

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
