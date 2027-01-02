/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.ChartLp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNodeSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.Complex.OperatorNorm
import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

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

At the gluing parameter `0`, for a branch `e` whose source is the cylinder `i`, the one-form is
the framed read-back `GluingParam.neckFrameForm` of `Gluing/BubbleNodeSeminorm.lean`, pulled
back along the neck coordinates `Complex.neckExp ρ₀`, almost everywhere on the end
`[0, ∞) × [0, 1]`, for a one-form `η` of the glued domain and a component `f` related as
`GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass` takes them, when `η` read in `Φ` is a
`(0,1)`-form near the node. At a point `w` of the disc, the read-back is the value of `η` at
`B • w`, `B = g.sideMoebius e`, on the image of a vector under the derivative of the Möbius
transformation; since `B • w = exp (2π (q w))`, that derivative is the derivative of the
cylinder coordinates composed with that of `q`
(`Matrix.GeneralLinearGroup.mfderiv_smul_coe_eq_cylinderExpDeriv`, checked on the formula of
Tau Ceti's `OnePoint.mfderiv_smul_coe_apply`), and the `(0,1)` property turns the value on the
image of `(a, b)` into `a - b i` times the value on `∂_s`, which the relation gives in terms of
`f`. The relation holds almost everywhere for the strip measure, and
`SymplecticGeometry.ae_restrict_comp_fract_of_ae_restrict` and
`SymplecticGeometry.quasiMeasurePreserving_neckExp` carry it to the disc and then to the end.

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
* `Matrix.GeneralLinearGroup.mfderiv_smul_coe_eq_cylinderExpDeriv`: the derivative of a Möbius
  transformation on the closed disc, in cylinder coordinates.
* `GluingParam.ae_neckFrameForm_zero_eq_cylinderNodeForm_comp`: at the gluing parameter `0`, the
  framed read-back to the side of a cylinder agrees almost everywhere on the end with the
  one-form of the cylinder component, pulled back along the neck coordinates.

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
open scoped ENNReal Manifold TauCeti.ComplexManifold

namespace Matrix.GeneralLinearGroup

/-- **The derivative of a Möbius transformation in cylinder coordinates**: on the closed disc that
`A` sends into `ℂ \ {0}`, the derivative of `z ↦ A • z` on the Riemann sphere at `w`, on a vector
`u`, is the derivative `OnePoint.cylinderExpDeriv` of the cylinder coordinates at
`A.cylinderChart w`, on the image of `u` under the derivative `A.cylinderChartDeriv w` of the
chart. This is the chain rule for `A • w = exp (2π (s + i t))`,
`(s, t) = A.cylinderChart w` (`Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart`),
checked on the formula `det A / (c w + d)²` of Tau Ceti's `OnePoint.mfderiv_smul_coe_apply`. -/
theorem mfderiv_smul_coe_eq_cylinderExpDeriv {A : GL (Fin 2) ℂ} {ρ : ℝ}
    (hA : ∀ w ∈ closedBall (0 : ℂ) ρ,
      A • (w : OnePoint ℂ) ≠ OnePoint.infty ∧ A • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) (u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A • · : OnePoint ℂ → OnePoint ℂ) w u : ℂ) =
      OnePoint.cylinderExpDeriv (A.cylinderChart w) (A.cylinderChartDeriv w u) := by
  have hden : A 1 0 * w + A 1 1 ≠ 0 := mt OnePoint.smul_some_eq_infty_iff.2 (hA w hw).1
  have hnum : A 0 0 * w + A 0 1 ≠ 0 := by
    intro h0
    have h := (hA w hw).2
    rw [OnePoint.smul_coe_of_ne_zero hden, h0, zero_div] at h
    exact h rfl
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := by
    simpa using (norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw)
  have hd : A 1 1 ≠ 0 := by simpa using (mt OnePoint.smul_some_eq_infty_iff.2 (hA 0 h0).1)
  have hb : A 0 1 ≠ 0 := by
    intro hb0
    have h := (hA 0 h0).2
    rw [OnePoint.smul_coe_of_ne_zero (by simpa using hd)] at h
    simp [hb0] at h
  rw [OnePoint.mfderiv_smul_coe_apply A hden u, OnePoint.cylinderExpDeriv_apply,
    cylinderChartDeriv_apply, cylinderChart_fst, cylinderChart_snd,
    Complex.cylinderExp_re_div_im_div, exp_moebiusLog hA hw, moebiusLogDeriv_def,
    Matrix.det_fin_two]
  simp only [Complex.equivRealProdCLM_apply]
  rw [Complex.re_add_im]
  have e1 : A 0 0 / A 0 1 / (1 + A 0 0 / A 0 1 * w) = A 0 0 / (A 0 0 * w + A 0 1) := by
    rw [show 1 + A 0 0 / A 0 1 * w = (A 0 0 * w + A 0 1) / A 0 1 by field_simp; ring,
      div_div_div_cancel_right₀ hb]
  have e2 : A 1 0 / A 1 1 / (1 + A 1 0 / A 1 1 * w) = A 1 0 / (A 1 0 * w + A 1 1) := by
    rw [show 1 + A 1 0 / A 1 1 * w = (A 1 0 * w + A 1 1) / A 1 1 by field_simp; ring,
      div_div_div_cancel_right₀ hd]
  rw [e1, e2]
  field_simp
  ring

end Matrix.GeneralLinearGroup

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


/-! ### The framed read-back at the gluing parameter `0` -/

namespace GluingParam

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  {Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E}
  {i : Fin (x.domain.length + 1)} {Φ : x.CylinderFrame i F} {κ : ℝ → ℝ}

/-- **At the gluing parameter `0`, the framed read-back of a one-form at a node on the side of a
cylinder is the one-form of the cylinder component**: let `e` be a branch whose source is the
cylinder `x.domain.cylinders i`, `0 < ρ₀`, and suppose that `B = (0 : x.GluingParam).sideMoebius e`
sends the closed disc of radius `ρ₀` into `ℂ \ {0}`; write `q = B.cylinderChart`. Let `η` be a
one-form of the glued domain of the parameter `0` such that, at each point `exp (2π (q w))` of the
class of the cylinder `i` over the disc, `(Φ (q w))⁻¹ ∘ η` is a `(0,1)`-form. Let `f` agree almost
everywhere, for the strip measure on a set `S` that contains the points
`((q w).1, Int.fract (q w).2)` of the disc, with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (η (∂_s))`, the value of
`η` on `∂_s` in the class of the cylinder `i` at `e^{2π(s + i t)}`, read in `Φ` and weighted by
`κ`: this is the relation of `GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass`. Then for
almost every `p` of the end `[0, ∞) × [0, 1]`, the framed read-back
`GluingParam.neckFrameForm hr Ψ ρ₀ e η` at `p` is the one-form
`GluingParam.cylinderNodeForm hr Ψ Φ κ e f` at `Complex.neckExp ρ₀ p`, composed with the
derivative of `Complex.neckExp ρ₀` at `p`. -/
theorem ae_neckFrameForm_zero_eq_cylinderNodeForm_comp {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {e : x.domain.Flag × Bool}
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {η : ∀ (_ : ((0 : x.GluingParam).glueDomain hr).V) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E}
    (hη : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      OnePoint.almostComplexStructure.IsZeroOneForm (V := fun _ ↦ F)
        (((Φ.toEquiv (((0 : x.GluingParam).sideMoebius e).cylinderChart w)).symm :
            E →L[ℝ] F).comp
          (η ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
            ((Complex.cylinderExp
              ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).1,
                ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).2 :
                  AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ))))
    {S : Set (ℝ × ℝ)}
    (hS : MapsTo (fun w ↦ ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).1,
      Int.fract (((0 : x.GluingParam).sideMoebius e).cylinderChart w).2)) (closedBall 0 ρ₀) S)
    {f : ℝ × ℝ → F}
    (hf : ∀ᵐ q ∂stripMeasure.restrict S,
      f q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (η ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0)))) :
    ∀ᵐ p ∂cylinderEndMeasure, (0 : x.GluingParam).neckFrameForm hr Ψ ρ₀ e η p =
      ((0 : x.GluingParam).cylinderNodeForm hr Ψ Φ κ e f (Complex.neckExp ρ₀ p)).comp
        (fderiv ℝ (Complex.neckExp ρ₀) p) := by
  set B := (0 : x.GluingParam).sideMoebius e
  have hdisc := ae_restrict_comp_fract_of_ae_restrict (isCompact_closedBall (0 : ℂ) ρ₀)
    (fun _ ↦ hasFDerivWithinAt_cylinderChart he)
    (continuousOn_cylinderChartDeriv.mono (closedBall_subset_moebiusLogDomain he))
    (injOn_cylinderChart he) (fun w hw ↦ isInvertible_cylinderChartDeriv he hw) hS hf
  have hend : ∀ᵐ p ∂cylinderEndMeasure, p ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    rw [cylinderEndMeasure_def]
    exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Icc)
  filter_upwards [(quasiMeasurePreserving_neckExp hρ₀).ae hdisc, hend] with p hp hp0
  have hw : Complex.neckExp ρ₀ p ∈ closedBall (0 : ℂ) ρ₀ :=
    Complex.neckExp_mem_closedBall hρ₀.le hp0.1
  set Q := B.cylinderChart (Complex.neckExp ρ₀ p)
  set c := (0 : x.GluingParam).coreClass hr (x.domain.cylinders i)
  set Z : OnePoint ℂ :=
    ((Complex.cylinderExp (Q.1, (Q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
  -- The values of `η` at equal classes, points and vectors agree. The vectors are taken as
  -- complex numbers, so that the statement does not depend on the points through their
  -- tangent spaces, which are all `ℂ`.
  have hcongr : ∀ (c c' : ((0 : x.GluingParam).glueDomain hr).V) (_ : c = c')
      (z z' : OnePoint ℂ) (_ : z = z') (v v' : ℂ) (_ : v = v'), η c z v = η c' z' v' := by
    rintro c _ rfl z _ rfl v _ rfl
    rfl
  -- The relation at the point `(s, Int.fract t)` of the strip, read at `(s, t)` through the
  -- periodicity of `Φ` and of the cylinder coordinates.
  have hfr : (Φ.toEquiv (Q.1, Int.fract Q.2)).symm
      (η c ((Complex.cylinderExp (Q.1, ((Int.fract Q.2 : ℝ) : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)
        (OnePoint.cylinderExpDeriv (Q.1, Int.fract Q.2) (1, 0))) =
      (Φ.toEquiv Q).symm (η c Z (OnePoint.cylinderExpDeriv Q (1, 0))) := by
    have h1 : Φ.toEquiv (Q.1, Int.fract Q.2) = Φ.toEquiv Q :=
      Function.Periodic.apply_fract (f := fun t ↦ Φ.toEquiv (Q.1, t))
        (fun t ↦ Φ.toEquiv_add_one Q.1 t) Q.2
    rw [h1]
    exact congrArg _ (hcongr _ _ rfl _ _ (by simp [Z]) _ _
      (by rw [OnePoint.cylinderExpDeriv_apply, OnePoint.cylinderExpDeriv_apply,
        AddCircle.coe_fract]))
  -- The `(0,1)` property: the value of `η` on the image of `v = (a, b)` under the derivative of
  -- the cylinder coordinates is `Φ ((a - b i) • Φ⁻¹ (η (∂_s)))`.
  have hzo := OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm (hη _ hw)
  have hcyl (v : ℝ × ℝ) : η c Z (OnePoint.cylinderExpDeriv Q v) =
      Φ Q ((starRingEnd ℂ) (Complex.equivRealProdCLM.symm v) •
        (Φ.toEquiv Q).symm (η c Z (OnePoint.cylinderExpDeriv Q (1, 0)))) := by
    have hv : OnePoint.cylinderExpDeriv Q v =
        v.1 • OnePoint.cylinderExpDeriv Q (1, 0) + v.2 • OnePoint.cylinderExpDeriv Q (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [← Φ.apply_toEquiv_symm_apply Q (η c Z _), hv, map_add, map_smul, map_smul, map_add,
      map_smul, map_smul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hzo
    have hconj (y : F) : (starRingEnd ℂ) (Complex.equivRealProdCLM.symm v) • y =
        v.1 • y + v.2 • -(Complex.I • y) := by
      simp only [Complex.equivRealProdCLM_symm_apply, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, add_smul, mul_smul, Complex.coe_smul, neg_smul, smul_neg, mul_neg]
    rw [hzo, hconj]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  -- The two derivatives of the neck coordinates agree as complex numbers; the multiplication on
  -- the left is that of the tangent space, which is that of `ℂ` by definition.
  have hN : (OnePoint.neckExpDeriv ρ₀ p a : ℂ) = fderiv ℝ (Complex.neckExp ρ₀) p a :=
    (OnePoint.neckExpDeriv_apply ρ₀ p a).trans
      (by rw [Complex.fderiv_neckExp_apply]; ring_nf; rfl)
  have hL := hcongr ((0 : x.GluingParam).coreClass hr
      ((serreGraph (0 : x.GluingParam).deformDomain.data).src e)) c (by rw [hsrc]) _ _
    (Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart he hw) _ _
    ((Matrix.GeneralLinearGroup.mfderiv_smul_coe_eq_cylinderExpDeriv he hw
      (OnePoint.neckExpDeriv ρ₀ p a)).trans
      (congrArg (fun u : ℂ ↦ (OnePoint.cylinderExpDeriv Q (B.cylinderChartDeriv
        (Complex.neckExp ρ₀ p) u) : ℂ)) hN))
  rw [neckFrameForm_apply, neckForm_apply_eq_classForm, classForm_apply,
    ContinuousLinearMap.comp_apply, cylinderNodeForm_apply_apply, hp, neckSide_eq_centeredIncl,
    Prod.mk.eta, hL, hcyl, hfr, smul_comm _ (Real.exp _), map_smul (Φ Q) (Real.exp (κ Q.1)),
    map_smul (Ψ _).symm (Real.exp (κ Q.1)), smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
