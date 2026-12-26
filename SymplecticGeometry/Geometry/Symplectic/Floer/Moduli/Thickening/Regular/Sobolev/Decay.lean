/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.PointwiseBound
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Window
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic

/-!
# Linear exponential decay in a cylinder frame

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory,
with coefficient field `Φ.frameCoeff` and limit loops `Φ.limitLoopAtBot`, `Φ.limitLoopAtTop`. Take
a `1`-periodic `C¹` map `ζ : ℝ × ℝ → F`, bounded near an end, on which the operator of
`Φ.frameCoeff` decays like `e^{-ν |s|}` there. If `0 ≤ μ ≤ ν` and the loops
`Φ.limitLoopAtTop - δ i` (at `+∞`), resp. `Φ.limitLoopAtBot + δ i` (at `-∞`), have return maps
without eigenvalue one for every `δ ∈ [0, μ]`, then `ζ` decays pointwise like `e^{-μ |s|}` near
that end, and so does the `Lᵖ` norm of its jet on unit windows, for every `p < ∞`.

## Main results

* `CylinderFrame.exists_norm_le_mul_exp_atTop`,
  `CylinderFrame.exists_norm_le_mul_exp_atBot`: the pointwise bounds.
* `CylinderFrame.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top`,
  `CylinderFrame.exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top`: the window `Lᵖ` bounds on
  `jet ζ`.

## Proof

These are the general statements of `Floer/ExponentialDecay/`,
`SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop` and
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top` and their versions at
`-∞`, for the field `a = Φ.frameCoeff` and the loop `S = Φ.limitLoopAtTop`, resp.
`Φ.limitLoopAtBot`. Their hypotheses on `a` and `S` are the principal part
(`CylinderFrame.frameCoeff_apply_zero_fst`) and the period one
(`CylinderFrame.frameCoeff_add_one`) of the field, its limits uniformly in `t ∈ [0, 1]`
(`CylinderFrame.tendstoUniformlyOn_frameCoeff_atTop` and `_atBot`), and the infinitesimal
symplecticity of the limit loops (`CylinderFrame.im_inner_limitLoopAtTop_add_eq_zero` and
`_atBot`).

The decay of solutions of the linear equation at a nondegenerate end is a linear version of the
decay results of Salamon's lectures [Salamon1999]. No copy of the lectures that is legally free
to read was found, so neither the statements nor the proofs here were compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Set MeasureTheory TauCeti
open TauCeti.StripSobolev (jet)
open scoped ENNReal

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

/-- **Pointwise exponential decay in a frame at `+∞`.** Let `0 ≤ μ ≤ ν`, with the loops
`Φ.limitLoopAtTop - δ i` nondegenerate for every `δ ∈ [0, μ]`. If `ζ` is `C¹`, of period one in
`t`, bounded for `s ≥ s₀`, and the operator of `Φ.frameCoeff` on it is at most `C e^{-ν s}` there,
then `‖ζ z‖ ≤ C' e^{-μ s}` for `s ≥ s₀`. -/
theorem exists_norm_le_mul_exp_atTop {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.limitLoopAtTop t - δ • Complex.I • ContinuousLinearMap.id ℝ F) 1) :
        F →ₗ[ℝ] F)) ≠ 0)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖Φ.frameCoeff z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ C' * Real.exp (-μ * z.1) := by
  have := Φ.finiteDimensional
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop
    Φ.im_inner_limitLoopAtTop_add_eq_zero hμ hμν
    (fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ))
    Φ.frameCoeff_add_one Φ.frameCoeff_apply_zero_fst Φ.tendstoUniformlyOn_frameCoeff_atTop hζ
    hζper hM hC

/-- **Pointwise exponential decay in a frame at `-∞`.** Let `0 ≤ μ ≤ ν`, with the loops
`Φ.limitLoopAtBot + δ i` nondegenerate for every `δ ∈ [0, μ]`. If `ζ` is `C¹`, of period one in
`t`, bounded for `s ≤ s₀`, and the operator of `Φ.frameCoeff` on it is at most `C e^{ν s}` there,
then `‖ζ z‖ ≤ C' e^{μ s}` for `s ≤ s₀`. -/
theorem exists_norm_le_mul_exp_atBot {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.limitLoopAtBot t + δ • Complex.I • ContinuousLinearMap.id ℝ F) 1) :
        F →ₗ[ℝ] F)) ≠ 0)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖Φ.frameCoeff z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ C' * Real.exp (μ * z.1) := by
  have := Φ.finiteDimensional
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact SymplecticGeometry.Floer.exists_norm_le_mul_exp_atBot
    Φ.im_inner_limitLoopAtBot_add_eq_zero hμ hμν
    (fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ))
    Φ.frameCoeff_add_one Φ.frameCoeff_apply_zero_fst Φ.tendstoUniformlyOn_frameCoeff_atBot hζ
    hζper hM hC

/-- **Window `Lᵖ` bounds in a frame at `+∞`.** Under the hypotheses of
`CylinderFrame.exists_norm_le_mul_exp_atTop`, for every `r < ∞`, in particular every
`1 ≤ r < ∞`, there is `C_r` such that the `Lʳ` norm of `jet ζ` on the window
`[s, s + 1] × [0, 1]` is at most `C_r e^{-μ s}` for every `s ≥ s₀`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.limitLoopAtTop t - δ • Complex.I • ContinuousLinearMap.id ℝ F) 1) :
        F →ₗ[ℝ] F)) ≠ 0)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖Φ.frameCoeff z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1))
    {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ∃ Cr : ℝ, ∀ s ≥ s₀, eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cr * Real.exp (-μ * s)) := by
  have := Φ.finiteDimensional
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top
    Φ.im_inner_limitLoopAtTop_add_eq_zero
    hμ hμν (fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ))
    Φ.frameCoeff_add_one Φ.frameCoeff_apply_zero_fst
    Φ.tendstoUniformlyOn_frameCoeff_atTop hζ hζper hM hC hr

/-- **Window `Lᵖ` bounds in a frame at `-∞`.** Under the hypotheses of
`CylinderFrame.exists_norm_le_mul_exp_atBot`, for every `r < ∞`, in particular every
`1 ≤ r < ∞`, there is `C_r` such that the `Lʳ` norm of `jet ζ` on the window
`[s, s + 1] × [0, 1]` is at most `C_r e^{μ s}` for every `s ≤ s₀ - 1`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.limitLoopAtBot t + δ • Complex.I • ContinuousLinearMap.id ℝ F) 1) :
        F →ₗ[ℝ] F)) ≠ 0)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖Φ.frameCoeff z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1))
    {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ∃ Cr : ℝ, ∀ s ≤ s₀ - 1, eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cr * Real.exp (μ * s)) := by
  have := Φ.finiteDimensional
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top
    Φ.im_inner_limitLoopAtBot_add_eq_zero
    hμ hμν (fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ))
    Φ.frameCoeff_add_one Φ.frameCoeff_apply_zero_fst
    Φ.tendstoUniformlyOn_frameCoeff_atBot hζ hζper hM hC hr

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
