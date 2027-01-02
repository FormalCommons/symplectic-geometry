/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Analysis.Sobolev.Strip.WindowDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.PointwiseBound
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Window
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic

/-!
# Linear exponential decay for the weighted coefficient field of a cylinder frame

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
and `κ : ℝ → ℝ` a weight whose slope `κ'` tends to `δ` at `+∞`, resp. to `-δ` at `-∞`. The
weighted coefficient field `Φ.weightedCoeff κ = Φ.frameCoeff - κ' • fst` then tends near that
end to the stationary field of the shifted limit loop `Φ.shiftedLimitLoopAtTop δ`, resp.
`Φ.shiftedLimitLoopAtBot δ`. This file proves for this field the decay results that
`Sobolev/Decay.lean` proves for `Φ.frameCoeff`: if the operator of `Φ.weightedCoeff κ` on a
`1`-periodic `C¹` map `ζ`, bounded near the end, decays like `e^{-ν |s|}` there, and the shifted
loops of every shift in `[δ, δ + μ]` are nondegenerate, where `0 ≤ μ ≤ ν`, then `ζ` decays like
`e^{-μ |s|}` there, pointwise and in `Lʳ` on unit windows for every `r < ∞`.

For an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) such a `μ > 0` always exists,
so the solutions of the homogeneous weighted equation decay at some positive rate.

## Main results

* `CylinderFrame.tendstoUniformlyOn_weightedCoeff_atTop`,
  `CylinderFrame.tendstoUniformlyOn_weightedCoeff_atBot`: the limits of the weighted field,
  uniformly in `t ∈ [0, 1]`.
* `CylinderFrame.exists_norm_le_mul_exp_atTop_of_weightedCoeff`,
  `CylinderFrame.exists_norm_le_mul_exp_atBot_of_weightedCoeff`: the pointwise bounds.
* `CylinderFrame.exists_eLpNorm_jet_le_mul_exp_atTop_of_weightedCoeff`,
  `CylinderFrame.exists_eLpNorm_jet_le_mul_exp_atBot_of_weightedCoeff`: the window `Lʳ` bounds
  on `jet ζ`.
* `IsAdmissibleWeight.exists_pos_isNondegenerateDysonSeriesLeft_shiftedLimitLoop`:
  an admissible weight of rate `δ` keeps the shifted loops nondegenerate on some `[δ, δ + μ]`,
  `μ > 0`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_pos_decay`: for an admissible weight, the
  solutions of the homogeneous weighted equation decay at both ends at one positive rate,
  pointwise and on windows.
* `ThickenedTrajectory.IsAdmissibleWeight.memLp_jet_of_weightedCoeff_jet_eq_zero`: the jet of a
  bounded `C¹` solution of the homogeneous weighted equation, of period one in `t`, lies in `Lᵖ`
  of the strip for every `0 < p < ∞`.

## Proof

As in `Sobolev/Decay.lean`, these are the general statements of `Floer/ExponentialDecay/`,
`SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop` and
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top` and their versions at
`-∞`, now for the field `a = Φ.weightedCoeff κ` and the loop `S = Φ.shiftedLimitLoopAtTop δ`,
resp. `Φ.shiftedLimitLoopAtBot δ`. Shifting `S` once more by `∓δ' i` gives the shifted loop of
`δ + δ'`, so the nondegeneracy that those statements ask of `S` is that of the shifted loops of
the shifts in `[δ, δ + μ]`.

The decay of solutions of the linear equation at a nondegenerate end is a linear version of the
decay results of Salamon's lectures [Salamon1999]. No copy of the lectures that is legally free
to read was found, so neither the statements nor the proofs here were compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Set Filter MeasureTheory TauCeti
open TauCeti.StripSobolev (jet)
open scoped ENNReal Topology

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The weighted coefficient field at `+∞`, uniformly in `t`.** If the slope `κ'` of the weight
tends to `δ` at `+∞`, then as `s → +∞` the field `Φ.weightedCoeff κ` tends, uniformly for
`t ∈ [0, 1]`, to Tau Ceti's field of the stationary operator `∂ₛ + i (∂ₜ - S_t)`
of the shifted limit loop `S = Φ.shiftedLimitLoopAtTop δ`. -/
theorem tendstoUniformlyOn_weightedCoeff_atTop [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Tendsto (deriv κ) atTop (𝓝 δ)) :
    TendstoUniformlyOn (fun s t ↦ Φ.weightedCoeff κ (s, t))
      (fun t ↦ Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.shiftedLimitLoopAtTop δ t) (0, t)) atTop (Icc 0 1) := by
  simp_rw [stationaryJetCoeff_shiftedLimitLoopAtTop]
  refine (Φ.tendstoUniformlyOn_frameCoeff_atTop.sub
    ((hκ.smul_const (ContinuousLinearMap.fst ℝ F (F × F))).tendstoUniformlyOn_const _)).congr
    (.of_forall fun s t _ ↦ ?_)
  simp [weightedCoeff_apply]

/-- **The weighted coefficient field at `-∞`, uniformly in `t`.** If the slope `κ'` of the weight
tends to `-δ` at `-∞`, then as `s → -∞` the field `Φ.weightedCoeff κ` tends, uniformly for
`t ∈ [0, 1]`, to Tau Ceti's field of the stationary operator `∂ₛ + i (∂ₜ - S_t)`
of the shifted limit loop `S = Φ.shiftedLimitLoopAtBot δ`. -/
theorem tendstoUniformlyOn_weightedCoeff_atBot [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Tendsto (deriv κ) atBot (𝓝 (-δ))) :
    TendstoUniformlyOn (fun s t ↦ Φ.weightedCoeff κ (s, t))
      (fun t ↦ Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.shiftedLimitLoopAtBot δ t) (0, t)) atBot (Icc 0 1) := by
  simp_rw [stationaryJetCoeff_shiftedLimitLoopAtBot]
  have hκ' : Tendsto (fun s ↦ -deriv κ s) atBot (𝓝 δ) := by simpa using hκ.neg
  refine (Φ.tendstoUniformlyOn_frameCoeff_atBot.add
    ((hκ'.smul_const (ContinuousLinearMap.fst ℝ F (F × F))).tendstoUniformlyOn_const _)).congr
    (.of_forall fun s t _ ↦ ?_)
  simp only [Pi.add_apply, weightedCoeff_apply, sub_eq_add_neg]
  -- `Tendsto.smul_const` gives the scalar action by another instance path, so `neg_smul` only
  -- applies up to defeq of the instances.
  exact congrArg (Φ.frameCoeff (s, t) + ·)
    (neg_smul (deriv κ s) (ContinuousLinearMap.fst ℝ F (F × F)))

/-- If the shifted limit loops at `+∞` are nondegenerate for every shift in a set `s`, then so is
the loop `Φ.shiftedLimitLoopAtTop δ₁ - δ₂ i` whenever `δ₁ + δ₂ ∈ s`, for `δ₂` of either sign:
it is the shifted loop of `δ₁ + δ₂`. With `δ₂` ranging over an interval, this gives the
nondegeneracy hypotheses of the decay statements of `Floer/ExponentialDecay/`. -/
theorem isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop_sub_smul {s : Set ℝ}
    (hdet : ∀ δ' ∈ s, IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1)
    {δ₁ δ₂ : ℝ} (h : δ₁ + δ₂ ∈ s) :
    IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ₁ t - δ₂ • Complex.I • ContinuousLinearMap.id ℝ F)
        1 := by
  simpa only [shiftedLimitLoopAtTop_apply_sub_smul] using hdet _ h

/-- If the shifted limit loops at `-∞` are nondegenerate for every shift in a set `s`, then so is
the loop `Φ.shiftedLimitLoopAtBot δ₁ + δ₂ i` whenever `δ₁ + δ₂ ∈ s`, for `δ₂` of either sign:
it is the shifted loop of `δ₁ + δ₂`. With `δ₂` ranging over an interval, this gives the
nondegeneracy hypotheses of the decay statements of `Floer/ExponentialDecay/`. -/
theorem isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot_add_smul {s : Set ℝ}
    (hdet : ∀ δ' ∈ s, IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1)
    {δ₁ δ₂ : ℝ} (h : δ₁ + δ₂ ∈ s) :
    IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ₁ t + δ₂ • Complex.I • ContinuousLinearMap.id ℝ F)
        1 := by
  simpa only [shiftedLimitLoopAtBot_apply, add_smul, add_assoc] using hdet _ h

/-- **Pointwise exponential decay for the weighted field at `+∞`.** Let `κ'` tend to `δ` at
`+∞`, let `0 ≤ μ ≤ ν`, and let the shifted limit loops `Φ.shiftedLimitLoopAtTop δ'` be
nondegenerate for every `δ' ∈ [δ, δ + μ]`. If `ζ` is `C¹`, of period one in `t`, bounded for
`s ≥ s₀`, and the operator of `Φ.weightedCoeff κ` on it is at most `C e^{-ν s}` there, then
`‖ζ z‖ ≤ C' e^{-μ s}` for `s ≥ s₀`. -/
theorem exists_norm_le_mul_exp_atTop_of_weightedCoeff {κ : ℝ → ℝ} {δ μ ν : ℝ}
    (hκ : Tendsto (deriv κ) atTop (𝓝 δ)) (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖Φ.weightedCoeff κ z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ C' * Real.exp (-μ * z.1) := by
  have := Φ.finiteDimensional_complex
  exact SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop
    (Φ.im_inner_shiftedLimitLoopAtTop_add_eq_zero δ) hμ hμν
    (fun _ h ↦ Φ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop_sub_smul hdet
      ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Φ.weightedCoeff_add_one κ)
    (Φ.weightedCoeff_apply_zero_fst κ) (Φ.tendstoUniformlyOn_weightedCoeff_atTop hκ) hζ hζper
    hM hC

/-- **Pointwise exponential decay for the weighted field at `-∞`.** Let `κ'` tend to `-δ` at
`-∞`, let `0 ≤ μ ≤ ν`, and let the shifted limit loops `Φ.shiftedLimitLoopAtBot δ'` be
nondegenerate for every `δ' ∈ [δ, δ + μ]`. If `ζ` is `C¹`, of period one in `t`, bounded for
`s ≤ s₀`, and the operator of `Φ.weightedCoeff κ` on it is at most `C e^{ν s}` there, then
`‖ζ z‖ ≤ C' e^{μ s}` for `s ≤ s₀`. -/
theorem exists_norm_le_mul_exp_atBot_of_weightedCoeff {κ : ℝ → ℝ} {δ μ ν : ℝ}
    (hκ : Tendsto (deriv κ) atBot (𝓝 (-δ))) (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖Φ.weightedCoeff κ z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ C' * Real.exp (μ * z.1) := by
  have := Φ.finiteDimensional_complex
  exact SymplecticGeometry.Floer.exists_norm_le_mul_exp_atBot
    (Φ.im_inner_shiftedLimitLoopAtBot_add_eq_zero δ) hμ hμν
    (fun _ h ↦ Φ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot_add_smul hdet
      ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Φ.weightedCoeff_add_one κ)
    (Φ.weightedCoeff_apply_zero_fst κ) (Φ.tendstoUniformlyOn_weightedCoeff_atBot hκ) hζ hζper
    hM hC

/-- **Window `Lʳ` bounds for the weighted field at `+∞`.** Under the hypotheses of
`CylinderFrame.exists_norm_le_mul_exp_atTop_of_weightedCoeff`, for every `r < ∞` there is `C_r`
such that the `Lʳ` norm of `jet ζ` on the window `[s, s + 1] × [0, 1]` is at most
`C_r e^{-μ s}` for every `s ≥ s₀`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atTop_of_weightedCoeff {κ : ℝ → ℝ} {δ μ ν : ℝ}
    (hκ : Tendsto (deriv κ) atTop (𝓝 δ)) (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖Φ.weightedCoeff κ z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1))
    {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ∃ Cr : ℝ, ∀ s ≥ s₀, eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cr * Real.exp (-μ * s)) := by
  have := Φ.finiteDimensional_complex
  exact SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top
    (Φ.im_inner_shiftedLimitLoopAtTop_add_eq_zero δ) hμ hμν
    (fun _ h ↦ Φ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop_sub_smul hdet
      ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Φ.weightedCoeff_add_one κ)
    (Φ.weightedCoeff_apply_zero_fst κ) (Φ.tendstoUniformlyOn_weightedCoeff_atTop hκ) hζ hζper
    hM hC hr

/-- **Window `Lʳ` bounds for the weighted field at `-∞`.** Under the hypotheses of
`CylinderFrame.exists_norm_le_mul_exp_atBot_of_weightedCoeff`, for every `r < ∞` there is `C_r`
such that the `Lʳ` norm of `jet ζ` on the window `[s, s + 1] × [0, 1]` is at most `C_r e^{μ s}`
for every `s ≤ s₀ - 1`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atBot_of_weightedCoeff {κ : ℝ → ℝ} {δ μ ν : ℝ}
    (hκ : Tendsto (deriv κ) atBot (𝓝 (-δ))) (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hdet : ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ K C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ K)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖Φ.weightedCoeff κ z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1))
    {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ∃ Cr : ℝ, ∀ s ≤ s₀ - 1, eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cr * Real.exp (μ * s)) := by
  have := Φ.finiteDimensional_complex
  exact SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top
    (Φ.im_inner_shiftedLimitLoopAtBot_add_eq_zero δ) hμ hμν
    (fun _ h ↦ Φ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot_add_smul hdet
      ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Φ.weightedCoeff_add_one κ)
    (Φ.weightedCoeff_apply_zero_fst κ) (Φ.tendstoUniformlyOn_weightedCoeff_atBot hκ) hζ hζper
    hM hC hr

end CylinderFrame

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}

/-- **An admissible weight leaves room to decay.** For an admissible weight `κ` of rate `δ`
there is `μ > 0` such that, on every cylinder `i`, the shifted limit loops of `Φ i` of every
shift in `[δ, δ + μ]` are nondegenerate, at `-∞` and at `+∞`. -/
theorem exists_pos_isNondegenerateDysonSeriesLeft_shiftedLimitLoop (h : IsAdmissibleWeight Φ κ δ) :
    ∃ μ > 0,
      (∀ i, ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1) ∧
      (∀ i, ∀ δ' ∈ Icc δ (δ + μ), IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1) := by
  obtain ⟨μ, hμ, hbot, htop⟩ :=
    h.exists_mem_Ioo_isNondegenerateDysonSeriesLeft_shiftedLimitLoop (lt_add_one δ)
  have hsub : ∀ δ' ∈ Icc δ (δ + (μ - δ)), δ' ∈ Icc 0 μ := fun δ' hδ' ↦
    ⟨h.pos.le.trans hδ'.1, by linarith [hδ'.2]⟩
  exact ⟨μ - δ, sub_pos.2 hμ.1, fun i δ' hδ' ↦ hbot i δ' (hsub δ' hδ'),
    fun i δ' hδ' ↦ htop i δ' (hsub δ' hδ')⟩

/-- **Solutions of the homogeneous weighted equation decay at both ends.** For an admissible
weight `κ` there is a rate `μ > 0`, the same at `+∞` and at `-∞`, such that on every cylinder `i`
the following hold for every `C¹` map `ζ` of period one in `t`:
* if `ζ` is bounded for `s ≥ s₀` and the operator of `(Φ i).weightedCoeff κ` vanishes on it
  there, then `‖ζ z‖ ≤ C e^{-μ s}` for `s ≥ s₀`, and the jets of `ζ` have `Lʳ` norm at most
  `C_r e^{-μ s}` on the windows `[s, s + 1] × [0, 1]`, `s ≥ s₀`, for every `r < ∞`;
* if `ζ` is bounded for `s ≤ s₀` and the operator vanishes on it there, then
  `‖ζ z‖ ≤ C e^{μ s}` for `s ≤ s₀`, and the jets of `ζ` have `Lʳ` norm at most `C_r e^{μ s}` on
  the windows `[s, s + 1] × [0, 1]`, `s ≤ s₀ - 1`, for every `r < ∞`. -/
theorem exists_pos_decay (h : IsAdmissibleWeight Φ κ δ) :
    ∃ μ > 0,
      (∀ i, ∀ {ζ : ℝ × ℝ → F}, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
        ∀ {s₀ K : ℝ}, (∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ K) →
        (∀ z : ℝ × ℝ, s₀ ≤ z.1 → (Φ i).weightedCoeff κ z (jet ζ z) = 0) →
        (∃ C : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ C * Real.exp (-μ * z.1)) ∧
        ∀ r : ℝ≥0∞, r ≠ ∞ → ∃ Cr : ℝ, ∀ s ≥ s₀,
          eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
            ENNReal.ofReal (Cr * Real.exp (-μ * s))) ∧
      (∀ i, ∀ {ζ : ℝ × ℝ → F}, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
        ∀ {s₀ K : ℝ}, (∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ K) →
        (∀ z : ℝ × ℝ, z.1 ≤ s₀ → (Φ i).weightedCoeff κ z (jet ζ z) = 0) →
        (∃ C : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ C * Real.exp (μ * z.1)) ∧
        ∀ r : ℝ≥0∞, r ≠ ∞ → ∃ Cr : ℝ, ∀ s ≤ s₀ - 1,
          eLpNorm (jet ζ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
            ENNReal.ofReal (Cr * Real.exp (μ * s))) := by
  obtain ⟨μ, hμ, hbot, htop⟩ := h.exists_pos_isNondegenerateDysonSeriesLeft_shiftedLimitLoop
  have hκt := h.tendsto_deriv_atTop
  have hκb := h.tendsto_deriv_atBot
  refine ⟨μ, hμ, fun i ζ hζ hζper s₀ K hM h0 ↦ ?_, fun i ζ hζ hζper s₀ K hM h0 ↦ ?_⟩
  · have hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 →
        ‖(Φ i).weightedCoeff κ z (jet ζ z)‖ ≤ 0 * Real.exp (-μ * z.1) := fun z hz ↦ by
      simp [h0 z hz]
    exact ⟨(Φ i).exists_norm_le_mul_exp_atTop_of_weightedCoeff hκt hμ.le le_rfl (htop i) hζ
      hζper hM hC, fun r hr ↦ (Φ i).exists_eLpNorm_jet_le_mul_exp_atTop_of_weightedCoeff hκt
        hμ.le le_rfl (htop i) hζ hζper hM hC hr⟩
  · have hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ →
        ‖(Φ i).weightedCoeff κ z (jet ζ z)‖ ≤ 0 * Real.exp (μ * z.1) := fun z hz ↦ by
      simp [h0 z hz]
    exact ⟨(Φ i).exists_norm_le_mul_exp_atBot_of_weightedCoeff hκb hμ.le le_rfl (hbot i) hζ
      hζper hM hC, fun r hr ↦ (Φ i).exists_eLpNorm_jet_le_mul_exp_atBot_of_weightedCoeff hκb
        hμ.le le_rfl (hbot i) hζ hζper hM hC hr⟩

/-- **Bounded solutions of the weighted equation have jets in `Lᵖ`.** For an admissible weight
`κ`, if `ξ` is `C¹`, of period one in `t`, bounded, and `(Φ i).weightedCoeff κ z (jet ξ z) = 0` at
every point `z` of the plane, then the jet `(ξ, ∂ₛ ξ, ∂ₜ ξ)` of `ξ` lies in `Lᵖ` of the strip for
every `0 < p < ∞`. -/
theorem memLp_jet_of_weightedCoeff_jet_eq_zero (h : IsAdmissibleWeight Φ κ δ)
    {i : Fin (x.domain.length + 1)} {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ)
    (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {K : ℝ} (hK : ∀ z, ‖ξ z‖ ≤ K)
    (h0 : ∀ z, (Φ i).weightedCoeff κ z (jet ξ z) = 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    MemLp (jet ξ) p StripSobolev.stripMeasure := by
  obtain ⟨μ, hμ, htop, hbot⟩ := h.exists_pos_decay
  obtain ⟨-, hW₁⟩ := htop i hξ hper (s₀ := 0) (fun z _ ↦ hK z) (fun z _ ↦ h0 z)
  obtain ⟨-, hW₂⟩ := hbot i hξ hper (s₀ := 0) (fun z _ ↦ hK z) (fun z _ ↦ h0 z)
  obtain ⟨D₁, hD₁⟩ := hW₁ p hp
  obtain ⟨D₂, hD₂⟩ := hW₂ p hp
  exact StripSobolev.memLp_stripMeasure_of_eLpNorm_le_exp hp0 hp
    (StripSobolev.continuous_jet hξ) hμ hD₁ hD₂

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
