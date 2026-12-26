/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Coeff
import SymplecticGeometry.Analysis.Sobolev.Strip.UniformLimit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Continuous
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The coefficient field of a cylinder frame at the ends, uniformly in `t`

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory,
with limit loops `T = Φ.limitLoopAtBot` and `T = Φ.limitLoopAtTop` at the two ends. The coefficient
field `CylinderFrame.frameCoeff Φ` tends, jointly as `s → ±∞` and `t → t₀`, to Tau Ceti's field
`TauCeti.Floer.stationaryJetCoeff` of the stationary operator `∂ₛ + i (∂ₜ - T_t)`
(`CylinderFrame.tendsto_frameCoeff_atBot`, `CylinderFrame.tendsto_frameCoeff_atTop`). This file
makes these limits uniform for `t ∈ [0, 1]` and puts them, with the essential boundedness of
`frameCoeff Φ`, in the form of the hypotheses `hM`, `hlimneg` and `hlimpos` of Tau Ceti's cylinder
parametrix `TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`.

## Main results

* `CylinderFrame.tendstoUniformlyOn_frameCoeff_atBot`,
  `CylinderFrame.tendstoUniformlyOn_frameCoeff_atTop`: the limits, uniformly for `t ∈ [0, 1]`.
* `CylinderFrame.exists_ae_norm_frameCoeff_sub_le_atBot`,
  `CylinderFrame.exists_ae_norm_frameCoeff_sub_le_atTop`: the same, on the measure of the strip.
* `CylinderFrame.memLp_frameCoeff`: `frameCoeff Φ` is essentially bounded on the strip.
* `CylinderFrame.exists_norm_frameCoeff_le`: `frameCoeff Φ` is bounded on the whole plane.

## Proof

The joint limits at each `t₀ ∈ [0, 1]` give uniform convergence on the compact interval
(`IsCompact.tendstoUniformlyOn_of_forall_tendsto`). A continuous field with such limits at both
ends is essentially bounded on the strip `ℝ × [0, 1]`
(`SymplecticGeometry.memLp_top_of_continuousOn_of_tendstoUniformlyOn`). As the field also has
period one in `t`, it is bounded at every point of the plane
(`TauCeti.exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn`).

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Filter MeasureTheory Set TauCeti TauCeti.StripSobolev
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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

/-- **The coefficient field at `-∞`, uniformly in `t`.** As `s → -∞`, the coefficient field of
`Φ` tends, uniformly for `t ∈ [0, 1]`, to Tau Ceti's field of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtBot`. -/
theorem tendstoUniformlyOn_frameCoeff_atBot :
    TendstoUniformlyOn (fun s t ↦ Φ.frameCoeff (s, t))
      (fun t ↦ Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) (0, t)) atBot (Icc 0 1) :=
  isCompact_Icc.tendstoUniformlyOn_of_forall_tendsto fun t₀ _ ↦
    (Φ.tendsto_frameCoeff_atBot t₀).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

/-- **The coefficient field at `+∞`, uniformly in `t`.** As `s → +∞`, the coefficient field of
`Φ` tends, uniformly for `t ∈ [0, 1]`, to Tau Ceti's field of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtTop`. -/
theorem tendstoUniformlyOn_frameCoeff_atTop :
    TendstoUniformlyOn (fun s t ↦ Φ.frameCoeff (s, t))
      (fun t ↦ Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) (0, t)) atTop (Icc 0 1) :=
  isCompact_Icc.tendstoUniformlyOn_of_forall_tendsto fun t₀ _ ↦
    (Φ.tendsto_frameCoeff_atTop t₀).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

/-- **The coefficient field at `-∞`, on the strip.** For every `ε > 0` there is `R` such that the
coefficient field of `Φ` is within `ε` of Tau Ceti's field of the stationary operator
`∂ₛ + i (∂ₜ - T_t)`, `T = Φ.limitLoopAtBot`, at almost every point `z` of the strip with
`z.1 < -R`: the hypothesis `hlimneg` of
`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`. -/
theorem exists_ae_norm_frameCoeff_sub_le_atBot :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖Φ.frameCoeff z -
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) z‖ ≤ ε := fun ε hε ↦
  ((exists_ae_norm_sub_le_of_tendstoUniformlyOn_atBot (X := F × F × F →L[ℝ] F)
    Φ.tendstoUniformlyOn_frameCoeff_atBot) ε hε).imp fun _ hR ↦ by
    -- The stationary field depends on `z.2` alone.
    filter_upwards [hR] with z hz
    rwa [Floer.stationaryJetCoeff_eq_of_snd_eq (z := z) (z' := (0, z.2)) rfl]

/-- **The coefficient field at `+∞`, on the strip.** For every `ε > 0` there is `R` such that the
coefficient field of `Φ` is within `ε` of Tau Ceti's field of the stationary operator
`∂ₛ + i (∂ₜ - T_t)`, `T = Φ.limitLoopAtTop`, at almost every point `z` of the strip with
`R < z.1`: the hypothesis `hlimpos` of
`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`. -/
theorem exists_ae_norm_frameCoeff_sub_le_atTop :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖Φ.frameCoeff z -
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) z‖ ≤ ε := fun ε hε ↦
  ((exists_ae_norm_sub_le_of_tendstoUniformlyOn_atTop (X := F × F × F →L[ℝ] F)
    Φ.tendstoUniformlyOn_frameCoeff_atTop) ε hε).imp fun _ hR ↦ by
    -- The stationary field depends on `z.2` alone.
    filter_upwards [hR] with z hz
    rwa [Floer.stationaryJetCoeff_eq_of_snd_eq (z := z) (z' := (0, z.2)) rfl]

/-- **The coefficient field is essentially bounded** on the strip `ℝ × [0, 1]`: the hypothesis
`hM` of `TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`. -/
theorem memLp_frameCoeff : MemLp Φ.frameCoeff ∞ stripMeasure :=
  memLp_top_of_continuousOn_of_tendstoUniformlyOn Φ.continuous_frameCoeff.continuousOn
    Φ.tendstoUniformlyOn_frameCoeff_atBot Φ.tendstoUniformlyOn_frameCoeff_atTop

/-- **The coefficient field is bounded** at every point of the plane: it is continuous, of period
one in `t`, and converges uniformly in `t` at both ends. -/
theorem exists_norm_frameCoeff_le : ∃ D, ∀ z, ‖Φ.frameCoeff z‖ ≤ D :=
  exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn Φ.continuous_frameCoeff
    Φ.frameCoeff_add_one Φ.tendstoUniformlyOn_frameCoeff_atBot Φ.tendstoUniformlyOn_frameCoeff_atTop

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
