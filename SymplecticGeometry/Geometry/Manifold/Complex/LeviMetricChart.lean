/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.LeviForm.RealPart
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The metric of a smooth function read in a holomorphic chart

Let `M` be a complex manifold modelled on a complex normed space `E`, let `φ` be a smooth real
function on `M`, and let `e = extChartAt 𝓘(ℂ, E) x₀` be the holomorphic chart at a point `x₀`.
The metric `g_φ(v, w) = ω_φ(v, J w)` of `φ` (`SymplecticGeometry.leviMetric`) read through
`e.symm` is a family of continuous real bilinear forms on `E`, indexed by the points of the
chart's target:

* `SymplecticGeometry.leviMetricInChart φ x₀ z`: the form `4 Re L_f(z)`, where `L_f` is the
  Levi form of `f = φ ∘ e.symm` on `E`; explicitly `D²f(z)(u, v) + D²f(z)(I • u, I • v)`
  (`SymplecticGeometry.leviMetricInChart_apply_eq_fderiv`).
* `SymplecticGeometry.leviMetric_mfderiv_extChartAt_symm`: for `z` in the target of `e`, it is
  `g_φ` at `e.symm z`, taken on the images of its arguments under the differential of `e.symm`
  at `z`.
* `SymplecticGeometry.contDiffOn_leviMetricInChart`: it is smooth on the target of `e`.
* `SymplecticGeometry.norm_leviMetricInChart_sub_le`: its change between two points is at most
  twice that of `D²f`.
* `SymplecticGeometry.leviMetricInChart_apply_self_pos`: it is positive definite at `z` where `φ`
  is strictly plurisubharmonic at `e.symm z`.
* `SymplecticGeometry.leviMetricInChart_comm` and
  `SymplecticGeometry.leviMetricInChart_I_smul_I_smul`: it is symmetric at the points of the
  target of `e`, and invariant under multiplication of both arguments by `Complex.I`.

The first statement combines `SymplecticGeometry.leviMetric_apply_eq`, `g_φ = 4 Re L_φ`, with
`TauCeti.leviForm_comp_extChartAt_symm_apply`, which carries the Levi form into the chart.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The **metric of `φ` read in the holomorphic chart at `x₀`**: at `z : E`, the real bilinear
form `4 Re L_f(z)` on `E`, where `L_f` is the Levi form of `f = φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm`.
For `z` in the chart's target it is the metric `leviMetric φ` at the point with coordinate `z`,
read through the differential of the inverse chart
(`SymplecticGeometry.leviMetric_mfderiv_extChartAt_symm`). -/
def leviMetricInChart (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (4 : ℝ) • reLeviFormCLM (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z

theorem leviMetricInChart_def (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z : E) :
    leviMetricInChart φ x₀ z = (4 : ℝ) • reLeviFormCLM (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z :=
  (rfl)

theorem leviMetricInChart_apply (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z u v : E) :
    leviMetricInChart φ x₀ z u v =
      4 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z u v).re := by
  simp only [leviMetricInChart_def, smul_apply, reLeviFormCLM_apply, smul_eq_mul]

/-- The chart reading of the metric of `φ` in terms of the second derivative of
`f = φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm`: it is `D²f(z)(u, v) + D²f(z)(I • u, I • v)`. -/
theorem leviMetricInChart_apply_eq_fderiv (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z u v : E) :
    leviMetricInChart φ x₀ z u v =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z u v +
        fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z (Complex.I • u)
          (Complex.I • v) := by
  rw [leviMetricInChart_apply, re_leviForm_apply]
  ring

/-- The chart reading of the metric of `φ` changes between two points by at most twice the change
of the second derivative of `φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm`. -/
theorem norm_leviMetricInChart_sub_le (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z z' : E) :
    ‖leviMetricInChart φ x₀ z - leviMetricInChart φ x₀ z'‖ ≤
      2 * ‖fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z -
        fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z'‖ := by
  rw [leviMetricInChart_def, leviMetricInChart_def,
    ← smul_sub (4 : ℝ) (reLeviFormCLM (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z)]
  refine (ContinuousLinearMap.opNorm_smul_le (4 : ℝ) _).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [norm_reLeviFormCLM_sub_le (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z z']

/-- The chart reading of the metric of `φ` is invariant under multiplication of both arguments by
`Complex.I`. -/
theorem leviMetricInChart_I_smul_I_smul (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) (z u v : E) :
    leviMetricInChart φ x₀ z (Complex.I • u) (Complex.I • v) = leviMetricInChart φ x₀ z u v := by
  simp only [leviMetricInChart_apply, leviForm_I_smul_I_smul]

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **The metric of `φ` in the holomorphic chart at `x₀`.** For `z` in the target of
`e = extChartAt 𝓘(ℂ, E) x₀`, the metric `leviMetric φ` at `e.symm z`, on the images of `u` and `v`
under the real differential of `e.symm` at `z`, is `leviMetricInChart φ x₀ z u v`. -/
theorem leviMetric_mfderiv_extChartAt_symm (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (u v : E) :
    leviMetric φ ((extChartAt 𝓘(ℂ, E) x₀).symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z v) =
      leviMetricInChart φ x₀ z u v := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
    rwa [← extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
  have h := leviForm_comp_extChartAt_symm_apply hz' (φ.contMDiff.contMDiffAt.of_le (by simp)) u v
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
    ← extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] at h
  rw [leviMetricInChart_apply, h]
  -- The arguments of `leviMetric` are vectors of `E`, those of `manifoldLeviForm` tangent
  -- vectors, which are the same by definition.
  exact leviMetric_apply_eq φ _ _ _

/-- At a point `z` of the target of the holomorphic chart at `x₀`, the chart reading of the metric
of `φ` is symmetric. -/
theorem leviMetricInChart_comm (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (u v : E) :
    leviMetricInChart φ x₀ z u v = leviMetricInChart φ x₀ z v u := by
  rw [← leviMetric_mfderiv_extChartAt_symm φ hz, ← leviMetric_mfderiv_extChartAt_symm φ hz]
  exact (isSymm_leviMetric φ _).eq _ _

/-- The chart reading of the metric of `φ` is smooth on the target of the chart. -/
theorem contDiffOn_leviMetricInChart (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x₀ : M) :
    ContDiffOn ℝ ∞ (leviMetricInChart φ x₀) (extChartAt 𝓘(ℂ, E) x₀).target := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hf : ContDiffOn ℝ (∞ + 2) (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (extChartAt 𝓘(ℂ, E) x₀).target := by
    rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
    exact (φ.contMDiff.of_le (by simp)).contDiffOn_comp_extChartAt_symm x₀
  have hopen : IsOpen (extChartAt 𝓘(ℂ, E) x₀).target := isOpen_extChartAt_target x₀
  exact (contDiffOn_reLeviFormCLM hopen hf).const_smul (4 : ℝ)

/-- Where `φ` is strictly plurisubharmonic at the point with coordinate `z` in the holomorphic
chart at `x₀`, the chart reading of the metric of `φ` at `z` is positive definite. -/
theorem leviMetricInChart_apply_self_pos {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ ((extChartAt 𝓘(ℂ, E) x₀).symm z))
    {v : E} (hv : v ≠ 0) : 0 < leviMetricInChart φ x₀ z v v := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  rw [← leviMetric_mfderiv_extChartAt_symm φ hz]
  refine leviMetric_apply_self_pos hφ fun h ↦ hv ?_
  -- The real differential of the inverse chart is invertible, hence injective.
  rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] at hz h
  exact (isInvertible_mfderiv_extChartAt_symm hz).injective (h.trans (map_zero _).symm)

end SymplecticGeometry
