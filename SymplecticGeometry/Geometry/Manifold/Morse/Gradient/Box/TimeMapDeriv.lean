/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import Mathlib.Analysis.Normed.Algebra.Exponential
import SymplecticGeometry.Analysis.ODE.ExpComparison
import SymplecticGeometry.Dynamics.Flow.Tube
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap

/-!
# The derivative of the time maps of the negative gradient flow near a critical point

Let `c` be a critical point of a `C²` function `f` on a compact boundaryless manifold modelled on
a finite-dimensional real space `E`, with a smooth Riemannian metric `g`, let `A` be the chart
derivative of `-∇f` at `c`, and let `q` be a chart of the maximal `C²` atlas with `c` in its
source whose derivative at `c`, read in the extended chart at `c`, is the identity, as for the box
chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. At `q c` the
time-`s` map of the negative gradient flow read through `q` has derivative `exp (s • A)`
(`SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_comp_symm`). This file shows that near
`q c` its derivative stays within `η * |s|` of `exp (s • A)` for all `|s| ≤ 1` at once, for any
`η > 0`: the error is small compared with `|s|`, not merely small.

The derivatives at `z` of the time-`u` maps solve the variational equation
`D' u = DW(Ψ_u z) ∘ D u` with `D 0 = id`, where `W` is the coordinate field of `-∇f` in `q`
(`SymplecticGeometry.hasDerivAt_fderiv_comp_negGradientFlow_comp_symm`). The field `W` is `C¹`
near `q c` with derivative `A` there (`SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`,
`SymplecticGeometry.mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt`), so `DW` is within any
`δ > 0` of `A` near `q c`, and by compactness of `[-1, 1]` the orbit segments of the points near
`q c` stay there. Grönwall's inequality in the form of `norm_sub_exp_smul_le_of_hasDerivWithinAt`
(`SymplecticGeometry.Analysis.ODE.ExpComparison`) then compares `D` with `exp (u • A)`.

## Main results

* `SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`: for
  every `η > 0` there is `r > 0` such that for `s ∈ [-1, 1]` and `z` within `r` of `q c`, the
  time-`s` map read through `q` is differentiable at `z`, with derivative within `η * |s|` of
  `exp (s • A)`.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter III, §1 (Grönwall's
  inequality) and Chapter V, Theorem 3.1 (the variational equation)
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The derivative of the time maps of the negative gradient flow near a critical point.** Let
`c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for the
metric `g`, and `q` a chart of the maximal `C²` atlas with `c` in its source whose derivative at
`c`, read in the extended chart at `c`, is the identity. Then for every `η > 0` there is `r > 0`
such that for every `s ∈ [-1, 1]` and every `z` with `‖z - q c‖ ≤ r`, the time-`s` map of the
negative gradient flow read through `q` is differentiable at `z`, and its derivative there is
within `η * |s|` of `exp (s • A)`. -/
theorem exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z ∈ closedBall (q c) r,
      HasFDerivAt (q ∘ negGradientFlow g hf s ∘ q.symm)
        (fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z) z ∧
      ‖fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z - exp (s • A)‖ ≤ η * |s| := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := negGradientFlow g hf
  set W := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)
  have hq1 : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) hq
  have hcq' : q c ∈ q.target := q.map_source hcq
  -- The tolerance `δ` on `DW - A` that gives the error `η * |s|`.
  set K := Real.exp (2 * ‖A‖ + 1) with hKdef
  set δ := min 1 (η / K)
  have hK : 0 < K := Real.exp_pos _
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hK)
  -- Near `q c`, `DW` is within `δ` of `A`.
  set U := {y : E | ‖fderiv ℝ W y - A‖ ≤ δ} ∩ q.target
  have hU : U ∈ 𝓝 (q c) := by
    refine inter_mem ?_ (q.open_target.mem_nhds hcq')
    have hWA : fderiv ℝ W (q c) = A :=
      (mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hc hA hq1 hcq hqd).2.fderiv
    have hcont : ContinuousAt (fderiv ℝ W) (q c) :=
      (contDiffAt_mpullback_symm_neg_mgradient g hf hq hcq').continuousAt_fderiv one_ne_zero
    filter_upwards [hcont.eventually (closedBall_mem_nhds _ hδ)] with y hy
    rwa [hWA, dist_eq_norm] at hy
  -- Over the times `[-1, 1]`, the orbits of the points near `q c` stay in `q.source ∩ q ⁻¹' U`.
  have htube : ∀ᶠ z in 𝓝 (q c), ∀ u ∈ Icc (-1 : ℝ) 1, φ u (q.symm z) ∈ q.source ∩ q ⁻¹' U := by
    refine (q.continuousAt_symm hcq').eventually
      (φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun u _ ↦ ?_)
    rw [q.left_inv hcq, negGradientFlow_eq_self g hf hc u]
    exact inter_mem (q.open_source.mem_nhds hcq) ((q.continuousAt hcq).preimage_mem_nhds hU)
  obtain ⟨r, hr, hrz⟩ :=
    nhds_basis_closedBall.eventually_iff.1 (htube.and (q.open_target.mem_nhds hcq'))
  refine ⟨r, hr, fun s hs z hz ↦ ?_⟩
  obtain ⟨hzt, hzq⟩ := hrz hz
  have hdiff : DifferentiableAt ℝ (q ∘ φ s ∘ q.symm) z := by
    have := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq1 s (q.map_target hzq)
      (hzt s hs).1
    rw [q.right_inv hzq] at this
    exact this.differentiableAt one_ne_zero
  refine ⟨hdiff.hasFDerivAt, ?_⟩
  -- The derivatives at `z` solve the variational equation, with coefficient within `δ` of `A`.
  set D : ℝ → E →L[ℝ] E := fun u ↦ fderiv ℝ (q ∘ φ u ∘ q.symm) z
  have hD : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt D
      (fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) * D u) (Icc (-1) 1) u := fun u hu ↦ by
    rw [ContinuousLinearMap.mul_def]
    exact (hasDerivAt_fderiv_comp_negGradientFlow_comp_symm g hf hq hzq
      (hzt u hu).1).hasDerivWithinAt
  have hD0 : D 0 = 1 := by
    have h : q ∘ q.symm =ᶠ[𝓝 z] id := q.eventually_right_inverse hzq
    simp only [D, φ, Flow.map_zero, id_comp]
    rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.one_def]
  have hB : ∀ u ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) - A‖ ≤ δ :=
    fun u hu ↦ ((hzt u hu).2).1
  have hle := norm_sub_exp_smul_le_of_hasDerivWithinAt ⟨by norm_num, by norm_num⟩ hD hD0 hB hs
  -- It remains to bound the constant of Grönwall's inequality by `K`, using `|s| ≤ 1`.
  have hs1 : |s| ≤ 1 := abs_le.2 hs
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hC : (‖(1 : E →L[ℝ] E)‖ + Real.exp (‖A‖ * |s|) - 1) * Real.exp ((‖A‖ + δ) * |s|) ≤ K := by
    have h1 : Real.exp (‖A‖ * |s|) ≤ Real.exp ‖A‖ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hA0 hs1)
    have h2 : Real.exp ((‖A‖ + δ) * |s|) ≤ Real.exp (‖A‖ + 1) :=
      Real.exp_le_exp.2 ((mul_le_of_le_one_right (by positivity) hs1).trans (by linarith))
    calc _ ≤ Real.exp ‖A‖ * Real.exp (‖A‖ + 1) := by
          gcongr
          linarith
      _ = K := by rw [← Real.exp_add, hKdef]; ring_nf
  have hδK : δ * K ≤ η := by
    have := min_le_right 1 (η / K)
    rwa [le_div_iff₀ hK] at this
  calc _ ≤ _ := hle
    _ ≤ δ * |s| * K := by gcongr
    _ = δ * K * |s| := by ring
    _ ≤ η * |s| := by gcongr

end SymplecticGeometry

end
