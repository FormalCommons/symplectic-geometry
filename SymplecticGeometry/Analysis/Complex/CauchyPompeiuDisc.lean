/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Pompeiu.Cycle
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Contour.Cycle.Circle

/-!
# Maps with small `\bar∂` on a disc

For a map `f : ℂ → F` into a complex Banach space that is real `C¹` near the closed disc
`|z - c| ≤ r`, and a point `w` of the open disc, Tau Ceti's Cauchy–Pompeiu formula
`TauCeti.cauchyPompeiu_smul`, for the circle cycle `TauCeti.Contour.circleCycle c r`, writes `f w`
as the boundary Cauchy integral `(2 π i)⁻¹ ∮_{|z - c| = r} (z - w)⁻¹ f(z) dz` minus the area term
`π⁻¹ ∫_{|z - c| < r} (z - w)⁻¹ \bar∂f(z) dA`. When `‖\bar∂f‖ ≤ ε` on the disc, Tau Ceti's bound
`TauCeti.norm_pi_inv_smul_integral_sub_inv_smul_le` gives the area term norm at most `4 r ε`. So
`f` is then within `4 r ε` of its boundary Cauchy integral, which is holomorphic in `w`.

## Main results

* `SymplecticGeometry.norm_sub_two_pi_I_inv_smul_circleIntegral_le`: `f` is within `4 r ε` of
  its boundary Cauchy integral on the disc when `‖\bar∂f‖ ≤ ε` there.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, §0.1][GriffithsHarris1978]
-/

public section

open Complex Metric MeasureTheory Set Filter Topology TauCeti
open scoped Real

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {c w : ℂ} {r : ℝ}

/-- **A map with small `\bar∂` is close to its boundary Cauchy integral.** If `f : ℂ → F` is
real `C¹` near the closed disc `|z - c| ≤ r` and `‖\bar∂f‖ ≤ ε` on the open disc, then at every
point `w` of the open disc `f w` is within `4 r ε` of the boundary Cauchy integral
`(2 π i)⁻¹ ∮_{|z - c| = r} (z - w)⁻¹ f(z) dz`. -/
theorem norm_sub_two_pi_I_inv_smul_circleIntegral_le {f : ℂ → F}
    (hf : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 f z) (hw : w ∈ ball c r) {ε : ℝ}
    (hε : ∀ z ∈ ball c r, ‖conjWirtingerDeriv f z 1‖ ≤ ε) :
    ‖f w - (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z‖ ≤ 4 * r * ε := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (mem_ball.1 hw).le
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε w hw)
  -- `f` is `C¹` on the open set of points near which it is `C¹`, which contains the closed disc.
  have hΩ : closedBall c r ⊆ interior {z | ContDiffAt ℝ 1 f z} := fun z hz ↦
    mem_interior_iff_mem_nhds.2 ((hf z hz).eventually (by simp))
  have hfΩ : ContDiffOn ℝ 1 f (interior {z | ContDiffAt ℝ 1 f z}) := fun z hz ↦
    (interior_subset hz : ContDiffAt ℝ 1 f z).contDiffWithinAt
  have htrace : (Contour.circleCycle c r).trace = sphere c r := by
    rw [Contour.Cycle.trace_circleCycle, abs_of_nonneg hr]
  have hindex : ∀ z ∉ (Contour.circleCycle c r).trace,
      (Contour.circleCycle c r).windingNumber z = if z ∈ ball c r then 1 else 0 := by
    intro z hz
    rw [htrace, mem_sphere] at hz
    split_ifs with hzb
    · exact Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.1 hzb)
    · exact Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr
        (lt_of_le_of_ne (not_lt.1 (mem_ball.not.1 hzb)) (Ne.symm hz))
  have hP := cauchyPompeiu_smul isOpen_interior isOpen_ball
    (closure_ball_subset_closedBall.trans hΩ) (Contour.circleCycle c r)
    ((Contour.Cycle.isIn_circleCycle_iff hr).2 (sphere_subset_closedBall.trans hΩ)) hindex f hfΩ hw
    (htrace ▸ fun h ↦ (mem_ball.1 hw).ne (mem_sphere.1 h))
  rw [Contour.Cycle.integral_circleCycle] at hP
  -- The area term, written with the kernel `(w - z)⁻¹` of Tau Ceti's bound.
  have hneg : ∀ z, (ball c r).indicator (fun z ↦ (z - w)⁻¹ • conjWirtingerDeriv f z 1) z =
      -((w - z)⁻¹ • (ball c r).indicator (fun z ↦ conjWirtingerDeriv f z 1) z) := fun z ↦ by
    by_cases hz : z ∈ ball c r
    · rw [indicator_of_mem hz, indicator_of_mem hz, ← neg_sub w z, inv_neg, neg_smul]
    · simp [hz]
  rw [hP, sub_sub_cancel_left, norm_neg, ← integral_indicator measurableSet_ball]
  simp_rw [hneg, integral_neg, smul_neg, norm_neg]
  calc _ ≤ 2 * (r + r) * ε := norm_pi_inv_smul_integral_sub_inv_smul_le hr hr
        ((support_indicator_subset).trans ball_subset_closedBall)
        (fun z ↦ by by_cases hz : z ∈ ball c r <;> simp [hz, hε, hε0])
        (ball_subset_closedBall hw)
    _ = 4 * r * ε := by ring

end SymplecticGeometry

end
