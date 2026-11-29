/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearAxis
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile

/-!
# The assembled cylinder leaves near the axis, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and let `ψ`, `u₃'`, `η`, `w`, `w_Q`, `w_R`, `Q`, `P`, `S`,
`R₀`, `c`, `V` and `a` be data with the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). The bend radii of the assembled leaf are
`R_p u = R₀ u` for `u ≤ m` and `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, as in
`contDiff_ite_bendRadius` (`CylinderLeaves/DataSigns.lean`), and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`; with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the
assembled leaf is

`ρ u R = smoothedMin w (if u ≤ u₀ + η then √(R² - u) / 8 else max δ (leafOverR ψ δ rₐ u₃' u R))
  (q u R)`.

This file proves the near-axis clauses of `exists_shapeFoliation_cylinder` for that leaf, by
`exists_leavesNearAxis` (`CylinderLeaves/NearAxis.lean`), whose hypotheses on `ρ` are checked on
`[0, R_q]`. There `Q` vanishes, and so does the profile, since `R_q ≤ R₀ u ≤ R_p u ≤ R_s u`
(`cylinderProfile_eq_zero_of_le`); so the curve is `c u` (`cylinderCurve_eq_of_eq_zero`). Up to
`m` the leaf is then the smoothed minimum of the standard leaf and `c u`; on `(m, u₀ + η]` it is
`c u`, as `c u ≤ √(-u) / 8 - w`; past `u₀ + η` it is `c u` too, as `c u + w ≤ 3 δ / 32 ≤ δ`
(`smoothedMin_eq_right` in both cases). The radius is positive on `(-∞, u₂]`, as `w_Q ≤ c u`
there.

## Main results

* `SymplecticGeometry.exists_leavesNearAxis_of_cylinderLeafData`: the near-axis clauses for the
  assembled leaves `u ∈ [u₀, u₂']`, for any `u₂' ≤ u₂`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set
open scoped ContDiff

namespace SymplecticGeometry

/-- **The assembled cylinder leaves near the axis, from the data.** Let `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here. Let `R_p u` be `R₀ u` for `u ≤ m`
and `smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond,
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, `q = cylinderCurve w_Q c V Q P_u` with
`P_u R = P (R - R_p u) + S (R - R_s u)`, and let `ρ u R` be the smoothed minimum of width `w`
of `√(R² - u) / 8` (for `u ≤ u₀ + η`) or `max δ (leafOverR ψ δ rₐ u₃' u R)` (beyond) and
`q u R`. Then for `u₂' ≤ u₂` there are `σ > 0`, with
`σ < R_q²` and `σ < -(u₀ + η / 2)`, and `T`, smooth in `(u, s)` on `[u₀, u₂'] × (-σ, σ)`, such
that `ρ u R ^ 2 = T u (R²)` for `u ∈ [u₀, u₂']`, `0 ≤ R` and `R² < σ`, and such that for
`u ∈ [u₀, u₂']` and `s ∈ [0, σ)`: `0 < T u s`, `0 ≤ ∂T/∂s`, `∂T/∂s + 2 s max (∂²T/∂s²) 0 < 1`
and `∂T/∂u < 0`. -/
theorem exists_leavesNearAxis_of_cylinderLeafData
    {ψ : ℝ → ℝ → ℝ} {δ r₀ u₃' u₂ u₂' R_q C_L R_T η w w_Q w_R a : ℝ} {Q P S R₀ c V : ℝ → ℝ}
    (hr₀ : 3 * δ ≤ r₀) (hR_q : R_q = 8 * (r₀ + 2 * δ))
    (hη : 0 < η) (hηδ : η ≤ 32 * δ ^ 2) (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q)
    (hw_R : 0 < w_R) (hQ0 : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hP0 : EqOn P 0 (Iic 0))
    (ha : 0 < a) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hc : ContDiff ℝ ∞ c) (hc' : ∀ u, deriv c u < 0)
    (hcη : ∀ u ∈ Icc (-64 * δ ^ 2 + η / 2) (-64 * δ ^ 2 + η), c u ≤ √(-u) / 8 - w)
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hcQ : ∀ u ≤ u₂, w_Q ≤ c u)
    (hu₂' : u₂' ≤ u₂) :
    ∃ σ > 0, σ < R_q ^ 2 ∧ σ < -(-64 * δ ^ 2 + η / 2) ∧ ∃ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂' ×ˢ Ioo (-σ) σ) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂', ∀ R, 0 ≤ R → R ^ 2 < σ →
        smoothedMin w
          (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
            else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
          (cylinderCurve w_Q c V Q (fun u R ↦
            P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
            S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R) ^ 2 =
          T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂', ∀ s ∈ Ico 0 σ, 0 < T u s ∧
        0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0) := by
  -- On `[0, R_q]` the curve is the cylinder `c u`: `Q` and the profile vanish there.
  have hq : ∀ u R, R ≤ R_q →
      cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R = c u := by
    intro u R hR
    have hp : R_q ≤ if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) := by
      split_ifs
      · exact (hR₀I u).1
      · exact (hR₀I u).1.trans (le_smoothedMax_left hw_R _ _)
    have hs := le_smoothedMax_right hw_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
      else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5)
    exact cylinderCurve_eq_of_eq_zero w_Q c V (hQ0 (mem_Iic.2 hR))
      (cylinderProfile_eq_zero_of_le hP0 (fun x hx ↦ hS0 hx) (by linarith) (by linarith))
  obtain ⟨σ, hσ, hσR, hσu, T, hT, hρT, hTs⟩ := exists_leavesNearAxis
    (u₂ := u₂') (R_q := R_q) (c := c)
    (ρ := fun u R ↦ smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R))
    hη hηδ hw hwδ (by rw [hR_q]; linarith) hc hc' hcη hcδ
    (fun u hu ↦ hw_Q.trans_le (hcQ u (hu.trans hu₂')))
    (fun u hu R hR ↦ by rw [ite_eq_left (by linarith [hu.2]), hq u R hR.2])
    (fun u hu R hR ↦ by
      rw [hq u R hR.2]
      split_ifs with h
      · -- Up to `u₀ + η`, the cylinder lies `w` below the standard leaf.
        refine smoothedMin_eq_right hw ?_
        linarith [hcη u ⟨hu.1.le, h⟩, sqrt_le_sqrt (show -u ≤ R ^ 2 - u by nlinarith)]
      · -- Past `u₀ + η`, the cylinder lies below `δ / 32`.
        refine smoothedMin_eq_right hw ?_
        linarith [hcδ u (not_le.1 h).le, le_max_left δ (leafOverR ψ δ (5 * δ / 4) u₃' u R)])
  exact ⟨σ, hσ, hσR, hσu, T, hT.mono fun _ hp ↦ mem_ofPred.2 hp.2.1, hρT,
    fun u hu s hs ↦ hTs u hu.2 s hs.1⟩

end SymplecticGeometry

end
