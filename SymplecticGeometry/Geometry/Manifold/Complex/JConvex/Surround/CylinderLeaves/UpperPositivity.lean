/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR

/-!
# The cylinder leaves past `u₀ + η` are positive

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves
`u ∈ (u₀ + η, u₂)`, with the data of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). As in `CylinderLeaves/UpperLeaves.lean`, such a leaf is
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)`, with `ψ̂ u = leafOverR ψ δ rₐ u₃' u` and the
curve `q = cylinderCurve w_Q c V Q P_u` of the profile `P_u R = P (R - R_p u) + S (R - R_s u)`.

* `SymplecticGeometry.smoothedMin_max_leafOverR_cylinderCurve_pos`: `0 < ρ u R` for every
  `u ≤ u₂` and every `R`. The first argument is at least `δ ≥ 16 w > 3 w / 2`, and the curve is
  at least `c u ≥ w_Q > 0` (`le_cylinderCurve`, as `Q`, `P` and `S` are nonnegative), so
  `smoothedMin_pos` applies. Nothing about `ψ̂ u` is used.

The leaves up to `u₀ + η` are positive by
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_pos`
(`CylinderLeaves/LowerLeaves.lean`).

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

/-- **The leaves past `u₀ + η` are positive.** Let `0 < w ≤ δ / 16`, let `Q`, `P` and `S` be
nonnegative, and let `w_Q ≤ c u'` for `u' ≤ u₂`, with `0 < w_Q`. Then for `u ≤ u₂` the leaf
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)`, with `ψ̂ u = leafOverR ψ δ rₐ u₃' u` and the
curve `q` of the profile `P_u R = P (R - R_p u) + S (R - R_s u)`, is positive at every `R`. -/
theorem smoothedMin_max_leafOverR_cylinderCurve_pos {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' w w_Q u₂ u R : ℝ}
    {c V Q P S R_p R_s : ℝ → ℝ} (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q)
    (hc : ∀ u ≤ u₂, w_Q ≤ c u) (hQ : ∀ x, 0 ≤ Q x) (hP : ∀ x, 0 ≤ P x) (hS : ∀ x, 0 ≤ S x)
    (hu : u ≤ u₂) :
    0 < smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) := by
  have hq := le_cylinderCurve w_Q c V (P := fun u R ↦ P (R - R_p u) + S (R - R_s u)) (u := u)
    (hQ R) (add_nonneg (hP (R - R_p u)) (hS (R - R_s u)))
  exact smoothedMin_pos hw (by linarith [le_max_left δ (leafOverR ψ δ rₐ u₃' u R)])
    (by linarith [hc u hu])

end SymplecticGeometry

end
