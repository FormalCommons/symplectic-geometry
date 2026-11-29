/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BelowCrossing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Crossing

/-!
# The leaves at the crossing are convex shapes over `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u ≥ u_T`
past `u₀ + η`. The leaf is `ρ u R = smoothedMin w (g R) (q u R)`, where
`q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`) is built with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)`, and `g` stands for `max δ (ψ̂ u)`, the leaf over `R`
`ψ̂ u = leafOverR ψ δ rₐ u₃' u` (`CylinderLeaves/OverR.lean`) clamped at `δ`. The notation is that
of `CylinderLeaves/Crossing.lean`. This file shows that `ρ u` satisfies the criterion over `R`
(`IsConvexShapeOverRAt`) at every height `R > 0`, in both cases of the crossing.

Up to `R_p u + a`, the leaf is the curve `q u` near `R`, as `δ ≤ g`
(`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_add`, `CylinderLeaves/BelowCrossing.lean`);
past `R_p u + a` it is the crossing of `CylinderLeaves/Crossing.lean`. For a curve `g ≥ δ` with
the bounds of the clamped leaf over `R` past `R_p u + a`:

* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_mem_Icc`: the first
  case, `R_p u ∈ [R_T, R_T + 2 w_R]`, with
  `isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt_of_mem_Icc` past `R_p u + a`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_add_add_div_le`:
  the second case, `R_p u + a + 6 δ / 5 ≤ R_s u`, with
  `isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt` past `R_p u + a`.

For `g = max δ (ψ̂ u)`, the hypotheses on `g` past `R_a u = ψ u rₐ ≤ R_p u + a` follow from facts
about the one leaf `ψ u`: it is an `i`-convex shape above its corner and `C²` above `rₐ`, so at
every height `R > R_a u` the clamped leaf is the leaf over `R` near `R`, `C²` there
(`contDiffAt_max_leafOverR_right`), a convex shape over `R` (`isConvexShapeOverRAt_max_leafOverR`),
and of slope `(∂ψ/∂r)⁻¹ > 0` (`deriv_leafOverR_of_contDiffAt`).

* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_mem_Icc`:
  the first case, given the bound `ψ̂ u R ≤ R / 8 + r₀ + δ` (`leafOverR_le`,
  `CylinderLeaves/RadiusBound.lean`) and a slope below `1.55` past `R_a u`
  (`deriv_leafOverR_lt_of_le_sub`, `CylinderLeaves/LowCorner.lean`, as the leaf is below `u_B - ε`
  by `le_sub_of_sub_le_add`).
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq`: the
  second case, where `R_p u + a = R_a u` and `rₐ ≤ 5 δ / 4`, given the same bound, a slope of
  `ψ u` at least `14 / 15` on `(rₐ, 3 δ)` (`fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily`,
  `CylinderLeaves/StruweSlope.lean`), a bound `M₀` on the slope of `ψ̂ u` from `ψ u (3 δ)` on
  (`exists_deriv_leafOverR_le`, `CylinderLeaves/SlopeBound.lean`), and either a slope below `1.55`
  past `R_a u` (the leaves `u ≤ u_B - ε`) or `R_s u ≤ R_p u + a + 6 δ / 5` (the leaves
  `u > u_B - ε`, by `smoothedMax_eq_add_add_div`). Below `ψ u (3 δ) ≥ R_a u + 49 δ / 30`, the leaf
  over `R` is below `3 δ` and has slope at most `15 / 14`; in the second alternative `S` has its
  full slope from `R_s u + δ / 5 ≤ R_a u + 7 δ / 5` on, before that height.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve`: both cases
  at once, for `R_p u = smoothedMax w_R R_T (R_a u - a)` and
  `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, given either a slope below `1.55` past
  `R_a u` or `N (r₀ + δ) - 2 δ ≤ R_a u` (the alternative that
  `exists_pos_forall_le_apply_of_sub_lt` gives for the leaves `u > u_B - ε`). The case is chosen
  by `R_a u - a ≤ R_T + w_R`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {r₀ δ a w_R w_Q w : ℝ} {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ}

/-! ### A curve `g` at least `δ` -/

/-- **The leaf is a shape over `R` at every height, first case.** Let `0 < w_Q ≤ w / 1000`,
`w ≤ δ / 16`, `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p u ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, with `48 (r₀ + 2 δ) ≤ R_s u`. Let `P` be
differentiable and nondecreasing, vanish on `(-∞, 0]`, and have monotone slope equal to `7 / 4` on
`[a, ∞)`, with `P a ≤ 7 δ / 8` and `P'' ≤ 1 / (2 (δ / 32 + P))`; let `S` vanish on `(-∞, 0]` and be
differentiable with nonnegative slope, and let `Q` be nonnegative with
`(x - 3 (8 (r₀ + 2 δ))) / 2 ≤ Q x`. Let `V u = 0`, `0 < c u ≤ δ / 32`, and let the curve `q u` be
`C²`. Let `δ ≤ g` everywhere, and past `R_p u + a` let `g` be `C²` and a convex shape over `R`,
with `g R ≤ R / 8 + r₀ + δ` and `|g' R| ≤ 31 / 20`. Then the leaf
`R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R` at every `R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_mem_Icc
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u))
    (hgδ : ∀ R, δ ≤ g R) (hg : ∀ R, R_p u + a < R → ContDiffAt ℝ 2 g R)
    (hgc : ∀ R, R_p u + a < R → IsConvexShapeOverRAt g R)
    (hgR : ∀ R, R_p u + a < R → g R ≤ R / 8 + r₀ + δ)
    (hdg : ∀ R, R_p u + a < R → |deriv g R| ≤ 31 / 20) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hw : 0 < w := by linarith
  obtain ⟨hR_p₁, hR_p₂⟩ := hR_p
  rcases le_or_gt R (R_p u + a) with hRa | hRa
  · -- Up to `R_p u + a`, which is before `R_x`, the profile is below `Q` near `R`.
    have hRx : R < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_add hw_Q hw_Qw hwδ hPm hP0 hdP
      hdPa hPa hddP hS hV hc hcδ (by linarith) (by linarith)
      (eventually_cylinderProfile_le_of_lt_div hr₀ ha₀ ha hw_R ⟨hR_p₁, hR_p₂⟩ hP hP0 hdP hdPa hS
        hQ hQ0 hRs hRx)
      hq.continuous.continuousAt (Eventually.of_forall hgδ) ⟨hR, hRa⟩
  · exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt_of_mem_Icc hw_Q hr₀ ha₀ ha
      hw_R ⟨hR_p₁, hR_p₂⟩ hP hP0 hdP hdPa hS hSd hS0 hQ hQ0 hRs hV hc hw (by linarith)
      (by linarith) hq.contDiffAt hg (hgc R hRa) (hgδ R) hgR hdg hRa

/-- **The leaf is a shape over `R` at every height, second case.** Let the widths, `r₀`, `a`, `P`,
`Q`, `V u`, `c u` and the curve `q u` be as in
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_mem_Icc`, now with
`40 (r₀ + 2 δ) ≤ R_p u`, `R_p u + a + 6 δ / 5 ≤ R_s u` and `3 δ / 5 ≤ P a`. Let `S` vanish on
`(-∞, 0]` and be differentiable with nonnegative slope, at least `M₀ - 7 / 4` on `[δ / 5, ∞)`, and
let `R_s u + δ / 5 ≤ R₃`. Let `δ ≤ g` everywhere, and past `R_p u + a` let `g` be `C²` and a convex
shape over `R` with `g R ≤ R / 8 + r₀ + δ`; let `|g'| ≤ 31 / 20` up to `R_p u + a + 6 δ / 5`,
`g' ≤ 7 / 4` from `R_p u + a + 23 δ / 20` to `R₃`, `g' ≤ M₀` beyond, and
`g (R_p u + a + 23 δ / 20) ≤ 5 δ / 4 + 15 / 14 (23 δ / 20)`. Then the leaf
`R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R` at every `R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_add_add_div_le {M₀ R₃ : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u)
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hPa' : 3 * δ / 5 ≤ P a)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hR₃ : R_s u + δ / 5 ≤ R₃)
    (hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u))
    (hgδ : ∀ R, δ ≤ g R) (hg : ∀ R, R_p u + a < R → ContDiffAt ℝ 2 g R)
    (hgc : ∀ R, R_p u + a < R → IsConvexShapeOverRAt g R)
    (hgR : ∀ R, R_p u + a < R → g R ≤ R / 8 + r₀ + δ)
    (hdg₀ : ∀ R, R_p u + a < R → R < R_p u + a + 6 * δ / 5 → |deriv g R| ≤ 31 / 20)
    (hdg : ∀ R ∈ Ioo (R_p u + a + 23 * δ / 20) R₃, deriv g R ≤ 7 / 4)
    (hdg' : ∀ R, R_p u + a + 23 * δ / 20 < R → R₃ ≤ R → deriv g R ≤ M₀)
    (hy : g (R_p u + a + 23 * δ / 20) ≤ 5 * δ / 4 + 15 / 14 * (23 * δ / 20)) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hw : 0 < w := by linarith
  rcases le_or_gt R (R_p u + a) with hRa | hRa
  · exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_add hw_Q hw_Qw hwδ hPm hP0 hdP
      hdPa hPa hddP hS hV hc hcδ (by linarith) (by linarith)
      (eventually_cylinderProfile_le_of_lt_add_add_div hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0
        hRs (by linarith))
      hq.continuous.continuousAt (Eventually.of_forall hgδ) ⟨hR, hRa⟩
  · exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt hw_Q hr₀ ha₀ ha hR_p hP hP0
      hdP hdPa hS hSd hS0 hS' hQ hQ0 hRs hV hc hPa' hw (by linarith) hwδ hR₃
      (fun _ _ ↦ hq.contDiffAt) hg hgc hgR (fun R _ _ ↦ hgδ R) hdg₀ hdg hdg' hy hRa

/-! ### The clamped leaf over `R` -/

section LeafOverR

variable {ψ : ℝ → ℝ → ℝ} {rₐ u₃' : ℝ}

/-- **The clamped leaf over `R` past `ψ u rₐ`.** Let `δ ≤ rₐ`, and let the leaf `ψ u` be an
`i`-convex shape at every radius above its corner (`δ` for `u ≤ u₃'`, `rₐ` beyond), `C²` at every
radius above `rₐ`, continuous from the right at `rₐ` and tending to `∞`. At a height
`R > ψ u rₐ`, the leaf `ψ u` reaches `R` at a radius `r > rₐ`, which is the value of the clamped
leaf over `R`, `max δ (leafOverR ψ δ rₐ u₃' u)`, at `R`; this clamped leaf is `C²` and a convex
shape over `R` at `R`, and its slope there is that of `leafOverR ψ δ rₐ u₃' u`, which is
`(∂ψ/∂r (u, r))⁻¹`, with `∂ψ/∂r (u, r) > 0`. -/
theorem exists_apply_eq_max_leafOverR_of_apply_lt (hδ : δ ≤ rₐ)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 2 (ψ u) r) (hR : ψ u rₐ < R) :
    ∃ r, rₐ < r ∧ ψ u r = R ∧ max δ (leafOverR ψ δ rₐ u₃' u R) = r ∧
      ContDiffAt ℝ 2 (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R ∧
      IsConvexShapeOverRAt (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R ∧
      deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R =
        deriv (leafOverR ψ δ rₐ u₃' u) R ∧
      deriv (leafOverR ψ δ rₐ u₃' u) R = (deriv (ψ u) r)⁻¹ ∧ 0 < deriv (ψ u) r := by
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := by split_ifs <;> linarith
  obtain ⟨r, hr, rfl⟩ := IsConvexShapeAt.Ioi_subset_image_Ioi
    (fun r hr ↦ hconv r (hκ.trans_lt hr)) hψc htop hR
  have hr' := hκ.trans_lt hr
  have hs₁ := (hs r hr).of_le one_le_two
  have he := max_leafOverR_eventuallyEq_right hδ hconv hr' hs₁
  exact ⟨r, hr, rfl, he.eq_of_nhds.trans (leafOverR_apply_apply hconv hr'),
    contDiffAt_max_leafOverR_right two_ne_zero hδ hconv hr' (hs r hr),
    isConvexShapeOverRAt_max_leafOverR hδ hconv hr' (hs r hr), he.deriv_eq,
    deriv_leafOverR_of_contDiffAt hconv hr' hs₁, (hconv r hr').deriv_pos⟩

/-- **The leaf with the clamped leaf over `R`, first case.** Let the widths, the constants, `P`,
`S`, `Q`, `V u`, `c u` and the curve `q u` be as in
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_mem_Icc`, and the leaf `ψ u` as in
`exists_apply_eq_max_leafOverR_of_apply_lt`, with `ψ u rₐ ≤ R_p u + a`. Past `ψ u rₐ`, let the
leaf over `R`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u`, satisfy `ψ̂ u R ≤ R / 8 + r₀ + δ` and have slope
below `1.55`. Then the leaf `R ↦ smoothedMin w (max δ (ψ̂ u R)) (q u R)` satisfies the criterion
over `R` at every `R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_mem_Icc
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u))
    (hδ : δ ≤ rₐ) (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 2 (ψ u) r) (hR_a : ψ u rₐ ≤ R_p u + a)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hd : ∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hRa : ∀ R', R_p u + a < R' → ψ u rₐ < R' := fun R' h ↦ hR_a.trans_lt h
  have key := fun R' (h : R_p u + a < R') ↦
    exists_apply_eq_max_leafOverR_of_apply_lt hδ hconv hψc htop hs (hRa R' h)
  refine isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_mem_Icc hw_Q hw_Qw hwδ hr₀ ha₀
    ha hw_R hR_p hP hPm hP0 hdP hdPa hPa hddP hS hSd hS0 hQ hQ0 hRs hV hc hcδ hq
    (fun _ ↦ le_max_left _ _) (fun R' h ↦ (key R' h).choose_spec.2.2.2.1)
    (fun R' h ↦ (key R' h).choose_spec.2.2.2.2.1)
    (fun R' h ↦ max_le (by linarith [hR_p.1]) (hle R' (hRa R' h))) (fun R' h ↦ ?_) hR
  obtain ⟨_, -, -, -, -, -, hd₁, hd₂, hpos⟩ := key R' h
  rw [hd₁, abs_of_pos (hd₂ ▸ inv_pos.2 hpos)]
  linarith [hd R' (hRa R' h)]

/-- **The leaf with the clamped leaf over `R`, second case.** Let the widths, the constants, `P`,
`S`, `Q`, `V u`, `c u` and the curve `q u` be as in
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_add_add_div_le`, but for `R₃`, and the
leaf `ψ u` as in `exists_apply_eq_max_leafOverR_of_apply_lt`, now with `R_p u + a = ψ u rₐ` and
`rₐ ≤ 5 δ / 4`, and with slope at least `14 / 15` on `(rₐ, 3 δ)`. Let the leaf over `R`,
`ψ̂ u = leafOverR ψ δ rₐ u₃' u`, be at most `R / 8 + r₀ + δ` past `ψ u rₐ` and of slope at most
`M₀` from `ψ u (3 δ)` on. Let either the slope of `ψ̂ u` be below `1.55` past `ψ u rₐ`, or
`R_s u ≤ R_p u + a + 6 δ / 5`. Then the leaf `R ↦ smoothedMin w (max δ (ψ̂ u R)) (q u R)`
satisfies the criterion over `R` at every `R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq {M₀ : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u)
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hPa' : 3 * δ / 5 ≤ P a)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u))
    (hδ : δ ≤ rₐ) (hrₐ : rₐ ≤ 5 * δ / 4)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 2 (ψ u) r) (hR_a : R_p u + a = ψ u rₐ)
    (hd₁ : ∀ r ∈ Ioo rₐ (3 * δ), 14 / 15 ≤ deriv (ψ u) r)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hM₀ : ∀ R, ψ u (3 * δ) ≤ R → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ M₀)
    (hlow : (∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) ∨
      R_s u ≤ R_p u + a + 6 * δ / 5) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hr₃ : rₐ < 3 * δ := by linarith
  have hRa : ∀ R', R_p u + a < R' → ψ u rₐ < R' := fun R' h ↦ hR_a ▸ h
  have key := fun R' (h : R_p u + a < R') ↦
    exists_apply_eq_max_leafOverR_of_apply_lt hδ hconv hψc htop hs (hRa R' h)
  -- Above `rₐ`, the leaf `ψ u` is a convex shape, so it is continuous and strictly increasing.
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := by split_ifs <;> linarith
  have hconv' : ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r' := fun r' h ↦ hconv r' (hκ.trans_lt h)
  have hmono := StrictMonoOn.of_forall_deriv_pos (convex_Ioi rₐ) fun r' h ↦ (hconv' r' h).deriv_pos
  have hcont : ContinuousOn (ψ u) (Icc rₐ (3 * δ)) := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hx'
    · exact hψc.mono Icc_subset_Ici_self
    · exact (differentiableAt_of_deriv_ne_zero
        (hconv' x hx').deriv_pos.ne').continuousAt.continuousWithinAt
  -- With slope at least `14 / 15`, each `r ∈ (rₐ, 3 δ]` is reached at a height at least
  -- `ψ u rₐ + 14 / 15 (r - rₐ)`; so `ψ u (3 δ) ≥ ψ u rₐ + 49 δ / 30`, past the crossing.
  have hlin : ∀ r ∈ Ioc rₐ (3 * δ), ψ u rₐ + 14 / 15 * (r - rₐ) ≤ ψ u r := fun r hr ↦
    add_mul_sub_le_apply_of_le hr.1 hconv' (hcont.mono (Icc_subset_Icc_right hr.2))
      (fun x hx ↦ hd₁ x ⟨hx.1, hx.2.trans_le hr.2⟩) le_rfl
  have h₃ := hlin (3 * δ) ⟨hr₃, le_rfl⟩
  -- Below `ψ u (3 δ)`, the clamped leaf over `R` has slope in `(0, 15 / 14]`.
  have hlt : ∀ R', R_p u + a < R' → R' < ψ u (3 * δ) →
      deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R' ≤ 15 / 14 ∧
        0 < deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R' := by
    intro R' h h'
    obtain ⟨r, hr, hrR, -, -, -, hd₂, hd₃, hpos⟩ := key R' h
    rw [← hrR] at h'
    have hr' := (hmono.lt_iff_lt hr hr₃).1 h'
    rw [hd₂, hd₃]
    exact ⟨(inv_anti₀ (by norm_num) (hd₁ r ⟨hr, hr'⟩)).trans_eq (by norm_num), inv_pos.2 hpos⟩
  refine isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_add_add_div_le
    (R₃ := max (ψ u (3 * δ)) (R_s u + δ / 5)) hw_Q hw_Qw hwδ hr₀ ha₀ ha hR_p hP hPm hP0 hdP hdPa
    hPa hPa' hddP hS hSd hS0 hS' hQ hQ0 hRs hV hc hcδ (le_max_right _ _) hq
    (fun _ ↦ le_max_left _ _) (fun R' h ↦ (key R' h).choose_spec.2.2.2.1)
    (fun R' h ↦ (key R' h).choose_spec.2.2.2.2.1)
    (fun R' h ↦ max_le (by linarith) (hle R' (hRa R' h))) (fun R' h h' ↦ ?_) (fun R' h ↦ ?_)
    (fun R' h h' ↦ ?_) ?_ hR
  · -- Up to `R_p u + a + 6 δ / 5`, the slope is at most `15 / 14`.
    obtain ⟨h₁, h₂⟩ := hlt R' h (by linarith)
    rw [abs_of_pos h₂]
    linarith
  · -- Up to `R₃`, the slope is at most `7 / 4`.
    have h₀ : R_p u + a < R' := by linarith [h.1]
    rcases hlow with hlow | hlow
    · rw [(key R' h₀).choose_spec.2.2.2.2.2.1]
      linarith [hlow R' (hRa R' h₀)]
    · linarith [(hlt R' h₀ (h.2.trans_le (max_le le_rfl (by linarith)))).1]
  · -- From `R₃ ≥ ψ u (3 δ)` on, the slope is at most `M₀`.
    rw [(key R' (by linarith)).choose_spec.2.2.2.2.2.1]
    exact hM₀ R' ((le_max_left _ _).trans h')
  · -- At `R_p u + a + 23 δ / 20`, the leaf over `R` is at most `rₐ + 15 / 14 (23 δ / 20)`.
    obtain ⟨r, hr, hrR, hmax, -⟩ := key (R_p u + a + 23 * δ / 20) (by linarith)
    have hr' : r < 3 * δ := (hmono.lt_iff_lt hr hr₃).1 (by rw [hrR]; linarith)
    have := hlin r ⟨hr, hr'.le⟩
    rw [hmax]
    linarith

/-- **The leaves at the crossing are shapes over `R`.** Let `0 < w_R ≤ δ / 100`, `100 ≤ N`, and
let the radii of the profile be `R_p u = smoothedMax w_R (40 (r₀ + 2 δ)) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R (48 (r₀ + 2 δ)) (R_p u + a + 6 δ / 5)`. Let the widths, `r₀`, `a`, `P`,
`S`, `Q`, `V u`, `c u` and the curve `q u` be as in
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_pos_of_add_add_div_le`, and the leaf `ψ u` as
in `isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq`, with `rₐ ≤ 5 δ / 4`,
slope at least `14 / 15` on `(rₐ, 3 δ)`, and the leaf over `R`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u`,
at most `R / 8 + r₀ + δ` past `ψ u rₐ` and of slope at most `M₀` from `ψ u (3 δ)` on. Let either
the slope of `ψ̂ u` be below `1.55` past `ψ u rₐ`, or `N (r₀ + δ) - 2 δ ≤ ψ u rₐ`. Then the leaf
`R ↦ smoothedMin w (max δ (ψ̂ u R)) (q u R)` satisfies the criterion over `R` at every `R > 0`.

If `ψ u rₐ - a ≤ 40 (r₀ + 2 δ) + w_R`, this is the first case, where the second alternative
fails (`lt_mul_add_sub_of_sub_le_add`); otherwise `R_p u + a = ψ u rₐ`, and in the second
alternative `R_s u = R_p u + a + 6 δ / 5` (`smoothedMax_eq_add_add_div`). -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve {M₀ N : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R₀ : 0 < w_R) (hw_R : w_R ≤ δ / 100) (hN : 100 ≤ N)
    (hR_p : R_p u = smoothedMax w_R (40 * (r₀ + 2 * δ)) (ψ u rₐ - a))
    (hRs : R_s u = smoothedMax w_R (48 * (r₀ + 2 * δ)) (R_p u + a + 6 * δ / 5))
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hPa' : 3 * δ / 5 ≤ P a)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u))
    (hδ : δ ≤ rₐ) (hrₐ : rₐ ≤ 5 * δ / 4)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 2 (ψ u) r)
    (hd₁ : ∀ r ∈ Ioo rₐ (3 * δ), 14 / 15 ≤ deriv (ψ u) r)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hM₀ : ∀ R, ψ u (3 * δ) ≤ R → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ M₀)
    (hB : (∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) ∨
      N * (r₀ + δ) - 2 * δ ≤ ψ u rₐ) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hδ₀ : 0 < δ := by linarith
  rcases le_or_gt (ψ u rₐ - a) (40 * (r₀ + 2 * δ) + w_R) with h | h
  · -- The first case: the leaf is below `u_B - ε`, so its slope over `R` is below `1.55`.
    have hIcc := smoothedMax_mem_Icc_of_sub_le_add hw_R₀ h
    rw [← hR_p] at hIcc
    have hR_a : ψ u rₐ ≤ R_p u + a := by
      rw [hR_p]
      linarith [le_smoothedMax_right hw_R₀ (40 * (r₀ + 2 * δ)) (ψ u rₐ - a)]
    exact isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_mem_Icc hw_Q hw_Qw hwδ
      hr₀ ha₀ ha hw_R hIcc hP hPm hP0 hdP hdPa hPa hddP hS hSd hS0 hQ hQ0
      (hRs ▸ le_smoothedMax_left hw_R₀ _ _) hV hc hcδ hq hδ hconv hψc htop hs hR_a hle
      (hB.resolve_right (lt_mul_add_sub_of_sub_le_add hr₀ hδ₀ ha hw_R hN h).not_ge) hR
  · -- The second case: the straight part of the bend starts at `ψ u rₐ`.
    have hRp : R_p u = ψ u rₐ - a := by
      rw [hR_p]
      exact smoothedMax_eq_right hw_R₀ h.le
    refine isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq hw_Q hw_Qw hwδ hr₀
      ha₀ ha (by linarith) hP hPm hP0 hdP hdPa hPa hPa' hddP hS hSd hS0 hS' hQ hQ0
      (hRs ▸ le_smoothedMax_right hw_R₀ _ _) hV hc hcδ hq hδ hrₐ hconv hψc htop hs
      (by rw [hRp]; ring) hd₁ hle hM₀ (hB.imp_right fun h' ↦ le_of_eq ?_) hR
    rw [hRs, smoothedMax_eq_add_add_div hr₀ hw_R₀ hw_R hN (by rw [hRp]; linarith)]

end LeafOverR

end SymplecticGeometry

end
