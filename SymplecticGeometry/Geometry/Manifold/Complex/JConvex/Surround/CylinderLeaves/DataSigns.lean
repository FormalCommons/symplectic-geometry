/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Continuation
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.RadiusBound
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DerivSign
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Smoothing
import SymplecticGeometry.Analysis.Calculus.ContDiff.Piecewise
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.SignedSqrt
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Order.Interval.Set.Piecewise

/-!
# The signs of the derivatives of the cylinder leaves past `u₀ + η`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let `χ`, `ψ`, `u₃'`, `u₄`, `u₂`, `η`, `w`, `w_Q`, `w_R`, `u_T`, `Q`, `P`,
`S`, `R₀`, `c`, `V` and `a` be data with the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). For the bend radii
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the
leaf `u ∈ (u₀ + η, u₂)` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`.
This file derives from those clauses the hypotheses of the lemmas of
`CylinderLeaves/DerivSign.lean`, and so proves that `ρ` increases in `R` and decreases in `u`.

The hypotheses on `ψ` alone are `isConvexShapeAt_of_cylinderLeafData` (the leaves are convex
shapes on the set of `CylinderLeaves/OverR.lean`), `contDiffAt_apply_of_cylinderLeafData` and
`monotoneOn_apply_of_cylinderLeafData` (the height `u ↦ ψ u rₐ` is smooth and nondecreasing
past `u₀`: inside `[u₀, u₂]` by the clauses of the smoothing, and past `u₄`, where `ψ` is the
continuation of the top leaf, `eq_leafContinuation_of_lt`). That the leaves tend to `∞` comes
from their standard form far out (`Real.tendsto_atTop_of_eq_sqrt_mul_sq_add`). The same clauses
give the bound `R / 8 + r₀ + δ` of `leafOverR_le` (`CylinderLeaves/RadiusBound.lean`) on the
leaves over `R`, `leafOverR_le_of_cylinderLeafData`.

The lemmas of `DerivSign.lean` ask `R_p` and `R_s` to be `C¹` and monotone on the whole line,
while nothing in the data controls `ψ u` below `u₀`. But `R_p = R₀` on `[u₀, u_T]`, which
contains `u₀ + η`. So the lemmas are applied to the radius `R₀` below a point `m` of
`(u₀, u₀ + η)` and `R_p` past it. This radius and the matching `R_s` are smooth
(`contDiff_ite_bendRadius`, from `contDiff_ite_le_of_eqOn`) and monotone
(`monotone_ite_bendRadius`, from `Set.monotone_ite_le`), they satisfy the two bounds that
`DerivSign.lean` asks past `m` (`apply_le_ite_bendRadius_add`, `ite_bendRadius_add_le`), and
the leaves past `m` are the same, since the curve `q u` depends only on the profile at `u`
(`cylinderCurve_congr`). A lower bound on `R₀` is one on this radius too
(`le_ite_bendRadius`).

## Main results

* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData`:
  `0 ≤ ∂ρ/∂R` for `u ∈ (u₀ + η, u₂)`;
* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_left_neg_of_cylinderLeafData`:
  `∂ρ/∂u < 0` for `u ∈ (u₀ + η, u₂)`, the height `R` being fixed.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ u₃ u₃' u₄ u₂ rₐ : ℝ}

/-! ### The hypotheses on `ψ` -/

/-- **The leaves are convex shapes.** If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are `i`-convex shapes
on `(δ, ∞)`, `ψ` keeps the glued family on the leaves `u ≤ u₃' ≤ 1`, and the leaves of `ψ` are
`i`-convex shapes on `[-64 δ², u₂] × (rₐ, ∞)`, then they are `i`-convex shapes at the points of
`(-64 δ², u₃'] × (δ, ∞) ∪ (-64 δ², u₂) × (rₐ, ∞)`, the set of `CylinderLeaves/OverR.lean`. -/
theorem isConvexShapeAt_of_cylinderLeafData (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hψ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) :
    ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ,
      IsConvexShapeAt (ψ x.1) x.2 := by
  rintro ⟨u, r⟩ (⟨⟨hu₀, hu⟩, hr⟩ | ⟨hu, hr⟩)
  · rw [hkeep u hu]
    exact isConvexShapeAt_gluedLeafFamily hδ hχ ⟨hu₀.le, hu.trans hu₃'⟩ hr
  · exact hψ _ ⟨Ioo_subset_Icc_self hu, hr⟩

/-- **The leaves over `R` lie below `R / 8 + r₀ + δ`, from the data.** Let `u₀ = -64 δ²` and
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that
are hypotheses here, with `u₀ ≤ u₃' ≤ v` and `u₃' ≤ 1`. For `u ∈ (u₀, u₂)` and every height
`R > ψ u rₐ`, `leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ`. This is `leafOverR_le`, whose
remaining hypotheses the clauses give: the leaves are standard from `r₀` on up to `u₃'`, and
the lowest leaf `ψ u₀ = χ (-8 δ)` is nonnegative. -/
theorem leafOverR_le_of_cylinderLeafData {r₀ v : ℝ} (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hχ₀ : ∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) (hr₀ : 3 * δ ≤ r₀)
    (hu₀₃' : -64 * δ ^ 2 ≤ u₃') (hu₃' : u₃' ≤ 1) (hu₃'v : u₃' ≤ v)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) {u R : ℝ}
    (hu : u ∈ Ioo (-64 * δ ^ 2) u₂) (hR : ψ u (5 * δ / 4) < R) :
    leafOverR ψ δ (5 * δ / 4) u₃' u R ≤ R / 8 + r₀ + δ := by
  have hsqrt : signedSqrt (-64 * δ ^ 2) = -8 * δ := by
    rw [signedSqrt_of_nonpos (by nlinarith), show -(-64 * δ ^ 2) = (8 * δ) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  refine leafOverR_le (u₃ := u₃') hδ.le (by linarith) hψ₂ hψ₃
    (isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep) (fun u' hu' r hr ↦ ?_)
    (fun r _ ↦ ?_) le_rfl hu₀₃' (by linarith) hu hR.le fun _ ↦ hR
  · rw [hkeep u' hu'.2]
    exact hvstd u' ⟨hu'.1, hu'.2.trans hu₃'v⟩ r hr
  · rw [hkeep _ hu₀₃', gluedLeafFamily_of_le_one (by nlinarith), hsqrt, hχ₀]
    exact Real.sqrt_nonneg _

/-- **The height of the leaves at `rₐ` is smooth past `u₀`.** If `ψ` is smooth on
`[-64 δ², u₂] × [rₐ, ∞)` and is the glued family outside `[u₃, u₄] × [rₐ, γ]`, with
`1 ≤ u₄ < u₂`, then `u ↦ ψ u rₐ` is smooth at every `u > -64 δ²`. -/
theorem contDiffAt_apply_of_cylinderLeafData
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici rₐ))
    (hu₄ : 1 ≤ u₄) (hu₄₂ : u₄ < u₂) {u : ℝ} (hu : -64 * δ ^ 2 < u) :
    ContDiffAt ℝ ∞ (fun u ↦ ψ u rₐ) u := by
  rcases lt_or_ge u u₂ with h | h
  · exact (hψ₂.uncurry_right rₐ self_mem_Ici).contDiffAt (Icc_mem_nhds hu h)
  · -- Past `u₄`, the height is that of the continuation of the top leaf.
    have hev : (fun u ↦ ψ u rₐ) =ᶠ[𝓝 u]
        fun u ↦ χ 1 rₐ + √(64 * rₐ ^ 2 + u) - √(64 * rₐ ^ 2 + 1) := by
      filter_upwards [eventually_gt_nhds (hu₄₂.trans_le h)] with u' hu'
      rw [eq_leafContinuation_of_lt hψ₁ hu₄ hu', leafContinuation_def]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine (contDiffAt_const.add (ContDiffAt.sqrt (by fun_prop) ?_)).sub contDiffAt_const
    have : 0 ≤ 64 * rₐ ^ 2 := by positivity
    linarith

/-- **The height of the leaves at `rₐ` is nondecreasing past `u₀`.** If `u ↦ ψ u rₐ` is strictly
increasing on `[-64 δ², u₂]` and `ψ` is the glued family outside `[u₃, u₄] × [rₐ, γ]`, with
`1 ≤ u₄ < u₂`, then `u ↦ ψ u rₐ` is nondecreasing on `[-64 δ², ∞)`. -/
theorem monotoneOn_apply_of_cylinderLeafData
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₄ : StrictMonoOn (fun u ↦ ψ u rₐ) (Icc (-64 * δ ^ 2) u₂))
    (hu₄ : 1 ≤ u₄) (hu₄₂ : u₄ < u₂) :
    MonotoneOn (fun u ↦ ψ u rₐ) (Ici (-64 * δ ^ 2)) := by
  -- Past `u₄`, the height is that of the continuation, which increases.
  have hcont : ∀ x y, u₄ < x → x ≤ y → ψ x rₐ ≤ ψ y rₐ := fun x y hx hxy ↦ by
    rw [eq_leafContinuation_of_lt hψ₁ hu₄ hx, eq_leafContinuation_of_lt hψ₁ hu₄ (hx.trans_le hxy),
      leafContinuation_def, leafContinuation_def]
    gcongr
  intro x hx y hy hxy
  rcases le_or_gt y u₂ with h | h
  · exact hψ₄.monotoneOn ⟨hx, hxy.trans h⟩ ⟨hy, h⟩ hxy
  rcases le_or_gt x u₂ with h' | h'
  · -- Pass through a point of `(u₄, u₂]` above `x`.
    set z := max x ((u₄ + u₂) / 2)
    have hz : (u₄ + u₂) / 2 ≤ z := le_max_right _ _
    have hz₂ : z ≤ u₂ := max_le h' (by linarith)
    calc ψ x rₐ ≤ ψ z rₐ :=
          hψ₄.monotoneOn ⟨hx, h'⟩ ⟨mem_Ici.1 hx |>.trans (le_max_left _ _), hz₂⟩
            (le_max_left _ _)
      _ ≤ ψ y rₐ := hcont z y (by linarith) (hz₂.trans h.le)
  · exact hcont x y (hu₄₂.trans h') hxy

/-! ### The bend radii, modified below a point `m` -/

variable {η w w_Q w_R u_T a C_L R_q : ℝ} {Q P S R₀ c V : ℝ → ℝ}

/-- **The bend radii, made smooth below `u₀`.** Let `ψ` be smooth on `[-64 δ², u₂] × [rₐ, ∞)`
and the glued family outside `[u₃, u₄] × [rₐ, γ]`, with `1 ≤ u₄ < u₂`, let `R₀` be smooth, and
let `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` equal `R₀ u` for `u ∈ [-64 δ², u_T]`. Then for
`m ∈ (-64 δ², u_T)` the radius that is `R₀` up to `m` and `R_p` beyond, and the matching
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, are smooth. -/
theorem contDiff_ite_bendRadius
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici rₐ))
    (hu₄ : 1 ≤ u₄) (hu₄₂ : u₄ < u₂) (hR₀ : ContDiff ℝ ∞ R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u rₐ - a)) R₀ (Icc (-64 * δ ^ 2) u_T))
    {m : ℝ} (hm : m ∈ Ioo (-64 * δ ^ 2) u_T) :
    ContDiff ℝ ∞ (fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) ∧
      ContDiff ℝ ∞ (fun u ↦ smoothedMax w_R C_L
        ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a + 6 * δ / 5)) := by
  have hp : ContDiff ℝ ∞
      (fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) :=
    contDiff_ite_le_of_eqOn (fun _ _ ↦ hR₀.contDiffAt)
      (fun u hu ↦ ContDiffAt.smoothedMax (δ := w_R) hR₀.contDiffAt
        ((contDiffAt_apply_of_cylinderLeafData hψ₁ hψ₂ hu₄ hu₄₂ hu).sub contDiffAt_const))
      (fun u hu ↦ hR₀eq (Ioo_subset_Icc_self hu)) hm
  exact ⟨hp, ContDiff.smoothedMax (δ := w_R) contDiff_const
    ((hp.add contDiff_const).add contDiff_const)⟩

/-- **The bend radii, made monotone below `u₀`.** Let `R₀` be monotone, let `u ↦ ψ u rₐ` be
nondecreasing on `[u₀, ∞)`, and let `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` equal `R₀` at
a point `m ≥ u₀`. Then the radius that is `R₀` up to `m` and `R_p` beyond, and the matching
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, are monotone. -/
theorem monotone_ite_bendRadius {u₀ m : ℝ} (hR₀ : Monotone R₀)
    (hψ : MonotoneOn (fun u ↦ ψ u rₐ) (Ici u₀)) (hm : u₀ ≤ m)
    (hR₀m : smoothedMax w_R (R₀ m) (ψ m rₐ - a) = R₀ m) :
    Monotone (fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) ∧
      Monotone (fun u ↦ smoothedMax w_R C_L
        ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a + 6 * δ / 5)) := by
  have hp : Monotone fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a) :=
    monotone_ite_le (hR₀.monotoneOn _) (fun x hx y hy hxy ↦ smoothedMax_le_smoothedMax
      (hR₀ hxy) (sub_le_sub_right (hψ (hm.trans hx) (hm.trans hy) hxy) a)) hR₀m.symm
  exact ⟨hp, fun x y hxy ↦ smoothedMax_le_smoothedMax le_rfl (by linarith [hp hxy])⟩

/-- Past `m`, the radius that is `R₀` up to `m` and `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`
beyond is at least `ψ u rₐ - a`, for `w_R > 0`. -/
theorem apply_le_ite_bendRadius_add (hw_R : 0 < w_R) {m u : ℝ} (hu : m < u) :
    ψ u rₐ ≤ (if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a := by
  rw [ite_eq_right hu.not_ge]
  linarith [le_smoothedMax_right hw_R (R₀ u) (ψ u rₐ - a)]

/-- For `w_R > 0`, a lower bound `R_q ≤ R₀ u` is also one of the radius that is `R₀` up to `m`
and `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond. -/
theorem le_ite_bendRadius (hw_R : 0 < w_R) {m u : ℝ} (h : R_q ≤ R₀ u) :
    R_q ≤ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a) := by
  split_ifs
  exacts [h, h.trans (le_smoothedMax_left hw_R _ _)]

/-- For `δ ≥ 0` and `w_R > 0`, the radius `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)` is
at least `R_p u + a`, for `R_p` the radius that is `R₀` up to `m` and
`smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond. -/
theorem ite_bendRadius_add_le (hδ : 0 ≤ δ) (hw_R : 0 < w_R) (m u : ℝ) :
    (if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a ≤
      smoothedMax w_R C_L
        ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a + 6 * δ / 5) := by
  linarith [le_smoothedMax_right hw_R C_L
    ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)) + a + 6 * δ / 5)]

/-! ### The signs of the derivatives -/

/-- **The cylinder leaves past `u₀ + η` increase in `R`, from the data.** Let `u₀ = -64 δ²` and
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that
are hypotheses here. For `u₀ + η < u < u₂` and every height `R`, the leaf
`R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, has nonnegative derivative at `R`. -/
theorem deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hu_T : -64 * δ ^ 2 + η < u_T)
    (hQ : ContDiff ℝ ∞ Q) (hQ' : Monotone (deriv Q)) (hQ0 : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q))
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hR₀ : ContDiff ℝ ∞ R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    {u : ℝ} (hu : u ∈ Ioo (-64 * δ ^ 2 + η) u₂) (R : ℝ) :
    0 ≤ deriv (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R)) R := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, -64 * δ ^ 2 < m ∧ m < -64 * δ ^ 2 + η :=
    ⟨-64 * δ ^ 2 + η / 2, by linarith, by linarith⟩
  have hm : m ∈ Ioo (-64 * δ ^ 2) u_T := ⟨by linarith, by linarith⟩
  have hmu : m < u := by linarith [hu.1]
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) hψ₁ hψ₂ hu₄.le hu₄₂ hR₀ hR₀eq hm
  have h := deriv_smoothedMin_max_leafOverR_nonneg (u₂ := u₂) (u₃' := u₃') (ψ := ψ)
    (by linarith : δ ≤ 5 * δ / 4) hη.le hw_Q hw_Qw hwδ (hc.of_le (by simp))
    (hV.of_le (by simp)) (hQ.of_le (by simp)) (hP.of_le (by simp)) (hS.of_le (by simp))
    (hRp.of_le (by simp)) (hRs.of_le (by simp))
    (monotone_of_deriv_nonneg (hQ.differentiable (by simp)) fun x ↦
      (hQ0 (mem_Iic.2 (min_le_right x R_q))).symm.le.trans (hQ' (min_le_left x R_q)))
    hPm hSm (fun x hx ↦ hS0 hx) hPa (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
    (fun v _ ↦ ite_bendRadius_add_le hδ.le hw_R m v)
    (isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep)
    (fun u hu ↦ Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (by norm_num) (hψ₆ u hu.1.le))
    ((hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).of_le (by simp))
    (fun v hv ↦ apply_le_ite_bendRadius_add hw_R (by linarith [hv.1])) hu R
  -- Past `m` the leaves are those of the data.
  refine h.trans_eq (congrArg (deriv · R) (funext fun R' ↦ congrArg (smoothedMin w _)
    (congrFun (cylinderCurve_congr (by simp only [ite_eq_right hmu.not_ge])) R')))

/-- **The cylinder leaves past `u₀ + η` decrease in `u`, from the data.** Let `u₀ = -64 δ²` and
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that
are hypotheses here. For `u₀ + η < u < u₂` and every height `R`, the map
`u' ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u' R)) (q u' R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, has negative derivative at `u`. -/
theorem deriv_smoothedMin_max_leafOverR_left_neg_of_cylinderLeafData (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₄ : ∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hu_T : -64 * δ ^ 2 + η < u_T) (hQ : ContDiff ℝ ∞ Q)
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hR₀ : ContDiff ℝ ∞ R₀) (hR₀m : Monotone R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hc' : ∀ u, deriv c u < 0)
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    (hV' : ∀ u, |deriv V u| ≤ -deriv c u / 2)
    {u : ℝ} (hu : u ∈ Ioo (-64 * δ ^ 2 + η) u₂) (R : ℝ) :
    deriv (fun u' ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u' R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u' R)) u < 0 := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, -64 * δ ^ 2 < m ∧ m < -64 * δ ^ 2 + η :=
    ⟨-64 * δ ^ 2 + η / 2, by linarith, by linarith⟩
  have hm : m ∈ Ioo (-64 * δ ^ 2) u_T := ⟨hm₁, by linarith⟩
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) hψ₁ hψ₂ hu₄.le hu₄₂ hR₀ hR₀eq hm
  obtain ⟨hRpm, hRsm⟩ := monotone_ite_bendRadius (C_L := C_L) (δ := δ) hR₀m
    (monotoneOn_apply_of_cylinderLeafData hψ₁ (hψ₄ _ le_rfl) hu₄.le hu₄₂) hm₁.le
    (hR₀eq (Ioo_subset_Icc_self hm))
  have h := deriv_smoothedMin_max_leafOverR_left_neg (u₂ := u₂) (u₃' := u₃') (ψ := ψ)
    (by linarith : δ ≤ 5 * δ / 4) hη.le hw_Q hw_Qw hwδ (hc.of_le (by simp))
    (hV.of_le (by simp)) (hQ.of_le (by simp)) (hP.of_le (by simp)) (hS.of_le (by simp))
    (hRp.of_le (by simp)) (hRs.of_le (by simp))
    hPm hSm hRpm hRsm (fun x hx ↦ hS0 hx) hPa (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
    (fun v _ ↦ ite_bendRadius_add_le hδ.le hw_R m v) (fun u _ ↦ hc' u) (fun u _ ↦ hV' u)
    (isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep)
    (fun u hu ↦ Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (by norm_num) (hψ₆ u hu.1.le))
    ((hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).of_le (by simp))
    (fun x hx ↦ hψ₃ x ⟨Ioo_subset_Icc_self hx.1, mem_Ici.2 (mem_Ioi.1 hx.2).le⟩)
    (fun v hv ↦ apply_le_ite_bendRadius_add hw_R (by linarith [hv.1])) hu R
  -- Past `m` the leaves are those of the data.
  refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_) h
  filter_upwards [eventually_gt_nhds (hm₂.trans hu.1)] with u' hu'
  exact congrArg (smoothedMin w _)
    (congrFun (cylinderCurve_congr (by simp only [ite_eq_right hu'.not_ge])) R)

end SymplecticGeometry

end
