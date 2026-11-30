/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BelowCrossing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.HandOver
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StandardLeaves
import SymplecticGeometry.Order.Basic

/-!
# The cylinder leaves past `u₀ + η`: the standard clause

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves
`u ∈ (u₀ + η, u₂]`. With the leaf over `R`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u`
(`CylinderLeaves/OverR.lean`), and the curve `q = cylinderCurve w_Q c V Q P_u` of the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Curve.lean`), the leaf is
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)`. This file proves its
standard clause, and says how the cylinders follow.

*The standard clause.* `ρ u R = √(R ^ 2 - u) / 8` wherever `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`. The first condition gives the second
(`SymplecticGeometry.sq_le_of_le_smoothedMin_max_leafOverR`): at the heights up to
`R_a u = ψ u rₐ`, the leaf is below the curve, which is below `δ - w < γ`
(`smoothedMin_cylinderCurve_lt_sub_of_le_add`), whatever `ψ̂ u` is there; past `R_a u`,
`γ ≤ ψ̂ u R`, and since `ψ u` increases and is standard from `γ` on, `R` is at least
`ψ u γ = √(64 γ ^ 2 + u)` (`sq_le_of_lt_apply_of_le_leafOverR`,
`CylinderLeaves/StandardLeaves.lean`, by the intermediate value theorem on `[rₐ, γ]`).
At such heights `ψ̂ u R = √(R ^ 2 - u) / 8 ≥ γ`
(`leafOverR_eq_sqrt_of_sq_le`), so `max δ (ψ̂ u R) = ψ̂ u R`, and what remains is that the leaf
`smoothedMin w (ψ̂ u R) (q u R)` is `ψ̂ u R` there
(`SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_or`). This last fact is

* for `u ≥ u_T`, the two crossing cases of `CylinderLeaves/StandardLeaves.lean`
  (`smoothedMin_cylinderCurve_eq_of_le_apply_of_mem_Icc`,
  `smoothedMin_cylinderCurve_eq_of_le_apply_of_le`, applied with `g = ψ̂ u`);
* for the hand-over `u ∈ (u₀ + η, u_T]`, where `R_p u ≤ R_T = 40 (r₀ + 2 δ)`,
  `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_sqrt_of_le`: from `C_L = 48 (r₀ + 2 δ)` on
  both arguments of the curve are at least `√(R ^ 2 - u) / 8 + 2 w`
  (`sqrt_sq_sub_div_eight_add_le_const_add_left`, `sqrt_sq_sub_div_eight_add_le_const_add_right`),
  and such heights are past `C_L` (`SymplecticGeometry.mul_add_le_of_sq_le`), as `8 r₀ < γ` and
  `104 δ < γ`. `SymplecticGeometry.smoothedMin_max_leafOverR_cylinderCurve_eq_sqrt_of_le` is
  the standard clause for these leaves. From the data of `eventually_exists_cylinderLeafData`
  (`CylinderLeaves/Data.lean`), with `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
  `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, it gives
  `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc`: on
  `[u₀, u_T]` the bend radius `R_p u` is `R₀ u ≤ R_T`, a smoothed maximum is at least each of its
  arguments (`le_smoothedMax_right`), and the leaves `u ≤ u_T < u₃'` are leaves of the glued
  family, continuous and convex past `δ` by the clauses of `χ`. It assumes `104 δ < γ`, which is
  not a clause of the data but holds for every small `δ`.

*The cylinders.* For the top leaves, where `V u = 0` and `R_a u > b + δ` with `1 < b`
(`exists_forall_add_lt_apply`, `CylinderLeaves/BendHeight.lean`, with `b = χ 1 δ`), the leaf is
the cylinder `c u` on `[0, 1]`: this is `smoothedMin_cylinderCurve_eq_of_mem_Icc`
(`CylinderLeaves/BelowCrossing.lean`) with `g R = max δ (ψ̂ u R)` and
`hg := fun _ _ ↦ le_max_left _ _`, so this file states nothing for it.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' γ u R : ℝ}

/-! ### Heights where the leaf is at least `γ` -/

/-- **Where the leaf is at least `γ`, the height is standard.** Let the leaf `ψ u` be as in
`sq_le_of_lt_apply_of_le_leafOverR`. Let the curve `q` be built with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` as in `cylinderCurve_lt_sub_of_le_add`, and let
`ψ u rₐ ≤ R_p u + a ≤ R_s u`. If the leaf
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` has `γ ≤ ρ u R`, then
`64 γ ^ 2 + u ≤ R ^ 2`. -/
theorem sq_le_of_le_smoothedMin_max_leafOverR {w_Q w a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s : ℝ → ℝ}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR_a : ψ u rₐ ≤ R_p u + a) (hRs : R_p u + a ≤ R_s u)
    (hδ : δ ≤ rₐ) (hψc : ContinuousOn (ψ u) (Ici rₐ))
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hrₐ : rₐ < γ) (hstd : ψ u γ = √(64 * γ ^ 2 + u))
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) :
    64 * γ ^ 2 + u ≤ R ^ 2 := by
  have hw : 0 < w := by linarith
  rcases le_or_gt R (ψ u rₐ) with hR | hR
  · -- Up to `R_a u` the leaf is below `δ - w < γ`.
    have := smoothedMin_cylinderCurve_lt_sub_of_le_add (g := fun R ↦ max δ (leafOverR ψ δ rₐ u₃'
      u R)) (Q := Q) (c := c) (V := V) hw_Q hw_Qw hwδ hP hS hPa hc hV (hR.trans hR_a)
      ((hR.trans hR_a).trans hRs)
    rw [cylinderProfile_def] at this
    linarith
  · refine sq_le_of_lt_apply_of_le_leafOverR hδ hψc hconv hrₐ hstd hR ?_
    exact (le_max_iff.1 (h.trans (smoothedMin_le_left hw _ _))).resolve_left (by linarith)

/-! ### The standard clause -/

/-- **The standard clause, from the leaf at the standard heights.** Under the hypotheses of
`sq_le_of_le_smoothedMin_max_leafOverR`, let `ψ u r = √(64 r ^ 2 + u)` for `γ ≤ r`, let
`0 ≤ R`, and suppose that at `R`, if `64 γ ^ 2 + u ≤ R ^ 2`, the leaf
`smoothedMin w (ψ̂ u R) (q u R)` is `ψ̂ u R`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, then the
leaf `ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_or {w_Q w a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s : ℝ → ℝ}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR_a : ψ u rₐ ≤ R_p u + a) (hRs : R_p u + a ≤ R_s u)
    (hδ : δ ≤ rₐ) (hψc : ContinuousOn (ψ u) (Ici rₐ))
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hrₐ : rₐ < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hR : 0 ≤ R)
    (hleaf : 64 * γ ^ 2 + u ≤ R ^ 2 → smoothedMin w (leafOverR ψ δ rₐ u₃' u R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) =
        leafOverR ψ δ rₐ u₃' u R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) =
        √(R ^ 2 - u) / 8 := by
  have hcor : (if u ≤ u₃' then δ else rₐ) < γ := (ite_le_of_le hδ).trans_lt hrₐ
  have hsq : 64 * γ ^ 2 + u ≤ R ^ 2 := h.elim (sq_le_of_le_smoothedMin_max_leafOverR hw_Q hw_Qw
    hwδ hP hS hPa hc hV hR_a hRs hδ hψc hconv hrₐ (hstd γ le_rfl)) id
  have hγ := le_leafOverR_of_sq_le hconv hcor hstd hR hsq
  rw [max_eq_right ((hδ.trans hrₐ.le).trans hγ), hleaf hsq,
    leafOverR_eq_sqrt_of_sq_le hconv hcor hstd hR hsq]

/-- **The standard heights are past `C_L`.** For `0 ≤ R`, `-64 δ ^ 2 ≤ u`, `0 ≤ δ`,
`8 r₀ < γ` and `104 δ < γ`, a height with `64 γ ^ 2 + u ≤ R ^ 2` is at least
`C_L = 48 (r₀ + 2 δ)`. -/
theorem mul_add_le_of_sq_le {r₀ : ℝ} (hR : 0 ≤ R) (hu : -(64 * δ ^ 2) ≤ u)
    (hδ : 0 ≤ δ) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ) (h : 64 * γ ^ 2 + u ≤ R ^ 2) :
    48 * (r₀ + 2 * δ) ≤ R := by
  -- `R ^ 2 ≥ 64 γ ^ 2 - 64 δ ^ 2 ≥ 49 γ ^ 2`, so `R ≥ 7 γ ≥ 48 (r₀ + 2 δ)`.
  have h7 : 7 * γ ≤ R := by nlinarith
  linarith

/-- **The hand-over leaves at the standard heights.** Let `0 < w_Q ≤ min (w / 2) (δ / 1000)`,
`w ≤ δ / 16`, `0 ≤ a ≤ δ`, `0 ≤ r₀`, `-64 δ ^ 2 ≤ u`, and let the profile be built from
`P`, differentiable, nonnegative and of slope `7 / 4` on `[a, ∞)`, and `S ≥ 0`, with
`R_p u ≤ 40 (r₀ + 2 δ)`. Let `(R' - 24 (r₀ + 2 δ)) / 2 ≤ Q R'` for all `R'`,
`0 ≤ c u` and `0 ≤ V u ≤ 2 w_Q + δ / 160`. At a height `R ≥ 48 (r₀ + 2 δ)` where
`g R = √(R ^ 2 - u) / 8`, the leaf `smoothedMin w (g R) (q u R)` is `g R`. -/
theorem smoothedMin_cylinderCurve_eq_of_sqrt_of_le {w_Q w r₀ a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 2) (hw_Qδ : w_Q ≤ δ / 1000) (hwδ : w ≤ δ / 16) (ha : 0 ≤ a) (haδ : a ≤ δ)
    (hr₀ : 0 ≤ r₀) (hu : -(64 * δ ^ 2) ≤ u) {c V Q P S R_p R_s g : ℝ → ℝ}
    (hP : Differentiable ℝ P) (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hP₀ : ∀ y, 0 ≤ P y) (hS₀ : ∀ y, 0 ≤ S y) (hR_p : R_p u ≤ 40 * (r₀ + 2 * δ))
    (hQ : ∀ R', (R' - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q R') (hc : 0 ≤ c u) (hV₀ : 0 ≤ V u)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR : 48 * (r₀ + 2 * δ) ≤ R) (hg : g R = √(R ^ 2 - u) / 8) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = g R := by
  have hw : 0 < w := by linarith
  have hδ : 0 ≤ δ := by linarith
  obtain ⟨k₁, hk₁, k₂, hk₂, hq⟩ := cylinderCurve_eq_smoothedMin_add hw_Q hw_Qδ c V Q
    (fun u R ↦ P (R - R_p u) + S (R - R_s u)) hV₀ hV
  have h₁ := sqrt_sq_sub_div_eight_add_le_const_add_left (x := c u + k₁) (R := R)
    (R_q := 8 * (r₀ + 2 * δ)) hδ hwδ (by linarith) hu (by linarith [hk₁.1]) hQ (by linarith)
  have h₂ := sqrt_sq_sub_div_eight_add_le_const_add_right (x := c u + k₂) (R := R)
    (R_s := R_s u) (R_T := 40 * (r₀ + 2 * δ)) hP hP' hP₀ hS₀ hR_p (by linarith [hk₂.1]) hδ hwδ
    hu (by linarith) ha (by linarith)
  rw [hq, hg]
  exact smoothedMin_smoothedMin_eq_left hw hw_Q (by linarith) (by linarith)

/-- **The standard clause for the hand-over leaves.** Let the leaf `ψ u`, the profile and the
curve be as in `smoothedMin_max_leafOverR_eq_sqrt_of_or` and
`smoothedMin_cylinderCurve_eq_of_sqrt_of_le`, with `R_p u ≤ 40 (r₀ + 2 δ)`, `8 r₀ < γ` and
`104 δ < γ`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a height `R ≥ 0`, then the leaf
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_cylinderCurve_eq_sqrt_of_le {w_Q w r₀ a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hw_Qδ : w_Q ≤ δ / 1000) (hwδ : w ≤ δ / 16)
    (ha : 0 ≤ a) (haδ : a ≤ δ) (hr₀ : 0 ≤ r₀) (hu : -(64 * δ ^ 2) ≤ u)
    {c V Q P S R_p R_s : ℝ → ℝ} (hPm : Monotone P) (hP : Differentiable ℝ P)
    (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hP₀ : ∀ y, 0 ≤ P y)
    (hPa : P a ≤ 7 * δ / 8) (hS : EqOn S 0 (Iic 0)) (hS₀ : ∀ y, 0 ≤ S y)
    (hR_p : R_p u ≤ 40 * (r₀ + 2 * δ)) (hQ : ∀ R', (R' - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q R')
    (hc₀ : 0 ≤ c u) (hc : c u ≤ δ / 32) (hV₀ : 0 ≤ V u) (hV : V u ≤ 2 * w_Q + δ / 160)
    (hR_a : ψ u rₐ ≤ R_p u + a) (hRs : R_p u + a ≤ R_s u) (hδ : δ ≤ rₐ)
    (hψc : ContinuousOn (ψ u) (Ici rₐ))
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hrₐ : rₐ < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) (hγr₀ : 8 * r₀ < γ)
    (hγδ : 104 * δ < γ) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) =
        √(R ^ 2 - u) / 8 := by
  have hcor : (if u ≤ u₃' then δ else rₐ) < γ := (ite_le_of_le hδ).trans_lt hrₐ
  refine smoothedMin_max_leafOverR_eq_sqrt_of_or hw_Q hw_Qw hwδ hPm hS hPa hc hV hR_a hRs hδ hψc
    hconv hrₐ hstd hR (fun hsq ↦ ?_) h
  exact smoothedMin_cylinderCurve_eq_of_sqrt_of_le hw_Q (by linarith) hw_Qδ hwδ ha haδ hr₀
    hu hP hP' hP₀ hS₀ hR_p hQ hc₀ hV₀ hV (mul_add_le_of_sq_le hR hu (by linarith) hγr₀ hγδ hsq)
    (leafOverR_eq_sqrt_of_sq_le hconv hcor hstd hR hsq)

open scoped ContDiff in
/-- **The standard clause of the hand-over cylinder leaves, from the data.** Let
`u₀ = -64 δ²` and `rₐ = 5 δ / 4`, let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, and let `104 δ < γ`. For
`u₀ + η < u ≤ u_T` with `u ≤ u₂` and a height `R ≥ 0`, write
`ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. If `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`, then `ρ u R = √(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc {χ ψ : ℝ → ℝ → ℝ}
    {δ γ r₀ u₃' u₂ η w w_Q w_R u_T a R_q R_T C_L : ℝ} {Q P S R₀ c V : ℝ → ℝ} (hδ : 0 < δ)
    (hχ₃ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ))
    (hχ₅ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hr₀ : r₀ ∈ Ioo δ (γ / 8)) (hu₃' : u₃' ≤ 1)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hR_T : R_T = 5 * R_q) (hη : 0 < η)
    (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_Qδ : w_Q ≤ δ / 1000)
    (hw_R : 0 < w_R) (hu_T : u_T ≤ u₃') (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a) (haδ : a ≤ δ)
    (hPa : P a ≤ 7 * δ / 8) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hc₀ : ∀ u ≤ u₂, w_Q ≤ c u)
    (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160)) (hγδ : 104 * δ < γ)
    {u R : ℝ} (hu : u ∈ Ioc (-64 * δ ^ 2 + η) u_T) (huu₂ : u ≤ u₂) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦
          P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
            6 * δ / 5))) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  subst hR_T hR_q
  obtain ⟨hu₁, hu₂⟩ := hu
  have hu₀ : -64 * δ ^ 2 < u := by linarith
  have huu₃' : u ≤ u₃' := hu₂.trans hu_T
  have hu₀1 : u ∈ Icc (-64 * δ ^ 2) 1 := ⟨hu₀.le, huu₃'.trans hu₃'⟩
  -- The leaf `ψ u` is a leaf of `χ`.
  obtain ⟨ℓ, hℓ, hψu⟩ := gluedLeafFamily_mem_image (χ := χ) hδ.le hu₀1
  rw [← hkeep u huu₃'] at hψu
  have hRp : smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) = R₀ u := hR₀eq ⟨hu₀.le, hu₂⟩
  refine smoothedMin_max_leafOverR_cylinderCurve_eq_sqrt_of_le (r₀ := r₀) hw_Q hw_Qw hw_Qδ hwδ
    ha.le haδ (by linarith [hr₀.1]) (by linarith) hPm (hP.differentiable (by simp)) hP' hP₀
    hPa hS0 hS₀ ?_ hQ ((hc₀ u huu₂).trans' hw_Q.le) (hcδ u hu₁.le) (hVI u).1
    (hVI u).2 ?_ ?_ (by linarith) ?_ ?_ (by linarith [hr₀.1]) (hψ₆ u (by linarith))
    (by linarith [hr₀.2]) hγδ hR h
  · -- On `[u₀, u_T]` the bend radius is `R₀ u ≤ R_T`.
    rw [hRp]
    linarith [(hR₀I u).2]
  · linarith [le_smoothedMax_right hw_R (R₀ u) (ψ u (5 * δ / 4) - a)]
  · linarith [le_smoothedMax_right hw_R C_L
      (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5)]
  · rw [← hψu]
    exact (hχ₃ ℓ hℓ).mono (Ici_subset_Ici.2 (by linarith))
  · intro r' hr'
    simp only [huu₃', ↓reduceIte] at hr'
    rw [hkeep u huu₃']
    exact isConvexShapeAt_gluedLeafFamily hδ.le hχ₅ hu₀1 hr'

end SymplecticGeometry

end
