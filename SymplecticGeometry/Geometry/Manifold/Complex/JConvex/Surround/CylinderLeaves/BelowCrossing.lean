/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue

/-!
# The cylinder leaves below their crossing

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
past `u₀ + η`. There the curve `q = cylinderCurve w_Q c V Q P` (`CylinderLeaves/Curve.lean`) is
built with the profile `P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Profile.lean`),
where `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)` and `R_a u = ψ u rₐ` is the height of the
leaf `u` at the radius `rₐ`. This file shows that `q u` stays below the leaf over `R`,
`ψ̂ u = leafOverR ψ δ rₐ u₃' u` (`CylinderLeaves/OverR.lean`), by the width `w` up to the
height `R_p u + a ≥ R_a u`, and that the sharp bend of `q u` satisfies the criterion over `R`.

* `SymplecticGeometry.le_smoothedMax_sub_add`: `R_a u ≤ R_p u + a`, as the smoothed maximum
  lies above the maximum.
* `SymplecticGeometry.cylinderProfile_le_of_le_add`: up to `R_p u + a`, the profile `P_u` is at
  most `P a`, when `R_s u` lies above.
* `SymplecticGeometry.cylinderCurve_lt_sub_of_le_add`: so `q u R < δ - w` there, by
  `cylinderCurve_lt_sub`.
* `SymplecticGeometry.lt_leafOverR`, `SymplecticGeometry.lt_leafOverR_of_le`,
  `SymplecticGeometry.le_leafOverR_of_apply_le`: at a height in the range of the leaf above its
  corner, `ψ̂ u` is above its corner, so above `δ`, and at least `rₐ` from `R_a u` on.
* `SymplecticGeometry.cylinderCurve_lt_leafOverR_sub`: hence `q u R < ψ̂ u R - w` at those
  heights up to `R_p u + a`.
* `SymplecticGeometry.exists_isOpen_neg_smoothedMax_neg_eq_cylinderCurve`: the leaf
  `ρ u = -smoothedMax w (-σ u) (-q u)` equals `q u` on an open set of points `(u, R)` that
  contains every `(u, R)` with `u > u₀ + η` and `R ≤ R_p u + a` in an open set `T` on which
  the curve `σ` is at least `δ`. So where `σ u` fails to be smooth below that height
  (the corner of the leaf, the radius `rₐ`, the switch at `u₀ + η`), `ρ` does not see it.
* `SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_le_add`: on the bend of
  `c u + P_u`, up to `R_p u + a`, the curve satisfies the criterion over `R` from `R ≥ 40 δ`, by
  `isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

/-- The smoothed maximum of `x` and `y - a`, plus `a`, lies above `y`: so the height `R_a u`
is at most `R_p u + a` for `R_p u = smoothedMax w (R₀ u) (R_a u - a)`. -/
theorem le_smoothedMax_sub_add {w : ℝ} (hw : 0 < w) (x y a : ℝ) :
    y ≤ smoothedMax w x (y - a) + a := by
  linarith [max_le_smoothedMax hw x (y - a), le_max_right x (y - a)]

/-- For `P` nondecreasing and `S` vanishing on `(-∞, 0]`, the profile
`P (R - R_p) + S (R - R_s)` is at most `P a` when `R ≤ R_p + a` and `R ≤ R_s`. -/
theorem cylinderProfile_le_of_le_add {P S : ℝ → ℝ} {a R_p R_s R : ℝ} (hP : Monotone P)
    (hS : EqOn S 0 (Iic 0)) (hR : R ≤ R_p + a) (hRs : R ≤ R_s) :
    P (R - R_p) + S (R - R_s) ≤ P a := by
  rw [hS (mem_Iic.2 (by linarith)), Pi.zero_apply, add_zero]
  exact hP (by linarith)

/-- **The curve below `R_p u + a`.** With the profile `P_u R = P (R - R_p u) + S (R - R_s u)`,
`P` nondecreasing with `P a ≤ 7 δ / 8` and `S` vanishing on `(-∞, 0]`, the curve of width
`w_Q` is below `δ - w` at the heights `R ≤ R_p u + a` with `R ≤ R_s u`, where `c u ≤ δ / 32` and
`V u ≤ 2 w_Q + δ / 160`, for `0 < w_Q ≤ w / 1000` and `w ≤ δ / 16`. -/
theorem cylinderCurve_lt_sub_of_le_add {w_Q w δ a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR : R ≤ R_p u + a) (hRs : R ≤ R_s u) :
    cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R < δ - w :=
  cylinderCurve_lt_sub hw_Q hw_Qw hwδ hc hV
    ((cylinderProfile_le_of_le_add hP hS hR hRs).trans hPa)

/-! ### Lower bounds on the leaves over `R` -/

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' : ℝ}

/-- At a height `R` that the leaf `ψ u` takes above its corner (`δ` for `u ≤ u₃'`, `rₐ`
beyond), the leaf over `R` lies above that corner. -/
theorem lt_leafOverR {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) :
    (if u ≤ u₃' then δ else rₐ) < leafOverR ψ δ rₐ u₃' u R := by
  obtain ⟨r, hr, rfl⟩ := hR
  rw [leafOverR_def]
  exact Function.invFunOn_mem ⟨r, hr, rfl⟩

/-- At a height `R` that the leaf `ψ u` takes above its corner, the leaf over `R` is above `δ`,
for `δ ≤ rₐ`. -/
theorem lt_leafOverR_of_le (hδ : δ ≤ rₐ) {u R : ℝ}
    (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) : δ < leafOverR ψ δ rₐ u₃' u R := by
  refine lt_of_le_of_lt ?_ (lt_leafOverR hR)
  split_ifs
  exacts [le_rfl, hδ]

/-- **The leaf over `R` from `R_a u` on.** Let the leaf `ψ u` be an `i`-convex shape above its
corner (`δ` for `u ≤ u₃'`, `rₐ` beyond). At a height `R ≥ ψ u rₐ` that `ψ u` takes above its
corner, the leaf over `R` is at least `rₐ`. -/
theorem le_leafOverR_of_apply_le {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) (hRₐ : ψ u rₐ ≤ R) :
    rₐ ≤ leafOverR ψ δ rₐ u₃' u R := by
  have hlt := lt_leafOverR hR
  obtain ⟨r, hr, rfl⟩ := hR
  have heq : ψ u (leafOverR ψ δ rₐ u₃' u (ψ u r)) = ψ u r := by
    rw [leafOverR_def]
    exact Function.invFunOn_eq ⟨r, hr, rfl⟩
  by_contra! h
  -- Below `rₐ`, the corner is `δ`, and `ψ u` is strictly increasing above it.
  have hmono := StrictMonoOn.of_forall_deriv_pos (convex_Ioi _) fun r' hr' ↦
    (hconv r' hr').deriv_pos
  have hrₐ : (if u ≤ u₃' then δ else rₐ) < rₐ := hlt.trans h
  have := hmono hlt hrₐ h
  linarith

/-- **The curve below the leaf over `R`.** Under the hypotheses of
`cylinderCurve_lt_sub_of_le_add`, at a height `R` that the leaf `ψ u` takes above its corner,
the curve is below `leafOverR ψ δ rₐ u₃' u R - w`, for `δ ≤ rₐ`. -/
theorem cylinderCurve_lt_leafOverR_sub {w_Q w a : ℝ} (hδ : δ ≤ rₐ) (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR : R ≤ R_p u + a) (hRs : R ≤ R_s u)
    (hRψ : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) :
    cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R <
      leafOverR ψ δ rₐ u₃' u R - w := by
  linarith [cylinderCurve_lt_sub_of_le_add (Q := Q) hw_Q hw_Qw hwδ hP hS hPa hc hV hR hRs,
    lt_leafOverR_of_le hδ hRψ]

/-! ### The leaf is the curve below the crossing -/

/-- **The leaf is the curve below `R_p u + a`.** Let the profile and the bounds be as in
`cylinderCurve_lt_sub_of_le_add` for every `u > u₀ + η`, with `R_p u + a ≤ R_s u`, and let the
curve `q` be continuous in `(u, R)`. Let `σ` be at least `δ` on an open set `T`. Then the leaf
`ρ u R = -smoothedMax w (-σ u R) (-q u R)` equals `q u R` on an open set that contains every
`(u, R) ∈ T` with `u > u₀ + η` and `R ≤ R_p u + a`; by `le_smoothedMax_sub_add`, these include
the heights `R ≤ R_a u` when `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)`. -/
theorem exists_isOpen_neg_smoothedMax_neg_eq_cylinderCurve {w_Q w δ a u₀ η : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    {c V Q P S R_p R_s : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8)
    (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32) (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hq : Continuous fun p : ℝ × ℝ ↦
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2)
    (hT : IsOpen T) (hσ : ∀ p ∈ T, δ ≤ σ p.1 p.2) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ T ∩ {p : ℝ × ℝ | u₀ + η < p.1 ∧ p.2 ≤ R_p p.1 + a} ⊆ U ∧
      ∀ p ∈ U, -smoothedMax w (-σ p.1 p.2)
        (-cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2) =
          cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2 := by
  have hw : 0 < w := by linarith
  refine ⟨T ∩ {p | u₀ + η < p.1 ∧
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2 < δ - w},
    hT.inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt hq continuous_const)), fun p ⟨hpT, hp⟩ ↦ ⟨hpT, hp.1, ?_⟩, ?_⟩
  · exact cylinderCurve_lt_sub_of_le_add hw_Q hw_Qw hwδ hP hS hPa (hc _ hp.1) (hV _ hp.1) hp.2
      (hp.2.trans (hRs _ hp.1))
  · rintro p ⟨hpT, -, hp⟩
    rw [smoothedMax_eq_right hw (by linarith [hσ p hpT]), neg_neg]

/-! ### The criterion on the bend -/

/-- **The criterion over `R` on the bend.** Let `P` be nondecreasing and nonnegative, with
monotone slope equal to `7 / 4` on `[a, ∞)`, `P a ≤ 7 δ / 8` and
`P'' ≤ 1 / (2 (δ / 32 + P))`, and let `S` vanish on `(-∞, 0]`. At a height `R ≤ R_p u + a`
below `R_s u`, with `40 δ ≤ R`, where the step `V u` vanishes, the profile
`P_u = P (· - R_p u) + S (· - R_s u)` is below `Q` near `R` and `0 < c u ≤ δ / 32`, the curve
satisfies the criterion over `R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_le_add {w_Q δ a : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hP : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hV : V u = 0)
    (h : ∀ᶠ R' in 𝓝 R, P (R' - R_p u) + S (R' - R_s u) ≤ Q R') (hc : 0 < c u)
    (hcδ : c u ≤ δ / 32) (hR : R ≤ R_p u + a) (hRs : R < R_s u) (hR₄₀ : 40 * δ ≤ R) :
    IsConvexShapeOverRAt
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R := by
  -- Near `R`, the profile is `P (· - R_p u)`, as `S` vanishes below `R_s u`.
  have he : (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) =ᶠ[𝓝 R] fun R' ↦ P (R' - R_p u) := by
    filter_upwards [Iio_mem_nhds hRs] with R' hR'
    rw [hS (mem_Iic.2 (by linarith [mem_Iio.1 hR'])), Pi.zero_apply, add_zero]
  have hSR : S (R - R_s u) = 0 := hS (mem_Iic.2 (by linarith))
  have hd : deriv (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) R = deriv P (R - R_p u) := by
    rw [he.deriv_eq, deriv_comp_sub_const]
  have hdd : iteratedDeriv 2 (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) R =
      deriv (deriv P) (R - R_p u) := by
    rw [he.iteratedDeriv_eq, iteratedDeriv_comp_sub_const, iteratedDeriv_succ,
      iteratedDeriv_one]
  refine isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le (δ := δ) hw_Q c hV h hc hcδ
    ?_ ?_ ?_ ?_ ?_ hR₄₀
  · simpa [hSR] using hP₀ (R - R_p u)
  · rw [hSR, add_zero]
    linarith [hP (show R - R_p u ≤ a by linarith)]
  · rw [hd]
    exact hP.deriv_nonneg
  · rw [hd]
    exact (hdP (by linarith : R - R_p u ≤ a)).trans_eq (hdPa (mem_Ici.2 le_rfl))
  · rw [hdd, hSR, add_zero]
    exact hddP _

end SymplecticGeometry

end
