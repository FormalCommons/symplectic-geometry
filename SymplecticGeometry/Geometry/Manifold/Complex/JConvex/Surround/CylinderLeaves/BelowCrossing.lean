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
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile

/-!
# The cylinder leaves below their crossing

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
past `u₀ + η`. There the curve `q = cylinderCurve w_Q c V Q P` (`CylinderLeaves/Curve.lean`) is
built with the profile `P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Profile.lean`),
where `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)` and `R_a u = ψ u rₐ` is the height of the
leaf `u` at the radius `rₐ`. This file shows that `q u` stays below the leaf over `R`,
`ψ̂ u = leafOverR ψ δ rₐ u₃' u` (`CylinderLeaves/OverR.lean`), by the width `w` up to the
height `R_p u + a ≥ R_a u`, and that the sharp bend of `q u` satisfies the criterion over `R`.

The height `R_a u` is at most `R_p u + a` by `le_smoothedMax_right`.

* `SymplecticGeometry.cylinderCurve_lt_sub_of_le_add`: up to `R_p u + a`, and below `R_s u`,
  `q u R < δ - w`, by `cylinderProfile_le_of_le_add` and `cylinderCurve_lt_sub`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_lt_sub_of_le_add`: so the leaf
  `ρ u = smoothedMin w g (q u)` is below `δ - w` there too, for every `g`; at `u = 1`, as
  `R_a 1 > χ 1 δ + δ`, the leaf `1` passes inside the corner of the leaf of `χ 1`.
* `SymplecticGeometry.cylinderCurve_lt_leafOverR_sub`: hence `q u R < ψ̂ u R - w` at the
  heights up to `R_p u + a` that `ψ u` takes above its corner, by `lt_leafOverR_of_le`.
* `SymplecticGeometry.exists_isOpen_smoothedMin_eq_cylinderCurve`: the leaf
  `ρ u = smoothedMin w (σ u) (q u)` equals `q u` on an open set of points `(u, R)` that
  contains every `(u, R)` with `u > u₀ + η` and `R ≤ R_p u + a` in an open set `T` on which
  the curve `σ` is at least `δ`. So where `σ u` fails to be smooth below that height
  (the corner of the leaf, the radius `rₐ`, the switch at `u₀ + η`), `ρ` does not see it.
* `SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_le_add`: on the bend of
  `c u + P_u`, up to `R_p u + a`, the curve satisfies the criterion over `R` from `R ≥ 40 δ`, by
  `isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_add`: hence, when
  `40 δ ≤ R_p u`, the leaf `ρ u = smoothedMin w g (q u)` satisfies the criterion over `R` at
  every height in `(0, R_p u + a]` near which `δ ≤ g`: there `ρ u = q u`, which is the constant
  `c u` below `40 δ` and the bend above.

For the top leaves, where the step `V u` vanishes and `R_a u` is above `b + δ` for some `b > 1`
(`exists_forall_add_lt_apply`, `CylinderLeaves/BendHeight.lean`, with `b = χ 1 δ`):

* `SymplecticGeometry.one_lt_smoothedMax_sub`: for `a ≤ δ`, the bend starts above `1`,
  `1 < R_a u - a ≤ R_p u`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_le`: up to `R_p u`, the leaf `ρ u` is the
  radius `c u` of the cylinder, as `q u = c u` there by
  `cylinderCurve_eq_of_step_eq_zero_of_eq_zero` and `c u ≤ δ / 32 < δ - w`.
  `SymplecticGeometry.smoothedMin_cylinderCurve_mem_Ioc_of_le`: so it lies in `(0, δ / 32]` when
  `0 < c u`; at `u = 1` and `R = 0` this is the radius of the leaf `1`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_mem_Icc`: hence `ρ u = c u` on `[0, 1]`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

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

/-- **The leaf below `δ - w` up to `R_p u + a`.** Under the hypotheses of
`cylinderCurve_lt_sub_of_le_add`, the leaf `smoothedMin w (g R) (q u R)` is below `δ - w` at
every height `R ≤ R_p u + a` with `R ≤ R_s u`, for every curve `g`. -/
theorem smoothedMin_cylinderCurve_lt_sub_of_le_add {w_Q w δ a : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hR : R ≤ R_p u + a) (hRs : R ≤ R_s u) :
    smoothedMin w (g R)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) < δ - w :=
  (smoothedMin_le_right (by linarith) _ _).trans_lt
    (cylinderCurve_lt_sub_of_le_add hw_Q hw_Qw hwδ hP hS hPa hc hV hR hRs)

/-! ### The curve below the leaf over `R` -/

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' : ℝ}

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
`ρ u R = smoothedMin w (σ u R) (q u R)` equals `q u R` on an open set that contains every
`(u, R) ∈ T` with `u > u₀ + η` and `R ≤ R_p u + a`; by `le_smoothedMax_right`, these include
the heights `R ≤ R_a u` when `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)`. -/
theorem exists_isOpen_smoothedMin_eq_cylinderCurve {w_Q w δ a u₀ η : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    {c V Q P S R_p R_s : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hP : Monotone P) (hS : EqOn S 0 (Iic 0)) (hPa : P a ≤ 7 * δ / 8)
    (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32) (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hq : Continuous fun p : ℝ × ℝ ↦
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2)
    (hT : IsOpen T) (hσ : ∀ p ∈ T, δ ≤ σ p.1 p.2) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ T ∩ {p : ℝ × ℝ | u₀ + η < p.1 ∧ p.2 ≤ R_p p.1 + a} ⊆ U ∧
      ∀ p ∈ U, smoothedMin w (σ p.1 p.2)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2) =
          cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2 := by
  have hw : 0 < w := by linarith
  refine ⟨T ∩ {p | u₀ + η < p.1 ∧
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2 < δ - w},
    hT.inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt hq continuous_const)), fun p ⟨hpT, hp⟩ ↦ ⟨hpT, hp.1, ?_⟩, ?_⟩
  · exact cylinderCurve_lt_sub_of_le_add hw_Q hw_Qw hwδ hP hS hPa (hc _ hp.1) (hV _ hp.1) hp.2
      (hp.2.trans (hRs _ hp.1))
  · rintro p ⟨hpT, -, hp⟩
    exact smoothedMin_eq_right hw (by linarith [hσ p hpT])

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
  have he := cylinderProfile_eventuallyEq_of_lt (P := P) (R_p := R_p u) hS hRs
  have hSR := cylinderProfile_eq_of_le (P := P) (R_p := R_p u) hS hRs.le
  have hd : deriv (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) R = deriv P (R - R_p u) := by
    rw [he.deriv_eq, deriv_comp_sub_const]
  have hdd : iteratedDeriv 2 (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) R =
      deriv (deriv P) (R - R_p u) := by
    rw [he.iteratedDeriv_eq, iteratedDeriv_comp_sub_const, iteratedDeriv_succ,
      iteratedDeriv_one]
  refine isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le (δ := δ) hw_Q c hV h hc hcδ
    ?_ ?_ ?_ ?_ ?_ hR₄₀
  · simpa [hSR] using hP₀ (R - R_p u)
  · rw [hSR]
    linarith [hP (show R - R_p u ≤ a by linarith)]
  · rw [hd]
    exact hP.deriv_nonneg
  · rw [hd]
    exact (hdP (by linarith : R - R_p u ≤ a)).trans_eq (hdPa (mem_Ici.2 le_rfl))
  · rw [hdd, hSR]
    exact hddP _

/-- **The leaf below the crossing.** Let `P` vanish on `(-∞, 0]`, be nondecreasing, with
monotone slope equal to `7 / 4` on `[a, ∞)`, `P a ≤ 7 δ / 8` and
`P'' ≤ 1 / (2 (δ / 32 + P))`, and let `S` vanish on `(-∞, 0]`. Let the step `V u` vanish, with
`0 < c u ≤ δ / 32`, `40 δ ≤ R_p u` and `R_p u + a < R_s u`, and widths
`0 < w_Q ≤ w / 1000`, `w ≤ δ / 16`. At a height `R ∈ (0, R_p u + a]` near which the profile
`P_u = P (· - R_p u) + S (· - R_s u)` is below `Q` and `δ ≤ g`, where the curve `q u` is
continuous, the leaf `R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R`. Near
`R` the leaf is `q u`, which is below `δ - w`; below `40 δ` it is the constant `c u`, and from
`40 δ` on it is the bend of `isConvexShapeOverRAt_cylinderCurve_of_le_add`. No regularity of
`g` is asked for. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_add {w_Q w δ a : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hP : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : EqOn S 0 (Iic 0)) (hV : V u = 0) (hc : 0 < c u) (hcδ : c u ≤ δ / 32)
    (hR_p : 40 * δ ≤ R_p u) (hRs : R_p u + a < R_s u)
    (hPQ : ∀ᶠ R' in 𝓝 R, P (R' - R_p u) + S (R' - R_s u) ≤ Q R')
    (hq : ContinuousAt
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ∀ᶠ R' in 𝓝 R, δ ≤ g R') (hR : R ∈ Ioc 0 (R_p u + a)) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hw : 0 < w := by linarith
  have hRs' : R < R_s u := hR.2.trans_lt hRs
  -- Near `R`, the curve is below `δ - w`, so the leaf is the curve.
  have hlt := cylinderCurve_lt_sub_of_le_add (V := V) (Q := Q) hw_Q hw_Qw hwδ hP hS hPa hcδ
    (by rw [hV]; linarith) hR.2 hRs'.le
  have he : (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) =ᶠ[𝓝 R]
        cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u := by
    filter_upwards [hq.eventually_lt continuousAt_const hlt, hg] with R' h₁ h₂
    exact smoothedMin_eq_right hw (by linarith)
  refine IsConvexShapeOverRAt.congr_of_eventuallyEq ?_ he
  rcases lt_or_ge R (40 * δ) with hR₄₀ | hR₄₀
  · -- Below `40 δ ≤ R_p u`, the profile vanishes near `R`, so the curve is `c u` there.
    have h0 : (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) =ᶠ[𝓝 R] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (hR₄₀.trans_le hR_p), Iio_mem_nhds hRs'] with R' h₁ h₂
      exact cylinderProfile_eq_zero_of_le hP0 hS (mem_Iio.1 h₁).le (mem_Iio.1 h₂).le
    refine isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right hw_Q c hV hPQ
      hR.1 ?_ ?_ ?_ ?_ <;>
      simp [h0.eq_of_nhds, h0.deriv_eq, h0.iteratedDeriv_eq, hc, hR.1]
  · -- The profile is nonnegative, as `P` vanishes on `(-∞, 0]` and is nondecreasing.
    have hP₀ (x : ℝ) : 0 ≤ P x := by
      rcases le_total x 0 with hx | hx
      · exact (hP0 (mem_Iic.2 hx)).ge
      · exact (hP0 (mem_Iic.2 le_rfl)).ge.trans (hP hx)
    exact isConvexShapeOverRAt_cylinderCurve_of_le_add hw_Q hP hP₀ hdP hdPa hPa hddP hS hV hPQ
      hc hcδ hR.2 hRs' hR₄₀

/-! ### The cylinders at the top -/

/-- **The bend starts above `1` at the top.** For `0 < w_R`, `a ≤ δ`, `1 < b` and
`b + δ < R_a`, the smoothed maximum `smoothedMax w_R R₀ (R_a - a)` is above `1`: it is at least
`R_a - a > b`. -/
theorem one_lt_smoothedMax_sub {w_R a δ b R₀ R_a : ℝ} (hw_R : 0 < w_R) (ha : a ≤ δ) (hb : 1 < b)
    (hR_a : b + δ < R_a) : 1 < smoothedMax w_R R₀ (R_a - a) := by
  linarith [le_smoothedMax_right hw_R R₀ (R_a - a)]

/-- **The leaf is the cylinder up to `R_p u`.** Let `P` and `S` vanish on `(-∞, 0]`, let the
step `V u` vanish, and let `c u ≤ δ / 32`, `0 < w ≤ δ / 16` and `0 < w_Q`. At a height
`R ≤ R_p u` with `R ≤ R_s u`, `0 ≤ Q R` and `δ ≤ g R`, the leaf `smoothedMin w (g R) (q u R)`,
for the curve `q` of width `w_Q` with the profile `P (R - R_p u) + S (R - R_s u)`, is the radius
`c u` of the cylinder. -/
theorem smoothedMin_cylinderCurve_eq_of_le {w_Q w δ : ℝ} (hw_Q : 0 < w_Q) (hw : 0 < w)
    (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hP : EqOn P 0 (Iic 0))
    (hS : EqOn S 0 (Iic 0)) (hV : V u = 0) (hc : c u ≤ δ / 32) (hR : R ≤ R_p u)
    (hRs : R ≤ R_s u) (hQ : 0 ≤ Q R) (hg : δ ≤ g R) :
    smoothedMin w (g R)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = c u := by
  rw [cylinderCurve_eq_of_step_eq_zero_of_eq_zero hw_Q c hV
    (cylinderProfile_eq_zero_of_le hP hS hR hRs) hQ]
  exact smoothedMin_eq_right hw (by linarith)

/-- **The radius of the cylinder.** Under the hypotheses of `smoothedMin_cylinderCurve_eq_of_le`,
with `0 < c u`, the leaf `smoothedMin w (g R) (q u R)` lies in `(0, δ / 32]`. -/
theorem smoothedMin_cylinderCurve_mem_Ioc_of_le {w_Q w δ : ℝ} (hw_Q : 0 < w_Q) (hw : 0 < w)
    (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hP : EqOn P 0 (Iic 0))
    (hS : EqOn S 0 (Iic 0)) (hV : V u = 0) (hc₀ : 0 < c u) (hc : c u ≤ δ / 32)
    (hR : R ≤ R_p u) (hRs : R ≤ R_s u) (hQ : 0 ≤ Q R) (hg : δ ≤ g R) :
    smoothedMin w (g R)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) ∈
      Ioc 0 (δ / 32) := by
  rw [smoothedMin_cylinderCurve_eq_of_le hw_Q hw hwδ hP hS hV hc hR hRs hQ hg]
  exact ⟨hc₀, hc⟩

/-- **The top leaves are cylinders on `[0, 1]`.** Let `P`, `S`, `V`, `c`, `w` and `w_Q` be as in
`smoothedMin_cylinderCurve_eq_of_le`, and let the bend start at
`R_p u = smoothedMax w_R (R₀ u) (R_a u - a)`, with `0 < w_R`, `a ≤ δ`, `1 < b` and
`b + δ < R_a u`. If `1 ≤ R_s u`, and `0 ≤ Q` and `δ ≤ g` on `[0, 1]`, then the leaf
`smoothedMin w (g R) (q u R)` is the radius `c u` of the cylinder at every `R ∈ [0, 1]`. -/
theorem smoothedMin_cylinderCurve_eq_of_mem_Icc {w_Q w δ w_R a b : ℝ} (hw_Q : 0 < w_Q)
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_R : 0 < w_R) (ha : a ≤ δ) (hb : 1 < b)
    {c V Q P S R₀ R_a R_s g : ℝ → ℝ} {u : ℝ} (hP : EqOn P 0 (Iic 0)) (hS : EqOn S 0 (Iic 0))
    (hV : V u = 0) (hc : c u ≤ δ / 32) (hR_a : b + δ < R_a u) (hRs : 1 ≤ R_s u)
    (hQ : ∀ R ∈ Icc (0 : ℝ) 1, 0 ≤ Q R) (hg : ∀ R ∈ Icc (0 : ℝ) 1, δ ≤ g R) :
    ∀ R ∈ Icc (0 : ℝ) 1, smoothedMin w (g R) (cylinderCurve w_Q c V Q
      (fun u R ↦ P (R - smoothedMax w_R (R₀ u) (R_a u - a)) + S (R - R_s u)) u R) = c u :=
  fun R hR ↦ smoothedMin_cylinderCurve_eq_of_le
    (R_p := fun u ↦ smoothedMax w_R (R₀ u) (R_a u - a)) hw_Q hw hwδ hP hS hV hc
    (hR.2.trans (one_lt_smoothedMax_sub hw_R ha hb hR_a).le) (hR.2.trans hRs) (hQ R hR) (hg R hR)

end SymplecticGeometry

end
