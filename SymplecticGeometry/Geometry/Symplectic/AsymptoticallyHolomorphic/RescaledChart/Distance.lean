/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import Mathlib.Algebra.Order.Star.Real
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# The rescaled distance read in rescaled unitary charts

This file compares the rescaled distance with norms in the rescaled unitary charts of
`AsymptoticallyHolomorphic/RescaledChart/Unitary.lean`, on a ball of radius `ρ₁ * √k` for a
comparison radius `ρ₁` (`SymplecticGeometry.RescaledUnitaryCharts.IsComparisonRadius`): on that
ball, `2π k σ(v, J v)` lies between `‖u‖ ^ 2 / 2` and `3 / 2 * ‖u‖ ^ 2`, `u` the image of the
tangent vector `v` under the derivative of the chart.

With the metric `g_J` installed on `M`, the upper half of this comparison bounds distances from
the centre: for `z` in the ball of radius `ρ₁ * √k`, the image under the inverse of the chart of
the segment from `0` to `z` has `g_J`-speed at most `√(3 / 2) * ‖z‖ / √(2π k)`, so
`√(2π k)` times the Riemannian distance from `x` to the inverse image of `z` is at most
`√(3 / 2) * ‖z‖` (`Manifold.riemannianEDist_le_of_norm_mfderiv_le`). The speed bound holds for
every direction, not only `z`
(`SymplecticGeometry.RescaledUnitaryCharts.mul_norm_mfderiv_symm_le`).

For the lower half, let `d_k = √(2π k) · d_{g_J}` (`SymplecticGeometry.rescaledEDist`, and
`SymplecticGeometry.rescaledDist` as a real number). On the same ball, the differential of each
chart stretches `g_J`-norms by at most `√2 * √(2π k)`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_mvfderiv_le_mul`), so
`‖z‖ / √2 ≤ d_k(x, (D.chart k x).symm z)`
(`SymplecticGeometry.RescaledUnitaryCharts.ofReal_mul_norm_le_rescaledEDist_symm`,
from `PartialDiffeomorph.ofReal_norm_sub_le_mul_riemannianEDist`). Each of these bounds is stated
for one `k`, one point `x` and a radius `ρ₁` on which the comparison above holds in
`D.chart k x` (`SymplecticGeometry.RescaledUnitaryCharts.IsComparisonRadius`), with `ρ₁ ≤ ρ₀`
where the ball must lie in the target of the chart. Together the two halves give the two-sided
bound `‖z‖ / √2 ≤ d_k(x, (D.chart k x).symm z) ≤ √(3 / 2) * ‖z‖`
(`SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_mem_Icc`).
Conversely, a point `y` that is not `(D.chart k x).symm z` for any `z` in that ball has
`ρ₁ * √k / √2 ≤ d_k(x, y)`, since a path from `x` to `y` must leave the ball, and the same
stretching bound makes the part of it inside the ball long
(`SymplecticGeometry.RescaledUnitaryCharts.ofReal_le_rescaledEDist_of_notMem`,
from `PartialDiffeomorph.ofReal_le_mul_riemannianEDist_of_notMem`). So every `y` with
`d_k(x, y) < R ≤ ρ₁ * √k / √2` is `(D.chart k x).symm z` for some `z` with `‖z‖ < √2 * R`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.mul_norm_mfderiv_symm_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.norm_mvfderiv_le_mul`: for the metric `g_J` and a
  comparison radius `ρ₁` for `D.chart k x` (with `ρ₁ ≤ ρ₀` for the first), on the
  ball of radius `ρ₁ * √k` the derivative of the inverse of each
  chart has operator norm at most `√(3 / 2) / √(2π k)`, and that of the chart at most
  `√2 * √(2π k)`.
* `SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_symm_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_le`:
  for the metric `g_J`, `√(2π k)` times the distance between the points with images `a` and `b`
  is at most `√(3 / 2) * ‖a - b‖` on a ball of radius `ρ₁ * √k`; in particular, that from the
  centre `x` to the point with image `z` is at most `√(3 / 2) * ‖z‖`.
* `SymplecticGeometry.RescaledUnitaryCharts.ofReal_mul_norm_le_rescaledEDist_symm`:
  on a ball of radius `ρ₁ * √k`, `‖z‖ / √2` is at most the rescaled distance `d_k` from `x` to
  the point with image `z`.
* `SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_mem_Icc`:
  the two bounds together, on the same ball of radius `ρ₁ * √k`: `d_k` from `x` to the point with
  image `z` lies between `‖z‖ / √2` and `√(3 / 2) * ‖z‖`; its two halves as real inequalities,
  `RescaledUnitaryCharts.norm_le_sqrt_two_mul_rescaledDist_symm` and
  `RescaledUnitaryCharts.rescaledDist_symm_le`, also with `√(3 / 2)` rounded up to `5 / 4`
  (`RescaledUnitaryCharts.rescaledDist_symm_le_five_div_four_mul`).
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_forall_rescaledDist_symm_le`: for every
  radius `R` and all large `k`, `d_k` from any `x` to the point with image `z` is at most
  `√(3 / 2) * ‖z‖` for every `z` in the ball of radius `R`, so at most `5 / 4 * ‖z‖`
  (`RescaledUnitaryCharts.eventually_forall_rescaledDist_symm_le_five_div_four_mul`); on the ball
  of radius `11 / 10` it is at most `2`
  (`RescaledUnitaryCharts.eventually_forall_rescaledDist_symm_le_two`).
* `SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_chart_symm_ne_top`: on any `M`, the
  points of the image of the ball of radius `ρ₀ * √k` under the inverse of the chart centred at
  `x` are at finite rescaled distance from `x`.
* `RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist`: on
  any `M`, for every radius `r` and all large `k`, centres at rescaled extended distance more
  than `5 / 2 * r` have disjoint images of the closed ball of radius `r`;
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall` is
  the same for the real rescaled distance, on a preconnected `M`.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_half_le_rescaledDist_chart_symm`: on a
  preconnected `M`, for all large `k`, a point at rescaled distance at least `ρ` from `b` is at
  rescaled distance at least `ρ / 2` from the image of the closed ball of radius `ρ / 4` under
  the inverse of the chart centred at `b`.
* `RescaledUnitaryCharts.eventually_exists_rescaledDist_lt_of_exists_chart_symm_mem`:
  if, for every `ε > 0` and all large `k`, every point of `S k` has a point of `Z k` reading as
  a vector of norm less than `ε` in the chart centred at it, then for every `ρ > 0` and all large
  `k`, every point of `S k` is at `d_k` less than `ρ` from a point of `Z k`; it follows from
  `RescaledUnitaryCharts.eventually_exists_rescaledEDist_lt_of_exists_chart_symm_mem`, the same
  for the extended distance.
* `SymplecticGeometry.RescaledUnitaryCharts.ofReal_le_rescaledEDist_of_notMem` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_lt_symm_eq_of_rescaledEDist_lt`:
  the points outside the image of the ball of radius `ρ₁ * √k` are at rescaled distance at least
  `ρ₁ * √k / √2` from `x`, so the points at rescaled distance less than `R ≤ ρ₁ * √k / √2` are
  images of points of norm less than `√2 * R`.
* `SymplecticGeometry.RescaledUnitaryCharts.mem_source_and_norm_le_of_rescaledEDist_le`: a point
  at rescaled distance at most `r` from `y`, with `0 ≤ r < ρ₁ * √k / √2`, lies in the source of
  `D.chart k y`, and its image has norm at most `√2 * r`.
* `RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt` (and `…Dist_lt`):
  for large `k`, if `d_k(a, b) < c` then `b = (D.chart k a).symm z` with `‖z‖ ≤ √2 * d_k(a, b)`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 2.5, 2.7, 3.2 and 7.4.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.SymplecticForm Metric

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]

/-! ### Rescaled unitary charts -/

section RescaledUnitaryCharts

open Bundle MulOpposite

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

namespace RescaledUnitaryCharts

omit [I.Boundaryless] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

section RiemannianEDist

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The derivative of the inverse of a rescaled unitary chart, for `g_J`.** Let `M` carry a
Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`, let `x` be a point,
and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For every `w` in the ball of radius `ρ₁ * √k` and
every vector `u`, the derivative of the inverse of `D.chart k x`
at `w` sends `u` to a tangent vector whose norm, multiplied by `√(2π k)`, is at most
`√(3 / 2) * ‖u‖`. -/
theorem mul_norm_mfderiv_symm_le
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {w : StdSpace ι} (hw : w ∈ ball (0 : StdSpace ι) (ρ₁ * √k))
    (u : StdSpace ι) :
    √(2 * Real.pi * k) * ‖mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm w u‖ ≤
      √(3 / 2) * ‖u‖ := by
  set φ := D.chart k x with hφ
  have hwt : w ∈ φ.target := D.ball_subset_target_of_le hk x (by gcongr) hw
  set v := mfderiv 𝓘(ℝ, StdSpace ι) I φ.symm w u
  have hu : mvfderiv I φ (φ.symm w) v = u := φ.mvfderiv_apply_mfderiv_symm_apply (by simp) hwt u
  have h := (hcmp.mem_Icc (y := φ.symm w) (φ.map_target hwt)
    (by convert hw; exact φ.right_inv hwt) v).2
  rw [← hφ, hu, ← hg, real_inner_self_eq_norm_sq] at h
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  linarith

/-- **A rescaled unitary chart stretches `g_J`-norms by at most `√2 * √(2π k)`.** Let `M` carry a
Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k` be a natural number, `x` a
point, and `ρ₁` a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For every `y` in the source of `D.chart k x`
whose image lies in the ball of radius `ρ₁ * √k`, and every tangent vector `v` at `y`, the
derivative of the chart sends `v` to a vector of norm at most `√2 * √(2π k) * ‖v‖`. -/
theorem norm_mvfderiv_le_mul
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} {k : ℕ} (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {y : M} (hy : y ∈ (D.chart k x).source) (hyB : D.chart k x y ∈ ball 0 (ρ₁ * √k))
    (v : TangentSpace I y) :
    ‖mvfderiv I (D.chart k x) y v‖ ≤ √2 * √(2 * Real.pi * k) * ‖v‖ := by
  have h := (hcmp.mem_Icc hy hyB v).1
  rw [← hg, real_inner_self_eq_norm_sq] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
  linarith

/-- **Distances between two points, bounded in the rescaled unitary charts.** Let `M` carry a
Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, let `k ≥ k₀`, let `x` be a
point, and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For all `a` and `b` in the ball of radius `ρ₁ * √k`,
the Riemannian distance between the points `(D.chart k x).symm a` and `(D.chart k x).symm b`,
multiplied by `√(2π k)`, is at most `√(3 / 2) * ‖a - b‖`. -/
theorem rescaledEDist_symm_symm_le
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {a b : StdSpace ι} (ha : a ∈ ball (0 : StdSpace ι) (ρ₁ * √k))
    (hb : b ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledEDist I k ((D.chart k x).symm a) ((D.chart k x).symm b) ≤
      ENNReal.ofReal (√(3 / 2) * ‖a - b‖) := by
  rw [rescaledEDist_def]
  set φ := D.chart k x
  have hR : 0 < ρ₁ * √k := (norm_nonneg a).trans_lt (mem_ball_zero_iff.1 ha)
  have hk0 : 0 < √k := pos_of_mul_pos_right hR (pos_of_mul_pos_left hR (Real.sqrt_nonneg _)).le
  set s := √(2 * Real.pi * k)
  have hs : 0 < s := by
    have : 0 < (k : ℝ) := Real.sqrt_pos.1 hk0
    positivity
  have hball : ball (0 : StdSpace ι) (ρ₁ * √k) ⊆ φ.target :=
    D.ball_subset_target_of_le hk x (by gcongr)
  -- The straight segment from `a` to `b` lies in the ball, and its image is a path.
  have hseg : segment ℝ a b ⊆ ball (0 : StdSpace ι) (ρ₁ * √k) :=
    (convex_ball _ _).segment_subset ha hb
  have hd := Manifold.riemannianEDist_le_of_norm_mfderiv_le (I := I) (f := φ.symm)
    (C := √(3 / 2) * ‖a - b‖ / s)
    (fun w hw ↦ (φ.symm.contMDiffAt (by simpa using hball (hseg hw))).of_le (by simp))
    (fun w hw ↦ by
      rw [le_div_iff₀ hs, mul_comm, ← norm_sub_rev]
      exact D.mul_norm_mfderiv_symm_le hg hρ₁₀ hk x hcmp (hseg hw) (b - a))
  calc ENNReal.ofReal s * Manifold.riemannianEDist I (φ.symm a) (φ.symm b)
      ≤ ENNReal.ofReal s * ENNReal.ofReal (√(3 / 2) * ‖a - b‖ / s) := by gcongr
    _ = ENNReal.ofReal (√(3 / 2) * ‖a - b‖) := by
        rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']

/-- **Distances from the centre, bounded in the rescaled unitary charts.** Let `M` carry a
Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, let `k ≥ k₀`, let `x` be a
point, and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For every `z` in the ball of
radius `ρ₁ * √k`, the Riemannian distance from `x` to the point
`(D.chart k x).symm z`, multiplied by `√(2π k)`, is at most `√(3 / 2) * ‖z‖`. -/
theorem rescaledEDist_symm_le
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledEDist I k x ((D.chart k x).symm z) ≤ ENNReal.ofReal (√(3 / 2) * ‖z‖) := by
  have h := D.rescaledEDist_symm_symm_le hg hρ₁₀ hk x hcmp
    (mem_ball_self ((norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz))) hz
  rwa [D.chart_symm_zero hk x, zero_sub, norm_neg] at h

open scoped ENNReal NNReal in
/-- A step shared by the lower bounds for `d_k` below: a bound `a ≤ C · d(x, w)`, for `d` the
Riemannian distance, that holds for every nonzero `C` with which the chart `D.chart k x` satisfies
the hypotheses of
`PartialDiffeomorph.ofReal_norm_sub_le_mul_riemannianEDist` on the ball of radius `ρ₁ * √k`
gives `a / √2 ≤ d_k(x, w)`, the chart stretching `g_J`-norms by at most `√2 * √(2π k)` there
(`norm_mvfderiv_le_mul`). -/
private theorem ofReal_inv_sqrt_two_mul_le_of_forall
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : 0 < (k : ℝ)) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {a : ℝ} {w : M}
    (h : ∀ C : ℝ≥0, C ≠ 0 → ball (D.chart k x x) (ρ₁ * √k) ⊆ (D.chart k x).target →
      (∀ y ∈ (D.chart k x).source, D.chart k x y ∈ ball (D.chart k x x) (ρ₁ * √k) →
        ∀ v : TangentSpace I y, ‖mvfderiv I (D.chart k x) y v‖ ≤ C * ‖v‖) →
      ENNReal.ofReal a ≤ C * Manifold.riemannianEDist I x w) :
    ENNReal.ofReal ((√2)⁻¹ * a) ≤ rescaledEDist I k x w := by
  rw [rescaledEDist_def]
  set d := Manifold.riemannianEDist I x w
  set s := √(2 * Real.pi * k)
  have hC := h (√2 * s).toNNReal (by rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity)
    (by
      rw [D.apply_self hk x]
      exact D.ball_subset_target_of_le hk x (by gcongr))
    (fun y hy hyB v ↦ by
      rw [D.apply_self hk x] at hyB
      rw [Real.coe_toNNReal _ (by positivity)]
      exact D.norm_mvfderiv_le_mul hg x hcmp hy hyB v)
  rw [ENNReal.ofNNReal_toNNReal] at hC
  calc ENNReal.ofReal ((√2)⁻¹ * a) = ENNReal.ofReal (√2)⁻¹ * ENNReal.ofReal a :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (√2)⁻¹ * (ENNReal.ofReal (√2 * s) * d) := by gcongr
    _ = ENNReal.ofReal ((√2)⁻¹ * (√2 * s)) * d := by
        rw [ENNReal.ofReal_mul (p := (√2)⁻¹) (by positivity), mul_assoc (ENNReal.ofReal _)]
    _ = ENNReal.ofReal s * d := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Rescaled distances bound chart distances from below.** Let `M` be Hausdorff, with a Riemannian
metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, such as the metric `g_J` of a compatible pair
(`TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂`), let `k ≥ k₀`, let `x` be a point, and let
`ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For every `z` in the ball of
radius `ρ₁ * √k`, the rescaled distance `d_k = √(2π k) · d_{g_J}` from `x` to the
point `(D.chart k x).symm z` is at least `‖z‖ / √2`. -/
theorem ofReal_mul_norm_le_rescaledEDist_symm [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    ENNReal.ofReal ((√2)⁻¹ * ‖z‖) ≤ rescaledEDist I k x ((D.chart k x).symm z) := by
  have hR : 0 < ρ₁ * √k := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  have hk0 : 0 < (k : ℝ) := Real.sqrt_pos.1
    (pos_of_mul_pos_right hR (pos_of_mul_pos_left hR (Real.sqrt_nonneg _)).le)
  refine D.ofReal_inv_sqrt_two_mul_le_of_forall hg hρ₁₀ hk hk0 x hcmp fun C hC0 hball hC ↦ ?_
  have h := (D.chart k x).ofReal_norm_sub_le_mul_riemannianEDist (by norm_cast)
    (D.mem_source hk x) hball hC0 hC (by rwa [D.apply_self hk x])
  rwa [D.apply_self hk x, sub_zero] at h

/-- **Rescaled distances compared with chart distances.** Let `M` be Hausdorff, with a Riemannian
metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, such as the metric `g_J` of a compatible pair
(`TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂`), let `k ≥ k₀`, let `x` be a point, and let
`ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`), as
`exists_forall_isComparisonRadius` provides. For every `z` in the ball of
radius `ρ₁ * √k`, the rescaled distance `d_k = √(2π k) · d_{g_J}` from `x` to the
point `(D.chart k x).symm z` lies between `‖z‖ / √2` and `√(3 / 2) * ‖z‖`. -/
theorem rescaledEDist_symm_mem_Icc [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledEDist I k x ((D.chart k x).symm z) ∈
      Set.Icc (ENNReal.ofReal ((√2)⁻¹ * ‖z‖)) (ENNReal.ofReal (√(3 / 2) * ‖z‖)) :=
  ⟨D.ofReal_mul_norm_le_rescaledEDist_symm hg hρ₁₀ hk x hcmp hz,
    D.rescaledEDist_symm_le hg hρ₁₀ hk x hcmp hz⟩

/-- The lower bound of `rescaledEDist_symm_mem_Icc` as a real inequality: under the
same hypotheses, `‖z‖ ≤ √2 * d_k(x, (D.chart k x).symm z)`, where the rescaled distance
`d_k = √(2π k) · d_{g_J}` is taken as a real number. -/
theorem norm_le_sqrt_two_mul_rescaledDist_symm [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    ‖z‖ ≤ √2 * rescaledDist I k x ((D.chart k x).symm z) := by
  obtain ⟨hlo, hhi⟩ := D.rescaledEDist_symm_mem_Icc hg hρ₁₀ hk x hcmp hz
  have h := (ofReal_le_rescaledEDist_iff_of_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi)).1 hlo
  have h2 : (0 : ℝ) < √2 := by positivity
  calc ‖z‖ = √2 * ((√2)⁻¹ * ‖z‖) := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le

/-- The upper bound of `rescaledEDist_symm_mem_Icc` as a real inequality: under the hypotheses of
`rescaledEDist_symm_le`, `d_k(x, (D.chart k x).symm z) ≤ √(3 / 2) * ‖z‖`, where the rescaled
distance `d_k = √(2π k) · d_{g_J}` is taken as a real number. -/
theorem rescaledDist_symm_le
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledDist I k x ((D.chart k x).symm z) ≤ √(3 / 2) * ‖z‖ :=
  rescaledDist_le_of_rescaledEDist_le_ofReal (by positivity)
    (D.rescaledEDist_symm_le hg hρ₁₀ hk x hcmp hz)

/-- `rescaledEDist_symm_le` with the constant `√(3 / 2)` rounded up to `5 / 4`: under the same
hypotheses, the rescaled extended distance from `x` to `(D.chart k x).symm z` is at most
`5 / 4 * ‖z‖`. -/
theorem rescaledEDist_symm_le_five_div_four_mul
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledEDist I k x ((D.chart k x).symm z) ≤ ENNReal.ofReal (5 / 4 * ‖z‖) :=
  (D.rescaledEDist_symm_le hg hρ₁₀ hk x hcmp hz).trans <| ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (norm_nonneg z)

/-- `rescaledDist_symm_le` with the constant `√(3 / 2)` rounded up to `5 / 4`: under the same
hypotheses, `d_k(x, (D.chart k x).symm z) ≤ 5 / 4 * ‖z‖`. -/
theorem rescaledDist_symm_le_five_div_four_mul
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) :
    rescaledDist I k x ((D.chart k x).symm z) ≤ 5 / 4 * ‖z‖ :=
  rescaledDist_le_of_rescaledEDist_le_ofReal (by positivity)
    (D.rescaledEDist_symm_le_five_div_four_mul hg hρ₁₀ hk x hcmp hz)

/-- **Distances from the centre on a ball of fixed radius.** Let `M` carry a Riemannian metric
whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For every radius `R`, for all
large `k`, every point `x` and every `z` in the ball of radius `R`, the rescaled distance
`d_k = √(2π k) · d_{g_J}` from `x` to `(D.chart k x).symm z` is at most `√(3 / 2) * ‖z‖`. -/
theorem eventually_forall_rescaledDist_symm_le
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (R : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M), ∀ z ∈ ball (0 : StdSpace ι) R,
      rescaledDist I k x ((D.chart k x).symm z) ≤ √(3 / 2) * ‖z‖ := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  filter_upwards [Real.eventually_lt_mul_sqrt R hρ₁, Filter.eventually_ge_atTop k₀]
    with k hkR hk x z hz
  exact D.rescaledDist_symm_le hg hρ₁₀ hk x (hcmp hk x)
    (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz).trans hkR))

/-- **Extended distances from the centre on a ball of fixed radius.** Let `M` carry a Riemannian
metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For every radius `R`,
for all large `k`, every point `x` and every `z` in the ball of radius `R`, the rescaled
extended distance from `x` to `(D.chart k x).symm z` is at most `5 / 4 * ‖z‖`. -/
theorem eventually_forall_rescaledEDist_symm_le_five_div_four_mul
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (R : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M), ∀ z ∈ ball (0 : StdSpace ι) R,
      rescaledEDist I k x ((D.chart k x).symm z) ≤ ENNReal.ofReal (5 / 4 * ‖z‖) := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  filter_upwards [Real.eventually_lt_mul_sqrt R hρ₁, Filter.eventually_ge_atTop k₀]
    with k hkR hk x z hz
  exact D.rescaledEDist_symm_le_five_div_four_mul hg hρ₁₀ hk x (hcmp hk x)
    (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz).trans hkR))

/-- `eventually_forall_rescaledDist_symm_le` with the constant `√(3 / 2)` rounded up to `5 / 4`:
for every radius `R`, for all large `k`, every point `x` and every `z` in the ball of radius `R`,
`d_k(x, (D.chart k x).symm z) ≤ 5 / 4 * ‖z‖`. -/
theorem eventually_forall_rescaledDist_symm_le_five_div_four_mul
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (R : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M), ∀ z ∈ ball (0 : StdSpace ι) R,
      rescaledDist I k x ((D.chart k x).symm z) ≤ 5 / 4 * ‖z‖ := by
  filter_upwards [D.eventually_forall_rescaledEDist_symm_le_five_div_four_mul hg hρ₀ R]
    with k h x z hz
  exact rescaledDist_le_of_rescaledEDist_le_ofReal (by positivity) (h x z hz)

/-- **Distances from the centre on the ball of radius `11 / 10`.** Let `M` carry a Riemannian
metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For all large `k`, every
point `x` and every `z` with `‖z‖ < 11 / 10`, the rescaled distance from `x` to
`(D.chart k x).symm z` is at most `2`. -/
theorem eventually_forall_rescaledDist_symm_le_two
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M), ∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
      rescaledDist I k x ((D.chart k x).symm z) ≤ 2 := by
  filter_upwards [D.eventually_forall_rescaledDist_symm_le_five_div_four_mul hg hρ₀ (11 / 10)]
    with k hd x z hz
  linarith [hd x z hz, mem_ball_zero_iff.1 hz]

/-- **Points of a chart ball are at finite distance from its centre.** For `k ≥ k₀` and `z` in
the ball of radius `ρ₀ * √k`, the rescaled extended distance from `x` to `(D.chart k x).symm z` is
finite: the image of that ball under the inverse of the chart is preconnected and contains `x`.
The manifold need not be connected. -/
theorem rescaledEDist_chart_symm_ne_top
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k)) :
    rescaledEDist I k x ((D.chart k x).symm z) ≠ ⊤ := by
  have hpre : IsPreconnected ((D.chart k x).symm '' ball 0 (ρ₀ * √k)) :=
    isPreconnected_ball.image _ ((D.chart k x).toOpenPartialHomeomorph.continuousOn_symm.mono
      (D.ball_subset_target hk x))
  have h0 : (D.chart k x).symm 0 = x := D.chart_symm_zero hk x
  rw [rescaledEDist_def]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Manifold.riemannianEDist_lt_top_of_isPreconnected I hpre ?_ ⟨z, hz, rfl⟩).ne
  exact ⟨0, mem_ball_self ((norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)), h0⟩

/-- **A point far from a centre stays far from its chart ball.** Let `M` be a preconnected
manifold with a Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let
`ρ₀ > 0`. For every `ρ` and all large `k`, if `ρ ≤ d_k(a, b)`, then `ρ / 2 ≤ d_k(a, w)` for every
point `w = (D.chart k b).symm z` with `‖z‖ ≤ ρ / 4`. -/
theorem eventually_half_le_rescaledDist_chart_symm [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (ρ : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, ρ ≤ rescaledDist I k a b →
      ∀ z : StdSpace ι, ‖z‖ ≤ ρ / 4 → ρ / 2 ≤ rescaledDist I k a ((D.chart k b).symm z) := by
  filter_upwards [D.eventually_forall_rescaledDist_symm_le_five_div_four_mul hg hρ₀ (ρ / 4 + 1)]
    with k hd a b hab z hz
  have hbz := hd b z (mem_ball_zero_iff.2 (by linarith))
  have htri := rescaledDist_sub_rescaledDist_le (I := I) k a b ((D.chart k b).symm z)
  linarith [norm_nonneg z]

/-- **Far-apart centres have disjoint chart balls, in the extended distance.** Let `M` carry a
Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For every
radius `r` and all large `k`, if two points are at rescaled extended distance more than
`5 / 2 * r`, for instance in different components of `M`, the images of the closed ball of
radius `r` under the inverses of the charts centred at them are disjoint. -/
theorem eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (r : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M, ENNReal.ofReal (5 / 2 * r) < rescaledEDist I k x y →
      Disjoint ((D.chart k x).symm '' closedBall (0 : StdSpace ι) r)
        ((D.chart k y).symm '' closedBall 0 r) := by
  filter_upwards [D.eventually_forall_rescaledEDist_symm_le_five_div_four_mul hg hρ₀ (r + 1)]
    with k hd x y hxy
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have hw' := mem_closedBall_zero_iff.1 hw
  -- Each of `x` and `y` is at rescaled distance at most `5 / 4 * r` from the common point.
  have hbound {a : M} {v : StdSpace ι} (hv : ‖v‖ ≤ r) :
      rescaledEDist I k a ((D.chart k a).symm v) ≤ ENNReal.ofReal (5 / 4 * r) :=
    (hd a v (mem_ball_zero_iff.2 (by linarith))).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hyz : rescaledEDist I k ((D.chart k x).symm z) y ≤ ENNReal.ofReal (5 / 4 * r) := by
    rw [rescaledEDist_comm, ← hwz]
    exact hbound hw'
  have hle := (rescaledEDist_triangle k x ((D.chart k x).symm z) y).trans
    (add_le_add (hbound hz') hyz)
  rw [← ENNReal.ofReal_add (by linarith [norm_nonneg z]) (by linarith [norm_nonneg z]),
    show 5 / 4 * r + 5 / 4 * r = 5 / 2 * r by ring] at hle
  exact (hxy.trans_le hle).false

/-- **Far-apart centres have disjoint chart balls.** Let `M` be a preconnected manifold with a
Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For every
radius `r` and all large `k`, if two points are at rescaled distance more than `5 / 2 * r`, the
images of the closed ball of radius `r` under the inverses of the charts centred at them are
disjoint. -/
theorem eventually_disjoint_image_chart_symm_closedBall [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (r : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M, 5 / 2 * r < rescaledDist I k x y →
      Disjoint ((D.chart k x).symm '' closedBall (0 : StdSpace ι) r)
        ((D.chart k y).symm '' closedBall 0 r) := by
  filter_upwards [D.eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist hg hρ₀ r]
    with k h x y hxy
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  · refine h x y ?_
    rwa [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (rescaledEDist_ne_top k x y),
      ← rescaledDist_def]

/-- **Points near a set in the charts are near it for `d_k`, in the extended distance.** Let `M`
carry a Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, let `ρ₀ > 0`, and let
`S k` and `Z k` be sets of points for each `k`. Suppose that for every `ε > 0` and all large `k`,
every `y ∈ S k` is the centre of a chart in which some point of `Z k` reads as a `z` with
`‖z‖ < ε`. Then for every `ρ > 0` and all large `k`, every `y ∈ S k` is at rescaled extended
distance less than `ρ` from a point of `Z k`. -/
theorem eventually_exists_rescaledEDist_lt_of_exists_chart_symm_mem
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {S Z : ℕ → Set M}
    (hSZ : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y ∈ S k,
      ∃ z : StdSpace ι, ‖z‖ < ε ∧ (D.chart k y).symm z ∈ Z k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y ∈ S k, ∃ a ∈ Z k, rescaledEDist I k a y < ENNReal.ofReal ρ := by
  filter_upwards [hSZ (2 * ρ / 3) (by positivity),
    D.eventually_forall_rescaledEDist_symm_le_five_div_four_mul hg hρ₀ ρ] with k hk hd y hy
  obtain ⟨z, hz, hzZ⟩ := hk y hy
  refine ⟨_, hzZ, ?_⟩
  rw [rescaledEDist_comm]
  exact (hd y z (mem_ball_zero_iff.2 (by linarith))).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith))

/-- **Points near a set in the charts are near it for `d_k`.** Let `M` carry a Riemannian metric
whose inner product is `g_J(u, w) = σ(u, J w)`, let `ρ₀ > 0`, and let `S k` and `Z k` be sets of
points for each `k`. Suppose that for every `ε > 0` and all large `k`, every `y ∈ S k` is the
centre of a chart in which some point of `Z k` reads as a `z` with `‖z‖ < ε`. Then for every
`ρ > 0` and all large `k`, every `y ∈ S k` is at rescaled distance less than `ρ` from a point of
`Z k`. The manifold need not be connected. -/
theorem eventually_exists_rescaledDist_lt_of_exists_chart_symm_mem
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {S Z : ℕ → Set M}
    (hSZ : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y ∈ S k,
      ∃ z : StdSpace ι, ‖z‖ < ε ∧ (D.chart k y).symm z ∈ Z k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y ∈ S k, ∃ a ∈ Z k, rescaledDist I k a y < ρ := by
  filter_upwards [D.eventually_exists_rescaledEDist_lt_of_exists_chart_symm_mem hg hρ₀ hSZ hρ]
    with k h y hy
  obtain ⟨a, ha, hlt⟩ := h y hy
  exact ⟨a, ha, rescaledDist_lt_of_rescaledEDist_lt_ofReal hlt⟩

/-- **Points far from the centre in the chart are far for `d_k`.** Let `M` be Hausdorff, with a
Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`, let `x` be a point,
and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`). Every point
`y` that is not `(D.chart k x).symm z` for any `z` in the ball of radius `ρ₁ * √k` is at
rescaled distance `d_k = √(2π k) · d_{g_J}` at least `ρ₁ * √k / √2` from `x`. -/
theorem ofReal_le_rescaledEDist_of_notMem [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {y : M} (hy : y ∉ (D.chart k x).symm '' ball 0 (ρ₁ * √k)) :
    ENNReal.ofReal ((√2)⁻¹ * (ρ₁ * √k)) ≤ rescaledEDist I k x y := by
  rcases le_or_gt (ρ₁ * √k) 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hR)]
    exact zero_le
  have hk0 : 0 < (k : ℝ) := Real.sqrt_pos.1
    (pos_of_mul_pos_right hR (pos_of_mul_pos_left hR (Real.sqrt_nonneg _)).le)
  have hy' : y ∉ (D.chart k x).source ∩ D.chart k x ⁻¹' ball (D.chart k x x) (ρ₁ * √k) := by
    rintro ⟨hys, hyB⟩
    rw [Set.mem_preimage, D.apply_self hk x] at hyB
    exact hy ⟨D.chart k x y, hyB, (D.chart k x).left_inv hys⟩
  exact D.ofReal_inv_sqrt_two_mul_le_of_forall hg hρ₁₀ hk hk0 x hcmp fun C hC0 hball hC ↦
    (D.chart k x).ofReal_le_mul_riemannianEDist_of_notMem (by norm_cast) (D.mem_source hk x)
      hball hC0 hC hy'

/-- **Points close to the centre for `d_k` lie in the rescaled chart.** Let `M` be Hausdorff,
with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`, let `x` be a
point, and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k x` (`IsComparisonRadius`). If the
rescaled distance `d_k = √(2π k) · d_{g_J}` from `x` to `y` is less than `R`, with
`R ≤ ρ₁ * √k / √2`, then `y = (D.chart k x).symm z` for some `z` with `‖z‖ < √2 * R`. -/
theorem exists_norm_lt_symm_eq_of_rescaledEDist_lt [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {R : ℝ} (hRρ : R ≤ (√2)⁻¹ * (ρ₁ * √k)) {y : M}
    (hy : rescaledEDist I k x y < ENNReal.ofReal R) :
    ∃ z, ‖z‖ < √2 * R ∧ (D.chart k x).symm z = y := by
  by_cases hmem : y ∈ (D.chart k x).symm '' ball 0 (ρ₁ * √k)
  · obtain ⟨z, hz, rfl⟩ := hmem
    have h := (D.ofReal_mul_norm_le_rescaledEDist_symm hg hρ₁₀ hk x hcmp hz).trans_lt hy
    have hR : 0 < R := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
    rw [ENNReal.ofReal_lt_ofReal_iff hR] at h
    refine ⟨z, ?_, rfl⟩
    have h2 : (0 : ℝ) < √2 := by positivity
    calc ‖z‖ = √2 * ((√2)⁻¹ * ‖z‖) := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
      _ < √2 * R := by gcongr
  · exact absurd ((D.ofReal_le_rescaledEDist_of_notMem hg hρ₁₀ hk x hcmp
      hmem).trans_lt hy) (not_lt.2 (ENNReal.ofReal_le_ofReal hRρ))

/-- **Points close to the centre for `d_k`, in the rescaled chart.** Let `M` be Hausdorff,
with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`, let `y` be a
point, and let `ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k y` (`IsComparisonRadius`). If
`0 ≤ r < ρ₁ * √k / √2` and the rescaled distance `d_k = √(2π k) · d_{g_J}` from `x` to `y` is
at most `r`, then `x` lies in the source of `D.chart k y`, and its image has norm at most
`√2 * r`. -/
theorem mem_source_and_norm_le_of_rescaledEDist_le [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (y : M) (hcmp : D.IsComparisonRadius k y ρ₁)
    {r : ℝ} (hr : 0 ≤ r) (hrρ : r < (√2)⁻¹ * (ρ₁ * √k)) {x : M}
    (hxy : rescaledEDist I k x y ≤ ENNReal.ofReal r) :
    x ∈ (D.chart k y).source ∧ ‖D.chart k y x‖ ≤ √2 * r := by
  rw [rescaledEDist_comm] at hxy
  obtain ⟨z, hz, rfl⟩ := D.exists_norm_lt_symm_eq_of_rescaledEDist_lt hg hρ₁₀ hk y hcmp
    le_rfl (hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 hrρ))
  have h2 : (0 : ℝ) < √2 := by positivity
  have hzB : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := by
    rw [mem_ball_zero_iff]
    calc ‖z‖ < √2 * ((√2)⁻¹ * (ρ₁ * √k)) := hz
      _ = ρ₁ * √k := mul_inv_cancel_left₀ h2.ne' _
  have hzt : z ∈ (D.chart k y).target := D.ball_subset_target_of_le hk y (by gcongr) hzB
  refine ⟨(D.chart k y).map_target hzt, ?_⟩
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, (D.chart k y).right_inv hzt]
  have h := (D.ofReal_mul_norm_le_rescaledEDist_symm hg hρ₁₀ hk y hcmp hzB).trans hxy
  rw [ENNReal.ofReal_le_ofReal_iff hr] at h
  calc ‖z‖ = √2 * ((√2)⁻¹ * ‖z‖) := (mul_inv_cancel_left₀ h2.ne' _).symm
    _ ≤ √2 * r := by gcongr

/-- **Reading a nearby point in a chart.** For `M` Hausdorff, `⟪u, w⟫ = σ(u, J w)`, `ρ₀ > 0`, all
`c` and large `k`: an extended `d_k(a, b) < c` gives `b = (D.chart k a).symm z` for some `z` with
`‖z‖ ≤ √2 * d_k(a, b)`, `d_k` being the real rescaled distance there. -/
theorem eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (c : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, rescaledEDist I k a b < ENNReal.ofReal c →
      ∃ z, ‖z‖ ≤ √2 * rescaledDist I k a b ∧ (D.chart k a).symm z = b := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  filter_upwards [Real.eventually_lt_mul_sqrt (√2 * c) hρ₁, Filter.eventually_ge_atTop k₀]
    with k hkc hk a b hab
  obtain ⟨hbs, hb⟩ := D.mem_source_and_norm_le_of_rescaledEDist_le hg hρ₁₀ hk a (hcmp hk a)
    (rescaledDist_nonneg I k a b) ((lt_inv_mul_iff₀ (by positivity)).2 ((mul_lt_mul_of_pos_left
      (rescaledDist_lt_of_rescaledEDist_lt_ofReal hab) (by positivity)).trans hkc))
    (by rw [ofReal_rescaledDist_of_ne_top hab.ne_top, rescaledEDist_comm])
  exact ⟨D.chart k a b, hb, (D.chart k a).left_inv hbs⟩

/-- `eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt` for the real rescaled distance. -/
theorem eventually_exists_norm_le_symm_eq_of_rescaledDist_lt [T2Space M] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (c : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, rescaledDist I k a b < c →
      ∃ z, ‖z‖ ≤ √2 * rescaledDist I k a b ∧ (D.chart k a).symm z = b := by
  filter_upwards [D.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt hg hρ₀ c] with k h a b hab
  exact h a b (rescaledEDist_lt_ofReal_iff.2 hab)

end RiemannianEDist

end RescaledUnitaryCharts

end RescaledUnitaryCharts

end SymplecticGeometry

end
