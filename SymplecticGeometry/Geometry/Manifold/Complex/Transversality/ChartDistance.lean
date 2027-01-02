/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Transversality.Chart
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Distance
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The distance of `g_φ` read in the charts of `Transversality/Chart.lean`

Let `φ` be a Stein function on a complex manifold `M`, with `0` a regular value, and let `M`
carry, as a real manifold, a Riemannian metric whose inner product is the metric
`g_φ = SymplecticGeometry.leviMetric φ`. This file compares the Riemannian distance of `M` with
the Euclidean norm in the holomorphic charts `ψ` of
`SymplecticGeometry.IsSteinFunction.exists_chart_family`, on a ball of radius `r` about `0` with
`C * r ≤ 1 / 2`, `C` the constant of the metric bound of those charts. The constants of the
comparison are absolute; only the radius depends on `M` and `φ`. The rescaling of the distance
by `√k` is left to where it is used.

## A chart whose metric is close to the Euclidean one

The first section works with any `C¹` partial diffeomorphism `ψ` from a real normed space `F`
to a manifold `M` with a Riemannian metric, defined on the ball of radius `r` about `0`, whose
differential at the points of that ball satisfies `‖dψ_z v‖ ≤ b * ‖v‖` and `‖v‖ ≤ c * ‖dψ_z v‖`.
Then:

* the distance between the images of two points `a` and `b` of the ball is at most
  `b * ‖a - b‖`, by the mean value inequality
  `Manifold.riemannianEDist_le_of_norm_mfderiv_le` along the segment from `a` to `b`;
* the inverse of `ψ` stretches Riemannian norms by at most `c` on the image of the ball, so
  `‖z‖ ≤ c * d(ψ 0, ψ z)` for `z` in the ball
  (`PartialDiffeomorph.ofReal_norm_sub_le_mul_riemannianEDist`, applied to `ψ.symm`), and a
  point that is not the image of a point of the ball is at distance at least `r / c` from `ψ 0`
  (`PartialDiffeomorph.ofReal_le_mul_riemannianEDist_of_notMem`).

These are the generic steps of the comparison that
`AsymptoticallyHolomorphic/RescaledChart/Distance.lean` makes for rescaled unitary charts, in
particular `SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_symm_le` and
`SymplecticGeometry.RescaledUnitaryCharts.ofReal_mul_norm_le_rescaledEDist_symm`, whose proofs
they adapt, stated here for a chart from the model space to `M` rather than its inverse.

## The charts of `exists_chart_family`

In the charts of `exists_chart_family`, `|g_φ(dψ_z v, dψ_z w) - Re ⟪v, w⟫| ≤ C ‖z‖ ‖v‖ ‖w‖`.
Where `C ‖z‖ ≤ 1 / 2`, this puts `‖dψ_z v‖²` between `‖v‖² / 2` and `3 / 2 * ‖v‖²`, so the
section above applies with `b = √(3 / 2)` and `c = √2`.

## Main results

* `SymplecticGeometry.norm_mfderiv_le_of_abs_leviMetric_sub_le` and
  `SymplecticGeometry.norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le`: the bounds
  `√(3 / 2)` and `√2` on the differentials of such a chart and of its inverse.
* `SymplecticGeometry.riemannianEDist_le_of_abs_leviMetric_sub_le`: the distance between the
  images of `a` and `b` is at most `√(3 / 2) * ‖a - b‖`.
* `SymplecticGeometry.ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le`: `‖z‖` is at
  most `√2` times the distance from the centre `ψ 0` to `ψ z`.
* `SymplecticGeometry.ofReal_le_mul_riemannianEDist_of_abs_leviMetric_sub_le`: a point outside
  the image of the ball is at distance at least `r / √2` from the centre.
* `SymplecticGeometry.IsSteinFunction.exists_chart_family_riemannianEDist`: the charts of
  `exists_chart_family` for the compact set `{x | φ x ≤ 1}`, with one radius `r > 0`, at most
  their radius, on which each of them satisfies all the comparisons above.
* `PartialDiffeomorph.riemannianEDist_le_of_norm_mfderiv_le`,
  `PartialDiffeomorph.ofReal_norm_le_mul_riemannianEDist_of_le_mul_norm_mfderiv` and
  `PartialDiffeomorph.ofReal_le_mul_riemannianEDist_of_le_mul_norm_mfderiv`: the generic forms,
  for a chart with bounds `b` and `c` on its differential.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], the start of §3 and Theorem 3.2.
* [D. Auroux, *Estimated transversality in symplectic geometry and projective
  maps*][Auroux2002].
-/

public section

open Bundle Metric Set
open scoped ENNReal NNReal Manifold ContDiff InnerProductSpace

/-! ### A chart whose metric is close to the Euclidean one -/

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

/-- **Distances in a chart with bounded differential.** Let `ψ` be a `C¹` partial
diffeomorphism from a real normed space `F` to a manifold with a Riemannian metric, whose source
contains the ball of radius `r` about `0`, and whose differential at the points of that ball
stretches vectors by at most `b`. Then the Riemannian distance between the images of two points
`a` and `b'` of the ball is at most `b * ‖a - b'‖`. -/
theorem riemannianEDist_le_of_norm_mfderiv_le (ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hn : 1 ≤ n) {r : ℝ} (hr : ball (0 : F) r ⊆ ψ.source) {b : ℝ}
    (hb : ∀ z ∈ ball (0 : F) r, ∀ v : F, ‖mfderiv 𝓘(ℝ, F) I ψ z v‖ ≤ b * ‖v‖)
    {a b' : F} (ha : a ∈ ball (0 : F) r) (hb' : b' ∈ ball (0 : F) r) :
    Manifold.riemannianEDist I (ψ a) (ψ b') ≤ ENNReal.ofReal (b * ‖a - b'‖) := by
  have hseg : segment ℝ a b' ⊆ ball (0 : F) r := (convex_ball _ _).segment_subset ha hb'
  refine Manifold.riemannianEDist_le_of_norm_mfderiv_le
    (fun z hz ↦ (ψ.contMDiffAt (hr (hseg hz))).of_le hn) fun z hz ↦ ?_
  rw [← norm_sub_rev]
  exact hb z (hseg hz) _

/-- Under a lower bound `‖v‖ ≤ c * ‖dψ_z v‖` at the points `z` of the ball of radius `r` about
`0`, the inverse of the `C¹` partial diffeomorphism `ψ` stretches tangent vectors by at most `c`
at the points of its source whose image lies in that ball. -/
theorem norm_mvfderiv_symm_le_of_le_mul_norm_mfderiv (ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hn : 1 ≤ n) {r c : ℝ}
    (hc : ∀ z ∈ ball (0 : F) r, ∀ v : F, ‖v‖ ≤ c * ‖mfderiv 𝓘(ℝ, F) I ψ z v‖)
    {y : M} (hy : y ∈ ψ.target) (hyr : ψ.symm y ∈ ball (0 : F) r) (v : TangentSpace I y) :
    ‖mvfderiv I ψ.symm y v‖ ≤ c * ‖v‖ := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ψ.source, ψ z = y := ⟨_, ψ.map_target hy, ψ.right_inv hy⟩
  have hsz : ψ.symm (ψ z) = z := ψ.left_inv hz
  -- The differential of `ψ` at `z` undoes that of `ψ.symm` at `ψ z`. The point `ψ.symm (ψ z)`
  -- is rewritten to `z` first: the Riemannian norm of a tangent vector depends on its base point.
  have heq : mfderiv 𝓘(ℝ, F) I ψ z (mvfderiv I ψ.symm (ψ z) v) = v := by
    have h := ψ.mfderiv_apply_mfderiv_symm_apply (zero_lt_one.trans_le hn).ne' hy v
    rw [hsz] at h
    rwa [mvfderiv_eq_mfderiv_apply]
  have h := hc z (hsz ▸ hyr) (mvfderiv I ψ.symm (ψ z) v)
  rwa [heq] at h

/-- **Chart norms are bounded by the Riemannian distance.** Let `M` be Hausdorff with a
Riemannian metric, `F` a proper real normed space, and `ψ` a `C¹` partial diffeomorphism from
`F` to `M` whose source contains the ball of radius `r` about `0`, such that
`‖v‖ ≤ c * ‖dψ_z v‖` at the points `z` of that ball, with `c > 0`. Then every `z` of the ball
satisfies `‖z‖ ≤ c * d(ψ 0, ψ z)`, for `d` the Riemannian extended distance. -/
theorem ofReal_norm_le_mul_riemannianEDist_of_le_mul_norm_mfderiv [T2Space M] [ProperSpace F]
    (ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : 1 ≤ n) {r : ℝ}
    (hr : ball (0 : F) r ⊆ ψ.source) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ z ∈ ball (0 : F) r, ∀ v : F, ‖v‖ ≤ c * ‖mfderiv 𝓘(ℝ, F) I ψ z v‖)
    {z : F} (hz : z ∈ ball (0 : F) r) :
    ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal c * Manifold.riemannianEDist I (ψ 0) (ψ z) := by
  have h0 : (0 : F) ∈ ψ.source := hr (mem_ball_self ((norm_nonneg z).trans_lt (by simpa using hz)))
  have hs0 : ψ.symm (ψ 0) = 0 := ψ.left_inv h0
  have h := ψ.symm.ofReal_norm_sub_le_mul_riemannianEDist hn (x := ψ 0) (ψ.map_source h0)
    (R := r) (by rw [hs0]; exact hr) (C := c.toNNReal) (by simpa using hc0)
    (fun y hy hyr v ↦ by
      rw [Real.coe_toNNReal _ hc0.le]
      exact ψ.norm_mvfderiv_symm_le_of_le_mul_norm_mfderiv hn hc hy (by rwa [← hs0]) v)
    (z := z) (by rwa [hs0])
  rwa [hs0, sub_zero, ψ.symm_symm, ENNReal.ofNNReal_toNNReal] at h

/-- **Points outside a chart's ball are far.** Under the hypotheses of
`PartialDiffeomorph.ofReal_norm_le_mul_riemannianEDist_of_le_mul_norm_mfderiv`, with `r > 0`,
every point `y` of `M` that is not `ψ z` for any `z` of the ball of radius `r` about `0`
satisfies `r ≤ c * d(ψ 0, y)`, for `d` the Riemannian extended distance. -/
theorem ofReal_le_mul_riemannianEDist_of_le_mul_norm_mfderiv [T2Space M] [ProperSpace F]
    (ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : ball (0 : F) r ⊆ ψ.source) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ z ∈ ball (0 : F) r, ∀ v : F, ‖v‖ ≤ c * ‖mfderiv 𝓘(ℝ, F) I ψ z v‖)
    {y : M} (hy : y ∉ ψ '' ball (0 : F) r) :
    ENNReal.ofReal r ≤ ENNReal.ofReal c * Manifold.riemannianEDist I (ψ 0) y := by
  have h0 : (0 : F) ∈ ψ.source := hr (mem_ball_self hr0)
  have hs0 : ψ.symm (ψ 0) = 0 := ψ.left_inv h0
  have h := ψ.symm.ofReal_le_mul_riemannianEDist_of_notMem hn (x := ψ 0) (ψ.map_source h0)
    (R := r) (by rw [hs0]; exact hr) (C := c.toNNReal) (by simpa using hc0)
    (fun y hy hyr v ↦ by
      rw [Real.coe_toNNReal _ hc0.le]
      exact ψ.norm_mvfderiv_symm_le_of_le_mul_norm_mfderiv hn hc hy (by rwa [← hs0]) v)
    (y := y) (fun ⟨hyt, hyr⟩ ↦ hy ⟨ψ.symm y, by rwa [hs0] at hyr, ψ.right_inv hyt⟩)
  rwa [ENNReal.ofNNReal_toNNReal] at h

end PartialDiffeomorph

/-! ### The charts of `exists_chart_family` -/

namespace SymplecticGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {τ : Type*} [Fintype τ]
  {ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
    (EuclideanSpace ℂ (Option τ)) M ∞} {r C : ℝ}

/-- The squared norm of `dψ_z v` for the metric `g_φ` lies within `‖v‖² / 2` of `‖v‖²`, at the
points `z` of the ball of radius `r` with `C * r ≤ 1 / 2`, if the pull-back of `g_φ` by `ψ` is the
Euclidean metric up to `C ‖z‖ ‖v‖ ‖w‖` there, as for the charts of
`IsSteinFunction.exists_chart_family`. -/
theorem abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    |‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ^ 2 - ‖v‖ ^ 2| ≤
      1 / 2 * ‖v‖ ^ 2 := by
  have h := hψ z hz v v
  have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [← hg, real_inner_self_eq_norm_sq, hv] at h
  refine h.trans ?_
  have hz' : ‖z‖ < r := mem_ball_zero_iff.1 hz
  have hCz : C * ‖z‖ ≤ 1 / 2 := by
    rcases le_or_gt 0 C with hC | hC
    · exact (mul_le_mul_of_nonneg_left hz'.le hC).trans hCr
    · exact (mul_nonpos_of_nonpos_of_nonneg hC.le (norm_nonneg z)).trans (by norm_num)
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right hCz (sq_nonneg _)

/-- **The differential of a chart of `exists_chart_family`.** Let `M` carry a Riemannian metric
whose inner product is `g_φ = leviMetric φ`, and let the pull-back of `g_φ` by `ψ` be the
Euclidean metric up to `C ‖z‖ ‖v‖ ‖w‖` on the ball of radius `r`, with `C * r ≤ 1 / 2`. Then at
the points `z` of that ball, `‖dψ_z v‖ ≤ √(3 / 2) * ‖v‖`. -/
theorem norm_mfderiv_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ≤ √(3 / 2) * ‖v‖ := by
  have h := (abs_le.1 (abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le hg hCr hψ hz v)).2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **The differential of the inverse of a chart of `exists_chart_family`.** Under the
hypotheses of `SymplecticGeometry.norm_mfderiv_le_of_abs_leviMetric_sub_le`, at the points `z`
of the ball of radius `r`, `‖v‖ ≤ √2 * ‖dψ_z v‖`: the inverse of `ψ` stretches `g_φ`-norms by at
most `√2` on the image of that ball. -/
theorem norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    ‖v‖ ≤ √2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ := by
  have h := (abs_le.1 (abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le hg hCr hψ hz v)).1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- **Distances in a chart of `exists_chart_family`, from above.** Let `M` carry a Riemannian
metric whose inner product is `g_φ = leviMetric φ`, and let the source of `ψ` contain the ball
of radius `r` about `0`, on which the pull-back of `g_φ` by `ψ` is the Euclidean metric up to
`C ‖z‖ ‖v‖ ‖w‖`, with `C * r ≤ 1 / 2`. Then for `a` and `b` in that ball, the Riemannian
distance from `ψ a` to `ψ b` is at most `√(3 / 2) * ‖a - b‖`. -/
theorem riemannianEDist_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source) (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {a b : EuclideanSpace ℂ (Option τ)} (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r) :
    Manifold.riemannianEDist 𝓘(ℝ, E) (ψ a) (ψ b) ≤ ENNReal.ofReal (√(3 / 2) * ‖a - b‖) :=
  ψ.riemannianEDist_le_of_norm_mfderiv_le (by simp) hr
    (fun _ hz v ↦ norm_mfderiv_le_of_abs_leviMetric_sub_le hg hCr hψ hz v) ha hb

variable [T2Space M]

/-- **Distances in a chart of `exists_chart_family`, from below.** Let `M` be Hausdorff, with a
Riemannian metric whose inner product is `g_φ = leviMetric φ`, and let the source of `ψ` contain
the ball of radius `r` about `0`, on which the pull-back of `g_φ` by `ψ` is the Euclidean metric
up to `C ‖z‖ ‖v‖ ‖w‖`, with `C * r ≤ 1 / 2`. Then for `z` in that ball, `‖z‖` is at most `√2`
times the Riemannian distance from `ψ 0` to `ψ z`. -/
theorem ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source) (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) :
    ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) (ψ 0) (ψ z) :=
  ψ.ofReal_norm_le_mul_riemannianEDist_of_le_mul_norm_mfderiv (by simp) hr (by positivity)
    (fun _ hz v ↦ norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v) hz

/-- **Points outside a chart of `exists_chart_family` are far.** Under the hypotheses of
`SymplecticGeometry.ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le`, with `r > 0`,
a point `y` that is not `ψ z` for any `z` in the ball of radius `r` about `0` is at Riemannian
distance at least `r / √2` from `ψ 0`. -/
theorem ofReal_le_mul_riemannianEDist_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr0 : 0 < r) (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {y : M} (hy : y ∉ ψ '' ball 0 r) :
    ENNReal.ofReal r ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) (ψ 0) y :=
  ψ.ofReal_le_mul_riemannianEDist_of_le_mul_norm_mfderiv (by simp) hr0 hr (by positivity)
    (fun _ hz v ↦ norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v) hy

/-- **Charts of `exists_chart_family` on one ball, with the distance of `g_φ`.** Let `φ` be a
Stein function on a Hausdorff complex manifold `M` of complex dimension `Fintype.card τ + 1`,
with `0` a regular value, and let `M` carry a Riemannian metric whose inner product is
`g_φ = leviMetric φ`. Then `IsSteinFunction.exists_chart_family` for the compact set
`{x | φ x ≤ 1}` holds with radius `r₁` and constant `C`, and there is `r` with `0 < r ≤ r₁`,
such that each chart `ψ` it gives, centred at `p`, satisfies, besides the properties of that
theorem, on the ball of radius `r` about `0`:

* `‖dψ_z v‖ ≤ √(3 / 2) * ‖v‖` and `‖v‖ ≤ √2 * ‖dψ_z v‖`;
* the Riemannian distance from `ψ a` to `ψ b` is at most `√(3 / 2) * ‖a - b‖`;
* `‖z‖` is at most `√2` times the Riemannian distance from `p` to `ψ z`;
* a point that is not `ψ z` for any `z` in the ball is at distance at least `r / √2` from `p`.

The radius `r` is `r₁` shrunk so that `C * r ≤ 1 / 2`. The charts are the coordinates in which
Giroux and Pardon work from the start of their §3 (see `Transversality/Chart.lean`). -/
theorem IsSteinFunction.exists_chart_family_riemannianEDist [FiniteDimensional ℂ E]
    (hφ : IsSteinFunction E φ)
    (h0 : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) (hE : finrank ℂ E = Fintype.card τ + 1)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w) :
    ∃ r₁ > 0, ∃ C, ∃ r > 0, r ≤ r₁ ∧ ∀ p, φ p ≤ 1 →
      ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Option τ)) M ∞,
      ψ.source = ball 0 r₁ ∧ ψ 0 = p ∧
      ContMDiffOn 𝓘(ℂ, EuclideanSpace ℂ (Option τ)) 𝓘(ℂ, E) ∞ ψ (ball 0 r₁) ∧
      (∃ u : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) u (ψ '' ball 0 r₁) ∧
        ∀ z ∈ ball 0 r₁, φ (ψ z) - 3 / 8 * ‖z‖ ^ 2 ≤ (u (ψ z)).re ∧
          (u (ψ z)).re ≤ φ (ψ z) - 1 / 8 * ‖z‖ ^ 2) ∧
      (∀ z ∈ ball 0 r₁, ∀ v w : EuclideanSpace ℂ (Option τ),
        |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
          C * ‖z‖ * ‖v‖ * ‖w‖) ∧
      (φ p = 0 → ∃ a > 0,
        IsGreatest (mvfderiv 𝓘(ℝ, E) φ p '' {v | leviMetric φ p v v ≤ 1}) a ∧
        (∀ z ∈ ball 0 r₁, |φ (ψ z) - a * (z none).re| ≤ C * ‖z‖ ^ 2) ∧
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 ''
          {v : EuclideanSpace ℂ (Option τ) | v none = 0} = (levelTangency E φ p : Set E)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v : EuclideanSpace ℂ (Option τ),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ≤ √(3 / 2) * ‖v‖ ∧
        ‖v‖ ≤ √2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖) ∧
      (∀ a ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ b ∈ ball 0 r,
        Manifold.riemannianEDist 𝓘(ℝ, E) (ψ a) (ψ b) ≤ ENNReal.ofReal (√(3 / 2) * ‖a - b‖)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r,
        ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) p (ψ z)) ∧
      (∀ y ∉ ψ '' ball 0 r,
        ENNReal.ofReal r ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) p y) := by
  obtain ⟨r₁, hr₁, C, h⟩ := hφ.exists_chart_family h0 hE (hφ.isCompact_setOf_le 1)
  set r := min r₁ (1 / (2 * (|C| + 1)))
  have hr0 : 0 < r := lt_min hr₁ (by positivity)
  have hCr : C * r ≤ 1 / 2 := by
    have h1 : C * r ≤ |C| * (1 / (2 * (|C| + 1))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hr0.le).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg C]
  refine ⟨r₁, hr₁, C, r, hr0, min_le_left _ _, fun p hp ↦ ?_⟩
  obtain ⟨ψ, hsrc, hψ0, hhol, hu, hmet, hlev⟩ := h p hp
  have hball : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ball 0 r₁ :=
    ball_subset_ball (min_le_left _ _)
  have hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source := hsrc ▸ hball
  have hψ := fun z hz ↦ hmet z (hball hz)
  refine ⟨ψ, hsrc, hψ0, hhol, hu, hmet, hlev, fun z hz v ↦
    ⟨norm_mfderiv_le_of_abs_leviMetric_sub_le hg hCr hψ hz v,
      norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v⟩,
    fun a ha b hb ↦ riemannianEDist_le_of_abs_leviMetric_sub_le hg hr hCr hψ ha hb,
    fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← hψ0]
    exact ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le hg hr hCr hψ hz
  · rw [← hψ0]
    exact ofReal_le_mul_riemannianEDist_of_abs_leviMetric_sub_le hg hr0 hr hCr hψ hy

end SymplecticGeometry

end
