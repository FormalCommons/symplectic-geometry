/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Integrability along negative gradient trajectories under a Łojasiewicz inequality

Let `f` be a `C²` function on a boundaryless finite-dimensional manifold `M` with a `C¹`
Riemannian metric, and let `γ` be the maximal integral curve of `-grad f` through `x`, defined for
all `t ≥ 0`. Suppose that `p` is a cluster point of `γ t` as `t → ∞`, and that near `p`

`c * |f y - f p| ^ θ ≤ ‖grad f y‖`,  with `c > 0` and `θ < 1`.

Tau Ceti shows that `γ` then converges to `p`
(`TauCeti.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt`), with a bound on the
Riemannian distance to the limit
(`TauCeti.eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow`), and that a
trajectory trapped in a compact set where such an inequality holds near every critical point
converges to one of them
(`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`).
This file adds that the speed `‖grad f (γ t)‖` of `γ` is integrable on `(0, ∞)`
(`SymplecticGeometry.integrableOn_Ioi_norm_mgradient_maximalIntegralCurve_of_lojasiewicz`), and so
is the excess `f (γ t) - f p`
(`SymplecticGeometry.integrableOn_Ioi_sub_comp_maximalIntegralCurve_of_lojasiewicz`).

Once `γ` stays where the inequality holds, from a time `T` on, Tau Ceti's scalar bound
`TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz`, applied to `e t = f (γ t) - f p`, whose
derivative is `-‖grad f (γ t)‖ ^ 2`, bounds the integral of the speed over `[T, b]` uniformly
in `b`. This adapts the proof of Tau Ceti's
`IsIntegralCurveOn.integrableOn_norm_gradient_Ioi_of_lojasiewicz`, with its private step
`integral_norm_gradient_le_of_lojasiewicz_of_le`, from integral curves of a gradient on a Hilbert
space to maximal integral curves of `-grad f` on a manifold. For the excess, `e` decreases,
so after `T` we have `c * e = e ^ (1 - θ) * (c * e ^ θ) ≤ e 0 ^ (1 - θ) * ‖grad f‖`. For
`θ = 1 / 2` the energy identity would do, but for `θ > 1 / 2` the excess is not bounded by a
multiple of `‖grad f‖ ^ 2`, and the finite length of `γ` is what is needed.

## Main results

* `SymplecticGeometry.integrableOn_Ioi_norm_mgradient_maximalIntegralCurve_of_lojasiewicz`,
  `SymplecticGeometry.integrableOn_Ioi_sub_comp_maximalIntegralCurve_of_lojasiewicz`: the speed of
  such a trajectory, and the excess of `f` over its value at the limit, are integrable on
  `(0, ∞)`.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, Éditions du CNRS, Paris, 1963, 87–89.
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, proof of Theorem 1.1.
-/

public section

open Bundle Filter Manifold MeasureTheory Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x p : M} {c θ : ℝ}

/-- **A negative gradient trajectory under a Łojasiewicz inequality has integrable speed.** Let
`f` be a `C²` function on a boundaryless finite-dimensional manifold with a `C¹` Riemannian
metric, and let the maximal integral curve `γ` of `-grad f` through `x` be defined for all
`t ≥ 0`. If `p` is a cluster point of `γ t` as `t → ∞`, and near `p` the inequality
`c * |f y - f p| ^ θ ≤ ‖grad f y‖` holds with `c > 0` and `θ < 1`, then the length
`‖grad f (γ t)‖` of the velocity of `γ` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_norm_mgradient_maximalIntegralCurve_of_lojasiewicz
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x)) (hc : 0 < c)
    (hθ : θ < 1) (hL : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖) :
    IntegrableOn (fun t ↦ ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖)
      (Ioi 0) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  set γ := maximalIntegralCurve (-mgradient I f) x
  have htend : Tendsto γ atTop (𝓝 p) :=
    tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hf hx hp ⟨θ, hθ, c, hc, hL⟩
  have hb (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f (γ s) - f p :=
    sub_nonneg.mpr (le_comp_maximalIntegralCurve_neg_mgradient hf hx hp hs)
  have hgc : ContinuousOn (fun t ↦ ‖mgradient I f (γ t)‖) (Ici 0) :=
    (continuous_norm_mgradient (hf.of_le one_le_two)).comp_continuousOn
      ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).continuousOn.mono hx)
  -- After some time `T ≥ 0` the trajectory stays where the inequality holds.
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((htend.eventually hL).and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  have hTi : IntegrableOn (fun t ↦ ‖mgradient I f (γ t)‖) (Ioi T) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((f (γ T) - f p) ^ (1 - θ) / (c * (1 - θ))) T (b := id) (l := atTop)
      (fun b ↦ ((hgc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))).integrableOn_Icc
        (b := b)).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop T] with b hTb
    simp only [id, norm_norm]
    refine (integral_le_rpow_sub_rpow_of_lojasiewicz hTb hc hθ (fun t ht ↦
      ((hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf (hx (hT0.trans ht.1))).sub_const
        (f p)).hasDerivWithinAt) (fun t ht ↦ hb t (hT0.trans ht.1)) fun t ht ↦ ?_).trans ?_
    · simpa only [abs_of_nonneg (hb t (hT0.trans ht.1))] using (hT t ht.1).1
    · gcongr
      exact sub_le_self _ (Real.rpow_nonneg (hb b (hT0.trans hTb)) _)
  rw [← Ioc_union_Ioi_eq_Ioi hT0]
  exact ((hgc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hTi

/-- **The excess of a negative gradient trajectory under a Łojasiewicz inequality is
integrable.** Under the hypotheses of
`integrableOn_Ioi_norm_mgradient_maximalIntegralCurve_of_lojasiewicz`, the excess
`f (γ t) - f p` of `f` along `γ` over its value at the limit `p` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_sub_comp_maximalIntegralCurve_of_lojasiewicz
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x)) (hc : 0 < c)
    (hθ : θ < 1) (hL : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖) :
    IntegrableOn (fun t ↦ f (maximalIntegralCurve (-mgradient I f) x t) - f p) (Ioi 0) := by
  set γ := maximalIntegralCurve (-mgradient I f) x
  set e : ℝ → ℝ := fun t ↦ f (γ t) - f p
  have htend : Tendsto γ atTop (𝓝 p) :=
    tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hf hx hp ⟨θ, hθ, c, hc, hL⟩
  have hb (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f (γ s) - f p :=
    sub_nonneg.mpr (le_comp_maximalIntegralCurve_neg_mgradient hf hx hp hs)
  have hec : ContinuousOn e (Ici 0) :=
    (hf.continuous.comp_continuousOn
      ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).continuousOn.mono hx)).sub
      continuousOn_const
  have hg := integrableOn_Ioi_norm_mgradient_maximalIntegralCurve_of_lojasiewicz hf hx hp hc hθ hL
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((htend.eventually hL).and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  -- After `T`, `c * e = e ^ (1 - θ) * (c * e ^ θ) ≤ e 0 ^ (1 - θ) * ‖grad f‖`.
  have hTi : IntegrableOn e (Ioi T) := by
    refine ((hg.mono_set (Ioi_subset_Ioi hT0)).const_mul (e 0 ^ (1 - θ) / c)).mono'
      ((hec.mono fun s hs ↦ hT0.trans (le_of_lt hs)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_))
    have ht0 : 0 ≤ t := hT0.trans (le_of_lt ht)
    have he0 := hb t ht0
    have hanti : f (γ t) - f p ≤ f (γ 0) - f p := sub_le_sub_right
      (antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf (hx le_rfl) (hx ht0) ht0) _
    have hL' : c * (f (γ t) - f p) ^ θ ≤ ‖mgradient I f (γ t)‖ := by
      simpa only [abs_of_nonneg he0] using (hT t (le_of_lt ht)).1
    rw [Real.norm_of_nonneg he0, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc (f (γ t) - f p) * c = (f (γ t) - f p) ^ (1 - θ) * (c * (f (γ t) - f p) ^ θ) := by
          rw [mul_left_comm, ← Real.rpow_add' he0 (by norm_num), sub_add_cancel, Real.rpow_one,
            mul_comm]
      _ ≤ (f (γ 0) - f p) ^ (1 - θ) * ‖mgradient I f (γ t)‖ := by
          gcongr
          exact Real.rpow_nonneg (hb 0 le_rfl) _
  rw [← Ioc_union_Ioi_eq_Ioi hT0]
  exact ((hec.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hTi

end SymplecticGeometry

end
