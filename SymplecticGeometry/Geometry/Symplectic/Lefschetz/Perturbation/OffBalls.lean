/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.RegularPoint
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance

/-!
# `∂̄ < ∂` outside the chart balls around the critical points

Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences that is uniformly
transverse, and uniformly transverse in the sense of `∂` of the pencil quotient. This file shows
that, for every `r > 0` and `k` large, at every point `y` with `s k y ≠ 0` that lies in none of
the closed balls `(D.chart k a).symm '' closedBall 0 r` around the points `a` of
`pencilCriticalSet J k (s k)`, `∂` dominates `∂̄` strictly: for the pencil quotient of `s k`
where `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, and for that of the swapped pair elsewhere. The two cases are
split as in `norm_dbarFunction_lt_norm_delFunction_of_mem_baseBall` (`BasePoint.lean`).

## Main results

* `IsUniformlyTransverseQuotientDel.`
  `eventually_norm_dbarFunction_lt_norm_delFunction_of_notMem_image_closedBall`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: the statement above. A point at
  rescaled distance less than `r / √2` from `a` is, for `k` large, the image under
  `(D.chart k a).symm` of a point of norm less than `r`
  (`eventually_exists_norm_le_symm_eq_of_rescaledDist_lt`), so a point outside every ball is at
  rescaled distance at least `r / √2` from the critical set, and the two lemmas of
  `RegularPoint.lean` apply.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P]
  [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace IsUniformlyTransverseQuotientDel

/-- **`∂` of the pencil quotient dominates outside the balls around the critical points.** Let
`M` be closed, Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible
pair, `α` a connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic
sequences be uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of
`∂` of the pencil quotient with constants `η` and `η' > 0`. For every `r > 0` and `k` large, at
every `y` with `s k y ≠ 0` that is not `(D.chart k a).symm z` for any `a` in
`pencilCriticalSet J k (s k)` and `‖z‖ ≤ r`: if `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, then
`‖∂̄f y‖ < ‖∂f y‖` for `f` the pencil quotient of `s k`, and otherwise the same holds for `f` the
pencil quotient of the swapped pair `y ↦ (s k y).swap`. -/
theorem eventually_norm_dbarFunction_lt_norm_delFunction_of_notMem_image_closedBall
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht₁ : IsUniformlyTransversePair J α η s) (ht : D.IsUniformlyTransverseQuotientDel η η' s)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y, s k y ≠ 0 →
      (∀ a ∈ pencilCriticalSet J k (s k), y ∉ (D.chart k a).symm '' closedBall 0 r) →
        (‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ <
            ‖J.delFunction (pencilQuotient k (s k)) y‖) ∧
        (2 * ‖(s k y).1‖ < ‖s k y‖ →
          ‖J.dbarFunction (pencilQuotient k fun y ↦ (s k y).swap) y‖ <
            ‖J.delFunction (pencilQuotient k fun y ↦ (s k y).swap) y‖) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hρ : 0 < r / √2 := div_pos hr h2
  filter_upwards [
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction D hg hJ hα
      hρ₀ hη hη' hs₀ hs₁ ht₁ ht hρ,
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_swap D hg
      hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht hρ,
    D.eventually_exists_norm_le_symm_eq_of_rescaledDist_lt hg hρ₀ (r / √2)]
    with k hk₁ hk₂ hchart y hy hball
  -- Outside every ball, `y` is at rescaled distance at least `r / √2` from the critical set.
  have hfar : ∀ a ∈ pencilCriticalSet J k (s k), r / √2 ≤ rescaledDist I k a y := by
    intro a ha
    by_contra hlt
    obtain ⟨z, hz, hzy⟩ := hchart a y (not_le.1 hlt)
    refine hball a ha ⟨z, mem_closedBall_zero_iff.2 (hz.trans ?_), hzy⟩
    calc √2 * rescaledDist I k a y ≤ √2 * (r / √2) := by gcongr; exact (not_le.1 hlt).le
      _ = r := mul_div_cancel₀ r h2.ne'
  refine ⟨fun h ↦ hk₁ y hfar ?_, fun h ↦ hk₂ y hfar ?_⟩
  · intro h₀
    rw [h₀, norm_zero, mul_zero] at h
    exact hy (norm_le_zero_iff.1 h)
  · intro h₁
    have : ‖s k y‖ ≤ ‖(s k y).1‖ := by
      rw [Prod.norm_def, h₁, norm_zero]
      exact max_le le_rfl (norm_nonneg _)
    linarith [norm_nonneg (s k y).1]

end IsUniformlyTransverseQuotientDel

end RescaledUnitaryCharts

end SymplecticGeometry

end
