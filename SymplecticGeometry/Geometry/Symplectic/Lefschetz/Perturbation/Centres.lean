/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint

/-!
# The centres of the corrections of a Lefschetz pencil

In Donaldson's construction, a uniformly transverse pair `s₀` is corrected near each of its common
zeros and near each point of the critical set `pencilCriticalSet J k (s₀ k)` of its pencil
quotient, inside the chart ball centred there. The summed corrections of `Perturbation/` need
these centres to form a finite set whose chart balls are pairwise disjoint. This file shows that
this holds for all radii below a fixed one and all large `k`.

The zeros are separated for the rescaled distance
(`RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_eq_zero`), hence finite
(`RescaledUnitaryCharts.finite_of_le_rescaledDist`); the critical set is finite, separated and at
a fixed rescaled distance from the zeros
(`IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet`); and chart balls
of radius `r` around points at rescaled distance more than `5 / 2 * r` are disjoint
(`RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall`).

## Main results

* `IsUniformlyTransverseQuotientDel.exists_pairwiseDisjoint_image_chart_symm_closedBall`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: there is `R > 0` such that for every
  `r ≤ R` and all large `k`, the zeros of `s₀ k` and the critical set of its pencil quotient form
  a finite set `T` on which the images of `closedBall 0 r` under the inverse charts are pairwise
  disjoint.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section 7.4.
-/

public section

open Bundle Metric TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The centres of the corrections have disjoint chart balls.** Let `M` be closed, Hausdorff
and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection
form and `ρ₀ > 0`. Let the pair `s₀` of asymptotically holomorphic sequences be uniformly
transverse with constant `η > 0`, and uniformly transverse in the sense of `∂` of its pencil
quotient with constants `η` and `η' > 0`. There is `R > 0` such that, for every `r ≤ R` and all
large `k`, the zeros of `s₀ k` together with `pencilCriticalSet J k (s₀ k)` form a finite set `T`
on which the images `(D.chart k x).symm '' closedBall 0 r` are pairwise disjoint. -/
theorem IsUniformlyTransverseQuotientDel.exists_pairwiseDisjoint_image_chart_symm_closedBall
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2))
    (ht₁ : IsUniformlyTransversePair J α η s₀) (ht : D.IsUniformlyTransverseQuotientDel η η' s₀) :
    ∃ R > 0, ∀ r ≤ R, ∀ᶠ k : ℕ in Filter.atTop,
      ∃ T : Finset M, (T : Set M) = {y | s₀ k y = 0} ∪ pencilCriticalSet J k (s₀ k) ∧
        (T : Set M).PairwiseDisjoint fun x ↦ (D.chart k x).symm '' closedBall 0 r := by
  obtain ⟨ρ₁, hρ₁, hZ⟩ :=
    D.exists_eventually_le_rescaledDist_of_eq_zero hg hJ hα hρ₀ hη ht₁ hs₀ hs₁
  obtain ⟨ρ₂, hρ₂, c, hc, hC⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet D hg hJ hα hρ₀
      hη hη' hs₀ hs₁ ht₁ ht
  set m := min (2 * ρ₁) (min (2 * ρ₂) c)
  have hm₀ : 0 < m := lt_min (by positivity) (lt_min (by positivity) hc)
  refine ⟨m / 3, by positivity, fun r hr ↦ ?_⟩
  have hrm : 5 / 2 * r < m := by linarith
  filter_upwards [hZ, hC, D.eventually_disjoint_image_chart_symm_closedBall hg hρ₀ r]
    with k hZk ⟨hfin, hpair, hfar⟩ hdisj
  have hZpair : {y | s₀ k y = 0}.Pairwise fun a b ↦ 2 * ρ₁ ≤ rescaledDist I k a b :=
    fun a ha b hb hab ↦ hZk a b ha hb hab
  have hT := (D.finite_of_le_rescaledDist hg hρ₀ (by positivity) hZpair).union hfin
  refine ⟨hT.toFinset, hT.coe_toFinset, ?_⟩
  rw [hT.coe_toFinset]
  intro a ha b hb hab
  refine hdisj a b (hrm.trans_le ?_)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (min_le_left _ _).trans (hZpair ha hb hab)
  · rw [rescaledDist_comm]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((hfar b hb).2 a ha))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((hfar a ha).2 b hb))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hpair ha hb hab))

end RescaledUnitaryCharts

end SymplecticGeometry

end
