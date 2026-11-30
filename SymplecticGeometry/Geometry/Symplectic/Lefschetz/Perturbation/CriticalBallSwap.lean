/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalBall
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Inv
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# `∂̄ < ∂` on the critical ball, for the quotient of the other region

`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall` compares `∂̄`
and `∂` on the ball of the correction at a critical point only for the pencil quotient `f` of the
corrected pair `s'`, the quotient of the region of the centre. This file gives the comparison
for the pencil quotient of the swapped pair `fun x ↦ (s' x).swap`, which is `f⁻¹`, at the points
of that ball where the second component of `s'` does not vanish.

On the ball, the first component of `s'` is that of `s k`, and for a small radius its norm stays
at least `η / 4` (`IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading` and
`RescaledUnitaryCharts.norm_reading`), so `f` does not vanish where the second component does
not. Then `pencilQuotient_swap` and
`SmoothAlmostComplexStructure.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff` carry
the comparison from `f` to `f⁻¹`, as in `RegularPoint.lean`.

## Main results

* `norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: at a centre where the first component dominates,
  the comparison for the quotient of the swap of the corrected pair.
* `norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall_swap`, in the same
  namespace: the same at a centre where the second component dominates, for the correction of
  the swapped pair.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **`∂̄ < ∂` on the critical ball after the correction, for the quotient of the swapped
pair.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`, there are
`R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point `y`
with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, write `w` for
`(D.chart k y).symm z` and `s'` for the corrected pair
`(s⁰, s¹ - D.criticalPointCorrection k y r c (s k))`. If `(s' w).2 ≠ 0`, the pencil quotient
`f` of `fun x ↦ (s' x).swap` satisfies `‖∂̄f‖ < ‖∂f‖` at `w`, for the structure `J`. -/
theorem norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        (s k ((D.chart k y).symm z)).2 -
            D.criticalPointCorrection k y r c (s k) ((D.chart k y).symm z) ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x).swap)
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x).swap)
            ((D.chart k y).symm z)‖ := by
  obtain ⟨R₁, hR₁, c₀, hc₀, hball⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht
  obtain ⟨R₀, hR₀, hlow⟩ := IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading
    D hg hJ hα hρ₀ (half_pos hη) hs₀
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, c₀, hc₀, fun r hr hrR ↦ ?_⟩
  filter_upwards [hball r hr (hrR.trans (min_le_right _ _)), hlow]
    with k hk hlowk y hy hy₁ hdel c hc z hz hz0 h₁
  -- The first component, which the correction leaves alone, does not vanish on the ball.
  have h₀ : (s k ((D.chart k y).symm z)).1 ≠ 0 := by
    have h := hlowk y (by linarith) z
      (Metric.ball_subset_ball (hrR.trans (min_le_left _ _)) hz)
    rw [norm_reading] at h
    exact norm_pos_iff.1 ((by positivity : (0 : ℝ) < η / 2 / 2).trans_le h)
  set s' : Π x, PowerBundle P k x × PowerBundle P k x :=
    fun x ↦ ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)
  rw [funext (pencilQuotient_swap (s := s')),
    J.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff
      (pencilQuotient_ne_zero (s := s') h₀ h₁)]
  exact hk y hy hy₁ hdel c hc z hz hz0

/-- **`∂̄ < ∂` on the critical ball after the correction, where the second component dominates,
for the quotient of the swapped corrected pair.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`, there are
`R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point `y`
with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).2‖` where `∂` of the pencil quotient of the swapped pair
vanishes, for every `c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, write `w`
for `(D.chart k y).symm z` and `s'` for the corrected pair
`(s¹, s⁰ - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap))`. If `(s' w).2 ≠ 0`, the
pencil quotient `f` of `fun x ↦ (s' x).swap`, whose first component is `s⁰` corrected, satisfies
`‖∂̄f‖ < ‖∂f‖` at `w`, for the structure `J`. -/
theorem norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall_swap
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        (s k ((D.chart k y).symm z)).1 -
            D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) ((D.chart k y).symm z) ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x).swap)
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x).swap)
            ((D.chart k y).symm z)‖ := by
  simpa only [Prod.norm_swap, Prod.fst_swap, Prod.snd_swap] using
    D.norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall hg hJ hα hρ₀ hη hη'
      hs₁ hs₀ (D.isUniformlyTransverseQuotientDel_swap.2 ht) (s := fun k y ↦ (s k y).swap)

end RescaledUnitaryCharts

end SymplecticGeometry

end
