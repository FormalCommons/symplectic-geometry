/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BallBoundary
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance

/-!
# `∂̄ < ∂` on the boundary sphere of the correction at a critical point

Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences that is uniformly
transverse, and uniformly transverse in the sense of `∂` of the pencil quotient. At a centre `y`
of `pencilCriticalSet J k (s k)` where the first component dominates,
`SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection` changes `s¹` on the image of
the open ball of radius `r` in the chart at `y`. This file treats the sphere `‖z‖ = r` of that
chart: there the corrected pencil quotient `f` has `‖∂̄f‖ < ‖∂f‖`, and so has the pencil quotient
of the swapped corrected pair wherever its first component does not vanish, for every shift `c`,
once `r` is small and `k` is large.

## Main results

* `norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`. The correction vanishes off the image of the open
  ball (`criticalPointCorrection_apply_eq_zero`), so on the sphere `∂̄` and `∂` of both corrected
  quotients are those of the quotients of `s k`
  (`dbarFunction_pencilQuotient_eq_of_le_norm`, `delFunction_pencilQuotient_eq_of_le_norm`).
  The point `w = (D.chart k y).symm z` is at rescaled distance at least `r / √2` from `y`
  (`norm_le_sqrt_two_mul_rescaledDist_symm`), and, since the other points `b` of the critical set
  are at rescaled distance at least `2 * ρ₁` from `y`
  (`IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet`)
  while `w` is at distance at most `5 / 4 * r` from `y` (`rescaledDist_symm_le_five_div_four_mul`),
  at distance at least `2 * ρ₁ - 5 / 4 * r` from `b`. For `r ≤ ρ₁` both bounds are at least
  `r / 2`, and the estimates away from the critical set
  (`IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction` and its
  `_swap` form) apply at `w`. These steps, apart from the bounds on distances, are those of
  `IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_of_le_norm`.
* `norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere_swap`, in the same namespace: the
  same statement at a centre where the second component dominates, for the correction of the
  swapped pair.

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
  {ι : Type*} [Fintype ι] [DecidableEq ι] {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
  (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
  (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
  (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
  (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
  (ht₁ : IsUniformlyTransversePair J α η s) (ht : D.IsUniformlyTransverseQuotientDel η η' s)

include hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht

omit [∀ x, Nonempty (P x)] in
/-- **`∂̄ < ∂` on the boundary sphere of the critical ball after the correction.** Let `M` be
closed, Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible pair,
`α` a connection form and `ρ₀ > 0`. Let the pair `s = (s⁰, s¹)` of asymptotically holomorphic
sequences be uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of
`∂` of the pencil quotient with constants `η` and `η' > 0`. There is `R > 0` such that, for every
`0 < r ≤ R` and then for `k` large, at every point `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where
`∂` of the pencil quotient vanishes, for every `c : ℂ` and every `z` with `‖z‖ = r`, at the point
`w = (D.chart k y).symm z`, for the structure `J` and the corrected pair
`s' = (s⁰, s¹ - D.criticalPointCorrection k y r c (s k))`:
* the pencil quotient `f` of `s'` satisfies `‖∂̄f w‖ < ‖∂f w‖`;
* if the second component of `s'` does not vanish at `w`, the pencil quotient of the swapped pair
  `(s¹ - D.criticalPointCorrection k y r c (s k), s⁰)` satisfies the same strict inequality
  at `w`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ (c : ℂ) (z : StdSpace ι), ‖z‖ = r →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x))
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x))
            ((D.chart k y).symm z)‖ ∧
        ((s k ((D.chart k y).symm z)).2 -
            D.criticalPointCorrection k y r c (s k) ((D.chart k y).symm z) ≠ 0 →
          ‖J.dbarFunction (pencilQuotient k fun x ↦
              ((s k x).2 - D.criticalPointCorrection k y r c (s k) x, (s k x).1))
              ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun x ↦
              ((s k x).2 - D.criticalPointCorrection k y r c (s k) x, (s k x).1))
              ((D.chart k y).symm z)‖) := by
  obtain ⟨R₀, hR₀, _, -, hR₀k⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm D hg hJ
      hα hρ₀ (half_pos hη) hs₀ hs₁ 0
  obtain ⟨R₂, hR₂, hR₂k⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_reading_fst_ne_zero D hg hJ hα hρ₀ hη hs₀
  obtain ⟨ρc, hρc, hρc₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨ρ₁, hρ₁, hsep⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet
      D hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht
  refine ⟨min (min R₀ R₂ / 2) ρ₁, lt_min (half_pos (lt_min hR₀ hR₂)) hρ₁, fun r hr hrR ↦ ?_⟩
  have hrR₀ : r < min R₀ R₂ := by linarith [min_le_left (min R₀ R₂ / 2) ρ₁]
  have hrρ₁ : r ≤ ρ₁ := hrR.trans (min_le_right _ _)
  filter_upwards [hR₀k, hR₂k, hsep, Filter.eventually_ge_atTop k₀,
    Real.eventually_lt_mul_sqrt r hρc,
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_of_le_norm
      D hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht (half_pos hr)]
    with k hRk hR₂k hsepk hk hkc hbd y hy hy₁ hdel c z hz
  set u := D.criticalPointCorrection k y r c (s k)
  have hy₀ : η / 2 ≤ ‖(s k y).1‖ := by linarith
  have hrk : r < ρ₀ * √k := hkc.trans_le (by gcongr)
  have hzk : ‖z‖ < ρ₀ * √k := hz ▸ hrk
  have hzc : z ∈ ball (0 : StdSpace ι) (ρc * √k) := mem_ball_zero_iff.2 (hz ▸ hkc)
  -- On the closed ball of radius `r`, both readings are smooth and the first one does not vanish.
  have hsm : ∀ v ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ ∞ (D.reading k y fun x ↦ (s k x).1) v ∧
        ContDiffAt ℝ ∞ (D.reading k y fun x ↦ (s k x).2) v ∧
        D.reading k y (fun x ↦ (s k x).1) v ≠ 0 := fun v hv ↦ by
    have hv' := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt hrR₀)
    obtain ⟨h0, h1, -, -, -⟩ := hRk y hy₀ v (ball_subset_ball (min_le_left _ _) hv')
    exact ⟨h0, h1, hR₂k y hy hy₁ v (ball_subset_ball (min_le_right _ _) hv')⟩
  have hzb : z ∈ closedBall (0 : StdSpace ι) r := mem_closedBall_zero_iff.2 hz.le
  obtain ⟨hc₀, hc₁, hne⟩ := hsm z hzb
  have h₀ := hc₀.differentiableAt (by simp)
  have h₁ := hc₁.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (D.reading k y u) z :=
    (D.contDiffAt_reading_criticalPointCorrection_of_mem_ball (m := ⊤) hk y hr hrk hzk c
      (fun v hv ↦ (hsm v hv).1) (fun v hv ↦ (hsm v hv).2.1)
      (fun v hv ↦ (hsm v hv).2.2)).differentiableAt (by simp)
  have h₁' : DifferentiableAt ℝ (D.reading k y fun x ↦ (s k x).2 - u x) z :=
    (D.reading_sub k y (fun x ↦ (s k x).2) u) ▸ h₁.sub hu
  have hu0 : ∀ x ∉ (D.chart k y).symm '' ball 0 r, u x = 0 :=
    fun x hx ↦ D.criticalPointCorrection_apply_eq_zero hr c (s k) hx
  have hagree : ∀ x ∉ (D.chart k y).symm '' ball 0 r, ((s k x).1, (s k x).2 - u x) = s k x :=
    fun x hx ↦ by rw [hu0 x hx, sub_zero]
  have hrz : r ≤ ‖z‖ := hz.ge
  -- The point `w` is at rescaled distance at least `r / 2` from the critical set.
  have hfar : ∀ a ∈ pencilCriticalSet J k (s k),
      r / 2 ≤ rescaledDist I k a ((D.chart k y).symm z) := by
    intro a ha
    have hwy := D.rescaledDist_symm_le_five_div_four_mul hg hρc₀ hk y (hcmp hk y) hzc
    by_cases hay : a = y
    · subst hay
      have h := D.norm_le_sqrt_two_mul_rescaledDist_symm hg hρc₀ hk a (hcmp hk a) hzc
      have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [rescaledDist_nonneg I k a ((D.chart k a).symm z)]
    · have hya :=
        hsepk y (norm_pos_iff.1 ((half_pos hη).trans_le hy₀)) hy₁ hdel a ha (Ne.symm hay)
      have htri := rescaledDist_sub_rescaledDist_le (I := I) k y a ((D.chart k y).symm z)
      linarith
  have hbd := hbd y r _ z hagree hrz hzk h₀ h₁' hfar
  refine ⟨hbd.1 (by rwa [Ne, reading_eq_zero_iff] at hne), fun h2 ↦ ?_⟩
  -- At `w`, the correction vanishes, so the second component of `s k` does not.
  rw [hu0 _ (D.chart_symm_notMem_image_ball_of_le_norm hk y hrz hzk), sub_zero] at h2
  simpa only [Prod.swap_prod_mk] using hbd.2 h2

omit [∀ x, Nonempty (P x)] in
/-- **`∂̄ < ∂` on the boundary sphere of the critical ball after the correction, where the second
component dominates.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere`, there is
`R > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point `y` with
`η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).2‖` where `∂` of the pencil quotient of the swapped pair vanishes, for
every `c : ℂ` and every `z` with `‖z‖ = r`, at `w = (D.chart k y).symm z`, with
`u = D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap)`:
* the pencil quotient `f` of the pair `(s¹, s⁰ - u)` satisfies `‖∂̄f w‖ < ‖∂f w‖`;
* if `s⁰ - u` does not vanish at `w`, the pencil quotient of the pair `(s⁰ - u, s¹)` satisfies the
  same strict inequality at `w`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere_swap :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ (c : ℂ) (z : StdSpace ι), ‖z‖ = r →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x))
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x))
            ((D.chart k y).symm z)‖ ∧
        ((s k ((D.chart k y).symm z)).1 -
            D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) ((D.chart k y).symm z) ≠
              0 →
          ‖J.dbarFunction (pencilQuotient k fun x ↦
              ((s k x).1 - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x,
                (s k x).2))
              ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun x ↦
              ((s k x).1 - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x,
                (s k x).2))
              ((D.chart k y).symm z)‖) := by
  simpa only [Prod.norm_swap, Prod.fst_swap, Prod.snd_swap] using
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere hg hJ hα hρ₀ hη hη' hs₁ hs₀
      ht₁.swap (D.isUniformlyTransverseQuotientDel_swap.2 ht) (s := fun k y ↦ (s k y).swap)

end RescaledUnitaryCharts

end SymplecticGeometry

end
