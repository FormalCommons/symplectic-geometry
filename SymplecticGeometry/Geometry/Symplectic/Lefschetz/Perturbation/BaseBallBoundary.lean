/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BallBoundary
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.RegularPoint

/-!
# `∂̄ < ∂` on the closed ball about a base point

In Donaldson's construction, both components of a uniformly transverse pair `s₀ k` are corrected
at each common zero `b`, with a radius `r`, by `D.basePointCorrection k b r`. On the open ball of
radius `r` in the chart at `b`, off its centre,
`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_baseBall`
shows that `∂` of the pencil quotient of the corrected pair dominates `∂̄`. This file adds the
boundary sphere `‖z‖ = r`, so that the inequality holds on the whole closed ball off its centre.

On the sphere the correction vanishes, and the corrected pair agrees with `s₀ k` off the image
of the open ball, so `∂` and `∂̄` of the two pencil quotients agree there
(`SymplecticGeometry.RescaledUnitaryCharts.dbarFunction_pencilQuotient_eq_of_le_norm` and
`SymplecticGeometry.RescaledUnitaryCharts.delFunction_pencilQuotient_eq_of_le_norm`). If `s₀` is
also uniformly transverse in the sense of `∂` of the pencil quotient, its critical set is at
rescaled distance at least some `c > 0` from the zeros of `s₀ k`
(`IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet`), while the points
of the sphere are at rescaled distance at most `√(3 / 2) * r` from `b`. For small `r` they are
then at distance at least `c / 2` from the critical set, where `∂` of the pencil quotient of
`s₀ k` dominates `∂̄`
(`IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction` and its
`_swap`). The component that dominates does not vanish, since `s₀ k` has no zero other
than `b` near `b` (`SymplecticGeometry.RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`).

## Main results

* `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedBaseBall`, in the
  namespace `SymplecticGeometry`: off a base point, on a small closed ball about it, the pencil
  quotient of the corrected pair, or of its swap, has `‖∂̄f‖ < ‖∂f‖`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

open Metric TauCeti Bundle
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- **`∂` dominates `∂̄` for the corrected pair on the closed ball about a base point.** Let `M`
be a compact, preconnected, Hausdorff and boundaryless manifold with a continuous metric
`σ(·, J ·)`, for `σ` compatible with `J`, let `α` be a connection form, and let `D` be rescaled
unitary charts with `ι = Fin 2` and `ρ₀ > 0`. Let the pair `s₀` have asymptotically holomorphic
components, be uniformly transverse with constant `η > 0`, and be uniformly transverse in the
sense of `∂` of the pencil quotient with constants `η` and `η' > 0`. Then there is `c > 0` such
that, for large `k`, at every zero `b` of `s₀ k`, for `0 < r ≤ c` and `z ≠ 0` in
`closedBall 0 r`, at `y = (D.chart k b).symm z` the pair `s` with both components corrected at
`b` with radius `r` satisfies `‖∂̄f y‖ < ‖∂f y‖`, for `f` the pencil quotient of `s` if
`‖s y‖ ≤ 2 * ‖(s y).1‖`, and for `f` that of the swapped pair `y ↦ (s y).swap` otherwise. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_closedBaseBall [T2Space M] [I.Boundaryless]
    [FiniteDimensional ℝ E] [CompactSpace M] [PreconnectedSpace M] [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η')
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (ht : D.IsUniformlyTransverseQuotientDel η η' s₀) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∀ r : ℝ, 0 < r → r ≤ c →
      ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) r, z ≠ 0 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
        s = (fun y ↦ ((s₀ k y).1 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
          (s₀ k y).2 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y)) →
        (‖s ((D.chart k b).symm z)‖ ≤ 2 * ‖(s ((D.chart k b).symm z)).1‖ →
          ‖J.dbarFunction (pencilQuotient k s) ((D.chart k b).symm z)‖ <
            ‖J.delFunction (pencilQuotient k s) ((D.chart k b).symm z)‖) ∧
        (2 * ‖(s ((D.chart k b).symm z)).1‖ < ‖s ((D.chart k b).symm z)‖ →
          ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) ((D.chart k b).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) ((D.chart k b).symm z)‖) := by
  obtain ⟨c₁, hc₁, hopen⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_baseBall hg hJ hα hρ₀ hη hs hs₁ hs₂
  obtain ⟨c₀, hc₀, hzero⟩ := D.eventually_eq_zero_iff_of_mem_ball hg hJ hα hρ₀ hs hs₁ hs₂
  obtain ⟨ρ₁, -, c', hc', hcrit⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet D hg hJ hα hρ₀
      hη hη' hs₁ hs₂ hs ht
  refine ⟨min (min c₁ (c₀ * η / 2)) (min 1 (c' / 4)), by positivity, ?_⟩
  filter_upwards [hopen, hzero, hcrit,
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction D hg hJ hα
      hρ₀ hη hη' hs₁ hs₂ hs ht (half_pos hc'),
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_swap D hg
      hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht (half_pos hc'),
    D.eventually_forall_rescaledDist_symm_le hg hρ₀ 2,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₂).1,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hopenk hzerok hcritk hreg hreg' hdist hs₁k hs₂k hk hρk b hb r hr0 hrc z hz hz0 s hsdef
  have hzr := mem_closedBall_zero_iff.1 hz
  rcases hzr.lt_or_eq with hzr | hzr
  · -- Inside the open ball, the open-ball statement applies.
    exact hopenk b hb r hr0 (hrc.trans ((min_le_left _ _).trans (min_le_left _ _))) z
      (mem_ball_zero_iff.2 hzr) hz0 s hsdef
  -- On the sphere `‖z‖ = r`, the corrected pair is `s₀ k` near `y`.
  subst hsdef
  set y := (D.chart k b).symm z
  have hr1 : r ≤ 1 := hrc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrc' : r ≤ c' / 4 := hrc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrη : r ≤ c₀ * η / 2 := hrc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrk : r < ρ₀ * √k := hr1.trans_lt hρk
  have hzk : ‖z‖ < ρ₀ * √k := hzr ▸ hrk
  set s : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
    ((s₀ k y).1 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
      (s₀ k y).2 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y)
  have hss : ∀ x ∉ (D.chart k b).symm '' ball 0 r, s x = s₀ k x := fun x hx ↦ by
    simp only [s, D.basePointCorrection_apply_eq_zero hr0 _ hx, add_zero]
  have hss' : ∀ x ∉ (D.chart k b).symm '' ball 0 r, (s x).swap = (s₀ k x).swap :=
    fun x hx ↦ by rw [hss x hx]
  have hsy : s y = s₀ k y :=
    hss _ (D.chart_symm_notMem_image_ball_of_le_norm hk b hzr.ge hzk)
  -- `y` is not a zero of `s₀ k`.
  have hne : s₀ k y ≠ 0 := by
    intro h0
    refine hz0 ((hzerok b hb (c₀ * η) le_rfl z (mem_ball_zero_iff.2 ?_)).2.1 ⟨?_, ?_⟩)
    · nlinarith [mul_pos hc₀ hη]
    · rw [reading_eq_zero_iff]
      exact congrArg Prod.fst h0
    · rw [reading_eq_zero_iff]
      exact congrArg Prod.snd h0
  -- `y` is at rescaled distance at least `c' / 2` from the critical set of `s₀ k`.
  have hfar : ∀ a ∈ pencilCriticalSet J k (s₀ k), c' / 2 ≤ rescaledDist I k a y := by
    intro a ha
    have h32 : √(3 / 2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hby := hdist b z (mem_ball_zero_iff.2 (by linarith))
    have hab := (hcritk.2.2 a ha).2 b hb
    have htri := rescaledDist_triangle (I := I) k a y b
    rw [rescaledDist_comm k y b] at htri
    nlinarith [norm_nonneg z]
  -- The readings of the components of `s₀ k` and of the corrections are `C¹` near `b`.
  have hzb : z ∈ ball (0 : StdSpace (Fin 2)) (ρ₀ * √k) := mem_ball_zero_iff.2 hzk
  have hu₁ : ∀ x, ContDiffAt ℝ 1 (D.reading k x (fun y ↦ (s₀ k y).1)) 0 :=
    fun x ↦ (hs₁k x).1.of_le (by simp)
  have hu₂ : ∀ x, ContDiffAt ℝ 1 (D.reading k x (fun y ↦ (s₀ k y).2)) 0 :=
    fun x ↦ (hs₂k x).1.of_le (by simp)
  have hd' (u : Π y, PowerBundle P k y) (hu : ∀ x, ContDiffAt ℝ 1 (D.reading k x u) 0) :
      DifferentiableAt ℝ (D.reading k b fun x ↦ u x + D.basePointCorrection k b r u x) z := by
    rw [← Pi.add_def, D.reading_add]
    exact ((D.contDiffAt_reading_of_forall_contDiffAt_zero hk b hzb hu).add
      (D.contDiffAt_reading_basePointCorrection_of_mem_ball hk b hr0 hrk hzk fun w hw ↦
        D.contDiffAt_reading_of_forall_contDiffAt_zero hk b (closedBall_subset_ball hrk hw)
          hu)).differentiableAt one_ne_zero
  have h₁ := (D.contDiffAt_reading_of_forall_contDiffAt_zero hk b hzb hu₁).differentiableAt
    one_ne_zero
  have h₂ := (D.contDiffAt_reading_of_forall_contDiffAt_zero hk b hzb hu₂).differentiableAt
    one_ne_zero
  have h₁' := hd' _ hu₁
  have h₂' := hd' _ hu₂
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · -- The first component dominates and does not vanish.
    rw [hsy] at hy
    have h₁ne : (s₀ k y).1 ≠ 0 := by
      intro h
      rw [h, norm_zero, mul_zero] at hy
      exact hne (norm_le_zero_iff.1 hy)
    have hR : D.reading k b (fun x ↦ (s₀ k x).1) z ≠ 0 := by
      rwa [Ne, reading_eq_zero_iff]
    rw [D.dbarFunction_pencilQuotient_eq_of_le_norm hk hss hzr.ge hzk h₁ h₂ h₁' h₂' hR,
      D.delFunction_pencilQuotient_eq_of_le_norm hk hss hzr.ge hzk h₁ h₂ h₁' h₂' hR]
    exact hreg y hfar h₁ne
  · -- The second component dominates and does not vanish.
    rw [hsy] at hy
    have h₂eq := Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le hy.le
    have h₂ne : (s₀ k y).2 ≠ 0 := norm_ne_zero_iff.1 (h₂eq ▸ norm_ne_zero_iff.2 hne)
    have hR : D.reading k b (fun x ↦ ((s₀ k x).swap).1) z ≠ 0 := by
      rwa [Ne, reading_eq_zero_iff]
    rw [D.dbarFunction_pencilQuotient_eq_of_le_norm hk hss' hzr.ge hzk h₂ h₁ h₂' h₁' hR,
      D.delFunction_pencilQuotient_eq_of_le_norm hk hss' hzr.ge hzk h₂ h₁ h₂' h₁' hR]
    exact hreg' y hfar h₂ne

end RescaledUnitaryCharts

end SymplecticGeometry

end
