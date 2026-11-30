/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BaseBallBoundary
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.ClosedCriticalBall
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.OffBalls
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedPair

/-!
# `∂̄ < ∂` for the summed pair off the base and critical points

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many disjoint chart balls of radius `r`: at zeros of `s₀ k` both components get their
base-point corrections, and at each point of the critical set `pencilCriticalSet J k (s₀ k)` one
component gets its critical-point correction, the second one where the first component carries
at least half of the norm, and the first one (through the swapped pair) otherwise. This file shows
that the summed pair `s = s₀ k + ∑ i ∈ S, t i` has `‖∂̄f y‖ < ‖∂f y‖` at every point `y` that is
neither a zero of `s₀ k` nor a critical point, for `f` the pencil quotient of `s` where
`‖s y‖ ≤ 2 * ‖(s y).1‖`, and of its swap elsewhere.

The proof reads the summed pair one ball at a time (`Perturbation/SummedPair.lean`):

* on the closed ball about a base point it is the pair corrected there, and
  `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedBaseBall` applies;
* on the closed ball about a critical point it is the pair corrected there, and
  `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall` or its
  `_swap` applies. The latter is stated for the swapped corrected pair, so where both components
  carry at least half of the norm, the estimate passes from one quotient to the other
  (`norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff`); the
  uncorrected component does not vanish on the ball
  (`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`);
* off all balls it is `s₀ k`, and `IsUniformlyTransverseQuotientDel.`
  `eventually_norm_dbarFunction_lt_norm_delFunction_of_notMem_image_closedBall` applies.

## Main results

* `IsUniformlyTransverseQuotientDel.norm_dbarFunction_lt_norm_delFunction_add_sum`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: the statement above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace IsUniformlyTransverseQuotientDel

/-- **`∂` dominates `∂̄` for the summed pair off the base and critical points.** Let `M` be
closed, Hausdorff, preconnected and boundaryless, with the metric `g(v, w) = σ(v, J w)` of a
compatible pair, `α` a connection form, and `D` rescaled unitary charts with `ι = Fin 2` and
`ρ₀ > 0`. Let the pair `s₀` have asymptotically holomorphic components, be uniformly transverse
with constant `η > 0`, and be uniformly transverse in the sense of `∂` of the pencil quotient with
constants `η` and `η' > 0`. There are `R > 0` and `c₀ > 0` such that for every `0 < r ≤ R`, for
`k` large, the following holds. Let `S` be a finite set of indices with centres `x i`, shifts
`c i` with `‖c i‖ ≤ c₀ * r ^ 2`, and pairs `t i`, such that each `i ∈ S` is

* a zero of `s₀ k`, with `t i` the base-point corrections of both components at `x i`, or
* a point of `pencilCriticalSet J k (s₀ k)` with `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖`, with
  `t i` subtracting from the second component its critical-point correction with shift `c i`, or
* a point of that set with `2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖`, with `t i` subtracting from the
  first component the critical-point correction of the swapped pair with shift `c i`,

all with radius `r`, such that every point of `pencilCriticalSet J k (s₀ k)` is some `x i`, and
such that the images under `(D.chart k (x i)).symm` of the closed balls of radius `r` are
pairwise disjoint. Then the summed pair `s = s₀ k + ∑ i ∈ S, t i` satisfies, at every `y` with
`s₀ k y ≠ 0` outside `pencilCriticalSet J k (s₀ k)`, `‖∂̄f y‖ < ‖∂f y‖` for `f` the pencil
quotient of `s` if `‖s y‖ ≤ 2 * ‖(s y).1‖`, and for `f` that of `y ↦ (s y).swap` otherwise. -/
theorem norm_dbarFunction_lt_norm_delFunction_add_sum
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) (ht : D.IsUniformlyTransverseQuotientDel η η' s₀)
    {κ : Type*} :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ i ∈ S,
        (s₀ k (x i) = 0 ∧ t i = fun y ↦
          (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
            D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ ∧
          t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ 2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖ ∧
          t i = fun y ↦
            (-D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y, 0))) →
      (∀ i ∈ S, ‖c i‖ ≤ c₀ * r ^ 2) →
      (∀ a ∈ pencilCriticalSet J k (s₀ k), ∃ i ∈ S, x i = a) →
      (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
      ∀ y, s₀ k y ≠ 0 → y ∉ pencilCriticalSet J k (s₀ k) →
        (‖(s₀ k + ∑ i ∈ S, t i) y‖ ≤ 2 * ‖((s₀ k + ∑ i ∈ S, t i) y).1‖ →
          ‖J.dbarFunction (pencilQuotient k (s₀ k + ∑ i ∈ S, t i)) y‖ <
            ‖J.delFunction (pencilQuotient k (s₀ k + ∑ i ∈ S, t i)) y‖) ∧
        (2 * ‖((s₀ k + ∑ i ∈ S, t i) y).1‖ < ‖(s₀ k + ∑ i ∈ S, t i) y‖ →
          ‖J.dbarFunction (pencilQuotient k fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).swap) y‖ <
            ‖J.delFunction (pencilQuotient k fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).swap) y‖) := by
  obtain ⟨cB, hcB, hbase⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_closedBaseBall hg hJ hα hρ₀ hη hη' hs hs₁ hs₂
      ht
  obtain ⟨R₁, hR₁, c₁, hc₁, hcrit₁⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall hg hJ hα hρ₀ hη hη' hs₁
      hs₂ hs ht
  obtain ⟨R₂, hR₂, c₂, hc₂, hcrit₂⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_swap hg hJ hα hρ₀ hη hη'
      hs₁ hs₂ hs ht
  obtain ⟨R₃, hR₃, hhalf⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ hη hs₂
  obtain ⟨_ρ₁, -, _c, -, hfin⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet D hg hJ hα hρ₀
      hη hη' hs₁ hs₂ hs ht
  refine ⟨min (min cB R₁) (min R₂ (R₃ / 2)), by positivity, min c₁ c₂, lt_min hc₁ hc₂,
    fun r hr hrR ↦ ?_⟩
  obtain ⟨⟨hrB, hr₁⟩, hr₂, hr₃⟩ : (r ≤ cB ∧ r ≤ R₁) ∧ r ≤ R₂ ∧ r ≤ R₃ / 2 := by
    simpa only [le_min_iff] using hrR
  filter_upwards [hbase, hcrit₁ r hr hr₁, hcrit₂ r hr hr₂, hhalf, hfin,
    eventually_norm_dbarFunction_lt_norm_delFunction_of_notMem_image_closedBall D hg hJ hα hρ₀ hη
      hη' hs₁ hs₂ hs ht hr,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt r hρ₀]
    with k hbasek hcrit₁k hcrit₂k hhalfk hfink hoffk hk hrk S x c t hS hc hcover hd y hy hyC
  set s := s₀ k + ∑ i ∈ S, t i
  -- Each `t i` vanishes off the image of the open ball of radius `r`.
  have htv : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0 := by
    intro i hi y hy
    rcases hS i hi with ⟨-, hti⟩ | ⟨-, -, hti⟩ | ⟨-, -, hti⟩ <;> rw [hti]
    · simp only [D.basePointCorrection_apply_eq_zero hr _ hy, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
  by_cases hball : ∃ i ∈ S, y ∈ (D.chart k (x i)).symm '' closedBall 0 r
  swap
  · -- Off every ball the summed pair is `s₀ k` near `y`.
    simp only [not_exists, not_and] at hball
    have hsy : s y = s₀ k y :=
      (D.eventually_add_sum_apply_eq_self (s₀ k) hk hrk htv hball).self_of_nhds
    rw [hsy, D.norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_forall_notMem (s₀ k) hk hrk
      htv hball, D.norm_dbarFunction_lt_norm_delFunction_add_sum_swap_iff_of_forall_notMem (s₀ k)
      hk hrk htv hball]
    refine hoffk y hy fun a ha hya ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hcover a ha
    exact hball i hi hya
  -- On the ball of `i`, the summed pair is `s₀ k + t i` near `y`.
  obtain ⟨i, hi, hyi⟩ := hball
  have hsy : s y = (s₀ k + t i) y :=
    (D.eventually_add_sum_apply_eq_of_mem (s₀ k) hk hrk htv hd hi hyi).self_of_nhds
  rw [hsy, D.norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_mem (s₀ k) hk hrk htv hd hi hyi,
    D.norm_dbarFunction_lt_norm_delFunction_add_sum_swap_iff_of_mem (s₀ k) hk hrk htv hd hi hyi]
  obtain ⟨z, hz, rfl⟩ := hyi
  -- The centre `x i` is a zero of `s₀ k` or a critical point, so `z ≠ 0`.
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [D.chart_symm_zero hk] at hy hyC
    rcases hS i hi with ⟨h0, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
    · exact hy h0
    · exact hyC hx
    · exact hyC hx
  have hc₁ : ‖c i‖ ≤ c₁ * r ^ 2 := (hc i hi).trans (by gcongr; exact min_le_left _ _)
  have hc₂ : ‖c i‖ ≤ c₂ * r ^ 2 := (hc i hi).trans (by gcongr; exact min_le_right _ _)
  rcases hS i hi with ⟨h0, hti⟩ | ⟨hx, hx₁, hti⟩ | ⟨hx, hx₂, hti⟩
  · -- A base ball.
    exact hbasek (x i) h0 r hr hrB z hz hz0 (s₀ k + t i)
      (by funext y; rw [hti, Pi.add_apply, Prod.add_def])
  · -- A critical ball where the first component carries half of the norm.
    have hdel : J.delFunction (pencilQuotient k (s₀ k)) (x i) = 0 := by
      rcases mem_pencilCriticalSet_iff.1 hx with ⟨-, -, h⟩ | ⟨h₂, -, h⟩
      · exact h
      · exact (delFunction_pencilQuotient_swap_eq_zero_iff
          (Prod.fst_ne_zero_of_norm_le_two_mul_norm_fst hx₁ h₂) h₂).1 h
    exact hcrit₁k (x i) ((hfink.2.2 _ hx).1) hx₁ hdel (c i) hc₁ z hz hz0 (s₀ k + t i)
      (by funext y; rw [hti, Pi.add_apply, Prod.add_def, add_zero, ← sub_eq_add_neg])
  · -- A critical ball where the second component carries more than half of the norm; the
    -- estimates are those of the swapped corrected pair.
    have hn₂ := Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le hx₂.le
    have hx₂' : ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).2‖ := by
      rw [← hn₂]; linarith [norm_nonneg (s₀ k (x i))]
    have hdel : J.delFunction (pencilQuotient k fun y ↦ (s₀ k y).swap) (x i) = 0 := by
      rcases mem_pencilCriticalSet_iff.1 hx with ⟨-, h, -⟩ | ⟨-, -, h⟩
      · exact absurd h (not_le.2 hx₂)
      · exact h
    have hpair : (fun y ↦ ((s₀ k + t i) y).swap) = fun y ↦ ((s₀ k y).2,
        (s₀ k y).1 - D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y) := by
      funext y
      rw [hti, Pi.add_apply, Prod.add_def, add_zero, ← sub_eq_add_neg, Prod.swap_prod_mk]
    obtain ⟨hA, hB⟩ := hcrit₂k (x i) ((hfink.2.2 _ hx).1) hx₂' hdel (c i) hc₂ z hz hz0 _ hpair
    simp only [Prod.norm_swap, Prod.fst_swap, Prod.swap_swap] at hA hB
    -- The second component is not corrected, and does not vanish on the ball.
    have h₂ne : ((s₀ k + t i) ((D.chart k (x i)).symm z)).2 ≠ 0 := by
      have hη₂ : η ≤ ‖(s₀ k (x i)).2‖ := hn₂ ▸ (hfink.2.2 _ hx).1
      have hR := hhalfk (x i) hη₂ z (mem_ball_zero_iff.2 (by
        linarith [mem_closedBall_zero_iff.1 hz]))
      have hR0 : D.reading k (x i) (fun y ↦ (s₀ k y).2) z ≠ 0 :=
        norm_ne_zero_iff.1 (by linarith)
      rw [Ne, reading_eq_zero_iff] at hR0
      rwa [hti, Pi.add_apply, Prod.snd_add, add_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ hA ?_⟩
    swap
    · rw [← Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le h.le]
      linarith [norm_nonneg ((s₀ k + t i) ((D.chart k (x i)).symm z))]
    rcases lt_or_ge (2 * ‖((s₀ k + t i) ((D.chart k (x i)).symm z)).2‖)
      ‖(s₀ k + t i) ((D.chart k (x i)).symm z)‖ with h' | h'
    · exact hB h'
    · exact (norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff
        (Prod.fst_ne_zero_of_norm_le_two_mul_norm_fst h h₂ne) h₂ne).1 (hA h')

end IsUniformlyTransverseQuotientDel

end RescaledUnitaryCharts

end SymplecticGeometry

end
