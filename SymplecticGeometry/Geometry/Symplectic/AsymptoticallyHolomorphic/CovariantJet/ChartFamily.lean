/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Dbar

/-!
# Asymptotic holomorphy does not depend on the rescaled charts

`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic` takes a family `D` of
rescaled unitary charts as a parameter. This file shows that two families `D` and `D'`, for the
same `σ`, `J` and connection form `α` but possibly other `k₀` and `ρ₀`, give the same notion, when
`M` carries the Riemannian metric `σ(·, J ·)`.

* `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.of_rescaledUnitaryCharts`: a sequence that
  is asymptotically holomorphic for `D` is so for `D'`, and
  `RescaledUnitaryCharts.isAsymptoticallyHolomorphic_iff` states the equivalence. For large `k`
  the sections are smooth (`IsAsymptoticallyHolomorphic.eventually_contMDiff`), so their
  readings in `D'` are smooth at the centres
  (`RescaledUnitaryCharts.contDiffAt_reading_zero_of_contMDiffAt`), and so are their `∂̄`
  readings. At each order `r`, the jet norms in `D'` are
  bounded by the rescaled norms of the iterated covariant derivatives `∇ʲ s` and `∇ʲ (∂̄ s)`,
  which do not mention a chart, and these are bounded by the jet norms in `D`
  (`CovariantJet/Basic.lean`, `CovariantJet/Dbar.lean`).

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.Manifold TauCeti.PrincipalBundle Bundle Metric CovariantDerivative Filter

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ k₀' : ℕ} {ρ₀ ρ₀' : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (D' : RescaledUnitaryCharts P σ J α ι k₀' ρ₀')

attribute [local instance] finrank_real_complex_fact'

/-- If `y ≤ B`, `x ≤ C₁ * S` and `S ≤ C₂ * y` with `0 ≤ S` and `0 ≤ y`, then `x` is at most
`max C₁ 0 * (max C₂ 0 * B)`. This is the chaining of two comparisons in the proof of
`IsAsymptoticallyHolomorphic.of_rescaledUnitaryCharts`. -/
private theorem le_max_mul_max_mul {x S y C₁ C₂ B : ℝ} (h₁ : x ≤ C₁ * S) (h₂ : S ≤ C₂ * y)
    (hS : 0 ≤ S) (hy : 0 ≤ y) (hyB : y ≤ B) : x ≤ max C₁ 0 * (max C₂ 0 * B) := by
  calc x ≤ C₁ * S := h₁
    _ ≤ max C₁ 0 * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    _ ≤ max C₁ 0 * (max C₂ 0 * y) := mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)) (le_max_right _ _)
    _ ≤ max C₁ 0 * (max C₂ 0 * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hyB (le_max_right _ _)) (le_max_right _ _)

variable {D} in
/-- **Asymptotic holomorphy does not depend on the charts.** On a boundaryless, Hausdorff
manifold with the metric `σ(·, J ·)` and a connection form `α`, let `D` and `D'` be rescaled
unitary charts for `σ`, `J` and `α`, with radii `ρ₀ > 0` and `ρ₀' > 0`. A sequence of sections
that is asymptotically holomorphic for `D` is asymptotically holomorphic for `D'`. -/
theorem IsAsymptoticallyHolomorphic.of_rescaledUnitaryCharts [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (hρ₀' : 0 < ρ₀')
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    D'.IsAsymptoticallyHolomorphic s := by
  -- For large `k`, the readings of `s k` in `D'` are smooth at the centres.
  have hsm : ∀ᶠ k in atTop, ∀ x : M, ContDiffAt ℝ ∞ (D'.reading k x (s k)) 0 ∧
      ContDiffAt ℝ ∞ (D'.dbarReading k x (s k)) 0 := by
    filter_upwards [hs.eventually_contMDiff D hρ₀, eventually_ge_atTop k₀',
      eventually_ne_atTop 0] with k hk hk' hk0 x
    have h := D'.contDiffAt_reading_zero_of_contMDiffAt hρ₀' hk' hk0 (hk x)
    exact ⟨h, D'.contDiffAt_dbarReading (D'.zero_mem_chart_target hk' x) h⟩
  refine (D'.isAsymptoticallyHolomorphic_def s).2 ⟨hsm, fun r ↦ ?_⟩
  rw [isAsymptoticallyHolomorphic_def] at hs
  obtain ⟨C, hC⟩ := hs.2 r
  obtain ⟨A₁, hA₁⟩ := D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm hg hα
    hρ₀ r
  obtain ⟨A₂, hA₂⟩ := D'.exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative hg hα
    hρ₀' r
  obtain ⟨B₁, hB₁⟩ :=
    D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm hg hα hρ₀ r
  obtain ⟨B₂, hB₂⟩ :=
    D'.exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart hg hα
      hρ₀' r
  refine ⟨max (max A₂ 0 * (max A₁ 0 * C)) (max B₂ 0 * (max B₁ 0 * C)), ?_⟩
  filter_upwards [hC, hs.1, hsm, hA₁, hA₂, hB₁, hB₂] with k hCk hsk hsk' hA₁ hA₂ hB₁ hB₂ x
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hr : ContDiffAt ℝ r (D.reading k x (s k)) 0 :=
    (hsk x).1.of_le (by exact_mod_cast le_top)
  have hr' : ContDiffAt ℝ r (D'.reading k x (s k)) 0 :=
    (hsk' x).1.of_le (by exact_mod_cast le_top)
  have hr1 : ContDiffAt ℝ (r + 1) (D.reading k x (s k)) 0 :=
    (hsk x).1.of_le (by exact_mod_cast le_top)
  have hr1' : ContDiffAt ℝ (r + 1) (D'.reading k x (s k)) 0 :=
    (hsk' x).1.of_le (by exact_mod_cast le_top)
  constructor
  · refine (le_max_mul_max_mul (hA₂ x (s k) hr') (hA₁ x (s k) hr)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (D.jetNorm_nonneg _ _ _ _)
      (hCk x).1).trans (le_max_left _ _)
  · refine (le_max_mul_max_mul (hB₂ x (s k) hr1') (hB₁ x (s k) hr1)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (D.dbarJetNorm_nonneg _ _ _ _)
      (hCk x).2).trans ?_
    calc max B₂ 0 * (max B₁ 0 * (C * (k : ℝ) ^ (-1 / 2 : ℝ)))
        = max B₂ 0 * (max B₁ 0 * C) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hk

/-- **Asymptotic holomorphy does not depend on the charts.** On a boundaryless, Hausdorff
manifold with the metric `σ(·, J ·)` and a connection form `α`, a sequence of sections is
asymptotically holomorphic for rescaled unitary charts `D` with radius `ρ₀ > 0` if and only if it
is for rescaled unitary charts `D'` with radius `ρ₀' > 0`, for the same `σ`, `J` and `α`. -/
theorem isAsymptoticallyHolomorphic_iff [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (hρ₀' : 0 < ρ₀')
    (s : ∀ k : ℕ, Π y, PowerBundle P k y) :
    D.IsAsymptoticallyHolomorphic s ↔ D'.IsAsymptoticallyHolomorphic s :=
  ⟨fun h ↦ h.of_rescaledUnitaryCharts D' hg hα hρ₀ hρ₀',
    fun h ↦ h.of_rescaledUnitaryCharts D hg hα hρ₀' hρ₀⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
