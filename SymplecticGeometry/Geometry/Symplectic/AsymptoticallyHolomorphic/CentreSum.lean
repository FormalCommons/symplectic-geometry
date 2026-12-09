/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import SymplecticGeometry.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Sums of sections over a set of centres

Let `D` be rescaled unitary charts for a principal `Circle`-bundle `P`, and let `F k x w` be a
family of sections of the powers `PowerBundle P k`, indexed by a centre `x` and coefficients
`w`. This file proves facts about the sums `∑ x ∈ S, F k x (w x)` over finite sets `S` of
centres that use nothing of `F` but its smoothness and its bounds at each centre. The peak
sections of `PeakSection.lean` and the quadratic peak sections of `QuadraticPeakSection.lean`
are such families.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.eventually_contDiffAt_reading_and_dbarReading_sum`:
  if the readings and `∂̄` readings of the members of the family are smooth at `0` for large
  `k`, so are those of their finite sums.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_le_of_forall_jetNorm_le`: for any
  family `F k x w` of sections, indexed by centres `x` and coefficients `w` in a seminormed
  group, with smooth readings and with Gaussian bounds at each centre, linear in `‖w‖`: `r`-jet
  norm at `y` at most `C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` for `d` the rescaled distance
  from `x` to `y`, and the same for `∂̄` with a factor `k ^ (-1 / 2)`; and whose jet norms at `y`
  are `0` when `y` is at infinite rescaled extended distance `rescaledEDist I k x y` from `x`.
  Then a sum `∑ x ∈ S, F k x (w x)` over a finite set `S` of centres that has at most
  `C₀ * (1 + ρ) ^ m` points at rescaled extended distance at most `ρ` from `y`, with
  `‖w x‖ ≤ δ`, has jet norm at most `C * δ` at `y`, its `∂̄` at most `C * δ * k ^ (-1 / 2)`, and
  the part over the centres at rescaled extended distance at least `R` has jet norm at most
  `C * δ * exp (-c * R ^ 2)`. The proof bounds the jet norms of the sum over any finite set by
  the sum of the bounds at the centres at finite distance from `y`
  (`RescaledUnitaryCharts.exists_jetNorm_sum_le_mul_sum_filter_of_forall_jetNorm_le` and its
  `∂̄` version, for any relation `p k x y` off which the jet norms vanish), since the others add
  nothing, and bounds these Gaussian sums with
  `SymplecticGeometry.exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist`. The two
  bounds on jet norms need neither the `∂̄` bound nor smooth `∂̄` readings, and
  `RescaledUnitaryCharts.exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le`
  states them under the jet bound alone.
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_le_of_subset_of_forall_jetNorm_le`
  gives, with coefficients of norm at most `1`, one bound for the sums over all subsets of a set
  with that counting bound around every point.
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_le_mul_sum_of_forall_jetNorm_le`
  and its `∂̄` version, the case of the relation that always holds, bound the jet norms of a sum by
  the sum of the bounds at all its centres.
* `SymplecticGeometry.RescaledUnitaryCharts.isAsymptoticallyHolomorphic_sum_of_forall_jetNorm_le`:
  if the family has these bounds at every order `r`, then the sums over sets `S k` with that
  counting bound around every point, with coefficients of norm at most `δ`, form an
  asymptotically holomorphic sequence.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le`: for
  such a family with the jet bound alone and a set `T` with that counting bound whose distinct
  points are at rescaled extended distance at least `R`, near a centre `x ∈ T` the sum over the
  other centres of `T` has jet norm `O(δ * exp (-c * R ^ 2))`. By `rescaledEDist_triangle`, the
  other centres are at rescaled extended distance at least `R - a` from a point within `a ≥ 0` of
  `x`, so this is the tail bound above together with `Real.exp_neg_mul_max_sub_sq_le`.
* `RescaledUnitaryCharts.exists_jetNorm_sum_le_of_forall_jetNorm_le_of_rescaledDist`
  and `RescaledUnitaryCharts.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le_of_rescaledDist`:
  the same bounds with the counting bounds, tails, separations and nearness conditions in the
  real distance `rescaledDist`, again on any manifold. The first three give their extended forms
  (`SymplecticGeometry.card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le`,
  `SymplecticGeometry.ofReal_le_rescaledEDist_of_le`). A nearness condition does not when `y` is
  at infinite distance from `x`; then for `R > 0` the other centres of `T`, at finite distance
  from `x`, are at infinite distance from `y` and add nothing, and for `R = 0` the uniform bound
  on the sums applies.

None of these needs `M` to be connected: points of two components are at rescaled extended
distance `∞`, and outside the forms ending in `_of_rescaledDist` the counting bounds,
separations and nearness conditions are stated with `rescaledEDist`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Lemmas 1–2 and the proof of Proposition 2.
-/

public section

open scoped Manifold ContDiff
open TauCeti Metric Bundle

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-! ### Smoothness of the readings of sums -/

/-- **Smoothness of the readings of sums of a family.** Let `F k x w` be sections of
`PowerBundle P k`, indexed by centres `x` and coefficients `w` in any type `V`, whose readings and
`∂̄` readings in every chart are smooth at `0` for large `k`. Then for large `k`, at every point
`y`, the reading and the `∂̄` reading in the chart at `y` of every finite sum
`∑ x ∈ S, F k x (w x)` are smooth at `0`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_sum {V : Type*}
    {F : ∀ k : ℕ, M → V → Π y, PowerBundle P k y}
    (hF : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (S : Finset M) (w : M → V) (y : M),
      ContDiffAt ℝ ∞ (D.reading k y (∑ x ∈ S, F k x (w x))) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (∑ x ∈ S, F k x (w x))) 0 :=
  hF.mono fun _ h _ w y ↦ D.contDiffAt_reading_and_dbarReading_sum fun x _ ↦ h x y (w x)

/-! ### Sums of families with Gaussian bounds at each centre

The bounds below hold for any family `F k x w` of sections of `PowerBundle P k`, indexed by a
centre `x` and coefficients `w` in a seminormed group `V`, whose jet norms and `∂̄` jet norms
have Gaussian bounds in the rescaled distance to the centre, linear in `‖w‖`, and whose readings
are smooth at the centres of the charts. The affine combinations of peak sections
(`PeakSection.lean`) are one such family. -/

section Family

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [SeminormedAddCommGroup V] {F : ∀ k : ℕ, M → V → Π y, PowerBundle P k y}

/-- **Jet norms of sums of a family with Gaussian bounds, over the centres where it can be
nonzero.** Let `p k x y` be a decidable relation, and let `F k x w` be sections whose readings
are smooth at `0` in every chart for large `k`, whose `r`-jet norm at `y` is at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with `d = rescaledDist I k x y`, and is
`0` for large `k` unless `p k x y`. Then there are `C' ≥ 0`, `N'` and `c' > 0` such that for large
`k`, every point `y`, every finite set `S` of centres and all coefficients `w` with `‖w x‖ ≤ δ` on
`S`, the `r`-jet norm at `y` of `∑ x ∈ S, F k x (w x)` is at most `C' * δ` times the sum of
`(1 + d) ^ N' * exp (-c' * d ^ 2)` over the centres `x ∈ S` with `p k x y`. -/
theorem exists_jetNorm_sum_le_mul_sum_filter_of_forall_jetNorm_le {r : ℕ}
    (p : ℕ → M → M → Prop) [∀ k x y, Decidable (p k x y)]
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), ¬ p k x y →
      D.jetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0) :
    ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M) (δ : ℝ)
      (w : M → V), (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, F k x (w x)) y ≤
          C * δ * ∑ x ∈ S with p k x y, (1 + rescaledDist I k x y) ^ N *
            Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := hF
  refine ⟨max C 0, le_max_right _ _, N, c, hc, ?_⟩
  filter_upwards [h, hF₀, hs] with k h h₀ hs y S δ w hw
  refine (D.jetNorm_sum_le_of_contDiffAt_infty fun x _ ↦ hs x y (w x)).trans ?_
  -- The centres where `p` fails add nothing.
  rw [← Finset.sum_filter_of_ne fun x _ hx ↦ not_not.1 (mt (h₀ x y (w x)) hx), Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ (h x y (w x)).trans ?_
  have := rescaledDist_nonneg I k x y
  rw [mul_assoc _ ((1 + _) ^ _)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hw x (Finset.mem_filter.1 hx).1) (le_max_right _ _))

/-- **`∂̄` jet norms of sums of a family with Gaussian bounds, over the centres where it can be
nonzero.** Let `p k x y` be a decidable relation, and let `F k x w` be sections whose readings and
`∂̄` readings are smooth at `0` in every chart for large `k`, and whose `∂̄` has `r`-jet norm at
`y` at most `C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with
`d = rescaledDist I k x y`, and `0` for large `k` unless `p k x y`. Then there are `C' ≥ 0`, `N'`
and `c' > 0` such that for large `k`, every point `y`, every finite set `S` of centres and all
coefficients `w` with `‖w x‖ ≤ δ` on `S`, the `r`-jet norm at `y` of the `∂̄` of
`∑ x ∈ S, F k x (w x)` is at most `C' * δ * k ^ (-1 / 2)` times the sum of
`(1 + d) ^ N' * exp (-c' * d ^ 2)` over the centres `x ∈ S` with `p k x y`. -/
theorem exists_dbarJetNorm_sum_le_mul_sum_filter_of_forall_dbarJetNorm_le {r : ℕ}
    (p : ℕ → M → M → Prop) [∀ k x y, Decidable (p k x y)]
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), ¬ p k x y →
      D.dbarJetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) :
    ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M) (δ : ℝ)
      (w : M → V), (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.dbarJetNorm k r (∑ x ∈ S, F k x (w x)) y ≤
          C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) * ∑ x ∈ S with p k x y,
            (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := hF
  refine ⟨max C 0, le_max_right _ _, N, c, hc, ?_⟩
  filter_upwards [h, hF₀, hs] with k h h₀ hs y S δ w hw
  refine (D.dbarJetNorm_sum_le_of_contDiffAt_infty fun x _ ↦ hs x y (w x)).trans ?_
  -- The centres where `p` fails add nothing.
  rw [← Finset.sum_filter_of_ne fun x _ hx ↦ not_not.1 (mt (h₀ x y (w x)) hx), Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ (h x y (w x)).trans ?_
  have := rescaledDist_nonneg I k x y
  rw [mul_assoc _ ((1 + _) ^ _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hw x (Finset.mem_filter.1 hx).1) (le_max_right _ _))

/-- **Jet norms of sums of a family with Gaussian bounds.** Let `F k x w` be sections whose
readings are smooth at `0` in every chart for large `k`, and whose `r`-jet norm at `y` is at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with `d = rescaledDist I k x y`. Then
there are `C' ≥ 0`, `N'` and `c' > 0` such that for large `k`, every point `y`, every finite set
`S` of centres and all coefficients `w` with `‖w x‖ ≤ δ` on `S`, the `r`-jet norm at `y` of
`∑ x ∈ S, F k x (w x)` is at most `C' * δ` times the sum over `S` of
`(1 + d) ^ N' * exp (-c' * d ^ 2)`. -/
theorem exists_jetNorm_sum_le_mul_sum_of_forall_jetNorm_le {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0) :
    ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M) (δ : ℝ)
      (w : M → V), (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, F k x (w x)) y ≤
          C * δ * ∑ x ∈ S, (1 + rescaledDist I k x y) ^ N *
            Real.exp (-c * rescaledDist I k x y ^ 2) := by
  simpa only [Finset.filter_true] using
    D.exists_jetNorm_sum_le_mul_sum_filter_of_forall_jetNorm_le (fun _ _ _ ↦ True) hF
      (Filter.Eventually.of_forall fun _ _ _ _ h ↦ absurd trivial h) hs

/-- **`∂̄` jet norms of sums of a family with Gaussian bounds.** Let `F k x w` be sections whose
readings and `∂̄` readings are smooth at `0` in every chart for large `k`, and whose `∂̄` has
`r`-jet norm at `y` at most `C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)` for large
`k`, with `d = rescaledDist I k x y`. Then there are `C' ≥ 0`, `N'` and `c' > 0` such that for
large `k`, every point `y`, every finite set `S` of centres and all coefficients `w` with
`‖w x‖ ≤ δ` on `S`, the `r`-jet norm at `y` of the `∂̄` of `∑ x ∈ S, F k x (w x)` is at most
`C' * δ * k ^ (-1 / 2)` times the sum over `S` of `(1 + d) ^ N' * exp (-c' * d ^ 2)`. -/
theorem exists_dbarJetNorm_sum_le_mul_sum_of_forall_dbarJetNorm_le {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) :
    ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M) (δ : ℝ)
      (w : M → V), (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.dbarJetNorm k r (∑ x ∈ S, F k x (w x)) y ≤
          C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) * ∑ x ∈ S, (1 + rescaledDist I k x y) ^ N *
            Real.exp (-c * rescaledDist I k x y ^ 2) := by
  simpa only [Finset.filter_true] using
    D.exists_dbarJetNorm_sum_le_mul_sum_filter_of_forall_dbarJetNorm_le (fun _ _ _ ↦ True) hF
      (Filter.Eventually.of_forall fun _ _ _ _ h ↦ absurd trivial h) hs

/-- **Jet norms of sums of a family with Gaussian bounds over a set of polynomial counting.** Let
`F k x w` be sections whose readings are smooth at `0` in every chart for large `k`, whose `r`-jet
norm at `y` is at most `C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with
`d = rescaledDist I k x y`, and is `0` for large `k` when `y` is at infinite rescaled extended
distance from `x`. Then for every counting constant `C₀` and exponent `m` there are `C'` and
`c' > 0` such that for large `k` the following holds. Let `y` be a point and `S` a finite set of
centres such that for every `ρ ≥ 0` at most `C₀ * (1 + ρ) ^ m` of them lie at rescaled extended
distance at most `ρ` from `y`, and let `w x` be coefficients of norm at most `δ` on `S`. Then the
`r`-jet norm at `y` of `∑ x ∈ S, F k x (w x)` is at most `C' * δ`, and for every `R ≥ 0` that of
the part of the sum over the centres at rescaled extended distance at least `R` from `y` is at
most `C' * δ * exp (-c' * R ^ 2)`. The manifold need not be connected. -/
theorem exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      ∀ (δ : ℝ) (w : M → V), 0 ≤ δ → (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, F k x (w x)) y ≤ C * δ ∧
        ∀ R : ℝ, 0 ≤ R →
          D.jetNorm k r (∑ x ∈ S with ENNReal.ofReal R ≤ rescaledEDist I k x y, F k x (w x)) y ≤
            C * δ * Real.exp (-c * R ^ 2) := by
  obtain ⟨C₁, hC₁, N₁, c₁, hc₁, h₁⟩ :=
    D.exists_jetNorm_sum_le_mul_sum_filter_of_forall_jetNorm_le
      (fun k x y ↦ rescaledEDist I k x y ≠ ⊤) hF
      (hF₀.mono fun _ h x y w hxy ↦ h x y w (not_not.1 hxy)) hs
  obtain ⟨K₁, hK₁⟩ :=
    exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist (M := M) I C₀ m N₁ hc₁
  refine ⟨C₁ * K₁, c₁ / 2, half_pos hc₁, ?_⟩
  filter_upwards [h₁] with k h₁ y S hS δ w hδ hw
  obtain ⟨e₁, e₃⟩ := hK₁ k y S hS
  refine ⟨?_, fun R hR ↦ ?_⟩
  · calc _ ≤ C₁ * δ * K₁ := (h₁ y S δ w hw).trans (by gcongr)
      _ = C₁ * K₁ * δ := by ring
  · have e₃ := e₃ R hR
    rw [← Finset.filter_filter] at e₃
    calc _ ≤ C₁ * δ * (K₁ * Real.exp (-(c₁ / 2) * R ^ 2)) :=
          (h₁ y _ δ w fun x hx ↦ hw x (Finset.mem_filter.1 hx).1).trans (by gcongr)
      _ = C₁ * K₁ * δ * Real.exp (-(c₁ / 2) * R ^ 2) := by ring

/-- **Sums of a family with Gaussian bounds over a set of polynomial counting.** Let `F k x w` be
sections whose readings and `∂̄` readings are smooth at `0` in every chart for large `k`, and
whose `r`-jet norm and `∂̄` `r`-jet norm at `y` are at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` and
`C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with
`d = rescaledDist I k x y`, and are `0` for large `k` when `y` is at infinite rescaled extended
distance from `x`. Then for every counting constant `C₀` and exponent `m` there are `C'` and
`c' > 0` such that for large `k` the following holds. Let `y` be a point and `S` a finite set of
centres such that for every `ρ ≥ 0` at most `C₀ * (1 + ρ) ^ m` of them lie at rescaled extended
distance at most `ρ` from `y`, and let `w x` be coefficients of norm at most `δ` on `S`. Then for
`t = ∑ x ∈ S, F k x (w x)`:
* the `r`-jet norm of `t` at `y` is at most `C' * δ`;
* the `r`-jet norm of `∂̄ t` at `y` is at most `C' * δ * k ^ (-1 / 2)`;
* for every `R ≥ 0`, the `r`-jet norm at `y` of the part of the sum over the centres at rescaled
  extended distance at least `R` from `y` is at most `C' * δ * exp (-c' * R ^ 2)`.

The manifold need not be connected. -/
theorem exists_jetNorm_sum_le_of_forall_jetNorm_le {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hFd : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hFd₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.dbarJetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      ∀ (δ : ℝ) (w : M → V), 0 ≤ δ → (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, F k x (w x)) y ≤ C * δ ∧
        D.dbarJetNorm k r (∑ x ∈ S, F k x (w x)) y ≤ C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ∀ R : ℝ, 0 ≤ R →
          D.jetNorm k r (∑ x ∈ S with ENNReal.ofReal R ≤ rescaledEDist I k x y, F k x (w x)) y ≤
            C * δ * Real.exp (-c * R ^ 2) := by
  obtain ⟨C₁, c, hc, h₁⟩ := D.exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le hF hF₀
    (hs.mono fun _ h x y w ↦ (h x y w).1) C₀ m
  obtain ⟨C₂, hC₂, N₂, c₂, hc₂, h₂⟩ :=
    D.exists_dbarJetNorm_sum_le_mul_sum_filter_of_forall_dbarJetNorm_le
      (fun k x y ↦ rescaledEDist I k x y ≠ ⊤) hFd
      (hFd₀.mono fun _ h x y w hxy ↦ h x y w (not_not.1 hxy)) hs
  obtain ⟨K₂, hK₂⟩ :=
    exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist (M := M) I C₀ m N₂ hc₂
  refine ⟨max C₁ (C₂ * K₂), c, hc, ?_⟩
  filter_upwards [h₁, h₂] with k h₁ h₂ y S hS δ w hδ hw
  obtain ⟨e₁, e₃⟩ := h₁ y S hS δ w hδ hw
  refine ⟨e₁.trans (by gcongr; exact le_max_left _ _), ?_,
    fun R hR ↦ (e₃ R hR).trans (by gcongr; exact le_max_left _ _)⟩
  calc _ ≤ C₂ * δ * (k : ℝ) ^ (-1 / 2 : ℝ) * K₂ :=
        (h₂ y S δ w hw).trans (by gcongr; exact (hK₂ k y S hS).1)
    _ = C₂ * K₂ * δ * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Sums of a family with Gaussian bounds over a set of polynomial counting, in the real
distance.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_le_of_forall_jetNorm_le`, for every
counting constant `C₀` and exponent `m` there are `C'` and `c' > 0` such that for large `k` the
following holds. Let `y` be a point and `S` a finite set of centres such that for every `ρ ≥ 0`
at most `C₀ * (1 + ρ) ^ m` of them lie at rescaled distance at most `ρ` from `y`, and let `w x`
be coefficients of norm at most `δ` on `S`. Then for `t = ∑ x ∈ S, F k x (w x)`:
* the `r`-jet norm of `t` at `y` is at most `C' * δ`;
* the `r`-jet norm of `∂̄ t` at `y` is at most `C' * δ * k ^ (-1 / 2)`;
* for every `R ≥ 0`, the `r`-jet norm at `y` of the part of the sum over the centres at rescaled
  distance at least `R` from `y` is at most `C' * δ * exp (-c' * R ^ 2)`.

The manifold need not be connected. -/
theorem exists_jetNorm_sum_le_of_forall_jetNorm_le_of_rescaledDist {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hFd : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hFd₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.dbarJetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ → ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
        C₀ * (1 + ρ) ^ m) →
      ∀ (δ : ℝ) (w : M → V), 0 ≤ δ → (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, F k x (w x)) y ≤ C * δ ∧
        D.dbarJetNorm k r (∑ x ∈ S, F k x (w x)) y ≤ C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ∀ R : ℝ, 0 ≤ R →
          D.jetNorm k r (∑ x ∈ S with R ≤ rescaledDist I k x y, F k x (w x)) y ≤
            C * δ * Real.exp (-c * R ^ 2) := by
  obtain ⟨C, c, hc, h⟩ := D.exists_jetNorm_sum_le_of_forall_jetNorm_le hF hFd hF₀ hFd₀ hs C₀ m
  refine ⟨C, c, hc, h.mono fun k h y S hS δ w hδ hw ↦ ?_⟩
  obtain ⟨e₁, e₂, -⟩ :=
    h y S (card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le hS) δ w hδ hw
  refine ⟨e₁, e₂, fun R hR ↦ ?_⟩
  -- The centres at rescaled distance at least `R` all lie in their own extended tail.
  have e₃ := (h y (S.filter fun x ↦ R ≤ rescaledDist I k x y)
    (card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le
      (card_filter_rescaledDist_le_of_subset (Finset.filter_subset _ S) hS)) δ w hδ
    fun x hx ↦ hw x (Finset.mem_of_mem_filter x hx)).2.2 R hR
  rwa [filter_ofReal_le_rescaledEDist_eq_self fun x hx ↦ (Finset.mem_filter.1 hx).2] at e₃

/-- **Uniform jet bounds for sums of a family with Gaussian bounds over subsets.** Under the
hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_le_of_forall_jetNorm_le`, for every
counting constant `C₀` and exponent `m` there is `B` such that for large `k` the following holds.
Let `S` be a finite set of centres such that, for every point `y` and every `ρ ≥ 0`, at most
`C₀ * (1 + ρ) ^ m` of them lie at rescaled extended distance at most `ρ` from `y`. Then for every
`U ⊆ S`, all coefficients `w x` of norm at most `1` on `U` and every point `y`, the sum
`t = ∑ x ∈ U, F k x (w x)` has `r`-jet norm at most `B` at `y`, and `∂̄ t` has `r`-jet norm at
most `B * k ^ (-1 / 2)` at `y`. -/
theorem exists_jetNorm_sum_le_of_subset_of_forall_jetNorm_le {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hFd : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hFd₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.dbarJetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ S : Finset M,
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      ∀ U ⊆ S, ∀ w : M → V, (∀ x ∈ U, ‖w x‖ ≤ 1) → ∀ y : M,
        D.jetNorm k r (∑ x ∈ U, F k x (w x)) y ≤ B ∧
          D.dbarJetNorm k r (∑ x ∈ U, F k x (w x)) y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨B, c, -, h⟩ := D.exists_jetNorm_sum_le_of_forall_jetNorm_le hF hFd hF₀ hFd₀ hs C₀ m
  refine ⟨B, ?_⟩
  filter_upwards [h] with k h S hS U hU w hw y
  obtain ⟨e₁, e₂, -⟩ := h y U (fun ρ hρ ↦ le_trans
    (mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hU)) (hS y ρ hρ))
    1 w zero_le_one hw
  rw [mul_one] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- **Sums of a family with Gaussian bounds are asymptotically holomorphic.** Let `F k x w` be
sections whose readings and `∂̄` readings are smooth at `0` in every chart for large `k`, and such
that for every order `r` their `r`-jet norm and `∂̄` `r`-jet norm at `y` are at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` and
`C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with
`d = rescaledDist I k x y` and constants that depend on `r`, and are `0` for large `k` when `y`
is at infinite rescaled extended distance from `x`. Let `S k` be finite sets of centres with at
most `C₀ * (1 + ρ) ^ m` points at rescaled extended distance at most `ρ` from any point, and
`w k x` coefficients of norm at most `δ` on `S k`, both for large `k`. Then the sequence of
sections `∑ x ∈ S k, F k x (w k x)` is asymptotically holomorphic. The manifold need not be
connected. -/
theorem isAsymptoticallyHolomorphic_sum_of_forall_jetNorm_le
    (hF : ∀ r : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hFd : ∀ r : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.dbarJetNorm k r (F k x w) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ r : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      rescaledEDist I k x y = ⊤ → D.jetNorm k r (F k x w) y = 0)
    (hFd₀ : ∀ r : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      rescaledEDist I k x y = ⊤ → D.dbarJetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (F k x w)) 0) {C₀ δ : ℝ} {m : ℕ}
    (S : ℕ → Finset M) (w : ℕ → M → V) (hδ : 0 ≤ δ)
    (hS : ∀ᶠ k in Filter.atTop, ∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
      (((S k).filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
        C₀ * (1 + ρ) ^ m)
    (hw : ∀ᶠ k in Filter.atTop, ∀ x ∈ S k, ‖w k x‖ ≤ δ) :
    D.IsAsymptoticallyHolomorphic fun k ↦ ∑ x ∈ S k, F k x (w k x) := by
  refine (D.isAsymptoticallyHolomorphic_def _).2
    ⟨(D.eventually_contDiffAt_reading_and_dbarReading_sum hs).mono
      fun k h x ↦ h (S k) (w k) x, fun r ↦ ?_⟩
  obtain ⟨C, _, -, hsum⟩ :=
    D.exists_jetNorm_sum_le_of_forall_jetNorm_le (hF r) (hFd r) (hF₀ r) (hFd₀ r) hs C₀ m
  refine ⟨C * δ, ?_⟩
  filter_upwards [hsum, hS, hw] with k hk hSk hwk x
  obtain ⟨h1, h2, -⟩ := hk x (S k) (hSk x) δ (w k) hδ hwk
  exact ⟨h1, h2⟩

/-- **A family with Gaussian bounds at the other centres of a separated set.** Let `F k x w` be
sections whose readings are smooth at `0` in every chart for large `k`, whose `r`-jet norm at `y`
is at most `C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)` for large `k`, with
`d = rescaledDist I k x y`, and is `0` for large `k` when `y` is at infinite rescaled extended
distance from `x`. For every counting constant `C₀`, exponent `m` and radius `a` there are `C'`
and `c' > 0` such that for all large `k`: let `T` be a finite set of centres with at most
`C₀ * (1 + ρ) ^ m` points at rescaled extended distance at most `ρ` from any point, for every
`ρ ≥ 0`, whose distinct points are at rescaled extended distance at least `R ≥ 0`. Then for
`x ∈ T`, every point `y` at rescaled extended distance at most `a` from `x` and coefficients `w`
of norm at most `δ ≥ 0` on `T`, the `r`-jet norm at `y` of the sum of `F k x' (w x')` over
`x' ∈ T.erase x` is at most `C' * δ * exp (-c' * R ^ 2)`. The manifold need not be
connected. -/
theorem exists_jetNorm_sum_erase_le_of_forall_jetNorm_le [DecidableEq M] {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) (a : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((T.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      (T : Set M).Pairwise (fun x x' ↦ ENNReal.ofReal R ≤ rescaledEDist I k x x') →
      ∀ x ∈ T, ∀ y : M, rescaledEDist I k x y ≤ ENNReal.ofReal a →
      ∀ (δ : ℝ) (w : M → V), 0 ≤ δ → (∀ x ∈ T, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x' ∈ T.erase x, F k x' (w x')) y ≤ C * δ * Real.exp (-c * R ^ 2) := by
  obtain ⟨C, c, hc, Hsum⟩ :=
    D.exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le hF hF₀ hs C₀ m
  set a' := max a 0
  refine ⟨max C 0 * Real.exp (c * a' ^ 2), c / 2, half_pos hc, ?_⟩
  filter_upwards [Hsum] with k hsum T R hR hT hsep x hx y hy δ w hδ hw
  -- The other centres of `T` lie at rescaled extended distance at least `R - a'` from `y`.
  set R' := max (R - a') 0
  have hfar : (T.erase x).filter (fun x' ↦ ENNReal.ofReal R' ≤ rescaledEDist I k x' y) =
      T.erase x := by
    refine Finset.filter_true_of_mem fun x' hx' ↦ ?_
    obtain ⟨hne, hx'T⟩ := Finset.mem_erase.1 hx'
    have h1 := (hsep hx hx'T (Ne.symm hne)).trans (rescaledEDist_triangle k x y x')
    rw [rescaledEDist_comm (I := I) k y x'] at h1
    have h2 : ENNReal.ofReal R ≤ ENNReal.ofReal a' + rescaledEDist I k x' y :=
      h1.trans (by gcongr; exact hy.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    calc ENNReal.ofReal R' = ENNReal.ofReal (R - a') := by simp [R']
      _ = ENNReal.ofReal R - ENNReal.ofReal a' := ENNReal.ofReal_sub _ (le_max_right _ _)
      _ ≤ rescaledEDist I k x' y := tsub_le_iff_left.2 h2
  have htail := (hsum y (T.erase x) (fun ρ hρ ↦ le_trans
    (mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x T)))
    (hT y ρ hρ)) δ w hδ fun x' hx' ↦ hw x' (Finset.mem_of_mem_erase hx')).2 R' (le_max_right _ _)
  rw [hfar] at htail
  refine htail.trans ?_
  calc C * δ * Real.exp (-c * R' ^ 2) ≤ max C 0 * δ * Real.exp (-c * R' ^ 2) := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * δ * (Real.exp (c * a' ^ 2) * Real.exp (-(c / 2) * R ^ 2)) := by
        gcongr; exact Real.exp_neg_mul_max_sub_sq_le hc.le hR
    _ = _ := by ring

/-- **A family with Gaussian bounds at the other centres of a separated set, in the real
distance.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le`, for
every counting constant `C₀`, exponent `m` and radius `a` there are `C'` and `c' > 0` such that
for all large `k`: let `T` be a finite set of centres with at most `C₀ * (1 + ρ) ^ m` points at
rescaled distance at most `ρ` from any point, for every `ρ ≥ 0`, whose distinct points are at
rescaled distance at least `R ≥ 0`. Then for `x ∈ T`, every point `y` at rescaled distance at
most `a` from `x` and coefficients `w` of norm at most `δ ≥ 0` on `T`, the `r`-jet norm at `y` of
the sum of `F k x' (w x')` over `x' ∈ T.erase x` is at most `C' * δ * exp (-c' * R ^ 2)`.

The manifold need not be connected. If `y` is at infinite distance from `x`, the condition
`rescaledDist I k x y ≤ a` holds for every `a ≥ 0`. Then for `R > 0` the other centres of `T`,
at finite distance from `x`, are all at infinite distance from `y` and add nothing, and for
`R = 0` the bound is the uniform bound on the sums. -/
theorem exists_jetNorm_sum_erase_le_of_forall_jetNorm_le_of_rescaledDist [DecidableEq M]
    {r : ℕ}
    (hF : ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      D.jetNorm k r (F k x w) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2))
    (hF₀ : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V), rescaledEDist I k x y = ⊤ →
      D.jetNorm k r (F k x w) y = 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : V),
      ContDiffAt ℝ ∞ (D.reading k y (F k x w)) 0) (C₀ : ℝ) (m : ℕ) (a : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
      (T : Set M).Pairwise (fun x x' ↦ R ≤ rescaledDist I k x x') →
      ∀ x ∈ T, ∀ y : M, rescaledDist I k x y ≤ a →
      ∀ (δ : ℝ) (w : M → V), 0 ≤ δ → (∀ x ∈ T, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x' ∈ T.erase x, F k x' (w x')) y ≤ C * δ * Real.exp (-c * R ^ 2) := by
  obtain ⟨C, c, hc, H⟩ := D.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le hF hF₀ hs C₀ m a
  obtain ⟨C₁, c₁, -, Hsum⟩ :=
    D.exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le hF hF₀ hs C₀ m
  obtain ⟨C₂, -, N₂, c₂, -, H₂⟩ :=
    D.exists_jetNorm_sum_le_mul_sum_filter_of_forall_jetNorm_le
      (fun k x y ↦ rescaledEDist I k x y ≠ ⊤) hF
      (hF₀.mono fun _ h x y w hxy ↦ h x y w (not_not.1 hxy)) hs
  refine ⟨max C (max C₁ 0), c, hc, ?_⟩
  filter_upwards [H, Hsum, H₂] with k H Hsum H₂ T R hR hT hsep x hx y hy δ w hδ hw
  have hT' (y : M) := card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le (hT y)
  have hw' (x' : M) (hx' : x' ∈ T.erase x) : ‖w x'‖ ≤ δ := hw x' (Finset.mem_of_mem_erase hx')
  by_cases hxy : rescaledEDist I k x y = ⊤
  · rcases hR.eq_or_lt with rfl | hR0
    · -- For `R = 0`, the uniform bound on the sums over subsets of `T` suffices.
      refine ((Hsum y (T.erase x) (fun ρ hρ ↦ le_trans (mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset x T))) (hT' y ρ hρ)) δ w hδ
          hw').1).trans ?_
      rw [sq, mul_zero, mul_zero, Real.exp_zero, mul_one]
      gcongr
      exact le_max_of_le_right (le_max_left _ _)
    · -- For `R > 0`, every other centre is at finite distance from `x`, so at infinite distance
      -- from `y`.
      have h0 := H₂ y (T.erase x) δ w hw'
      rw [Finset.filter_false_of_mem, Finset.sum_empty, mul_zero] at h0
      · exact h0.trans (by positivity)
      intro x' hx' hx'y
      obtain ⟨hne, hx'T⟩ := Finset.mem_erase.1 hx'
      have hxx' : rescaledEDist I k x x' ≠ ⊤ := fun h ↦ by
        have : R ≤ rescaledDist I k x x' := hsep hx hx'T (Ne.symm hne)
        rw [rescaledDist_def, h, ENNReal.toReal_top] at this
        linarith
      exact (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hxx', hx'y⟩)
        (rescaledEDist_triangle k x x' y)) hxy
  · refine (H T R hR hT' (hsep.mono' fun _ _ ↦ ofReal_le_rescaledEDist_of_le) x hx y
      (by rw [← ofReal_rescaledDist_of_ne_top hxy]; exact ENNReal.ofReal_le_ofReal hy) δ w hδ
        hw).trans ?_
    gcongr
    exact le_max_left _ _

end Family

end RescaledUnitaryCharts

end SymplecticGeometry

end
