/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import SymplecticGeometry.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Linear combinations of a finite family of sections

Let `D` be rescaled unitary charts for a principal `Circle`-bundle `P`, and let `s k x j`, for
`j` in a finite type `κ`, be sections of the powers `PowerBundle P k`, indexed by a centre `x`.
This file shows that the combinations `∑ j, w j • s k x j` at one centre, with coefficients
`w : EuclideanSpace ℂ κ`, keep the smoothness of the readings and the Gaussian bounds of the
members of the family, the bounds gaining a factor `‖w‖`. The affine combinations of peak
sections of `PeakSection.lean` and the quadratic peak sections of `QuadraticPeakSection.lean`
are such combinations. Sums over a set of centres are in `CentreSum.lean`.

## Main results

* `RescaledUnitaryCharts.eventually_contDiffAt_reading_and_dbarReading_sum_smul`: if the
  readings and `∂̄` readings of the members are smooth at `0` for large `k`, so are those of
  the combinations.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_smul_le_of_forall_jetNorm_le`,
  `RescaledUnitaryCharts.exists_dbarJetNorm_sum_smul_le_of_forall_dbarJetNorm_le`: if each
  member has an `r`-jet norm at `y` at most `C * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the
  rescaled distance from `x` to `y`, then the combinations have such a bound with a factor
  `‖w‖`; and the same for `∂̄` with a factor `k ^ (-1 / 2)`. The finitely many bounds are first
  made uniform with `Real.exists_forall_le_one_add_pow_mul_exp_neg_mul_sq`.
* `SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_smul_eq_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.dbarJetNorm_sum_smul_eq_zero`: if the jet norms (of
  `∂̄`) of the members vanish at a point, so do those of the combinations.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Lemmas 1–2 and the proof of Proposition 2.
-/

public section

open scoped Manifold ContDiff Topology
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

/-! ### Smoothness of the readings -/

/-- **Smoothness of the readings of linear combinations of a finite family.** Let `s k x j`, for
`j` in a finite type `κ`, be sections of `PowerBundle P k` whose readings and `∂̄` readings in
every chart are smooth at `0` for large `k`. Then for large `k`, at every point `y`, the reading
and the `∂̄` reading in the chart at `y` of every combination `∑ j, w j • s k x j` are smooth at
`0`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_sum_smul {κ : Type*} [Fintype κ]
    {s : (k : ℕ) → M → κ → Π y, PowerBundle P k y}
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (j : κ),
      ContDiffAt ℝ ∞ (D.reading k y (s k x j)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (s k x j)) 0) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : EuclideanSpace ℂ κ),
      ContDiffAt ℝ ∞ (D.reading k y (∑ j, w j • s k x j)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (∑ j, w j • s k x j)) 0 :=
  hs.mono fun _ h x y w ↦ D.contDiffAt_reading_and_dbarReading_sum fun j _ ↦
    D.contDiffAt_reading_and_dbarReading_const_smul (h x y j) (w j)

/-! ### Vanishing at a point -/

/-- If the readings of the members of a finite family of sections are smooth at `0` in the chart
at `y`, and their `r`-jet norms at `y` are `0`, then so is that of every combination
`∑ j, w j • s j`. -/
theorem jetNorm_sum_smul_eq_zero {κ : Type*} [Fintype κ] {k r : ℕ} {y : M}
    {s : κ → Π y, PowerBundle P k y} (hs : ∀ j, ContDiffAt ℝ ∞ (D.reading k y (s j)) 0)
    (h0 : ∀ j, D.jetNorm k r (s j) y = 0) (w : EuclideanSpace ℂ κ) :
    D.jetNorm k r (∑ j, w j • s j) y = 0 := by
  refine le_antisymm ((D.jetNorm_sum_le_of_contDiffAt_infty fun j _ ↦ ?_).trans ?_)
    (D.jetNorm_nonneg _ _ _ _)
  · rw [reading_smul]
    exact (hs j).const_smul (w j)
  · simp [h0]

/-- If the readings and `∂̄` readings of the members of a finite family of sections are smooth
at `0` in the chart at `y`, and the `r`-jet norms at `y` of their `∂̄` are `0`, then so is that of
the `∂̄` of every combination `∑ j, w j • s j`. -/
theorem dbarJetNorm_sum_smul_eq_zero {κ : Type*} [Fintype κ] {k r : ℕ} {y : M}
    {s : κ → Π y, PowerBundle P k y}
    (hs : ∀ j, ContDiffAt ℝ ∞ (D.reading k y (s j)) 0 ∧
      ContDiffAt ℝ ∞ (D.dbarReading k y (s j)) 0)
    (h0 : ∀ j, D.dbarJetNorm k r (s j) y = 0) (w : EuclideanSpace ℂ κ) :
    D.dbarJetNorm k r (∑ j, w j • s j) y = 0 :=
  le_antisymm ((D.dbarJetNorm_sum_le_of_contDiffAt_infty fun j _ ↦
    D.contDiffAt_reading_and_dbarReading_const_smul (hs j) (w j)).trans (by simp [h0]))
    (D.dbarJetNorm_nonneg _ _ _ _)

/-! ### Gaussian bounds -/

section RiemannianEDist

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Gaussian decay of linear combinations of a finite family of sections.** Let `s k x j`, for
`j` in a finite type `κ`, be sections of `PowerBundle P k` whose readings in every chart
are smooth at `0` for large `k`, and whose `r`-jet norms at `y` each have a bound
`C * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the rescaled distance `√(2π k) · d_g(x, y)`. Then
there are `C`, `N` and `c > 0` such that for large `k`, all points `x` and `y` and all
coefficients `w`, the `r`-jet norm at `y` of `∑ j, w j • s k x j` is at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)`. -/
theorem exists_jetNorm_sum_smul_le_of_forall_jetNorm_le {κ : Type*} [Fintype κ] {r : ℕ}
    {s : (k : ℕ) → M → κ → Π y, PowerBundle P k y}
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (j : κ),
      ContDiffAt ℝ ∞ (D.reading k y (s k x j)) 0)
    (hb : ∀ j : κ, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.jetNorm k r (s k x j) y ≤
        C * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2)) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : EuclideanSpace ℂ κ),
      D.jetNorm k r (∑ j, w j • s k x j) y ≤
        C * ‖w‖ * (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨C, -, N, c, hc, h⟩ := Real.exists_forall_le_one_add_pow_mul_exp_neg_mul_sq
    (F := fun j k (p : M × M) ↦ D.jetNorm k r (s k p.1 j) p.2) (w := fun _ _ ↦ 1)
    (fun k (p : M × M) ↦ rescaledDist_nonneg I k p.1 p.2) (fun _ _ ↦ zero_le_one)
    fun j ↦ let ⟨C, N, c, hc, h⟩ := hb j
      ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
  refine ⟨C * Fintype.card κ, N, c, hc, ?_⟩
  filter_upwards [h, hs] with k h hs x y w
  set W := (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2)
  refine (D.jetNorm_sum_le_of_contDiffAt_infty fun j _ ↦ ?_).trans ?_
  · rw [reading_smul]
    exact (hs x y j).const_smul (w j)
  · calc ∑ j, D.jetNorm k r (w j • s k x j) y
        ≤ ∑ _j : κ, ‖w‖ * (C * W) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [jetNorm_smul]
          exact mul_le_mul (PiLp.norm_apply_le w j) ((h j (x, y)).trans_eq (by ring))
            (D.jetNorm_nonneg _ _ _ _) (norm_nonneg _)
      _ = C * Fintype.card κ * ‖w‖ * W := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by simp only [W]; ring

/-- **Gaussian decay of `∂̄` of linear combinations of a finite family of sections.** Let
`s k x j`, for `j` in a finite type `κ`, be sections of `PowerBundle P k` whose readings and `∂̄`
readings in every chart are smooth at `0` for large `k`, and the
`r`-jet norms at `y` of whose `∂̄` each have a bound
`C * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the rescaled distance
`√(2π k) · d_g(x, y)`. Then there are `C`, `N` and `c > 0` such that for large `k`, all points
`x` and `y` and all coefficients `w`, the `r`-jet norm at `y` of `∂̄` of `∑ j, w j • s k x j` is
at most `C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)`. -/
theorem exists_dbarJetNorm_sum_smul_le_of_forall_dbarJetNorm_le {κ : Type*} [Fintype κ]
    {r : ℕ} {s : (k : ℕ) → M → κ → Π y, PowerBundle P k y}
    (hs : ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (j : κ),
      ContDiffAt ℝ ∞ (D.reading k y (s k x j)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (s k x j)) 0)
    (hb : ∀ j : κ, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.dbarJetNorm k r (s k x j) y ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2)) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : EuclideanSpace ℂ κ),
      D.dbarJetNorm k r (∑ j, w j • s k x j) y ≤
        C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨C, -, N, c, hc, h⟩ := Real.exists_forall_le_one_add_pow_mul_exp_neg_mul_sq
    (F := fun j k (p : M × M) ↦ D.dbarJetNorm k r (s k p.1 j) p.2)
    (w := fun _ (k : ℕ) ↦ (k : ℝ) ^ (-1 / 2 : ℝ))
    (fun k (p : M × M) ↦ rescaledDist_nonneg I k p.1 p.2) (fun _ _ ↦ by positivity)
    fun j ↦ let ⟨C, N, c, hc, h⟩ := hb j
      ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
  refine ⟨C * Fintype.card κ, N, c, hc, ?_⟩
  filter_upwards [h, hs] with k h hs x y w
  set W := (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2)
  refine (D.dbarJetNorm_sum_le_of_contDiffAt_infty fun j _ ↦
    D.contDiffAt_reading_and_dbarReading_const_smul (hs x y j) (w j)).trans ?_
  calc ∑ j, D.dbarJetNorm k r (w j • s k x j) y
      ≤ ∑ _j : κ, ‖w‖ * (C * (k : ℝ) ^ (-1 / 2 : ℝ) * W) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [dbarJetNorm_smul]
        exact mul_le_mul (PiLp.norm_apply_le w j) ((h j (x, y)).trans_eq (by ring))
          (D.dbarJetNorm_nonneg _ _ _ _) (norm_nonneg _)
    _ = C * Fintype.card κ * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = _ := by simp only [W]; ring

end RiemannianEDist

end RescaledUnitaryCharts

end SymplecticGeometry

end
