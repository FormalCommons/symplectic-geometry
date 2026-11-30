/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
public import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LocalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Recurrence
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Global uniform transversality

Let `D` be rescaled unitary charts of radius `ρ₀ > 0` for `(σ, J)` and a connection form `α`, and
let `M` carry the metric `σ(·, J ·)`. This file corrects a section `s` of `PowerBundle P k` on
one ball, of radius one in the chart centred at `x`, so that it becomes transverse there in the
quantitative sense of `SymplecticGeometry.IsUniformlyTransverse`, and then corrects a section at
all centres of one colour of a separated set at once. Iterating over the colours of a separated
net, it proves that asymptotically holomorphic sections that are uniformly transverse exist.

The correction is an affine combination of peak sections,
`D.affinePeakSection k x w = w₀ • peakSection k x + Σ_j w_j • peakSection_mul k x j` for
`w = (w₀, w₁, …, wₙ)`; its reading in the chart at `x` is `(w₀ + Σ_j w_j z_j)` times the cut-off
Gaussian (`RescaledUnitaryCharts.reading_affinePeakSection`).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction`: for every bound `B` there
  are an exponent `p > 0` and `δ₀ > 0` such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`,
  for all large `k`, every centre `x` and every section `s` whose reading is `C²` on the ball of
  radius `11 / 10` with `2`-jet norm at most `B` and with `∂̄` reading of `1`-jet norm at most
  `B * k ^ (-1 / 2)`, some `w` with `‖w‖ ≤ δ` makes `t = s - D.affinePeakSection k x w` satisfy
  `ε / 4 ≤ transversalityQuantity J α k t y` at every point `y` of the image of the closed unit
  ball. The constants are chosen in the order that the iteration over colours needs: `δ` first,
  then `k`, uniformly in `x` and `s`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`: one step of the
  iteration over colours. All centres of a finite set `T` of polynomial counting whose distinct
  points are at rescaled distance at least `R` are corrected at once, with coefficients of norm at
  most `δ`. Near each centre of `T` the corrected section has transversality quantity at least
  `ε / 4 - C₂ * δ * exp (-c₂ * R ^ 2)`, and at every point the quantity drops by at most `C₁ * δ`.
  Its hypotheses are global bounds on the `2`-jet of `s` and the `1`-jet of `∂̄ s`.
* `SymplecticGeometry.exists_forall_le_sub_sum_of_forall_le_sub`: the argument of one colour for
  any pointwise quantity `Q` that is stable under small corrections. If each centre of `T` can be
  corrected on its own so that `Q` is at least `ε` near it, the other centres of `T` contribute
  at most `τ` near each centre and all of `T` at most `e` everywhere, then correcting at all of
  `T` at once leaves `Q ≥ ε - C * τ` near each centre and lowers `Q` by at most `C * e`.
  `exists_correction_of_separated` and its counterparts for pairs of sections and for `∂ s` are
  proved from it.
* `SymplecticGeometry.exists_forall_le_sum_of_coloring`: the iteration over colours, for any
  pointwise quantity `Q` of a sum of corrections at the centres of a coloured finite set. If
  every colour class can be corrected, after any earlier partial sum, so that `Q` is at least
  `a j` near its centres and drops by at most `e j` near the others, and the lower bounds
  `b j` satisfy `b (j + 1) ≤ a j` and `b (j + 1) ≤ b j - e j`, then the sum over all colours
  has `Q ≥ b N` near every centre.
* `SymplecticGeometry.exists_forall_le_sub_sum_of_coloring`: the same iteration starting from
  `u₀` and subtracting the corrections, with coefficients of norm at most `δ j` at the centres of
  colour `j`, where each colour can be corrected on any set of centres with a given property
  that the colour classes have. It rescales the coefficients of each colour by `δ j` and applies
  `exists_forall_le_sum_of_coloring`.
* `Finset.forall_mem_filter_val_eq_of_forall_eq`: a relation that holds between distinct points
  of the same colour holds between distinct points of each colour class.
* `SymplecticGeometry.exists_coloring_iteration_constants`: the choice of the separation `R`,
  the sizes `δ j` and the lower bounds `b j` that make the iteration work when a correction of
  size `δ` gives `δ / log (1 / δ) ^ p / 4 - C₂ * δ * exp (-c₂ * R ^ 2)` and costs `C₁ * δ`,
  for at most `C * R ^ m` colours.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_forall_le_of_coloring`: the step
  for all large `k`, for any cover radius, quantity, property of the coefficients and one-colour
  property. The separated nets of `exists_separated_chart_cover_coloring` and their colourings
  are fed to a given iteration over colours, and its bound on the chart balls of the centres
  becomes a bound on all of `M`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverse`: on a compact,
  Hausdorff, preconnected and boundaryless `M`, there are an asymptotically holomorphic sequence
  `s` of sections and `η > 0` such that `s` is uniformly transverse with constant `η`.

The proof of the local correction divides the reading of `s` by the cut-off Gaussian, which meets
the hypotheses of the local transversality estimate
(`exists_forall_norm_reading_div_peakFunction_le`); the estimate
`SymplecticGeometry.exists_norm_le_max_ge_of_flatDbar_le` gives `w`; the reading of the corrected
section is then the corrected quotient times the Gaussian near the closed unit ball, and
`eventually_div_four_le_transversalityQuantity_of_mul_gaussian` carries the lower bound back to
the section.

For one colour, the changes of chart of `ChartChange.lean` turn the global bounds on `s` into the
hypotheses of the local correction at each centre
(`exists_forall_jetNormAt_le_of_forall_jetNorm_le`). Near a centre `x ∈ T`, the corrections at the
other centres are at rescaled distance at least `R - 2` and form a Gaussian tail
(`exists_jetNorm_sum_erase_le_of_forall_jetNorm_le`, in `CentreSum.lean`), and at every point
the whole sum has `1`-jet norm `O(δ)`.
Both effects on the transversality quantity are bounded by
`abs_transversalityQuantity_add_sub_le_jetNorm`, and `exists_forall_le_sub_sum_of_forall_le_sub`
combines the three bounds.

For the milestone, `exists_separated_chart_cover_coloring` gives, for each large `k`, a finite
set `S` of centres whose closed unit chart balls cover `M`, with polynomial counting, and for
every `R ≥ 1` a colouring with at most `C * R ^ m` colours in which centres of one colour are at
rescaled distance at least `R`. Starting from the zero section, colour `j` is corrected by
`exists_correction_of_separated` with coefficients of size `δ_j = b_j / A`, where
`A = 2 max C₁ 0 + 2` and `b_{j+1} = δ_j / log (1 / δ_j) ^ p / 8`. Then `b_{j+1} ≤ b_j - C₁ δ_j`
keeps the bound on the centres already treated, and on the new ones it is enough that
`8 C₂ exp (-c₂ R²) log (1 / δ_j) ^ p ≤ 1` for every colour `j`. The logarithms
`u_j = log (1 / b_j)` satisfy `u_{j+1} = u_j + log (8 A) + p log (u_j + log A)`, so
`Real.exists_le_mul_mul_log_of_le_add_log` bounds `log (1 / δ_j)` by a polynomial in `R` for
`j < C * R ^ m`, and the Gaussian factor beats it for a large `R`, chosen before `k`
(`tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact`). Every partial sum is a sum of
`affinePeakSection` over a subset of `S` with coefficients of norm at
most `1`, so `exists_jetNorm_sum_affinePeakSection_le_of_subset` gives the bounds on its jets that
the correction needs, uniformly in the colour, and
`isAsymptoticallyHolomorphic_sum_affinePeakSection` shows that the final sections are
asymptotically holomorphic. The induction over the colours is
`exists_forall_le_sub_sum_of_coloring`, starting from `0`, for the corrections
`D.affinePeakSection k x w` and the transversality quantity on the images of the closed unit
ball.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Theorem 1 and the proof of Proposition 2
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 3
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

/-- The iterates `b (j + 1) = b j / A / log (1 / (b j / A)) ^ p / 8` with `A ≥ 2`, started at
`0 < b 0 ≤ exp (-1)`, stay in `(0, b 0]`, satisfy `log (1 / (b j / A)) ≥ 1`, and their
logarithms `u j = log (1 / b j)` satisfy `log (1 / (b j / A)) = u j + log A` and
`u (j + 1) = u j + log (8 * A) + p * log (u j + log A)`. -/
private theorem iterate_mem_Ioc {p : ℕ} {A : ℝ} {b : ℕ → ℝ} (hA : 2 ≤ A) (hb₀ : 0 < b 0)
    (hb₀e : b 0 ≤ Real.exp (-1))
    (hb : ∀ j, b (j + 1) = b j / A / Real.log (1 / (b j / A)) ^ p / 8) (j : ℕ) :
    (0 < b j ∧ b j ≤ b 0) ∧ 1 ≤ Real.log (1 / (b j / A)) ∧
      Real.log (1 / (b j / A)) = Real.log (1 / b j) + Real.log A ∧
      Real.log (1 / b (j + 1)) =
        Real.log (1 / b j) + Real.log (8 * A) + p * Real.log (Real.log (1 / b j) + Real.log A) := by
  have hA0 : 0 < A := by linarith
  have hlog {β : ℝ} (hβ : 0 < β) (hβb : β ≤ b 0) : 1 ≤ Real.log (1 / (β / A)) := by
    rw [one_div_div, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hβ]
    calc Real.exp 1 * β ≤ Real.exp 1 * Real.exp (-1) := by gcongr; exact hβb.trans hb₀e
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ A := by linarith
  have hmem : 0 < b j ∧ b j ≤ b 0 := by
    induction j with
    | zero => exact ⟨hb₀, le_rfl⟩
    | succ j ih =>
      have hL := hlog ih.1 ih.2
      have hA0 : 0 < b j / A := by have := ih.1; positivity
      have h1 : b j / A ≤ b j := div_le_self ih.1.le (by linarith)
      have h2 : b j / A / Real.log (1 / (b j / A)) ^ p ≤ b j / A :=
        div_le_self hA0.le (one_le_pow₀ hL)
      rw [hb]
      exact ⟨by positivity, by linarith [ih.2]⟩
  have hL := hlog hmem.1 hmem.2
  have hLu : Real.log (1 / (b j / A)) = Real.log (1 / b j) + Real.log A := by
    rw [one_div_div, div_eq_mul_one_div, Real.log_mul hA0.ne' (one_div_pos.2 hmem.1).ne']
    ring
  refine ⟨hmem, hL, hLu, ?_⟩
  have hLj : 0 < Real.log (1 / (b j / A)) := by linarith
  rw [← hLu, hb]
  generalize Real.log (1 / (b j / A)) = L at hLj ⊢
  have hδj : 0 < b j / A := div_pos hmem.1 hA0
  simp only [one_div, Real.log_inv]
  rw [Real.log_div (div_pos hδj (pow_pos hLj p)).ne' (by norm_num),
    Real.log_div hδj.ne' (pow_pos hLj p).ne', Real.log_pow, Real.log_div hmem.1.ne' hA0.ne',
    Real.log_mul (by norm_num) hA0.ne']
  ring

/-- If `u j ≤ K * (j + 1) * log (j + 2)` for every `j`, then for `a ≥ 0`, `R ≥ 1` and
`j < C * R ^ m`, the sum `u j + a` is at most `Q * R ^ (2 * m)` with
`Q = max K 0 * (max C 0 + 1) ^ 2 + a + 1`. -/
private theorem add_le_mul_pow_of_lt_mul_pow {u : ℕ → ℝ} {K C a R : ℝ} {m j : ℕ}
    (hK : ∀ j : ℕ, u j ≤ K * (j + 1) * Real.log (j + 2)) (ha : 0 ≤ a) (hR : 1 ≤ R)
    (hj : (j : ℝ) < C * R ^ m) :
    u j + a ≤ (max K 0 * (max C 0 + 1) ^ 2 + a + 1) * R ^ (2 * m) := by
  set K' := max K 0
  set C' := max C 0
  have hRm : 1 ≤ R ^ m := one_le_pow₀ hR
  have hlj : Real.log ((j : ℝ) + 2) ≤ j + 1 := by
    linarith [Real.log_le_sub_one_of_pos (x := (j : ℝ) + 2) (by linarith)]
  have hlj0 : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h1 : u j ≤ K' * ((j + 1) * (j + 1)) :=
    calc u j ≤ K * (j + 1) * Real.log (j + 2) := hK j
      _ ≤ K' * ((j + 1) * Real.log (j + 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ K' * ((j + 1) * (j + 1)) := by gcongr
  have h2 : (j : ℝ) + 1 ≤ (C' + 1) * R ^ m := by
    have : C * R ^ m ≤ C' * R ^ m := by gcongr; exact le_max_left _ _
    linarith
  have h3 : ((j : ℝ) + 1) * (j + 1) ≤ (C' + 1) ^ 2 * R ^ (2 * m) := by
    rw [mul_comm 2 m, pow_mul]
    nlinarith
  have hR2 : 1 ≤ R ^ (2 * m) := one_le_pow₀ hR
  have : 0 ≤ K' := le_max_right _ _
  calc u j + a ≤ K' * ((C' + 1) ^ 2 * R ^ (2 * m)) + a * R ^ (2 * m) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact le_mul_of_one_le_right ha hR2
    _ ≤ (K' * (C' + 1) ^ 2 + a + 1) * R ^ (2 * m) := by nlinarith

/-- For `δ ≥ 0` and `L ≥ 1`, if `C₂ * E * L ^ p ≤ 1 / 8`, then
`δ / L ^ p / 8 ≤ δ / L ^ p / 4 - C₂ * δ * E`. -/
private theorem div_pow_div_eight_le {δ L C₂ E : ℝ} (p : ℕ) (hδ : 0 ≤ δ) (hL : 1 ≤ L)
    (h : C₂ * E * L ^ p ≤ 1 / 8) : δ / L ^ p / 8 ≤ δ / L ^ p / 4 - C₂ * δ * E := by
  have hLp : 0 < L ^ p := pow_pos (by linarith) p
  have hY : 0 ≤ δ / L ^ p := div_nonneg hδ hLp.le
  have e : C₂ * δ * E = δ / L ^ p * (C₂ * E * L ^ p) := by field_simp
  have := mul_le_mul_of_nonneg_left h hY
  linarith

/-- The Gaussian `exp (-c₂ * R ^ 2)` beats every power of `R`: for `c₂ > 0` and `Q ≥ 0` there is
`R ≥ 1` such that `C₂ * exp (-c₂ * R ^ 2) * L ^ p ≤ 1 / 8` for every `L` with
`0 ≤ L ≤ Q * R ^ (2 * m)`. -/
private theorem exists_mul_exp_neg_mul_sq_mul_pow_le (p m : ℕ) {C₂ c₂ Q : ℝ} (hc₂ : 0 < c₂)
    (hQ : 0 ≤ Q) : ∃ R ≥ (1 : ℝ), ∀ L : ℝ, 0 ≤ L → L ≤ Q * R ^ (2 * m) →
      C₂ * Real.exp (-c₂ * R ^ 2) * L ^ p ≤ 1 / 8 := by
  set C₂' := max C₂ 0
  have hε : 0 < 1 / (8 * C₂' * Q ^ p + 1) := by have : 0 ≤ C₂' := le_max_right _ _; positivity
  obtain ⟨R, hRε, hR⟩ := ((((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc₂
    ((2 * m * p : ℕ) : ℝ)).mono_left atTop_le_cocompact).eventually_lt_const hε).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [Real.rpow_natCast, abs_of_nonneg (by linarith)] at hRε
  refine ⟨R, hR, fun L hL0 hLQ ↦ ?_⟩
  set X := R ^ (2 * m * p) * Real.exp (-c₂ * R ^ 2)
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X * (8 * C₂' * Q ^ p + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hRε
  have hLp : L ^ p ≤ Q ^ p * R ^ (2 * m * p) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hL0 hLQ p
  have h1 : C₂ * Real.exp (-c₂ * R ^ 2) * L ^ p ≤ C₂' * Q ^ p * X :=
    calc _ ≤ C₂' * Real.exp (-c₂ * R ^ 2) * L ^ p := by gcongr; exact le_max_left _ _
      _ ≤ C₂' * Real.exp (-c₂ * R ^ 2) * (Q ^ p * R ^ (2 * m * p)) := by
          have : 0 ≤ C₂' := le_max_right _ _
          gcongr
      _ = _ := by ring
  have : 0 ≤ C₂' * Q ^ p * X := by have : 0 ≤ C₂' := le_max_right _ _; positivity
  nlinarith

/-- The constants of the iteration over colours. Given an exponent `p`, a dimension `m`, a bound
`δ₀ > 0` on the size of the corrections, constants `C₁, C₂`, `c₂ > 0` and a colour constant
`C`, there are `R ≥ 1`, antitone lower bounds `b j > 0` with `b 0 ≤ δ₀ / 2` and sizes
`0 < δ j < δ₀` with `δ j ≤ 1` such that `b (j + 1) ≤ b j - C₁ * δ j` for every `j`, and
`b (j + 1) ≤ δ j / log (1 / δ j) ^ p / 4 - C₂ * δ j * exp (-c₂ * R ^ 2)` for `j < C * R ^ m`. -/
theorem exists_coloring_iteration_constants (p m : ℕ) (C₁ C₂ : ℝ) {δ₀ c₂ : ℝ} (hδ₀ : 0 < δ₀)
    (hc₂ : 0 < c₂) (C : ℝ) :
    ∃ R ≥ (1 : ℝ), ∃ b δ : ℕ → ℝ, (∀ j, 0 < b j) ∧ b 0 ≤ δ₀ / 2 ∧ Antitone b ∧
      (∀ j, 0 < δ j ∧ δ j < δ₀ ∧ δ j ≤ 1) ∧ (∀ j, b (j + 1) ≤ b j - C₁ * δ j) ∧
      ∀ j : ℕ, (j : ℝ) < C * R ^ m →
        b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p / 4 - C₂ * δ j * Real.exp (-c₂ * R ^ 2) := by
  set A := 2 * max C₁ 0 + 2
  have hA : 2 ≤ A := by linarith [le_max_right C₁ 0]
  set b₀ := min (δ₀ / 2) (Real.exp (-1))
  set b : ℕ → ℝ := fun j ↦ (fun β ↦ β / A / Real.log (1 / (β / A)) ^ p / 8)^[j] b₀
  have hb₀e : b 0 ≤ Real.exp (-1) := min_le_right _ _
  have hb := iterate_mem_Ioc hA (lt_min (half_pos hδ₀) (Real.exp_pos _)) hb₀e
    fun j ↦ Function.iterate_succ_apply' _ j b₀
  set δ : ℕ → ℝ := fun j ↦ b j / A
  set L : ℕ → ℝ := fun j ↦ Real.log (1 / δ j)
  have hL (j : ℕ) : 1 ≤ L j := (hb j).2.1
  have hLu (j : ℕ) : L j = Real.log (1 / b j) + Real.log A := (hb j).2.2.1
  have hδ (j : ℕ) : 0 < δ j ∧ δ j < δ₀ ∧ δ j ≤ 1 := by
    have h1 : δ j ≤ b j := div_le_self (hb j).1.1.le (by linarith)
    have h2 : b 0 ≤ δ₀ / 2 := min_le_left _ _
    have h3 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    exact ⟨div_pos (hb j).1.1 (by linarith), by linarith [(hb j).1.2], by linarith [(hb j).1.2]⟩
  have hbδ (j : ℕ) : b (j + 1) = δ j / L j ^ p / 8 := Function.iterate_succ_apply' _ j b₀
  have hold (j : ℕ) : b (j + 1) ≤ b j - max C₁ 0 * δ j := by
    have hbA : b j = 2 * (max C₁ 0 * δ j) + 2 * δ j := by
      simp only [δ, A]; field_simp
    have : δ j / L j ^ p ≤ δ j := div_le_self (hδ j).1.le (one_le_pow₀ (hL j))
    have := mul_nonneg (le_max_right C₁ 0) (hδ j).1.le
    rw [hbδ]
    linarith [(hδ j).1]
  -- The logarithms `log (1 / b j)` satisfy the recurrence of `Recurrence.lean`.
  obtain ⟨K, hK⟩ := Real.exists_le_mul_mul_log_of_le_add_log
    (fun j ↦ Real.log_nonneg (one_le_one_div (hb j).1.1 ((hb j).1.2.trans
      (hb₀e.trans (Real.exp_le_one_iff.2 (by norm_num)))))) (Nat.cast_nonneg p)
    (Real.log_pos (by linarith : (1 : ℝ) < A)) fun j ↦ (hb j).2.2.2.le
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  obtain ⟨R, hR, hRL⟩ := exists_mul_exp_neg_mul_sq_mul_pow_le p m (C₂ := C₂) hc₂
    (Q := max K 0 * (max C 0 + 1) ^ 2 + Real.log A + 1) (by positivity)
  refine ⟨R, hR, b, δ, fun j ↦ (hb j).1.1, min_le_left _ _,
    antitone_nat_of_succ_le fun j ↦ (hold j).trans (by
      have := mul_nonneg (le_max_right C₁ 0) (hδ j).1.le; linarith),
    hδ, fun j ↦ (hold j).trans ?_, fun j hj ↦ ?_⟩
  · have : C₁ * δ j ≤ max C₁ 0 * δ j := by gcongr; exacts [(hδ j).1.le, le_max_left _ _]
    linarith
  · rw [hbδ]
    refine div_pow_div_eight_le p (hδ j).1.le (hL j) (hRL _ (by linarith [hL j]) ?_)
    rw [hLu]
    exact add_le_mul_pow_of_lt_mul_pow hK hlogA hR hj

/-- **Correcting one colour of centres at once.** Let `T` be a finite set of centres, let
`f x w` be the correction at the centre `x` with coefficient `w`, let `Q v y` be a real quantity
of `v` at the point `y`, to be bounded below on a region `K x` around each centre, and let
`N v y` measure the size of `v` at `y`. Let `G y` be the regularity at `y` under which `Q` is
stable: `Q (a - t) y ≥ Q a y - C * N t y` for `a` and `t` regular at `y`, with `C ≥ 0`.
Suppose that `s` is regular everywhere, that `s - f x w` is regular on `K x` when `‖w‖ ≤ δ`, and
that every sum of corrections over a subset of `T`, with coefficients of norm at most `δ`, is
regular everywhere. Suppose that for every `x` some `w` of norm at most `δ` makes
`Q (s - f x w)` at least `ε` on `K x`, and that for coefficients of norm at most `δ` the
corrections at the other centres of `T` have size at most `τ` on the region of each centre of
`T`, and the corrections at all of `T` have size at most `e` everywhere. Then some coefficients
`w` of norm at most `δ` make `Q (s - Σ_{x ∈ T} f x (w x))` at least `ε - C * τ` on the region of
every centre of `T`, and at least `Q s y - C * e` at every point `y`. -/
theorem exists_forall_le_sub_sum_of_forall_le_sub {X Y V W : Type*} [DecidableEq X]
    [AddCommGroup V] [Norm W] (f : X → W → V) (Q N : V → Y → ℝ) (G : Y → V → Prop)
    (K : X → Set Y) {T : Finset X} {s : V} {C δ ε τ e : ℝ} (hC : 0 ≤ C)
    (hstab : ∀ y a t, G y a → G y t → Q a y - C * N t y ≤ Q (a - t) y)
    (hs : ∀ y, G y s) (hsf : ∀ x w, ‖w‖ ≤ δ → ∀ y ∈ K x, G y (s - f x w))
    (hsum : ∀ U ⊆ T, ∀ w : X → W, (∀ x, ‖w x‖ ≤ δ) → ∀ y, G y (∑ x ∈ U, f x (w x)))
    (hloc : ∀ x, ∃ w, ‖w‖ ≤ δ ∧ ∀ y ∈ K x, ε ≤ Q (s - f x w) y)
    (htail : ∀ w : X → W, (∀ x, ‖w x‖ ≤ δ) → ∀ x ∈ T, ∀ y ∈ K x,
      N (∑ x' ∈ T.erase x, f x' (w x')) y ≤ τ)
    (hall : ∀ w : X → W, (∀ x, ‖w x‖ ≤ δ) → ∀ y, N (∑ x ∈ T, f x (w x)) y ≤ e) :
    ∃ w : X → W, (∀ x, ‖w x‖ ≤ δ) ∧
      (∀ x ∈ T, ∀ y ∈ K x, ε - C * τ ≤ Q (s - ∑ x' ∈ T, f x' (w x')) y) ∧
      ∀ y, Q s y - C * e ≤ Q (s - ∑ x ∈ T, f x (w x)) y := by
  choose w hw hwQ using hloc
  refine ⟨w, hw, fun x hx y hy ↦ ?_, fun y ↦ ?_⟩
  · have heq : s - ∑ x' ∈ T, f x' (w x') =
        (s - f x (w x)) - ∑ x' ∈ T.erase x, f x' (w x') := by
      rw [← Finset.add_sum_erase T _ hx]
      abel
    rw [heq]
    have := mul_le_mul_of_nonneg_left (htail w hw x hx y hy) hC
    linarith [hwQ x y hy, hstab y _ _ (hsf x (w x) (hw x) y hy)
      (hsum (T.erase x) (Finset.erase_subset _ _) w hw y)]
  · have := mul_le_mul_of_nonneg_left (hall w hw y) hC
    linarith [hstab y _ _ (hs y) (hsum T subset_rfl w hw y)]

/-- **The iteration over colours.** Let `S` be a finite set of centres coloured by
`c : X → Fin N`, let `f x w` be the correction at the centre `x` with coefficient `w`, and let
`Q v y` be a real quantity of `v` at the point `y`, to be bounded below on a region `K x` around
each centre. Suppose that, for every colour `j < N` and every partial sum
`v = Σ_{x ∈ U} f x (w x)` over `U ⊆ S` with coefficients of norm at most `1`, the colour class
`T = {x ∈ S | c x = j}` can be corrected, to `v + Σ_{x ∈ T} f x (w' x)` with `‖w' x‖ ≤ 1` on
`T`, so that `Q` is at least `a j` on the regions of the centres of `T` and drops by at most
`e j` on the regions of all centres of `S`. If `b (j + 1) ≤ a j` and `b (j + 1) ≤ b j - e j`
for `j < N`, then some coefficients `w` of norm at most `1` on `S` make
`Q (Σ_{x ∈ S} f x (w x))` at least `b N` on the region of every centre of `S`. -/
theorem exists_forall_le_sum_of_coloring {X Y V W : Type*} [AddCommMonoid V]
    [SeminormedAddGroup W] (f : X → W → V) (Q : V → Y → ℝ) (K : X → Set Y) {S : Finset X}
    {N : ℕ} (c : X → Fin N) {a b e : ℕ → ℝ} (hold : ∀ j < N, b (j + 1) ≤ b j - e j)
    (hnew : ∀ j < N, b (j + 1) ≤ a j)
    (hcorr : ∀ j < N, ∀ U ⊆ S, ∀ w : X → W, (∀ x ∈ U, ‖w x‖ ≤ 1) →
      ∃ w' : X → W, (∀ x ∈ S.filter fun x ↦ (c x : ℕ) = j, ‖w' x‖ ≤ 1) ∧
        (∀ x ∈ S.filter fun x ↦ (c x : ℕ) = j, ∀ y ∈ K x,
          a j ≤ Q (∑ x ∈ U, f x (w x) + ∑ x ∈ S.filter fun x ↦ (c x : ℕ) = j, f x (w' x)) y) ∧
        ∀ x ∈ S, ∀ y ∈ K x, Q (∑ x ∈ U, f x (w x)) y - e j ≤
          Q (∑ x ∈ U, f x (w x) + ∑ x ∈ S.filter fun x ↦ (c x : ℕ) = j, f x (w' x)) y) :
    ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ K x, b N ≤ Q (∑ x ∈ S, f x (w x)) y := by
  classical
  set U : ℕ → Finset X := fun j ↦ S.filter fun x ↦ (c x : ℕ) < j
  suffices h : ∀ j ≤ N, ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ x ∈ U j, ∀ y ∈ K x, b j ≤ Q (∑ x ∈ U j, f x (w x)) y by
    obtain ⟨w, hw, hb⟩ := h N le_rfl
    have hU : U N = S := Finset.filter_true_of_mem fun x _ ↦ (c x).isLt
    rw [hU] at hb
    exact ⟨w, hw, hb⟩
  intro j hj
  induction j with
  | zero => exact ⟨0, fun _ _ ↦ by simp, fun x hx ↦ by simp [U] at hx⟩
  | succ j ih =>
    obtain ⟨w, hw, hb⟩ := ih (by omega)
    have hjN : j < N := by omega
    set T := S.filter fun x ↦ (c x : ℕ) = j
    have hUS : U j ⊆ S := Finset.filter_subset _ _
    obtain ⟨w', hw', hT, hall⟩ := hcorr j hjN (U j) hUS w fun x hx ↦ hw x (hUS hx)
    set w'' : X → W := fun x ↦ if (c x : ℕ) = j then w' x else w x
    -- The corrected sum is the sum over the colours up to `j`.
    have hsum : ∑ x ∈ U j, f x (w x) + ∑ x ∈ T, f x (w' x) =
        ∑ x ∈ U (j + 1), f x (w'' x) := by
      rw [← Finset.sum_filter_add_sum_filter_not (U (j + 1)) fun x ↦ (c x : ℕ) = j]
      have h1 : (U (j + 1)).filter (fun x ↦ (c x : ℕ) = j) = T := by
        ext x
        simp only [U, T, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have h2 : (U (j + 1)).filter (fun x ↦ ¬(c x : ℕ) = j) = U j := by
        ext x
        simp only [U, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩
      have e1 : ∑ x ∈ T, f x (w'' x) = ∑ x ∈ T, f x (w' x) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [w'', (Finset.mem_filter.1 hx).2]
      have e2 : ∑ x ∈ U j, f x (w'' x) = ∑ x ∈ U j, f x (w x) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [w'', (Finset.mem_filter.1 hx).2.ne]
      rw [h1, h2, e1, e2, add_comm]
    refine ⟨w'', fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · simp only [w'']
      split_ifs with hcx
      · exact hw' x (Finset.mem_filter.2 ⟨hx, hcx⟩)
      · exact hw x hx
    · rw [← hsum]
      obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
      by_cases hcx : (c x : ℕ) = j
      · exact (hnew j hjN).trans (hT x (Finset.mem_filter.2 ⟨hxS, hcx⟩) y hy)
      · have := hb x (Finset.mem_filter.2 ⟨hxS, by omega⟩) y hy
        have := hall x hxS y hy
        linarith [hold j hjN]

/-- **The iteration over colours, with sizes per colour.** Let `S` be a finite set of centres
coloured by `c : X → Fin N`, let `g x w` be the correction at the centre `x` with coefficient
`w`, let `Q v y` be a real quantity of `v` at the point `y`, to be bounded below on a region
`K x` around each centre, let `P` be a property of sets of centres that every colour class of
`S` has, and let `δ j > 0`. Suppose that, for every colour `j < N`, every `T ⊆ S` with `P T`,
and every `u = u₀ - Σ_{x ∈ U} g x (w x)` with `U ⊆ S` and `‖w x‖ ≤ δ (c x)` on `U`, some
coefficients `w'` of norm at most `δ j` on `T` make `Q (u - Σ_{x ∈ T} g x (w' x))` at least
`a j` on `K x` for every `x ∈ T`, and at least `Q u - e j` on `K x` for every `x ∈ S`. If
`b (j + 1) ≤ b j - e j` and `b (j + 1) ≤ a j` for `j < N`, then some coefficients `w` with
`‖w x‖ ≤ δ (c x)` on `S` make `Q (u₀ - Σ_{x ∈ S} g x (w x))` at least `b N` on `K x` for every
`x ∈ S`. -/
theorem exists_forall_le_sub_sum_of_coloring {X Y V W : Type*} [AddCommGroup V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (g : X → W → V) (Q : V → Y → ℝ)
    (K : X → Set Y) (P : Finset X → Prop) {S : Finset X} {N : ℕ} (c : X → Fin N) {u₀ : V}
    {a b e δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (hold : ∀ j < N, b (j + 1) ≤ b j - e j)
    (hnew : ∀ j < N, b (j + 1) ≤ a j) (hsep : ∀ j < N, P (S.filter fun x ↦ (c x : ℕ) = j))
    (hcorr : ∀ j < N, ∀ T ⊆ S, P T → ∀ U ⊆ S, ∀ w : X → W, (∀ x ∈ U, ‖w x‖ ≤ δ (c x)) →
      ∃ w' : X → W, (∀ x ∈ T, ‖w' x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ y ∈ K x,
          a j ≤ Q (u₀ - ∑ x ∈ U, g x (w x) - ∑ x' ∈ T, g x' (w' x')) y) ∧
        ∀ x ∈ S, ∀ y ∈ K x, Q (u₀ - ∑ x ∈ U, g x (w x)) y - e j ≤
          Q (u₀ - ∑ x ∈ U, g x (w x) - ∑ x' ∈ T, g x' (w' x')) y) :
    ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ δ (c x)) ∧
      ∀ x ∈ S, ∀ y ∈ K x, b N ≤ Q (u₀ - ∑ x ∈ S, g x (w x)) y := by
  classical
  -- The coefficient `w` at a centre `x` stands for `δ (c x) • w`.
  set f : X → W → V := fun x w ↦ -g x (δ (c x) • w)
  have hf (U : Finset X) (w : X → W) :
      u₀ + ∑ x ∈ U, f x (w x) = u₀ - ∑ x ∈ U, g x (δ (c x) • w x) := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hnorm {x : X} {w : W} (hw : ‖w‖ ≤ 1) : ‖δ (c x) • w‖ ≤ δ (c x) := by
    rw [norm_smul, Real.norm_of_nonneg (hδ _).le]
    exact mul_le_of_le_one_right (hδ _).le hw
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sum_of_coloring f (fun v y ↦ Q (u₀ + v) y) K c
    hold hnew (fun j hj U hUS w hw ↦ by
      set T := S.filter fun x ↦ (c x : ℕ) = j
      obtain ⟨w', hw', hT, hall⟩ := hcorr j hj T (Finset.filter_subset _ _) (hsep j hj)
        U hUS (fun x ↦ δ (c x) • w x) fun x hx ↦ hnorm (hw x hx)
      -- On the colour `j`, the coefficient `(δ j)⁻¹ • w' x` stands for `w' x`.
      have hT' : ∑ x ∈ T, f x ((δ j)⁻¹ • w' x) = -∑ x ∈ T, g x (w' x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [f, (Finset.mem_filter.1 hx).2, smul_smul, mul_inv_cancel₀ (hδ j).ne',
          one_smul]
      have heq : u₀ + (∑ x ∈ U, f x (w x) + ∑ x ∈ T, f x ((δ j)⁻¹ • w' x)) =
          u₀ - ∑ x ∈ U, g x (δ (c x) • w x) - ∑ x ∈ T, g x (w' x) := by
        rw [hT', ← add_assoc, hf, sub_eq_add_neg _ (∑ x ∈ T, _)]
      refine ⟨fun x ↦ (δ j)⁻¹ • w' x, fun x hx ↦ ?_, fun x hx y hy ↦ ?_,
        fun x hx y hy ↦ ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ j).le, inv_mul_le_iff₀ (hδ j),
          mul_one]
        exact hw' x hx
      · rw [heq]
        exact hT x hx y hy
      · rw [heq, hf]
        exact hall x hx y hy)
  refine ⟨fun x ↦ δ (c x) • w x, fun x hx ↦ hnorm (hw x hx), fun x hx y hy ↦ ?_⟩
  have := hlow x hx y hy
  rwa [hf] at this

/-- If a relation `r` holds between any two distinct points of `S` of the same colour under
`c : X → Fin N`, then it holds between any two distinct points of each colour class
`S.filter fun x ↦ (c x : ℕ) = j`. This turns a colouring with separated colour classes into
the hypothesis on the colour classes of `exists_forall_le_sub_sum_of_coloring`. -/
theorem _root_.Finset.forall_mem_filter_val_eq_of_forall_eq {X : Type*} {N : ℕ} {S : Finset X}
    {c : X → Fin N} {r : X → X → Prop}
    (h : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → r x x') (j : ℕ) :
    ∀ x ∈ S.filter (fun x ↦ (c x : ℕ) = j), ∀ x' ∈ S.filter (fun x ↦ (c x : ℕ) = j),
      x ≠ x' → r x x' := by
  intro x hx x' hx' hne
  rw [Finset.mem_filter] at hx hx'
  exact h x hx.1 x' hx'.1 hne (Fin.ext (hx.2.trans hx'.2.symm))

/-- The bounds in `k` of a local correction. Let `0 < δ < 1`, let `p` be an exponent and
`ρ₀ > 0`. Then for all large natural numbers `k`: `C * k ^ (-1 / 2) ≤ δ / log (1 / δ) ^ p`,
`k₀ ≤ k`, `1 < k ^ (1 / 6)` and `1 < ρ₀ * √k`. -/
theorem eventually_mul_rpow_neg_half_le_div_log_pow (C : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (k₀ p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, C * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ δ / Real.log (1 / δ) ^ p ∧ k₀ ≤ k ∧
      (1 : ℝ) < (k : ℝ) ^ (1 / 6 : ℝ) ∧ (1 : ℝ) < ρ₀ * √k := by
  have hε : 0 < δ / Real.log (1 / δ) ^ p := by
    refine div_pos hδ (pow_pos (Real.log_pos ?_) _)
    rw [one_div]
    exact (one_lt_inv₀ hδ).2 hδ1
  filter_upwards [Real.eventually_mul_rpow_neg_half_lt C hε, Filter.eventually_ge_atTop k₀,
    Real.eventually_lt_rpow 1 (by norm_num : (0 : ℝ) < 1 / 6), Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hC hk h6 hρ
  exact ⟨hC.le, hk, h6, hρ⟩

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

/-- Let `q` be the quotient of the reading of `s` by the cut-off Gaussian, differentiable at a
point `z` of the closed unit ball, with `‖q z‖ ≤ A` and `‖dq_z‖ ≤ A`. Then the corrected quotient
`q - w₀ - Σ_j w_j z_j` is differentiable at `z`, and, for `‖w‖ ≤ 1`, the connection read at `z`
of the section corrected by peak sections has norm at most `2 * A + 1 + 2 * card ι`. -/
theorem differentiableAt_and_norm_connectionReading_sub_affinePeakSection_le {k : ℕ}
    (hk : k₀ ≤ k) (x : M) (s : Π y, PowerBundle P k y) {w : EuclideanSpace ℂ (Option ι)}
    (hw : ‖w‖ ≤ 1) {z : StdSpace ι} (hz : ‖z‖ ≤ 1) (hzρ : ‖z‖ < ρ₀ * √k)
    (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) {A : ℝ}
    (hqd : DifferentiableAt ℝ (fun y ↦ D.reading k x s y / peakFunction k y) z)
    (hqA : ‖D.reading k x s z / peakFunction k z‖ ≤ A)
    (hdqA : ‖fderiv ℝ (fun y ↦ D.reading k x s y / peakFunction k y) z‖ ≤ A) :
    DifferentiableAt ℝ (fun y ↦ D.reading k x s y / peakFunction k y - w none -
        ∑ j, w (some j) * (complexToRealEuclidean ι).symm y j) z ∧
      ‖D.connectionReading k x (s - D.affinePeakSection k x w) z‖ ≤
        2 * A + 1 + 2 * Fintype.card ι := by
  set q := fun y ↦ D.reading k x s y / peakFunction k y
  set L : StdSpace ι →L[ℝ] ℂ := ∑ j, w (some j) • complexToRealEuclideanCoord ι j
  have hL (y : StdSpace ι) :
      L y = ∑ j, w (some j) * (complexToRealEuclidean ι).symm y j := by
    simp [L]
  have hw' (i : Option ι) : ‖w i‖ ≤ 1 := (PiLp.norm_apply_le w i).trans hw
  set qw := fun y ↦ q y - w none - ∑ j, w (some j) * (complexToRealEuclidean ι).symm y j
  have hqw : HasFDerivAt qw (fderiv ℝ q z - L) z := by
    have h := hqd.hasFDerivAt.sub (L.hasFDerivAt.const_add (w none))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
    simp only [qw, hL, Pi.sub_apply, sub_sub]
  -- Bounds on the corrected quotient and on its differential.
  have hLn : ‖L‖ ≤ Fintype.card ι := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦
      (norm_smul (w (some j)) (complexToRealEuclideanCoord ι j)).trans_le <|
        mul_le_mul (hw' _) (norm_complexToRealEuclideanCoord_le j) (norm_nonneg _) zero_le_one
  have hLz : ‖L z‖ ≤ Fintype.card ι :=
    (L.le_of_opNorm_le hLn z).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hz)
  have hqwz : ‖qw z‖ ≤ A + 1 + Fintype.card ι := by
    have : qw z = q z - w none - L z := by simp only [qw, hL]
    rw [this]
    have := norm_sub_le (q z - w none) (L z)
    have := norm_sub_le (q z) (w none)
    linarith [hw' none]
  have hdqw : ‖fderiv ℝ qw z‖ ≤ A + Fintype.card ι := by
    rw [hqw.fderiv]
    exact (norm_sub_le _ _).trans (add_le_add hdqA hLn)
  refine ⟨hqw.differentiableAt, ?_⟩
  have hb := norm_modelConnection_mul_gaussian_le hqw.differentiableAt
  rw [← modelConnection_congr_of_eventuallyEq
    (D.reading_sub_affinePeakSection_eventuallyEq hk x s w hzρ hz6), ← connectionReading_def] at hb
  have hG1 : Real.exp (-‖z‖ ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg ‖z‖
    linarith)
  have hzq : ‖z‖ * ‖qw z‖ / 2 ≤ ‖qw z‖ := by nlinarith [norm_nonneg z, norm_nonneg (qw z)]
  have hsum : 0 ≤ ‖fderiv ℝ qw z‖ + ‖z‖ * ‖qw z‖ / 2 := by positivity
  nlinarith [Real.exp_pos (-‖z‖ ^ 2 / 4)]

/-- **The local correction.** Let the metric of `M` be `g(u, w) = σ(u, J w)`, let `α` be a
connection form and `ρ₀ > 0`. For every bound `B` there are an exponent `p > 0` and `δ₀ > 0`
such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the following holds for all large
`k`, every centre `x` and every section `s` of `PowerBundle P k` whose reading in the chart at
`x` is, at each point of the ball of radius `11 / 10`, `C²` with `2`-jet norm at most `B`, and
whose `∂̄` reading has `1`-jet norm at most `B * k ^ (-1 / 2)` there. Some `w ∈ ℂⁿ⁺¹` with
`‖w‖ ≤ δ` makes the corrected section `t = s - D.affinePeakSection k x w` satisfy
`ε / 4 ≤ transversalityQuantity J α k t y` at `y = (D.chart k x).symm z` for every `z` of the
closed unit ball. The transversality quantity is `max ‖t y‖ ((2π k)^(-1/2) ‖∂ t(y)‖)`, where
`∂ t(y)` is the `(1,0)`-part `J.oneZeroPart` of `D_k t` at `y`, with its operator norm. -/
theorem exists_local_correction [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (B : ℝ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ContDiffAt ℝ 2 (D.reading k x s) z ∧
          jetNormAt ℝ 2 (D.reading k x s) z ≤ B ∧
          jetNormAt ℝ 1 (D.dbarReading k x s) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (Option ι), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall (0 : StdSpace ι) 1,
          δ / Real.log (1 / δ) ^ p / 4 ≤
            transversalityQuantity J α k (s - D.affinePeakSection k x w)
              ((D.chart k x).symm z) := by
  obtain ⟨A, C, hC⟩ := D.exists_forall_norm_reading_div_peakFunction_le hρ₀ B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ := exists_norm_le_max_ge_of_flatDbar_le (ι := ι) A
  refine ⟨p, hp, min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun δ hδ hδδ₀ ↦ ?_⟩
  have hδ1 : δ < 1 / 2 := hδδ₀.trans_le (min_le_right _ _)
  set ε := δ / Real.log (1 / δ) ^ p
  have hk := eventually_mul_rpow_neg_half_le_div_log_pow C hρ₀ k₀ p hδ
    (hδ1.trans (by norm_num))
  filter_upwards [hC, hk, D.eventually_div_four_le_transversalityQuantity_of_mul_gaussian hg
    hα hρ₀ ε (2 * A + 1 + 2 * Fintype.card ι)]
    with k hCk' ⟨hck, hk, hk6, hkρ⟩ hDk x s hs
  have hq := hCk' x s hs
  -- The local transversality estimate applies to the quotient by the cut-off Gaussian.
  obtain ⟨w, hw, hwz⟩ := H δ hδ (hδδ₀.trans_le (min_le_left _ _)) _
    (fun z hz ↦ (hq z hz).1) (fun z hz ↦ ⟨(hq z hz).2.1, (hq z hz).2.2.1⟩)
    (fun z hz ↦ ⟨(hq z hz).2.2.2.1.trans hck, fun b ↦ ((hq z hz).2.2.2.2 b).trans
      (mul_le_mul_of_nonneg_right hck (norm_nonneg b))⟩)
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  obtain ⟨hqC, hqA, hdqA, -, -⟩ := hq z (mem_ball_zero_iff.2 (by linarith))
  have hqd := hqC.differentiableAt two_ne_zero
  obtain ⟨hqwd, hB⟩ := D.differentiableAt_and_norm_connectionReading_sub_affinePeakSection_le hk x
    s (hw.trans (by linarith)) hz1 (hz1.trans_lt hkρ) (hz1.trans_lt hk6) hqd hqA hdqA
  exact hDk x _ _ z hz1
    (D.reading_sub_affinePeakSection_eventuallyEq hk x s w (hz1.trans_lt hkρ) (hz1.trans_lt hk6))
    hqwd hB (hwz z hz)

/-- **Global bounds give bounds in every chart, at any order.** Let `M` be Hausdorff and
boundaryless, with the metric `σ(·, J ·)`, let `α` be a connection form and `ρ₀ > 0`. For every
order `r` and bound `B` there is `B'` such that, for all large `k`, every section `s` of
`PowerBundle P k` whose readings are `C^(r+1)` and whose `∂̄` readings are `C^r` at the centre of
every chart, with `D.jetNorm k (r + 1) s ≤ B` and `D.dbarJetNorm k r s ≤ B * k ^ (-1 / 2)`
everywhere, has, in the chart at every point `x` and at every `z` of the ball of radius `11 / 10`,
a `C^(r+1)` reading of `(r + 1)`-jet norm at most `B'` and a `∂̄` reading of `r`-jet norm at most
`B' * k ^ (-1 / 2)`. For `r = 1` these are the hypotheses of `exists_local_correction` with the
bound `B'`. -/
theorem exists_forall_jetNormAt_le_of_forall_jetNorm_le [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) (B : ℝ) :
    ∃ B' : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ s : Π y, PowerBundle P k y,
      (∀ y, ContDiffAt ℝ (r + 1 : ℕ) (D.reading k y s) 0 ∧
        ContDiffAt ℝ r (D.dbarReading k y s) 0) →
      (∀ y, D.jetNorm k (r + 1) s y ≤ B ∧ D.dbarJetNorm k r s y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
      ∀ (x : M), ∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
        ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) z ∧
        jetNormAt ℝ (r + 1) (D.reading k x s) z ≤ B' ∧
        jetNormAt ℝ r (D.dbarReading k x s) z ≤ B' * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₃, hC₃, h₃⟩ :=
    D.exists_forall_jetNormAt_le_jetNorm_of_mem_ball hg hJ hα hρ₀ (11 / 10) (r + 1)
  obtain ⟨C₄, hC₄, h₄⟩ :=
    D.exists_forall_jetNormAt_le_jetNorm_of_mem_ball hg hJ hα hρ₀ (11 / 10) r
  refine ⟨max (C₃ * B) (C₄ * B), ?_⟩
  filter_upwards [h₃, h₄] with k h₃ h₄ s hs hsB x z hz
  set y := (D.chart k x).symm z
  have hdiff : ∀ᶠ v in 𝓝 0, DifferentiableAt ℝ (D.reading k y s) v :=
    ((hs y).1.eventually (by simp)).mono fun _ hv ↦ hv.differentiableAt (by simp)
  obtain ⟨hc, -, hb, -⟩ := h₃ x z hz s
  obtain ⟨-, -, -, hdb⟩ := h₄ x z hz s
  refine ⟨hc (hs y).1, ?_, ?_⟩
  · calc _ ≤ C₃ * D.jetNorm k (r + 1) s y := hb (hs y).1
      _ ≤ C₃ * B := by gcongr; exact (hsB y).1
      _ ≤ _ := le_max_left _ _
  · calc _ ≤ C₄ * D.dbarJetNorm k r s y := hdb hdiff (hs y).2
      _ ≤ C₄ * (B * (k : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr; exact (hsB y).2
      _ = C₄ * B * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ max (C₃ * B) (C₄ * B) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        gcongr; exact le_max_right _ _

/-- **Correcting one colour of a separated set of centres.** Let `M` be preconnected, Hausdorff and
boundaryless, with the metric `σ(·, J ·)`, let `α` be a connection form and `ρ₀ > 0`. For every
bound `B`, counting constant `C₀` and exponent `m` there are an exponent `p > 0`, `δ₀ > 0` and
constants `C₁`, `C₂` and `c₂ > 0` such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the
following holds for all large `k`. Let `T` be a finite set of centres with at most
`C₀ * (1 + ρ) ^ m` points at rescaled distance at most `ρ` from any point, for every `ρ ≥ 0`, whose
distinct points are at rescaled distance at least `R ≥ 0`. Let `s` be a section of
`PowerBundle P k` whose readings are `C²` and whose `∂̄` readings are `C¹` at the centre of every
chart, with `D.jetNorm k 2 s ≤ B` and `D.dbarJetNorm k 1 s ≤ B * k ^ (-1 / 2)` everywhere. Then
there are coefficients `w x` of norm at most `δ` on `T` such that
`transversalityQuantity J α k t y`, for `t = s - Σ_{x ∈ T} D.affinePeakSection k x (w x)`, is
* at least `ε / 4 - C₂ * δ * exp (-c₂ * R ^ 2)` at `y = (D.chart k x).symm z`, for `x ∈ T` and
  `‖z‖ ≤ 1`;
* at least the same quantity for `s` minus `C₁ * δ`, at every point `y`. -/
theorem exists_correction_of_separated [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (B C₀ : ℝ) (m : ℕ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∃ C₁ C₂ c₂ : ℝ, 0 < c₂ ∧ ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
        (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
        (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
        ∀ s : Π y, PowerBundle P k y,
        (∀ y, ContDiffAt ℝ 2 (D.reading k y s) 0 ∧ ContDiffAt ℝ 1 (D.dbarReading k y s) 0) →
        (∀ y, D.jetNorm k 2 s y ≤ B ∧ D.dbarJetNorm k 1 s y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : M → EuclideanSpace ℂ (Option ι), (∀ x ∈ T, ‖w x‖ ≤ δ) ∧
          (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
            δ / Real.log (1 / δ) ^ p / 4 - C₂ * δ * Real.exp (-c₂ * R ^ 2) ≤
              transversalityQuantity J α k (s - ∑ x' ∈ T, D.affinePeakSection k x' (w x'))
                ((D.chart k x).symm z)) ∧
          ∀ y : M, transversalityQuantity J α k s y - C₁ * δ ≤
            transversalityQuantity J α k (s - ∑ x' ∈ T, D.affinePeakSection k x' (w x')) y := by
  classical
  obtain ⟨B', HB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le hg hJ hα hρ₀ 1 B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ := D.exists_local_correction hg hα hρ₀ B'
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1
  obtain ⟨C₂, c₂, hc₂, Htail⟩ :=
    D.exists_jetNorm_sum_erase_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1 2
  refine ⟨p, hp, δ₀, hδ₀, C, C₂, c₂, hc₂, fun δ hδ hδδ₀ ↦ ?_⟩
  filter_upwards [H δ hδ hδδ₀, Hsum, Htail, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, D.eventually_forall_rescaledDist_symm_le_two hg hρ₀, HB',
    D.eventually_contDiffAt_reading_and_dbarReading_affinePeakSection hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection hρ₀]
    with k hloc hsum htail hk hk0 hdist hhyp hsm₁ hsm T R hR hT hsep s hs hsB
  have hs₁ (y : M) : DifferentiableAt ℝ (D.reading k y s) 0 :=
    (hs y).1.differentiableAt (by simp)
  obtain ⟨w, hw, hnear, hall⟩ := exists_forall_le_sub_sum_of_forall_le_sub
    (D.affinePeakSection k) (transversalityQuantity J α k) (D.jetNorm k 1)
    (fun y u ↦ DifferentiableAt ℝ (D.reading k y u) 0)
    (fun x ↦ (D.chart k x).symm '' closedBall 0 1) zero_le_one
    (fun y a t ha ht ↦ by
      have h := D.abs_transversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0 (t := -t) ha
        (by rw [reading_neg]; exact ht.neg)
      rw [jetNorm_neg, ← sub_eq_add_neg] at h
      linarith [(abs_le.1 h).1])
    hs₁ (fun x w _ y _ ↦ by
      rw [reading_sub]; exact (hs₁ y).sub ((hsm₁ x y w).1.differentiableAt (by simp)))
    (fun U _ w _ y ↦ (hsm U w y).1.differentiableAt (by simp))
    (fun x ↦
      have ⟨w, hw, hwQ⟩ := hloc x s (hhyp s hs hsB x)
      ⟨w, hw, by rintro _ ⟨z, hz, rfl⟩; exact hwQ z hz⟩)
    (fun w hw x hx y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := hy
      exact htail T R hR hT hsep x hx _ (hdist x z
        (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))))
        δ w hδ.le fun x' _ ↦ hw x')
    (fun w hw y ↦ (hsum y T (hT y) δ w hδ.le fun x _ ↦ hw x).1)
  exact ⟨w, fun x _ ↦ hw x, fun x hx z hz ↦ by
    simpa using hnear x hx _ (Set.mem_image_of_mem _ hz), fun y ↦ by simpa using hall y⟩

section Iteration

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The iteration over the colours `c : M → Fin N` of a finite set `S` of centres, for one `k`:
colour `j` is corrected with coefficients of size `δ j`, by `hcorr`, which is the conclusion of
`exists_correction_of_separated` for `δ j`, and the lower bound `b j` holds near the centres of
the colours below `j`. It is `exists_forall_le_sub_sum_of_coloring` for the corrections
`D.affinePeakSection k x w`, starting from `0`, the transversality quantity and the sets of
centres at pairwise rescaled distance at least `R`. -/
private theorem exists_forall_le_transversalityQuantity_of_coloring [∀ y, Nonempty (P y)]
    {k : ℕ} {S : Finset M}
    {N : ℕ} (c : M → Fin N) {B C₁ C₂ c₂ R : ℝ} {p : ℕ} {b δ : ℕ → ℝ}
    (hδ0 : ∀ j, 0 < δ j) (hδ : ∀ j, δ j ≤ 1) (hold : ∀ j, b (j + 1) ≤ b j - C₁ * δ j)
    (hnew : ∀ j < N,
      b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p / 4 - C₂ * δ j * Real.exp (-c₂ * R ^ 2))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → R ≤ rescaledDist I k x x')
    (hsm : ∀ (U : Finset M) (w : M → EuclideanSpace ℂ (Option ι)) (y : M),
      ContDiffAt ℝ ∞ (D.reading k y (∑ x ∈ U, D.affinePeakSection k x (w x))) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (∑ x ∈ U, D.affinePeakSection k x (w x))) 0)
    (hB : ∀ U ⊆ S, ∀ w : M → EuclideanSpace ℂ (Option ι), (∀ x ∈ U, ‖w x‖ ≤ 1) → ∀ y,
      D.jetNorm k 2 (∑ x ∈ U, D.affinePeakSection k x (w x)) y ≤ B ∧
        D.dbarJetNorm k 2 (∑ x ∈ U, D.affinePeakSection k x (w x)) y ≤
          B * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hcorr : ∀ j < N, ∀ T ⊆ S, (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
      ∀ s : Π y, PowerBundle P k y,
      (∀ y, ContDiffAt ℝ 2 (D.reading k y s) 0 ∧ ContDiffAt ℝ 1 (D.dbarReading k y s) 0) →
      (∀ y, D.jetNorm k 2 s y ≤ B ∧ D.dbarJetNorm k 1 s y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
      ∃ w : M → EuclideanSpace ℂ (Option ι), (∀ x ∈ T, ‖w x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
          δ j / Real.log (1 / δ j) ^ p / 4 - C₂ * δ j * Real.exp (-c₂ * R ^ 2) ≤
            transversalityQuantity J α k (s - ∑ x' ∈ T, D.affinePeakSection k x' (w x'))
              ((D.chart k x).symm z)) ∧
        ∀ y : M, transversalityQuantity J α k s y - C₁ * δ j ≤
          transversalityQuantity J α k (s - ∑ x' ∈ T, D.affinePeakSection k x' (w x')) y) :
    ∃ w : M → EuclideanSpace ℂ (Option ι), (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
        b N ≤ transversalityQuantity J α k (-∑ x ∈ S, D.affinePeakSection k x (w x))
          ((D.chart k x).symm z) := by
  classical
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sub_sum_of_coloring (D.affinePeakSection k)
    (transversalityQuantity J α k) (fun x ↦ (D.chart k x).symm '' closedBall 0 1)
    (fun T ↦ ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') c (u₀ := 0)
    (e := fun j ↦ C₁ * δ j) hδ0 (fun j _ ↦ hold j) hnew
    (fun j _ ↦ Finset.forall_mem_filter_val_eq_of_forall_eq hsep j)
    (fun j hj T hT hsepT U hUS w hw ↦ by
      rw [zero_sub]
      obtain ⟨w', hw', hT', hall⟩ := hcorr j hj T hT hsepT _
        (fun y ↦
          have h := D.contDiffAt_reading_and_dbarReading_neg (hsm U w y)
          ⟨h.1.of_le (by simp), h.2.of_le (by simp)⟩)
        (fun y ↦ by
          rw [jetNorm_neg, dbarJetNorm_neg]
          have h := hB U hUS w (fun x hx ↦ (hw x hx).trans (hδ _)) y
          exact ⟨h.1, (D.dbarJetNorm_mono k _ y (by norm_num : 1 ≤ 2)).trans h.2⟩)
      exact ⟨w', hw', fun x hx _ ⟨z, hz, hy⟩ ↦ hy ▸ hT' x hx z hz, fun _ _ y _ ↦ hall y⟩)
  exact ⟨w, fun x hx ↦ (hw x hx).trans (hδ _), fun x hx z hz ↦ by
    simpa only [zero_sub] using hlow x hx _ (Set.mem_image_of_mem _ hz)⟩

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **The colouring step for all large `k`.** Let `M` be compact, Hausdorff and preconnected, with
the metric `σ(·, J ·)`, let `D` have radius `ρ₀ > 0`, and let `r > 0` be a cover radius. There is
a counting constant `C₀` with the following property. Fix a separation `R ≥ 1`, an antitone
sequence of lower bounds `b`, a quantity `Q k S w y` of coefficients `w : M → W` on a finite set
`S` of centres at the point `y`, a property `Ψ k S w` of the coefficients, such as a bound on
their norms, and a property `Φ j k T` of the colour `j` and a set `T` of centres, such as the
conclusion of a one-colour correction. Write `m` for the real dimension of `StdSpace ι` and
`N₀ = ⌈C₀ * R ^ m⌉₊`. Suppose that
* for each `j < N₀`, for all large `k`, `Φ j k T` holds for every finite `T` with at most
  `C₀ * (1 + ρ) ^ m` points at rescaled distance at most `ρ` from any point and whose distinct
  points are at rescaled distance at least `R`;
* for all large `k`, for every finite `S` with that counting bound and every colouring of `S` by
  `N ≤ N₀` colours in which distinct centres of one colour are at rescaled distance at least `R`,
  if `Φ j k T` holds for every colour `j < N` and every such `R`-separated `T ⊆ S`, then some
  coefficients `w` with `Ψ k S w` make `Q` at least `b N` on the images of the closed ball of
  radius `r` in the charts at the centres of `S`.

Then, for all large `k`, there are a finite set `S` with the counting bound and coefficients `w`
with `Ψ k S w` such that `Q` is at least `b N₀` everywhere. The set `S` and its colourings are
those of `exists_separated_chart_cover_coloring` for the cover radius `r`. -/
theorem exists_eventually_forall_le_of_coloring [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hρ₀ : 0 < ρ₀) {r : ℝ} (hr : 0 < r) :
    ∃ C₀ : ℝ, ∀ {W : Type*} {R : ℝ} {b : ℕ → ℝ} (Φ : ℕ → ℕ → Finset M → Prop)
      (Ψ : ℕ → Finset M → (M → W) → Prop)
      (Q : ℕ → Finset M → (M → W) → M → ℝ), 1 ≤ R → Antitone b →
      (∀ j < ⌈C₀ * R ^ Module.finrank ℝ (StdSpace ι)⌉₊, ∀ᶠ k : ℕ in Filter.atTop,
        ∀ T : Finset M, (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
            C₀ * (1 + ρ) ^ Module.finrank ℝ (StdSpace ι)) →
        (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') → Φ j k T) →
      (∀ᶠ k : ℕ in Filter.atTop, ∀ S : Finset M, (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
            C₀ * (1 + ρ) ^ Module.finrank ℝ (StdSpace ι)) →
        ∀ N ≤ ⌈C₀ * R ^ Module.finrank ℝ (StdSpace ι)⌉₊, ∀ c : M → Fin N,
        (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → R ≤ rescaledDist I k x x') →
        (∀ j < N, ∀ T ⊆ S, (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
          Φ j k T) →
        ∃ w : M → W, Ψ k S w ∧
          ∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) r, b N ≤ Q k S w ((D.chart k x).symm z)) →
      ∀ᶠ k : ℕ in Filter.atTop, ∃ S : Finset M,
        (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
            C₀ * (1 + ρ) ^ Module.finrank ℝ (StdSpace ι)) ∧
        ∃ w : M → W, Ψ k S w ∧ ∀ y, b ⌈C₀ * R ^ Module.finrank ℝ (StdSpace ι)⌉₊ ≤ Q k S w y := by
  obtain ⟨r₀, -, C₀, hnet⟩ := D.exists_separated_chart_cover_coloring hg hρ₀ hr
  refine ⟨C₀, fun {W} {R b} Φ Ψ Q hR hbanti hΦ hiter ↦ ?_⟩
  set N₀ := ⌈C₀ * R ^ Module.finrank ℝ (StdSpace ι)⌉₊
  filter_upwards [Filter.eventually_all.2 fun j : Fin N₀ ↦ hΦ j j.isLt, hiter,
    Filter.eventually_ge_atTop (max k₀ 1)] with k hΦk hiterk hk
  obtain ⟨S, -, hcover, hcount, hcol⟩ := hnet hk
  obtain ⟨N, hN, c, hc⟩ := hcol hR
  have hNN₀ : N ≤ N₀ := by exact_mod_cast hN.trans (Nat.le_ceil _)
  obtain ⟨w, hw, hlow⟩ := hiterk S hcount N hNN₀ c hc fun j hj T hT hsep ↦
    hΦk ⟨j, hj.trans_le hNN₀⟩ T
      (fun y ↦ card_filter_rescaledDist_le_of_subset hT (hcount y)) hsep
  refine ⟨S, hcount, w, hw, fun y ↦ ?_⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := hcover y
  exact (hbanti hNN₀).trans (hlow x hx z hz)

/-- **Global uniform transversality.** Let `M` be compact, Hausdorff, preconnected and
boundaryless, with the metric `g(u, w) = σ(u, J w)`, let `α` be a connection form and let `D` be
rescaled unitary charts of radius `ρ₀ > 0`. There are an asymptotically holomorphic sequence `s`
of sections, `s k` of `PowerBundle P k`, and `η > 0` such that `s` is uniformly transverse with
constant `η`: for all large `k` and every point `y`,
`η ≤ max ‖s k y‖ ((2π k)^(-1/2) ‖∂ (s k) y‖)`.

Milestone: *Global uniform transversality of asymptotically holomorphic sections*. -/
theorem exists_isUniformlyTransverse [CompactSpace M] [T2Space M] [I.Boundaryless]
    [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y, D.IsAsymptoticallyHolomorphic s ∧
      ∃ η > 0, IsUniformlyTransverse J α η s := by
  classical
  set m := Module.finrank ℝ (StdSpace ι)
  obtain ⟨C₀, hcol⟩ := D.exists_eventually_forall_le_of_coloring hg hρ₀ one_pos
  obtain ⟨B, hBk⟩ := D.exists_jetNorm_sum_affinePeakSection_le_of_subset hg hJ hα hρ₀ C₀ m 2
  obtain ⟨p, -, δ₀, hδ₀, C₁, C₂, c₂, hc₂, Hcorr⟩ :=
    D.exists_correction_of_separated hg hJ hα hρ₀ B C₀ m
  obtain ⟨R, hR, b, δ, hb, -, hbanti, hδ, hold, hnew⟩ :=
    exists_coloring_iteration_constants p m C₁ C₂ hδ₀ hc₂ C₀
  have hgood := hcol _ (fun _ S w ↦ ∀ x ∈ S, ‖w x‖ ≤ 1) (fun k S w y ↦
      transversalityQuantity J α k
      (-∑ x ∈ S, D.affinePeakSection k x (w x)) y) hR hbanti
    (fun j _ ↦ (Hcorr (δ j) (hδ j).1 (hδ j).2.1).mono fun k h T hT ↦ h T R (by linarith) hT)
    (by
      filter_upwards [hBk, D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection
        hρ₀] with k hBk hsm S hS N hN c hc hcorr
      exact exists_forall_le_transversalityQuantity_of_coloring D c (fun j ↦ (hδ j).1)
        (fun j ↦ (hδ j).2.2) hold
        (fun j hj ↦ hnew j (Nat.lt_ceil.1 (hj.trans_le hN))) hc hsm
        (hBk S hS) hcorr)
  -- Choose the centres and the coefficients for each `k`.
  obtain ⟨S, hSw⟩ := hgood.choice
  obtain ⟨w, hw⟩ := (hSw.mono fun _ h ↦ h.2).choice
  exact ⟨fun k ↦ -∑ x ∈ S k, D.affinePeakSection k x (w k x),
    (D.isAsymptoticallyHolomorphic_sum_affinePeakSection hg hJ hα hρ₀ S w zero_le_one
      (hSw.mono fun _ h ↦ h.1) (hw.mono fun _ h ↦ h.1)).neg, _, hb _,
    isUniformlyTransverse_def.2 (hw.mono fun _ h ↦ h.2)⟩

end Iteration

end RescaledUnitaryCharts

end SymplecticGeometry

end
