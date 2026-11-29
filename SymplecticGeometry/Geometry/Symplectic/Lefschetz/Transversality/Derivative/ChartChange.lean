/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
public import SymplecticGeometry.Analysis.Complex.QuotientDel.BadParameters
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# Swapping the pair, changes of chart, and `C²` perturbations for `∂` of the quotient

The swap of the pair, the change of the chart, and the stability of uniform transversality
in the sense of `∂` of the pencil quotient under perturbations small in `C²`, which uses
the swap.

Swapping the two components of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` inverts
the reading of its pencil quotient in every chart
(`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_swap`). Since
`∂(1 / f) = -f⁻² ∂f` (`SymplecticGeometry.flatDelWith_inv`), the reading of `∂` of the quotient of
the swapped pair is that of `s` times `-g ^ 2`, where `g` is the reading of the quotient of the
swapped pair, at every point where the readings of both components are differentiable and
nonzero (`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_swap`). Its derivative
follows by the product rule
(`SymplecticGeometry.RescaledUnitaryCharts.hasFDerivAt_quotientDelReading_swap`), and so does
its complex-linear part
(`RescaledUnitaryCharts.complexLinearPartContinuousLinearMap_fderiv_quotientDelReading_swap`).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_swap`: for
  `c > 0` and `B` there is `C ≥ 1` such that, where both components of `s` have norm at least `c`
  at `y` and the readings of both in the chart centred at `y` are `C²` at `0` with `1`-jet norms
  at most `B`, a lower bound `θ` on the transversality quantity of `∂` of the quotient of `s` at
  `y` gives the lower bound `θ / C` on that of the swapped pair.
* `RescaledUnitaryCharts.exists_isUniformlyTransverseQuotientDel_add_of_jetNorm_le`:
  given a bound `B` on the `2`-jets of the readings of the components of `s k`, there is `C ≥ 1`
  such that adding `t` whose components have `2`-jet norms at most `δ ≤ ε / C` turns uniform
  transversality with constants `ε` and `η` into uniform transversality of `s + t` with
  constants `2 * ε` and `η / C - C * δ`.

The value at `0` of the reading `-g ^ 2 • u` of `∂` of the swapped quotient is
`-g(0) ^ 2 • u 0`, and the complex-linear part of its derivative there is `-g(0) ^ 2` times that
of `du_0` plus a rank-one map `e ⊗ u 0` with `‖e‖` bounded. Since `|g(0)|` is bounded below, the
general estimate `ContinuousLinearMap.exists_div_le_maxNormInvRightInverseNorm_smul_add_smulRight`
gives the constant. This is the comparison of `s¹ / s⁰` with
`s⁰ / s¹` behind the symmetry of Donaldson's transversality condition for the derivative of the
pencil map in the two affine charts of `ℂP¹` [Donaldson1999] (see also [Auroux1997]).

For the stability result, a point `y` where `2 * ε ≤ ‖(s + t) y‖ ≤ 2 * ‖((s + t) y).1‖` has
`ε ≤ ‖s y‖` and `ε / 2 ≤ ‖(s y).1‖`, since `‖t y‖ ≤ ε / 4`. There the lower bound for `s` holds,
either directly or, where the second component of `s` dominates, through the swap lemma applied
to the swapped pair; `abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm` then passes it
to `s + t`. The second half of the predicate is the first one for the swapped pairs
(`isUniformlyTransverseQuotientDel_swap`).

## Changes of chart

The unitary frames cancel in the quotient, so the readings of the pencil quotient in the charts
centred at `x` and `y` differ by the transition `τ` between them
(`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_eventuallyEq_comp_chartTransition`).
Let `q` be the reading in the chart at `x`, `z` a point with `‖z‖ ≤ 1` and
`y = (D.chart k x)⁻¹ z`. Through the transition `τ'` from the chart at `x` to that at `y`,
which sends `z` to `0`, the derivative `dq_z` is `dq^y_0 ∘ dτ'_z`, and `dτ'_z` is complex
linear from `J_x(z)` to `J₀`. So the complex-linear part of `dq_z` for `J_x(z)` is the flat `∂`
of the reading at `y` at `0` composed with `dτ'_z`, whose norm is at most `√2` on a comparison
radius, and the flat `∂` of `q` at `z`, for `J₀`, differs from it by at most
`½ ‖dq_z‖ ‖J_x(z) - J₀‖`
(`TauCeti.IsComplexLinear.complexLinearPart_comp_right` and
`TauCeti.norm_complexLinearPart_apply_sub_complexLinearPart_apply_le`). This is the pointwise
bound `SymplecticGeometry.RescaledUnitaryCharts.norm_flatDel_quotientReading_le`. The error term
is `O(k ^ (-1/2))` where the readings of the pair have bounded `1`-jets and that of the first
component is bounded below, which gives
`RescaledUnitaryCharts.exists_norm_quotientDel_le_norm_quotientDelReading_chart_symm_zero`,
in the coordinates of `TauCeti.complexToRealEuclideanIsometry ι` where
`SymplecticGeometry.quotientDel` lives. The argument adapts the proof of
`SymplecticGeometry.RescaledUnitaryCharts.norm_delReading_le_mul_norm_delReading_chart_symm_zero`
for the reading of `∂` of a section, with the additive term from the change of structure.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology
open Metric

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

/-- Swapping the two components of the pair inverts the reading of the pencil quotient, as it
inverts the quotient itself (`SymplecticGeometry.pencilQuotient_swap`). -/
@[simp]
theorem quotientReading_swap (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (z : StdSpace ι) :
    D.quotientReading k x (fun y ↦ (s y).swap) z = (D.quotientReading k x s z)⁻¹ := by
  simp only [quotientReading_def, Prod.fst_swap, Prod.snd_swap, inv_div]

/-- **The reading of `∂` of the quotient of the swapped pair.** At a point `z` where the readings
of both components of the pair are differentiable and nonzero, the reading of `∂` of the pencil
quotient of the swapped pair is `-g ^ 2` times that of the pair, where `g` is the reading at `z`
of the quotient of the swapped pair: `∂(1 / f) = -f⁻² ∂f`. -/
theorem quotientDelReading_swap [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (h₁ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).1)) z)
    (h₂ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).2)) z)
    (hne₁ : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hne₂ : D.reading k x (fun y ↦ (s y).2) z ≠ 0) :
    D.quotientDelReading k x (fun y ↦ (s y).swap) z =
      -(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2) • D.quotientDelReading k x s z := by
  have hq : D.quotientReading k x (fun y ↦ (s y).swap) = fun w ↦ (D.quotientReading k x s w)⁻¹ :=
    funext (D.quotientReading_swap k x s)
  have hne : D.quotientReading k x s z ≠ 0 := by
    rw [quotientReading_def]; exact div_ne_zero hne₂ hne₁
  rw [quotientDelReading_def, quotientDelReading_def, Function.comp_apply, Function.comp_apply, hq,
    flatDelWith_inv (D.differentiableAt_quotientReading h₁ h₂ hne₁) hne]
  ext i
  simp

/-- **The derivative of the reading of `∂` of the quotient of the swapped pair.** On a boundaryless
manifold, at a point `z` of the target of the chart where the readings of both components of the
pair are `C²` and nonzero, the reading of `∂` of the quotient of the swapped pair has derivative
`-g ^ 2 • du + (-2 g dg) ⊗ u` at `z`, where `u` is the reading of `∂` of the quotient of the pair
and `g` the reading of the quotient of the swapped pair. -/
theorem hasFDerivAt_quotientDelReading_swap [I.Boundaryless] [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target)
    (h₁ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).1)) z)
    (h₂ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).2)) z)
    (hne₁ : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hne₂ : D.reading k x (fun y ↦ (s y).2) z ≠ 0) :
    HasFDerivAt (D.quotientDelReading k x (fun y ↦ (s y).swap))
      (-(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2 •
          fderiv ℝ (D.quotientDelReading k x s) z) +
        (-((2 * D.quotientReading k x (fun y ↦ (s y).swap) z) •
          fderiv ℝ (D.quotientReading k x (fun y ↦ (s y).swap)) z)).smulRight
          (D.quotientDelReading k x s z)) z := by
  set g := D.quotientReading k x (fun y ↦ (s y).swap)
  have hu : DifferentiableAt ℝ (D.quotientDelReading k x s) z :=
    (D.contDiffAt_quotientDelReading (n := 1) hz (by exact_mod_cast h₁)
      (by exact_mod_cast h₂) hne₁).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g z :=
    (D.contDiffAt_quotientReading (s := fun y ↦ (s y).swap) h₂ h₁ hne₂).differentiableAt
      (by simp)
  -- Near `z`, the reading for the swapped pair is `-g ^ 2` times that for the pair.
  have hev : (fun w ↦ (-(g w ^ 2)) • D.quotientDelReading k x s w) =ᶠ[nhds z]
      D.quotientDelReading k x (fun y ↦ (s y).swap) := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp),
      h₁.continuousAt.eventually_ne hne₁, h₂.continuousAt.eventually_ne hne₂]
      with w hw₁ hw₂ hw₁' hw₂'
    exact (D.quotientDelReading_swap (hw₁.differentiableAt (by simp))
      (hw₂.differentiableAt (by simp)) hw₁' hw₂').symm
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev.symm
  refine (((hg.hasFDerivAt.pow 2).neg).fun_smul hu.hasFDerivAt).congr_fderiv ?_
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.neg_apply, neg_smul]

/-- **The complex-linear part of the derivative of the reading of `∂` of the swapped quotient.**
Under the hypotheses of `hasFDerivAt_quotientDelReading_swap`, the complex-linear part (for `J₀`
and multiplication by `i`) of the derivative at `z` of the reading of `∂` of the quotient of the
swapped pair is `-g ^ 2` times that of `du`, plus the rank-one map `A(-2 g dg) ⊗ u`, where `u` is
the reading of `∂` of the quotient of the pair, `g` the reading of the quotient of the swapped
pair, and `A(-2 g dg)` the complex-linear part of `-2 g dg`, all at `z`. -/
theorem complexLinearPartContinuousLinearMap_fderiv_quotientDelReading_swap [I.Boundaryless]
    [DecidableEq ι] {k : ℕ} {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (h₁ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).1)) z)
    (h₂ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).2)) z)
    (hne₁ : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hne₂ : D.reading k x (fun y ↦ (s y).2) z ≠ 0) :
    complexLinearPartContinuousLinearMap
        (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x (fun y ↦ (s y).swap)) z) =
      -(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2) • complexLinearPartContinuousLinearMap
          (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) z) +
        (complexLinearPartContinuousLinearMap
          (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
          (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
          (-((2 * D.quotientReading k x (fun y ↦ (s y).swap) z) •
            fderiv ℝ (D.quotientReading k x (fun y ↦ (s y).swap)) z))).smulRight
          (D.quotientDelReading k x s z) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [(D.hasFDerivAt_quotientDelReading_swap hz h₁ h₂ hne₁ hne₂).fderiv]
  simp only [complexLinearPartContinuousLinearMap_apply_apply, TauCeti.complexLinearPart_apply,
    coe_coe, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply, add_apply, neg_apply,
    smul_apply, smulRight_apply, map_add, smul_eq_mul, Complex.real_smul]
  module

/-- **Swapping the pair in the transversality quantity of `∂` of the quotient.** On a boundaryless
manifold, for `c > 0` and `B` there is a constant `C ≥ 1`, independent of `k ≥ k₀`, of the point
`y` and of the pair `s`, with the following property. Let both components of `s` have norm at
least `c` at `y`, and let their readings in the chart centred at `y` be `C²` at `0` with `1`-jet
norms at most `B` there. Then every lower bound `θ` on the transversality quantity of `∂` of the
pencil quotient of `s` at `y` gives the lower bound `θ / C` on that of the swapped pair. -/
theorem le_quotientDelTransversalityQuantity_swap [I.Boundaryless] [DecidableEq ι] {c : ℝ}
    (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ (y : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 →
      D.jetNorm k 1 (fun y ↦ (s y).1) y ≤ B → D.jetNorm k 1 (fun y ↦ (s y).2) y ≤ B →
      c ≤ ‖(s y).1‖ → c ≤ ‖(s y).2‖ → ∀ {θ : ℝ},
      θ ≤ D.quotientDelTransversalityQuantity k s y →
      θ / C ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s y).swap) y := by
  -- The constants: `b` bounds the readings, `K` the error term, and `a ≤ ‖g 0‖ ^ 2`.
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 1 hc (max B c)
  set b := max B c
  have hb : 0 < b := lt_max_of_lt_right hc
  set K := 2 * (b / c) * max Q 0
  set a := (c / b) ^ 2
  obtain ⟨C, hC, hCθ⟩ :=
    exists_div_le_maxNormInvRightInverseNorm_smul_add_smulRight (𝕜' := ℂ) (E := StdSpace ι)
      (F := EuclideanSpace ℂ ι) (complexToRealEuclideanIsometry ι).toLinearEquiv.finrank_eq.symm
      (by positivity : 0 < a) K
  refine ⟨C, hC, fun {k} hk y s hs₁ hs₂ hB₁ hB₂ hc₁ hc₂ θ hθ ↦ ?_⟩
  rw [quotientDelTransversalityQuantity_def] at hθ ⊢
  -- Bounds at `0` on the reading `g = r₁ / r₂` of the quotient of the swapped pair.
  simp only [jetNorm_def] at hB₁ hB₂
  set r₁ := D.reading k y fun y ↦ (s y).1
  set r₂ := D.reading k y fun y ↦ (s y).2
  set g := D.quotientReading k y fun y ↦ (s y).swap
  set u := D.quotientDelReading k y s
  set w := D.quotientDelReading k y fun y ↦ (s y).swap
  have hz := D.zero_mem_chart_target hk y
  have hn₁ : ‖r₁ 0‖ = ‖(s y).1‖ := by rw [norm_reading, D.chart_symm_zero hk y]
  have hn₂ : ‖r₂ 0‖ = ‖(s y).2‖ := by rw [norm_reading, D.chart_symm_zero hk y]
  have hne₁ : r₁ 0 ≠ 0 := norm_pos_iff.1 (by rw [hn₁]; linarith)
  have hne₂ : r₂ 0 ≠ 0 := norm_pos_iff.1 (by rw [hn₂]; linarith)
  have hb₁ : ‖r₁ 0‖ ≤ b := (norm_le_jetNormAt 1 r₁ 0).trans (hB₁.trans (le_max_left _ _))
  have hb₂ : ‖r₂ 0‖ ≤ b := (norm_le_jetNormAt 1 r₂ 0).trans (hB₂.trans (le_max_left _ _))
  have hgq : g = fun z ↦ r₁ z / r₂ z := funext fun z ↦ by
    simp only [g, quotientReading_def, Prod.fst_swap, Prod.snd_swap, r₁, r₂]
  have hg0 : ‖g 0‖ = ‖r₁ 0‖ / ‖r₂ 0‖ := by rw [hgq, norm_div]
  have hga : a ≤ ‖g 0‖ ^ 2 := by
    rw [hg0]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div₀ (norm_nonneg _) (hn₁ ▸ hc₁) (by linarith) hb₂) 2
  have hgb : ‖g 0‖ ≤ b / c := by
    rw [hg0]
    exact div_le_div₀ hb.le hb₁ hc (by linarith)
  have hdg : ‖fderiv ℝ g 0‖ ≤ max Q 0 := by
    refine (norm_fderiv_le_jetNormAt le_rfl g 0).trans (le_trans ?_ (le_max_left _ _))
    rw [hgq]
    exact hQ (hs₁.of_le (by norm_num)) (hs₂.of_le (by norm_num)) (hB₁.trans (le_max_left _ _))
      (hB₂.trans (le_max_left _ _)) (by linarith)
  -- The value at `0` of the reading for the swapped pair, and the size of the rank-one term of
  -- its derivative.
  have hw0 : w 0 = -(g 0 ^ 2) • u 0 :=
    D.quotientDelReading_swap (hs₁.differentiableAt (by simp)) (hs₂.differentiableAt (by simp))
      hne₁ hne₂
  set h' := -((2 * g 0) • fderiv ℝ g 0)
  have hh' : ‖h'‖ ≤ K := by
    rw [norm_neg, norm_smul, norm_mul, Complex.norm_two, show K = 2 * (b / c * max Q 0) by ring,
      mul_assoc]
    gcongr
  have hE : ‖complexLinearPartContinuousLinearMap
      (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) h'‖ ≤ K :=
    (norm_complexLinearPartContinuousLinearMap_le (fun v ↦ (norm_stdComplexStructure v).le)
      (fun w ↦ by simp) _).trans hh'
  -- The value is `-g(0) ^ 2 • u 0`, and the complex-linear part of the derivative is `-g(0) ^ 2`
  -- times that of `du_0` plus that rank-one term: the general estimate applies.
  rw [hw0, D.complexLinearPartContinuousLinearMap_fderiv_quotientDelReading_swap hz hs₁ hs₂ hne₁
    hne₂]
  exact hCθ (by rwa [norm_neg, norm_pow]) hE hθ

/-! ### Changes of chart -/

/-- **The reading of the pencil quotient under a change of chart.** Near each point `w` of the
source of the transition `τ` from the chart centred at `y` to the chart centred at `x`, the
reading of the pencil quotient in the chart at `y` is its reading in the chart at `x` composed
with `τ`: both are the pencil quotient read through the inverse charts, since the unitary frames
cancel in the quotient. -/
theorem quotientReading_eventuallyEq_comp_chartTransition {k : ℕ} {x y : M}
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {w : StdSpace ι}
    (hw : w ∈ (D.chartTransition k x y).source) :
    D.quotientReading k y s =ᶠ[𝓝 w] D.quotientReading k x s ∘ D.chartTransition k x y := by
  filter_upwards [(D.chartTransition k x y).open_source.mem_nhds hw] with w' hw'
  rw [Function.comp_apply, D.quotientReading_eq_pencilQuotient,
    D.quotientReading_eq_pencilQuotient, chartTransition_apply]
  exact congrArg (pencilQuotient k s) ((D.chart k x).left_inv
    (D.mem_chartTransition_source_iff.1 hw').2).symm

/-- **The flat `∂` of the quotient at `z` is bounded by its reading at the centre `y`.** Let
`k ≥ k₀`, `ρ₁ ≤ ρ₀` a comparison radius for the chart centred at `x` (`IsComparisonRadius`), `z` a
point of the ball of radius `ρ₁ * √k`, `y = (D.chart k x)⁻¹ z`, and `s` a pair whose quotient
reading `q` in the chart at `x` is differentiable at `z`. Then the flat `∂` of `q` at `z` has norm
at most `√2` times that of the flat `∂` of the quotient reading in the chart at `y` at `0`, plus
`½ ‖dq_z‖ ‖J_x(z) - J₀‖`, where `J_x` is `J` pushed forward by the chart at `x` and
`J₀ = stdComplexStructure ι`. -/
theorem norm_flatDel_quotientReading_le {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {x : M}
    (hcmp : D.IsComparisonRadius k x ρ₁) {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k))
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hq : DifferentiableAt ℝ (D.quotientReading k x s) z) :
    ‖flatDel (D.quotientReading k x s) z‖ ≤
      √2 * ‖flatDel (D.quotientReading k ((D.chart k x).symm z) s) 0‖ +
        2⁻¹ * (‖fderiv ℝ (D.quotientReading k x s) z‖ *
          ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
            LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖) := by
  set y := (D.chart k x).symm z
  set q := D.quotientReading k x s
  set qy := D.quotientReading k y s
  set τ' := D.chartTransition k y x
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  set J₀ := LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  set J' := (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  -- The transitions `τ` from the chart at `y` and `τ'` back to it.
  have h0 : 0 ∈ (D.chartTransition k x y).source :=
    D.zero_mem_chartTransition_source hk ((D.chart k x).map_target hzt)
  have hzs : z ∈ τ'.source := D.mem_chartTransition_source_iff.2 ⟨hzt, D.mem_source hk y⟩
  have hτ'z : τ' z = 0 := D.chartTransition_chart_symm_apply_self hk x z
  have hqy : DifferentiableAt ℝ qy (τ' z) := by
    rw [hτ'z]
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (D.quotientReading_eventuallyEq_comp_chartTransition s h0)
    exact (D.chartTransition_symm_zero hk hzt ▸ hq).comp 0 (D.differentiableAt_chartTransition h0)
  -- The chain rule through `τ'`: `dq_z = dqy_0 ∘ dτ'_z`.
  set T := fderiv ℝ τ' z
  have hLT : fderiv ℝ q z = fderiv ℝ qy 0 ∘L T := by
    rw [(D.quotientReading_eventuallyEq_comp_chartTransition s hzs).fderiv_eq,
      fderiv_comp z hqy (D.differentiableAt_chartTransition hzs), hτ'z]
  -- `dτ'_z` is complex linear from `J_x(z)` to `J₀`, the structure at the centre of the chart at
  -- `y`, so the complex-linear part of `dq_z` for `J_x(z)` is the flat `∂` of `qy` at `0`
  -- composed with `dτ'_z`.
  have hT := D.isComplexLinear_fderiv_chartTransition hzs
  rw [hτ'z, show J.chartPushforward (D.chart k y).toOpenPartialHomeomorph 0 = J₀ from
    ContinuousLinearMap.ext (D.chartPushforward_zero hk y), LinearMap.coe_toContinuousLinearMap]
    at hT
  have hcov : complexLinearPart (Jx : StdSpace ι →ₗ[ℝ] StdSpace ι) J'
      (fderiv ℝ q z : StdSpace ι →ₗ[ℝ] ℂ) =
        (flatDel qy 0 : StdSpace ι →ₗ[ℝ] ℂ) ∘ₗ (T : StdSpace ι →ₗ[ℝ] StdSpace ι) := by
    rw [hLT, ContinuousLinearMap.toLinearMap_comp, hT.complexLinearPart_comp_right,
      toLinearMap_flatDel]
  have hJ' (w : ℂ) : ‖J' w‖ ≤ ‖w‖ := by simp [J', AlmostComplexStructure.ofComplexModule_apply]
  have hT2 : ‖T‖ ≤ √2 := D.norm_fderiv_chartTransition_chart_symm_le hk hcmp hzt hz
  rw [mul_comm √2, ← mul_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The flat `∂` of `q` at `z`, for `J₀`, differs from the complex-linear part for `J_x(z)` by
  -- the change of structure.
  have hchange := norm_complexLinearPart_apply_sub_complexLinearPart_apply_le J₀ Jx hJ'
    (fderiv ℝ q z) v
  rw [LinearMap.coe_toContinuousLinearMap, ← toLinearMap_flatDel, hcov, norm_sub_rev J₀] at hchange
  have h₁ : ‖flatDel qy 0 (T v)‖ ≤ ‖flatDel qy 0‖ * √2 * ‖v‖ :=
    mul_assoc ‖flatDel qy 0‖ √2 ‖v‖ ▸
      (flatDel qy 0).le_opNorm_of_le ((T.le_opNorm v).trans (by gcongr))
  have h := norm_le_norm_add_norm_sub' (flatDel q z v) (flatDel qy 0 (T v))
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_comp, Function.comp_apply] at hchange
  rw [add_mul, mul_assoc 2⁻¹]
  linarith [norm_sub_rev (flatDel q z v) (flatDel qy 0 (T v))]

/-- **The flat `∂` of the quotient at `z` is bounded by the reading at the centre `y`.** For
rescaled unitary charts of radius `ρ₀ > 0`, `c > 0` and `B`, there is `C ≥ 0` with the following
property, for all large `k`. Let `x` be a point, `z` a point with `‖z‖ ≤ 1`,
`y = (D.chart k x)⁻¹ z`, and `s` a pair whose components have readings `r₀` and `r₁` in the chart
at `x` that are `C¹` at `z`, with `1`-jet norms at most `B` there and `c ≤ ‖r₀ z‖`. Then, for
`e = complexToRealEuclideanIsometry ι`, the vector of Wirtinger derivatives of
`(r₁ ∘ e) / (r₀ ∘ e)` at `e⁻¹ z` has norm at most `C` times that of the reading of `∂` of the
pencil quotient of `s` in the chart at `y` at `0`, plus `C * k ^ (-1/2)`. -/
theorem exists_norm_quotientDel_le_norm_quotientDelReading_chart_symm_zero [DecidableEq ι]
    (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
      ContDiffAt ℝ 1 (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ 1 (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ 1 (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ 1 (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ →
      ‖quotientDel (D.reading k x (fun y ↦ (s y).2) ∘ complexToRealEuclideanIsometry ι)
          (D.reading k x (fun y ↦ (s y).1) ∘ complexToRealEuclideanIsometry ι)
          ((complexToRealEuclideanIsometry ι).symm z)‖ ≤
        C * ‖D.quotientDelReading k ((D.chart k x).symm z) s 0‖ +
          C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 1 hc B
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set C₀ := max (D.bound 1) 0
  set C := max √2 (max Q 0 * C₀)
  refine ⟨C, (Real.sqrt_nonneg 2).trans (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk hk1 x z hz s h₀ h₁ hB₀ hB₁ hc₀
  set e := complexToRealEuclideanIsometry ι
  set r₀ := D.reading k x fun y ↦ (s y).1
  set r₁ := D.reading k x fun y ↦ (s y).2
  set q := D.quotientReading k x s
  have hz₁ : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hk1)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz₁
  have hqfun : q = fun w ↦ r₁ w / r₀ w := funext (D.quotientReading_def k x s)
  have hq : ContDiffAt ℝ 1 q z :=
    D.contDiffAt_quotientReading h₀ h₁ (norm_pos_iff.1 (hc.trans_le hc₀))
  -- The derivative of the quotient at `z` is bounded by its `1`-jet norm, and the structure
  -- `J_x(z)` is within `C₀ * k ^ (-1/2)` of `J₀`.
  have hL : ‖fderiv ℝ q z‖ ≤ max Q 0 :=
    (norm_fderiv_le_jetNormAt le_rfl q z).trans
      (by rw [hqfun]; exact (hQ h₁ h₀ hB₁ hB₀ hc₀).trans (le_max_left _ _))
  have hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
      LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ ≤
        C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
    rw [← Real.inv_sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (le_max_right _ _) hz)
      (Real.sqrt_nonneg _)
  have hflat := D.norm_flatDel_quotientReading_le hρ₁₀ hk (hcmp hk x) hz₁
    (hq.differentiableAt one_ne_zero)
  -- The vector of Wirtinger derivatives has the norm of the flat `∂` of `q` at `z`.
  have hlhs : ‖quotientDel (r₁ ∘ e) (r₀ ∘ e) (e.symm z)‖ = ‖flatDel q z‖ := by
    have h : quotientDel (r₁ ∘ e) (r₀ ∘ e) (e.symm z) = WithLp.toLp 2 fun i ↦
        wirtingerDeriv (q ∘ e) (e.symm z) (EuclideanSpace.single i 1) := by
      rw [quotientDel_def, hqfun]
      simp only [Function.comp_def]
    rw [h, EuclideanSpace.norm_toLp_apply_single,
      norm_wirtingerDeriv_comp_complexToRealEuclideanIsometry, LinearIsometryEquiv.apply_symm_apply]
  rw [hlhs, D.norm_quotientDelReading_zero_eq_norm_flatDel hk]
  have hC₁ : √2 ≤ C := le_max_left _ _
  have hC₂ : max Q 0 * C₀ ≤ C := le_max_right _ _
  have hprod : 2⁻¹ * (‖fderiv ℝ q z‖ * ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
      LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖) ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    calc _ ≤ 1 * (max Q 0 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ))) := by
          gcongr
          · norm_num
      _ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [one_mul, ← mul_assoc]
          gcongr
  have := mul_le_mul_of_nonneg_right hC₁ (norm_nonneg (flatDel (D.quotientReading k
    ((D.chart k x).symm z) s) 0))
  linarith

/-! ### Adding a pair small in `C²` -/

/-- The step of `exists_isUniformlyTransverseQuotientDel_add_of_jetNorm_le` at one point `y`, for
the first component: where `2 * ε ≤ ‖(s + t) y‖ ≤ 2 * ‖((s + t) y).1‖`, the first component of
`s` has norm at least `ε / 2`, and the lower bound comes from that for `s` or, where the second
component of `s` dominates, from that for the swapped pair through
`le_quotientDelTransversalityQuantity_swap`. -/
private theorem exists_le_quotientDelTransversalityQuantity_add [I.Boundaryless]
    [DecidableEq ι] (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 → ∀ {η δ : ℝ} (y : M)
      (s t : Π y, PowerBundle P k y × PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).2) 0 →
      D.jetNorm k 2 (fun y ↦ (s y).1) y ≤ B → D.jetNorm k 2 (fun y ↦ (s y).2) y ≤ B →
      D.jetNorm k 2 (fun y ↦ (t y).1) y ≤ δ → D.jetNorm k 2 (fun y ↦ (t y).2) y ≤ δ →
      δ ≤ ε / C →
      (ε ≤ ‖s y‖ →
        (‖s y‖ ≤ 2 * ‖(s y).1‖ → η ≤ D.quotientDelTransversalityQuantity k s y) ∧
        (‖s y‖ ≤ 2 * ‖(s y).2‖ →
          η ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s y).swap) y)) →
      2 * ε ≤ ‖(s + t) y‖ → ‖(s + t) y‖ ≤ 2 * ‖((s + t) y).1‖ →
      η / C - C * δ ≤ D.quotientDelTransversalityQuantity k (s + t) y := by
  obtain ⟨Cs, hCs, hCsθ⟩ := D.le_quotientDelTransversalityQuantity_swap (c := ε / 2)
    (by positivity) B
  obtain ⟨C₁, hC₁⟩ := D.abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm hρ₀
    (c := ε / 2) (by positivity) B
  refine ⟨max 4 (max Cs C₁), le_max_left _ _,
    fun {k} hk hk0 η δ y s t hs₁ hs₂ ht₁ ht₂ hB₁ hB₂ hδ₁ hδ₂ hδ hs hst hst₁ ↦ ?_⟩
  set C := max 4 (max Cs C₁)
  have hC4 : 4 ≤ C := le_max_left _ _
  have hCs' : Cs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁' : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  -- The perturbation is small at `y`: `‖t y‖ ≤ m ≤ δ ≤ ε / 4`.
  set m := max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y)
  have hm : 0 ≤ m := (D.jetNorm_nonneg k 2 _ y).trans (le_max_left _ _)
  have hmδ : m ≤ δ := max_le hδ₁ hδ₂
  have hmε : m ≤ ε / 4 :=
    hmδ.trans (hδ.trans (div_le_div_of_nonneg_left hε.le (by norm_num) hC4))
  have h0 (r : Π y, PowerBundle P k y) : ‖r y‖ ≤ D.jetNorm k 2 r y :=
    (D.jetNorm_zero hk r y).ge.trans (D.jetNorm_mono k r y (by norm_num))
  have hty : ‖t y‖ ≤ m := by
    rw [Prod.norm_def]
    exact max_le_max (h0 fun y ↦ (t y).1) (h0 fun y ↦ (t y).2)
  have hn : ‖(s + t) y‖ ≤ ‖s y‖ + m := by
    rw [Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have hn₁ : ‖((s + t) y).1‖ ≤ ‖(s y).1‖ + m := by
    rw [Pi.add_apply, Prod.fst_add]
    exact (norm_add_le _ _).trans (by linarith [norm_fst_le (t y)])
  have hsε : ε ≤ ‖s y‖ := by linarith
  have hc₁ : ε / 2 ≤ ‖(s y).1‖ := by linarith
  -- A lower bound for `s` at `y`, from `s` itself or from the swapped pair.
  have hQs : min η (η / Cs) ≤ D.quotientDelTransversalityQuantity k s y := by
    rcases le_total ‖s y‖ (2 * ‖(s y).1‖) with h | h
    · exact (min_le_left _ _).trans ((hs hsε).1 h)
    · have h2 : ‖s y‖ ≤ 2 * ‖(s y).2‖ := by
        rw [Prod.norm_def] at h ⊢
        rcases le_total ‖(s y).1‖ ‖(s y).2‖ with h' | h'
        · rw [max_eq_right h']; linarith [norm_nonneg (s y).2]
        · rw [max_eq_left h'] at h; linarith
      have h := hCsθ hk y (fun y ↦ (s y).swap) (by simpa only [Prod.fst_swap] using hs₂)
        (by simpa only [Prod.snd_swap] using hs₁)
        (by simpa only [Prod.fst_swap] using
          (D.jetNorm_mono k (fun y ↦ (s y).2) y (by norm_num : 1 ≤ 2)).trans hB₂)
        (by simpa only [Prod.snd_swap] using
          (D.jetNorm_mono k (fun y ↦ (s y).1) y (by norm_num : 1 ≤ 2)).trans hB₁)
        (by rw [Prod.fst_swap]; linarith) (by rwa [Prod.snd_swap]) ((hs hsε).2 h2)
      simp only [Prod.swap_swap] at h
      exact (min_le_right _ _).trans h
  -- The change from `s` to `s + t`.
  have hQst : D.quotientDelTransversalityQuantity k s y - C₁ * m ≤
      D.quotientDelTransversalityQuantity k (s + t) y := by
    have h := hC₁ hk hk0 y s t hs₁ hs₂ ht₁ ht₂ hB₁ hB₂ hc₁
      ((le_max_left _ _ : _ ≤ m).trans (hmε.trans (by linarith)))
      ((le_max_right _ _ : _ ≤ m).trans (hmε.trans (by linarith)))
    linarith [(abs_le.1 h).1]
  have hCδ : C₁ * m ≤ C * δ := (mul_le_mul_of_nonneg_right hC₁' hm).trans
    (mul_le_mul_of_nonneg_left hmδ (by linarith))
  rcases le_or_gt 0 η with hη | hη
  · have h1 : η / C ≤ η / Cs := div_le_div_of_nonneg_left hη (by linarith) hCs'
    have h3 : η / C ≤ min η (η / Cs) := le_min (h1.trans (div_le_self hη hCs)) h1
    linarith
  · have : η / C < 0 := div_neg_of_neg_of_pos hη (by linarith)
    have : 0 ≤ C * δ := mul_nonneg (by linarith) (hm.trans hmδ)
    linarith [D.quotientDelTransversalityQuantity_nonneg k (s + t) y]

/-- **Condition 3 under `C²` perturbations.** On a boundaryless manifold, for `ρ₀ > 0`, `ε > 0`
and `B` there is a constant `C ≥ 1` with the following property. Let `s` be uniformly transverse
in the sense of `∂` of the pencil quotient with constants `ε` and `η`, and let, for `k` large and
every `y`, the readings in the chart centred at `y` of the components of `s k` and `t k` be `C²`
at `0`, those of `s k` with `2`-jet norms at most `B` and those of `t k` with `2`-jet norms at
most `δ`, where `δ ≤ ε / C`. Then `s + t` is uniformly transverse in the sense of `∂` of the
pencil quotient with constants `2 * ε` and `η / C - C * δ`. -/
theorem exists_isUniformlyTransverseQuotientDel_add_of_jetNorm_le [I.Boundaryless]
    [DecidableEq ι] (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {η δ : ℝ} {s t : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y},
      D.IsUniformlyTransverseQuotientDel ε η s →
      (∀ᶠ k in Filter.atTop, ∀ y : M,
        ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s k y).1) 0 ∧
          ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s k y).2) 0) →
      (∀ᶠ k in Filter.atTop, ∀ y : M,
        D.jetNorm k 2 (fun y ↦ (s k y).1) y ≤ B ∧ D.jetNorm k 2 (fun y ↦ (s k y).2) y ≤ B) →
      (∀ᶠ k in Filter.atTop, ∀ y : M,
        ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t k y).1) 0 ∧
          ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t k y).2) 0) →
      (∀ᶠ k in Filter.atTop, ∀ y : M,
        D.jetNorm k 2 (fun y ↦ (t k y).1) y ≤ δ ∧ D.jetNorm k 2 (fun y ↦ (t k y).2) y ≤ δ) →
      δ ≤ ε / C →
      D.IsUniformlyTransverseQuotientDel (2 * ε) (η / C - C * δ) (s + t) := by
  obtain ⟨C, hC, hCq⟩ := D.exists_le_quotientDelTransversalityQuantity_add hρ₀ hε B
  refine ⟨C, by linarith, fun {η δ s t} hs hsd hsB htd htδ hδ ↦ ?_⟩
  have hs' := D.isUniformlyTransverseQuotientDel_swap.2 hs
  rw [isUniformlyTransverseQuotientDel_def] at hs hs' ⊢
  filter_upwards [hs, hs', hsd, hsB, htd, htδ, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k hk hk' hsk hsBk htk htδk hk₀ hk0 y hy
  rw [Pi.add_apply] at hy ⊢
  refine ⟨fun h ↦ hCq hk₀ hk0 y (s k) (t k) (hsk y).1 (hsk y).2 (htk y).1 (htk y).2
    (hsBk y).1 (hsBk y).2 (htδk y).1 (htδk y).2 hδ (hk y) hy h, fun h ↦ ?_⟩
  -- The second half is the first for the swapped pairs.
  set s' : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦ (s k y).swap
  set t' : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦ (t k y).swap
  have hswap : (fun y ↦ ((s k + t k) y).swap) = s' + t' :=
    funext fun y ↦ Prod.ext (by simp [s', t']) (by simp [s', t'])
  have hn : ‖(s' + t') y‖ = ‖(s k + t k) y‖ := by
    rw [← hswap, Prod.norm_def, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]
  have h1 : ‖(s' + t') y‖ ≤ 2 * ‖((s' + t') y).1‖ := by
    rw [hn, ← hswap, Prod.fst_swap]
    exact h
  rw [hswap]
  exact hCq hk₀ hk0 y s' t' (by simpa only [s', Prod.fst_swap] using (hsk y).2)
    (by simpa only [s', Prod.snd_swap] using (hsk y).1)
    (by simpa only [t', Prod.fst_swap] using (htk y).2)
    (by simpa only [t', Prod.snd_swap] using (htk y).1)
    (by simpa only [s', Prod.fst_swap] using (hsBk y).2)
    (by simpa only [s', Prod.snd_swap] using (hsBk y).1)
    (by simpa only [t', Prod.fst_swap] using (htδk y).2)
    (by simpa only [t', Prod.snd_swap] using (htδk y).1)
    hδ (hk' y) (hn ▸ hy) h1

end RescaledUnitaryCharts

end SymplecticGeometry
