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

/-!
# Changing the order of the pair, and the chart, for `∂` of the quotient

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

## Main result

* `SymplecticGeometry.RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_swap`: for
  `c > 0` and `B` there is `C ≥ 1` such that, where both components of `s` have norm at least `c`
  at `y` and the readings of both in the chart centred at `y` are `C²` at `0` with `1`-jet norms
  at most `B`, a lower bound `θ` on the transversality quantity of `∂` of the quotient of `s` at
  `y` gives the lower bound `θ / C` on that of the swapped pair.

The value at `0` of the reading `-g ^ 2 • u` of `∂` of the swapped quotient is
`-g(0) ^ 2 • u 0`, and the complex-linear part of its derivative there is `-g(0) ^ 2` times that
of `du_0` plus a rank-one map `e ⊗ u 0` with `‖e‖` bounded. Since `|g(0)|` is bounded below, the
general estimate `ContinuousLinearMap.exists_div_le_maxNormInvRightInverseNorm_smul_add_smulRight`
gives the constant. This is the comparison of `s¹ / s⁰` with
`s⁰ / s¹` behind the symmetry of Donaldson's transversality condition for the derivative of the
pencil map in the two affine charts of `ℂP¹` [Donaldson1999] (see also [Auroux1997]).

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
`‖dq_z‖ * ‖J_x(z) - J₀‖`, which is `O(k ^ (-1/2))` where the readings of the pair have bounded
`1`-jets and that of the first component is bounded below. This gives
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

/-- **The flat `∂` of the quotient at `z` is bounded by the reading at the centre `y`.** On a
boundaryless manifold, for rescaled unitary charts of radius `ρ₀ > 0`, `c > 0` and `B`, there is
`C ≥ 0` with the following property, for all large `k`. Let `x` be a point, `z` a point with
`‖z‖ ≤ 1`, `y = (D.chart k x)⁻¹ z`, and `s` a pair whose components have readings `r₀` and `r₁`
in the chart at `x` that are `C¹` at `z`, with `1`-jet norms at most `B` there and
`c ≤ ‖r₀ z‖`. Then, for `e = complexToRealEuclideanIsometry ι`, the vector of Wirtinger
derivatives of `(r₁ ∘ e) / (r₀ ∘ e)` at `e⁻¹ z` has norm at most `C` times that of the reading of
`∂` of the pencil quotient of `s` in the chart at `y` at `0`, plus `C * k ^ (-1/2)`. -/
theorem exists_norm_quotientDel_le_norm_quotientDelReading_chart_symm_zero [I.Boundaryless]
    [DecidableEq ι] (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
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
  set y := (D.chart k x).symm z
  set r₀ := D.reading k x fun y ↦ (s y).1
  set r₁ := D.reading k x fun y ↦ (s y).2
  set q := D.quotientReading k x s
  set qy := D.quotientReading k y s
  set τ := D.chartTransition k x y
  set τ' := D.chartTransition k y x
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  set J₀ := LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  have hz₁ : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hk1)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz₁
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  have hne : r₀ z ≠ 0 := norm_pos_iff.1 (hc.trans_le hc₀)
  have hqfun : q = fun w ↦ r₁ w / r₀ w := funext (D.quotientReading_def k x s)
  -- The derivative `L` of the quotient at `z` is bounded by its `1`-jet norm.
  have hq : ContDiffAt ℝ 1 q z := D.contDiffAt_quotientReading h₀ h₁ hne
  have hL : ‖fderiv ℝ q z‖ ≤ max Q 0 :=
    (norm_fderiv_le_jetNormAt le_rfl q z).trans
      (by rw [hqfun]; exact (hQ h₁ h₀ hB₁ hB₀ hc₀).trans (le_max_left _ _))
  -- The transitions `τ` from the chart at `y` and `τ'` back to it.
  have h0 : 0 ∈ τ.source := D.zero_mem_chartTransition_source hk ((D.chart k x).map_target hzt)
  have hτ0 : τ 0 = z := D.chartTransition_symm_zero hk hzt
  have hzs : z ∈ τ'.source := D.mem_chartTransition_source_iff.2 ⟨hzt, D.mem_source hk y⟩
  have hτ'z : τ' z = 0 := D.chartTransition_chart_symm_apply_self hk x z
  have hqy : DifferentiableAt ℝ qy (τ' z) := by
    rw [hτ'z]
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (D.quotientReading_eventuallyEq_comp_chartTransition s h0)
    exact (hτ0 ▸ hq.differentiableAt one_ne_zero).comp 0 (D.differentiableAt_chartTransition h0)
  -- The chain rule through `τ'`: `L = dqy_0 ∘ dτ'_z`.
  set T := fderiv ℝ τ' z
  have hLT : fderiv ℝ q z = fderiv ℝ qy 0 ∘L T := by
    rw [(D.quotientReading_eventuallyEq_comp_chartTransition s hzs).fderiv_eq,
      fderiv_comp z hqy (D.differentiableAt_chartTransition hzs), hτ'z]
  -- `dτ'_z` is complex linear from `J_x(z)` to `J₀`, the structure at the centre of the chart at
  -- `y`.
  have hTJ (v : StdSpace ι) : T (Jx v) = J₀ (T v) := by
    have hJ0 : J.chartPushforward (D.chart k y).toOpenPartialHomeomorph 0 = J₀ :=
      ContinuousLinearMap.ext (D.chartPushforward_zero hk y)
    have h := (D.isComplexLinear_fderiv_chartTransition hzs).apply v
    rw [hτ'z, hJ0] at h
    exact h
  -- So the flat `∂` of `q` at `z` is the flat `∂` of `qy` at `0` composed with `dτ'_z`, up to a
  -- term of size at most `‖L‖ * ‖J_x(z) - J₀‖`.
  have hdecomp (v : StdSpace ι) : flatDel q z v =
      flatDel qy 0 (T v) + (2⁻¹ : ℝ) • (Complex.I * fderiv ℝ q z ((Jx - J₀) v)) := by
    have h := hTJ v
    simp only [J₀, LinearMap.coe_toContinuousLinearMap'] at h
    rw [flatDel_apply, flatDel_apply, ← h, hLT]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub, J₀,
      LinearMap.coe_toContinuousLinearMap']
    rw [← smul_add]
    congr 1
    ring
  have hJ : ‖Jx - J₀‖ ≤ C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
    rw [← Real.inv_sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (le_max_right _ _) hz)
      (Real.sqrt_nonneg _)
  have hflat : ‖flatDel q z‖ ≤
      ‖flatDel qy 0‖ * √2 + max Q 0 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hT : ‖T‖ ≤ √2 := D.norm_fderiv_chartTransition_chart_symm_le hk (hcmp hk x) hzt hz₁
    have h₁ : ‖flatDel qy 0 (T v)‖ ≤ ‖flatDel qy 0‖ * √2 * ‖v‖ :=
      mul_assoc (‖flatDel qy 0‖) √2 ‖v‖ ▸
        (flatDel qy 0).le_opNorm_of_le ((T.le_opNorm v).trans (by gcongr))
    have h₂ : ‖(2⁻¹ : ℝ) • (Complex.I * fderiv ℝ q z ((Jx - J₀) v))‖ ≤
        max Q 0 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) * ‖v‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by norm_num)]
      have := (fderiv ℝ q z).le_opNorm ((Jx - J₀) v)
      have := (Jx - J₀).le_opNorm v
      have : 0 ≤ ‖fderiv ℝ q z ((Jx - J₀) v)‖ := norm_nonneg _
      calc _ ≤ ‖fderiv ℝ q z‖ * (‖Jx - J₀‖ * ‖v‖) := by
            nlinarith [norm_nonneg (fderiv ℝ q z), norm_nonneg (Jx - J₀), norm_nonneg v]
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    linarith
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
  calc ‖flatDel q z‖ ≤ ‖flatDel qy 0‖ * √2 + max Q 0 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) := hflat
    _ ≤ C * ‖flatDel qy 0‖ + C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← mul_assoc, mul_comm _ √2]
      gcongr

end RescaledUnitaryCharts

end SymplecticGeometry
