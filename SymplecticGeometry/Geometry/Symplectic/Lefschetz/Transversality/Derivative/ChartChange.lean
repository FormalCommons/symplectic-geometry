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
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Group.Prod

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
* `RescaledUnitaryCharts.exists_le_quotientDelTransversalityQuantity_of_flat`: for `ι` nonempty,
  `c > 0` and `B` there is `C ≥ 1` such that, for `k` large, `‖z‖ ≤ 1` and readings in the chart
  at `x` with `2`-jets at most `B` at `z` and denominator at least `c` there, a lower bound `θ`
  on the value or on the Wirtinger derivative of the vector `u` of Wirtinger derivatives of the
  quotient, in the coordinates of `complexToRealEuclideanIsometry ι` and after dividing both
  readings by a common factor that does not vanish, gives the lower bound
  `θ / C - C * k ^ (-1/2)` on the transversality quantity at `y = (D.chart k x)⁻¹ z`.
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
(`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_eventuallyEq_comp_chartTransition`),
so differentiability of the reading moves along `τ`
(`RescaledUnitaryCharts.differentiableAt_quotientReading_of_mem_chartTransition_source`).
Let `q` be the reading in the chart at `x`, `z` a point with `‖z‖ ≤ 1` and
`y = (D.chart k x)⁻¹ z`. Through the transition `τ'` from the chart at `x` to that at `y`,
which sends `z` to `0`, the derivative `dq_z` is `dq^y_0 ∘ dτ'_z`, and `dτ'_z` is complex
linear from `J_x(z)` to `J₀`. So the complex-linear part of `dq_z` for `J_x(z)` is the flat `∂`
of the reading at `y` at `0` composed with `dτ'_z`
(`SymplecticGeometry.RescaledUnitaryCharts.flatDelWith_quotientReading_eq_comp`, which holds
between any two charts, by the chain rule `SymplecticGeometry.flatDelWith_comp`), whose
norm is at most `√2` on a comparison radius
(`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDelWith_quotientReading_le`), and the flat
`∂` of `q` at `z`, for `J₀`, differs from it by at most
`½ ‖dq_z‖ ‖J_x(z) - J₀‖`
(`TauCeti.norm_complexLinearPart_apply_sub_complexLinearPart_apply_le`). This is the pointwise
bound `SymplecticGeometry.RescaledUnitaryCharts.norm_flatDel_quotientReading_le`. The error term
is `O(k ^ (-1/2))` where the readings of the pair have bounded `1`-jets and that of the first
component is bounded below, which gives
`RescaledUnitaryCharts.exists_norm_quotientDel_le_norm_quotientDelReading_chart_symm_zero`,
in the coordinates of `TauCeti.complexToRealEuclideanIsometry ι` where
`SymplecticGeometry.quotientDel` lives. The argument adapts the proof of
`SymplecticGeometry.RescaledUnitaryCharts.norm_delReading_le_mul_norm_delReading_chart_symm_zero`
for the reading of `∂` of a section, with the additive term from the change of structure.

The derivative at `0` of the flat `∂` of the reading at `y` is read through the chart at `x` in
`RescaledUnitaryCharts.exists_norm_fderiv_flatDelWith_quotientReading_zero_sub_le`. Let `τ` be the
transition from the chart at `y` to that at `x`, so `τ 0 = z`, and `ℓ` the flat `∂` of `q` for
`J_x`. Near `0` the flat `∂` of the reading at `y` is `w ↦ ℓ (τ w) ∘ dτ_w`, whose derivative at
`0` in the direction `v` is `dℓ_z (T v) ∘ T + ℓ z ∘ d²τ_0 (v, ·)` for `T = dτ_0`
(`SymplecticGeometry.RescaledUnitaryCharts.fderiv_flatDelWith_quotientReading_apply`, at any
point of the source of a transition). The first term
is the complex-linear part of `d²q_z (T v)` for `J_x(z)`, composed with `T`, up to
`½ ‖dq_z‖ ‖dJ_x(z)‖` (`SymplecticGeometry.norm_fderiv_flatDelWith_apply_sub_le`), where
`‖dJ_x(z)‖` is `O(k ^ (-1/2))`, and `J_x(z)` is within `O(k ^ (-1/2))` of `J₀`, which moves the
complex-linear part by `O(k ^ (-1/2))`
(`TauCeti.norm_complexLinearPartContinuousLinearMap_sub_le`); the second is bounded by `‖ℓ z‖`,
so by the reading of `∂` of the quotient at the centre `y`, times the bound on the second
derivatives of the transitions
(`RescaledUnitaryCharts.exists_forall_norm_iteratedFDeriv_chartTransition_le`).

For `e = complexToRealEuclideanIsometry ι`, the vector of Wirtinger derivatives of
`(f ∘ e) / (h ∘ e)` is the vector of coordinates of the flat `∂` of `f / h` on the vectors `e_i`,
read through `e` (`SymplecticGeometry.quotientDel_comp_complexToRealEuclideanIsometry`).

This comparison gives `RescaledUnitaryCharts.exists_norm_wirtingerDeriv_quotientDel_le`: the
Wirtinger derivative at `e⁻¹ z` of the vector `u` of Wirtinger derivatives of the quotient, in the
coordinates of `e = complexToRealEuclideanIsometry ι`, is bounded by the complex-linear part `A`
of the derivative at `0` of the reading of `∂` of the quotient in the chart at `y`, evaluated at
`dτ'_z (e v)` for the transition `τ'` from the chart at `x` to that at `y`, up to
`C (‖u_y(0)‖ + k ^ (-1/2)) ‖v‖`. The coordinates of that derivative are half those of
`A (d²q_z (e v)) - i • A (d²q_z (J₀ e v))`. Since `dτ_0 ∘ dτ'_z = id` and `dτ_0` sends `J₀` to
`J_x(z)`, the comparison above, applied at `dτ'_z (e v)` and `J₀ dτ'_z (e v)`, writes this,
composed with `dτ_0`, as the same expression for the reading at `y`, up to the error terms and a
change from `J_x(z)` to `J₀`. Composing with `dτ'_z`, of norm at most `√2`, removes `dτ_0`. Last,
the reading at `y` is complex linear for `J_y`, which is `J₀` at `0`, so the derivative at `0` of
its flat `∂` fails to be complex linear for `J₀` by a multiple of its value there
(`SymplecticGeometry.norm_fderiv_apply_comp_sub_I_smul_le`,
`RescaledUnitaryCharts.norm_fderiv_flatDelWith_quotientReading_zero_sub_I_smul_le`), and its norm
is controlled by its coordinates on the vectors `e_i`, as in the proof of
`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_modelDelWith_zero_apply_le` for the
model `∂` of a section, which that lemma adapts.

These bounds give `RescaledUnitaryCharts.exists_le_quotientDelTransversalityQuantity_of_flat`.
A common factor of the two readings, such as a Gaussian, does not change `u` near `e⁻¹ z`
(`SymplecticGeometry.quotientDel_div_eventuallyEq`). If `θ ≤ ‖u (e⁻¹ z)‖`, the first bound gives
`θ / C ≤ ‖u_y(0)‖ + k ^ (-1/2)`, and `‖u_y(0)‖` is at most the quantity. If instead
`θ ‖v‖ ≤ ‖du(e⁻¹ z) v‖` for all `v`, take `v = e⁻¹ (dτ_0 w)` for a vector `w`, so that
`dτ'_z (e v) = w` (`RescaledUnitaryCharts.fderiv_chartTransition_comp_fderiv_chartTransition_zero`)
and `‖w‖ ≤ √2 ‖v‖`. The second bound then bounds the complex-linear part at `0` of the derivative
of the reading at `y` below by `θ / C - C * k ^ (-1/2)` wherever `‖u_y(0)‖` is smaller than that,
which is the lower bound on the quantity by
`RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_iff`. In dimension zero the second
alternative holds for every `θ`, while the quantity is `0`, so `ι` must be nonempty there.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology
open Metric

namespace SymplecticGeometry

/-- For the isometry `e = complexToRealEuclideanIsometry ι`, the vector of Wirtinger derivatives
of `(f ∘ e) / (h ∘ e)` at `u` is the vector of coordinates on the vectors `e_i` of the flat `∂` of
`f / h` at `e u`. -/
theorem quotientDel_comp_complexToRealEuclideanIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : StdSpace ι → ℂ) :
    quotientDel (f ∘ complexToRealEuclideanIsometry ι) (h ∘ complexToRealEuclideanIsometry ι) =
      stdFrameCoords ι ℂ ∘ flatDel (fun w ↦ f w / h w) ∘ complexToRealEuclideanIsometry ι := by
  funext p
  ext i
  rw [quotientDel_apply, Function.comp_apply, Function.comp_apply, stdFrameCoords_apply_apply,
    ← wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply]
  simp only [Function.comp_def]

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
        (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x (fun y ↦ (s y).swap)) z) =
      -(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2) • complexLinearPartContinuousLinearMap
          (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) z) +
        (complexLinearPartContinuousLinearMap
          (stdComplexStructureCLM ι)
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
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) h'‖ ≤ K :=
    (norm_complexLinearPartContinuousLinearMap_le (fun v ↦ by simp [norm_stdComplexStructure])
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

/-- **Differentiability of the quotient reading moves along the transition.** At a point `w` of
the source of the transition `τ` from the chart centred at `y` to the chart centred at `x`, if
the reading of the pencil quotient in the chart at `x` is differentiable at `τ w`, then its
reading in the chart at `y` is differentiable at `w`. -/
theorem differentiableAt_quotientReading_of_mem_chartTransition_source {k : ℕ} {x y : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {w : StdSpace ι}
    (hw : w ∈ (D.chartTransition k x y).source)
    (hq : DifferentiableAt ℝ (D.quotientReading k x s) (D.chartTransition k x y w)) :
    DifferentiableAt ℝ (D.quotientReading k y s) w :=
  (hq.comp w (D.differentiableAt_chartTransition hw)).congr_of_eventuallyEq
    (D.quotientReading_eventuallyEq_comp_chartTransition s hw)

/-- **The flat `∂` of the quotient reading under a change of chart.** At a point `w` of the source
of the transition `τ` from the chart centred at `y` to the chart centred at `x`, where the reading
`q` of the pencil quotient in the chart at `x` is differentiable at `τ w`, the flat `∂` of the
reading in the chart at `y`, for `J` read in that chart, is at `w` the flat `∂` of `q` at `τ w`,
for `J` read in the chart at `x`, composed with `dτ_w`: `dτ_w` is complex linear for the two
structures. -/
theorem flatDelWith_quotientReading_eq_comp {k : ℕ} {x y : M}
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {w : StdSpace ι}
    (hw : w ∈ (D.chartTransition k x y).source)
    (hq : DifferentiableAt ℝ (D.quotientReading k x s) (D.chartTransition k x y w)) :
    flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
        (D.quotientReading k y s) w =
      flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.quotientReading k x s) (D.chartTransition k x y w) ∘L
        fderiv ℝ (D.chartTransition k x y) w := by
  rw [flatDelWith_congr_of_eventuallyEq (D.quotientReading_eventuallyEq_comp_chartTransition s hw)]
  exact flatDelWith_comp hq (D.differentiableAt_chartTransition hw)
    (D.isComplexLinear_fderiv_chartTransition hw)

/-- **The derivative of the flat `∂` of the quotient reading under a change of chart.** Let `τ`
be the transition from the chart centred at `y` to the chart centred at `x`, `w` a point of its
source, and `ℓ` the flat `∂` of the quotient reading `q` in the chart at `x`, for `J` read in that
chart. If `q` is `C²` at `τ w`, then the derivative at `w`, in the direction `v`, of the flat `∂`
of the quotient reading in the chart at `y`, for `J` read in that chart, is
`ℓ (τ w) ∘L d²τ_w v + dℓ_{τ w} (dτ_w v) ∘L dτ_w`. -/
theorem fderiv_flatDelWith_quotientReading_apply [I.Boundaryless] {k : ℕ} {x y : M}
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {w : StdSpace ι}
    (hw : w ∈ (D.chartTransition k x y).source)
    (hq : ContDiffAt ℝ 2 (D.quotientReading k x s) (D.chartTransition k x y w)) (v : StdSpace ι) :
    fderiv ℝ (flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
        (D.quotientReading k y s)) w v =
      flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.quotientReading k x s) (D.chartTransition k x y w) ∘L
          fderiv ℝ (fderiv ℝ (D.chartTransition k x y)) w v +
        fderiv ℝ (flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (D.quotientReading k x s)) (D.chartTransition k x y w)
            (fderiv ℝ (D.chartTransition k x y) w v) ∘L
          fderiv ℝ (D.chartTransition k x y) w := by
  set τ := D.chartTransition k x y
  set ℓ := flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
    (D.quotientReading k x s)
  have hτw : τ w ∈ (D.chart k x).target := by
    rw [chartTransition_apply]
    exact (D.chart k x).map_source (D.mem_chartTransition_source_iff.1 hw).2
  -- Near `w`, the flat `∂` of the reading in the chart at `y` is `w' ↦ ℓ (τ w') ∘L dτ_w'`.
  have hev : flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
      (D.quotientReading k y s) =ᶠ[𝓝 w] fun w' ↦ ℓ (τ w') ∘L fderiv ℝ τ w' := by
    have hqev : ∀ᶠ w' in 𝓝 (τ w), DifferentiableAt ℝ (D.quotientReading k x s) w' :=
      (hq.eventually (by simp)).mono fun w' hw' ↦ hw'.differentiableAt (by norm_num)
    filter_upwards [τ.open_source.mem_nhds hw,
      (D.differentiableAt_chartTransition hw).continuousAt.tendsto.eventually hqev] with w' hw' hqw
    exact D.flatDelWith_quotientReading_eq_comp s hw' hqw
  have hℓ : HasFDerivAt ℓ (fderiv ℝ ℓ (τ w)) (τ w) :=
    (hasFDerivAt_flatDelWith
      ((J.contDiffAt_chartPushforward (D.chart k x) hτw).differentiableAt (by simp))
      ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num))).differentiableAt.hasFDerivAt
  have hτ' : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) w) w :=
    (((D.contDiffAt_chartTransition (n := 2) hw).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hτ : DifferentiableAt ℝ τ w := D.differentiableAt_chartTransition hw
  rw [(((hℓ.comp w hτ.hasFDerivAt).clm_comp hτ').congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, coe_comp, Function.comp_apply, compL_apply, flip_apply]

/-- **The flat `∂` of the quotient at `z` for `J` read in the chart, against the centre `y`.** Let
`k ≥ k₀`, `ρ₁ ≤ ρ₀` a comparison radius for the chart centred at `x` (`IsComparisonRadius`), `z` a
point of the ball of radius `ρ₁ * √k`, `y = (D.chart k x)⁻¹ z`, and `s` a pair whose quotient
reading `q` in the chart at `x` is differentiable at `z`. Then the flat `∂` of `q` at `z`, for `J`
read in the chart at `x`, has norm at most `√2` times that of the flat `∂` of the quotient reading
in the chart at `y` at `0`. -/
theorem norm_flatDelWith_quotientReading_le {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    {x : M} (hcmp : D.IsComparisonRadius k x ρ₁) {z : StdSpace ι}
    (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hq : DifferentiableAt ℝ (D.quotientReading k x s) z) :
    ‖flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.quotientReading k x s) z‖ ≤
      √2 * ‖flatDel (D.quotientReading k ((D.chart k x).symm z) s) 0‖ := by
  set y := (D.chart k x).symm z
  set τ' := D.chartTransition k y x
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  -- The transitions `τ` from the chart at `y` and `τ'` back to it.
  have h0 : 0 ∈ (D.chartTransition k x y).source :=
    D.zero_mem_chartTransition_source hk ((D.chart k x).map_target hzt)
  have hzs : z ∈ τ'.source := D.mem_chartTransition_source_iff.2 ⟨hzt, D.mem_source hk y⟩
  have hτ'z : τ' z = 0 := D.chartTransition_chart_symm_apply_self hk x z
  have hqy : DifferentiableAt ℝ (D.quotientReading k y s) (τ' z) := by
    rw [hτ'z]
    exact D.differentiableAt_quotientReading_of_mem_chartTransition_source h0
      (D.chartTransition_symm_zero hk hzt ▸ hq)
  rw [D.flatDelWith_quotientReading_eq_comp s hzs hqy, hτ'z, flatDelWith_def,
    D.chartPushforward_zero_eq hk y, ← flatDel_eq, mul_comm]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (D.norm_fderiv_chartTransition_chart_symm_le hk hcmp hzt hz) (norm_nonneg _))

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
            stdComplexStructureCLM ι‖) := by
  have hℓ := D.norm_flatDelWith_quotientReading_le hρ₁ hk hcmp hz hq
  have h := norm_complexLinearPartContinuousLinearMap_sub_le (stdComplexStructureCLM ι)
    (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z)
    (J' := (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)) (by simp) (fderiv ℝ (D.quotientReading k x s) z)
  rw [← flatDel_eq, ← flatDelWith_def, norm_sub_rev (stdComplexStructureCLM ι)] at h
  linarith [norm_le_norm_add_norm_sub' (flatDel (D.quotientReading k x s) z)
    (flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
      (D.quotientReading k x s) z)]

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
  have hJ :
      ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z - stdComplexStructureCLM ι‖ ≤
        C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
    rw [← Real.inv_sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (le_max_right _ _) hz)
      (Real.sqrt_nonneg _)
  have hflat := D.norm_flatDel_quotientReading_le hρ₁₀ hk (hcmp hk x) hz₁
    (hq.differentiableAt one_ne_zero)
  -- The vector of Wirtinger derivatives has the norm of the flat `∂` of `q` at `z`.
  have hlhs : ‖quotientDel (r₁ ∘ e) (r₀ ∘ e) (e.symm z)‖ = ‖flatDel q z‖ := by
    have hJ₀ := isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap
      stdComplexStructureCLM_comp_self (fderiv ℝ q z)
    rw [← flatDel_eq, coe_stdComplexStructureCLM] at hJ₀
    rw [quotientDel_comp_complexToRealEuclideanIsometry, ← hqfun, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
      norm_stdFrameCoords_of_isComplexLinear hJ₀]
  rw [hlhs, D.norm_quotientDelReading_zero_eq_norm_flatDel hk]
  have hC₁ : √2 ≤ C := le_max_left _ _
  have hC₂ : max Q 0 * C₀ ≤ C := le_max_right _ _
  have hprod : 2⁻¹ * (‖fderiv ℝ q z‖ * ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
      stdComplexStructureCLM ι‖) ≤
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

/-- **The derivative at the centre of `∂` of the quotient, read through the chart at `x`.** On a
boundaryless manifold, for `J` compatible with `σ`, rescaled unitary charts of radius `ρ₀ > 0`,
`c > 0` and `B`, there is `C ≥ 0` with the following property, for all large `k`. Let `x` be a
point, `z` a point with `‖z‖ ≤ 1`, `y = (D.chart k x)⁻¹ z`, `τ` the transition from the chart at
`y` to the chart at `x` (so `τ 0 = z`) and `T = dτ_0`, and let `s` be a pair whose components have
readings `r₀` and `r₁` in the chart at `x` that are `C²` at `z`, with `2`-jet norms at most `B`
there and `c ≤ ‖r₀ z‖`, and `q` the reading of its quotient in the chart at `x`. Then, for every
`v`, the derivative at `0` in the direction `v` of the flat `∂` of the quotient reading in the
chart at `y`, for `J` read in that chart, differs from the complex-linear part for `J₀` of
`d²q_z (T v)`, composed with `T`, by at most `C` times the sum of the norm of the reading of `∂`
of the quotient in the chart at `y` at `0` and `k ^ (-1/2)`, times `‖v‖`. -/
theorem exists_norm_fderiv_flatDelWith_quotientReading_zero_sub_le [I.Boundaryless]
    [DecidableEq ι] (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ → ∀ v : StdSpace ι,
      ‖fderiv ℝ (flatDelWith
            (J.chartPushforward (D.chart k ((D.chart k x).symm z)).toOpenPartialHomeomorph)
            (D.quotientReading k ((D.chart k x).symm z) s)) 0 v -
          complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
            (fderiv ℝ (fderiv ℝ (D.quotientReading k x s)) z
              (fderiv ℝ (D.chartTransition k x ((D.chart k x).symm z)) 0 v)) ∘L
            fderiv ℝ (D.chartTransition k x ((D.chart k x).symm z)) 0‖ ≤
        C * (‖D.quotientDelReading k ((D.chart k x).symm z) s 0‖ + (k : ℝ) ^ (-1 / 2 : ℝ)) *
          ‖v‖ := by
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 2 hc B
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨Cτ, hCτ, hCττ⟩ := D.exists_forall_norm_iteratedFDeriv_chartTransition_le hJ 2 √2
  set Q' := max Q 0
  set C₀ := max (D.bound 1) 0
  have hQ' : 0 ≤ Q' := le_max_right _ _
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨√2 * Cτ + 2 * Q' * C₀, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk hk1 x z hz s h₀ h₁ hB₀ hB₁ hc₀ v
  set y := (D.chart k x).symm z
  set τ := D.chartTransition k x y
  set T := fderiv ℝ τ 0
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set q := D.quotientReading k x s
  set ℓ := flatDelWith Jx q
  set A := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  set N := ‖D.quotientDelReading k y s 0‖
  set K := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hK : 0 ≤ K := by positivity
  have hKs : (√k)⁻¹ = K := Real.inv_sqrt_eq_rpow _
  have hz₁ : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hk1)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz₁
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  have hy : y ∈ (D.chart k x).source := (D.chart k x).map_target hzt
  have h0 : 0 ∈ τ.source := D.zero_mem_chartTransition_source hk hy
  have hτ0 : τ 0 = z := D.chartTransition_symm_zero hk hzt
  -- The quotient reading `q` and the structure `J_x` at `z`.
  have hqfun : q = fun w ↦ (D.reading k x fun y ↦ (s y).2) w / (D.reading k x fun y ↦ (s y).1) w :=
    funext (D.quotientReading_def k x s)
  have hq : ContDiffAt ℝ 2 q z :=
    D.contDiffAt_quotientReading h₀ h₁ (norm_pos_iff.1 (hc.trans_le hc₀))
  have hqQ : jetNormAt ℝ 2 q z ≤ Q' := by
    rw [hqfun]; exact (hQ h₁ h₀ hB₁ hB₀ hc₀).trans (le_max_left _ _)
  have hdq : ‖fderiv ℝ q z‖ ≤ Q' := (norm_fderiv_le_jetNormAt (by norm_num) q z).trans hqQ
  have hd2q : ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ Q' := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (norm_iteratedFDeriv_le_jetNormAt le_rfl q z).trans hqQ
  have hqd : DifferentiableAt ℝ (fderiv ℝ q) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hJxd : DifferentiableAt ℝ Jx z :=
    (J.contDiffAt_chartPushforward (D.chart k x) hzt).differentiableAt (by simp)
  have hdJ : ‖fderiv ℝ Jx z‖ ≤ C₀ * K := by
    rw [← hKs]
    exact (D.norm_fderiv_chartPushforward_le hk x hz₀).trans (by gcongr; exact le_max_left _ _)
  have hJz : ‖Jx z - stdComplexStructureCLM ι‖ ≤ C₀ * K := by
    refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
    rw [← hKs, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC₀ hz) (Real.sqrt_nonneg _)
  -- The transition `τ` at `0`.
  have hT : ‖T‖ ≤ √2 :=
    D.norm_fderiv_chartTransition_zero_le hk (hcmp hk x) hy
      (by rw [show D.chart k x y = z from (D.chart k x).right_inv hzt]; exact hz₁)
  have hd2τ : ‖fderiv ℝ (fderiv ℝ τ) 0‖ ≤ Cτ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hCττ hk (D.zero_mem_chartTransitionDomain hk x hz₀) hT 2 (by norm_num) le_rfl
  have hℓz : ‖ℓ z‖ ≤ √2 * N := by
    rw [show N = ‖flatDel (D.quotientReading k y s) 0‖ from
      D.norm_quotientDelReading_zero_eq_norm_flatDel hk y s]
    exact D.norm_flatDelWith_quotientReading_le hρ₁₀ hk (hcmp hk x) hz₁
      (hq.differentiableAt (by norm_num))
  -- The derivative is `ℓ z ∘L d²τ_0 v + dℓ_z (T v) ∘L T`.
  rw [D.fderiv_flatDelWith_quotientReading_apply s h0 (by rw [hτ0]; exact hq) v, hτ0]
  -- Two terms, and the change from `J_x(z)` to `J₀`.
  have h₁ : ‖ℓ z ∘L fderiv ℝ (fderiv ℝ τ) 0 v‖ ≤ √2 * N * Cτ * ‖v‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [mul_assoc (√2 * N)]
    gcongr
    exact le_of_opNorm_le _ hd2τ v
  have hTv : ‖T v‖ ≤ √2 * ‖v‖ := T.le_of_opNorm_le hT v
  have hd2qTv : ‖fderiv ℝ (fderiv ℝ q) z (T v)‖ ≤ Q' * (√2 * ‖v‖) :=
    le_of_opNorm_le_of_le _ hd2q hTv
  set A' := complexLinearPartContinuousLinearMap (Jx z) (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  have h₂ : ‖(fderiv ℝ ℓ z (T v) - A' (fderiv ℝ (fderiv ℝ q) z (T v))) ∘L T‖ ≤
      Q' * C₀ * K * ‖v‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    have h := norm_fderiv_flatDelWith_apply_sub_le hJxd hqd (T v)
    have h' : ‖fderiv ℝ Jx z (T v)‖ ≤ C₀ * K * (√2 * ‖v‖) :=
      le_of_opNorm_le_of_le _ hdJ hTv
    calc _ ≤ 2⁻¹ * Q' * (C₀ * K * (√2 * ‖v‖)) * √2 := by
          gcongr
          exact h.trans (by gcongr)
      _ = Q' * C₀ * K * ‖v‖ * (2⁻¹ * (√2 * √2)) := by ring
      _ = Q' * C₀ * K * ‖v‖ := by rw [Real.mul_self_sqrt zero_le_two]; ring
  have h₃ : ‖(A' (fderiv ℝ (fderiv ℝ q) z (T v)) - A (fderiv ℝ (fderiv ℝ q) z (T v))) ∘L T‖ ≤
      Q' * C₀ * K * ‖v‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    have h := norm_complexLinearPartContinuousLinearMap_sub_le (Jx z) (stdComplexStructureCLM ι)
      (J' := (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)) (by simp) (fderiv ℝ (fderiv ℝ q) z (T v))
    calc _ ≤ 2⁻¹ * (Q' * (√2 * ‖v‖) * (C₀ * K)) * √2 := by
          gcongr
          exact h.trans (by gcongr)
      _ = Q' * C₀ * K * ‖v‖ * (2⁻¹ * (√2 * √2)) := by ring
      _ = Q' * C₀ * K * ‖v‖ := by rw [Real.mul_self_sqrt zero_le_two]; ring
  have hsplit : ℓ z ∘L fderiv ℝ (fderiv ℝ τ) 0 v + fderiv ℝ ℓ z (T v) ∘L T -
      A (fderiv ℝ (fderiv ℝ q) z (T v)) ∘L T =
      ℓ z ∘L fderiv ℝ (fderiv ℝ τ) 0 v +
        (fderiv ℝ ℓ z (T v) - A' (fderiv ℝ (fderiv ℝ q) z (T v))) ∘L T +
        (A' (fderiv ℝ (fderiv ℝ q) z (T v)) - A (fderiv ℝ (fderiv ℝ q) z (T v))) ∘L T := by
    simp only [sub_comp]; abel
  rw [hsplit]
  refine (norm_add₃_le).trans ?_
  have hN : 0 ≤ N := norm_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hQ' hC₀) (mul_nonneg hN (norm_nonneg v)),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hCτ) (mul_nonneg hK (norm_nonneg v))]

/-- **The derivative at the centre of the flat `∂` of the quotient, against its reading.** For
`k ≥ k₀`, a point `y` and a pair `s` whose quotient reading in the chart at `y` is `C²` at `0`,
let `H` be the derivative at `0` of the flat `∂` of that reading, for `J` read in the chart. Then,
for every `b`, `H b - i • H (J₀ b)` has norm at most twice that of the complex-linear part (for
`J₀` and multiplication by `i`) of the derivative at `0` of the reading of `∂` of the quotient,
applied to `b`, plus `(1 + √(card ι))` times the norm of that reading at `0`, the norm of the
derivative at `0` of the pushed-forward structure, and `‖b‖`.

The flat `∂` at `p` is complex linear for `J_y(p)`, and `J_y(0) = J₀`, so `H b` fails to be complex
linear for `J₀` by at most a multiple of the value at `0`, and its norm is controlled by its values
on the vectors `e_i`
(`SymplecticGeometry.mul_norm_le_norm_stdFrameCoords_add`). -/
theorem norm_fderiv_flatDelWith_quotientReading_zero_sub_I_smul_le [I.Boundaryless] [DecidableEq ι]
    {k : ℕ} (hk : k₀ ≤ k) (y : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (hq : ContDiffAt ℝ 2 (D.quotientReading k y s) 0) (b : StdSpace ι) :
    ‖fderiv ℝ (flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
          (D.quotientReading k y s)) 0 b -
        Complex.I • fderiv ℝ (flatDelWith
          (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
          (D.quotientReading k y s)) 0 (stdComplexStructureCLM ι b)‖ ≤
      2 * ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k y s) 0) b‖ +
        (1 + √(Fintype.card ι)) * ‖D.quotientDelReading k y s 0‖ *
          ‖fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0‖ * ‖b‖ := by
  set Jy := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  set f := D.quotientReading k y s
  set ℓ := flatDelWith Jy f
  set J₀ := stdComplexStructureCLM ι
  set N := ‖D.quotientDelReading k y s 0‖
  have h0t := D.zero_mem_chart_target hk y
  have hJ0 : Jy 0 = J₀ := D.chartPushforward_zero_eq hk y
  have hJd : DifferentiableAt ℝ Jy 0 :=
    (J.contDiffAt_chartPushforward (D.chart k y) h0t).differentiableAt (by simp)
  have hℓd : DifferentiableAt ℝ ℓ 0 :=
    (hasFDerivAt_flatDelWith hJd ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num))).differentiableAt
  -- On the target of the chart, `ℓ p` is complex linear for `Jy p`, which squares to `-1`.
  have hlin : (fun p ↦ (ℓ p).comp (Jy p)) =ᶠ[𝓝 0] Complex.I • ℓ := by
    filter_upwards [(D.chart k y).open_target.mem_nhds h0t] with p hp
    rw [Pi.smul_apply]
    refine flatDelWith_comp_eq_I_smul ?_ f
    rw [← ContinuousLinearMap.mul_def]
    exact J.chartPushforward_mul_self (D.chart k y) hp
  have hℓ0 : ‖ℓ 0‖ = N := by
    rw [show N = _ from D.norm_quotientDelReading_zero_eq_norm_flatDel hk y s, flatDel_eq,
      show ℓ 0 = _ from flatDelWith_def Jy f 0, hJ0]
  -- Differentiating at `0`, where `Jy 0 = J₀`.
  have hR (b' : StdSpace ι) :
      ‖fderiv ℝ ℓ 0 b' ∘L J₀ - Complex.I • fderiv ℝ ℓ 0 b'‖ ≤ N * ‖fderiv ℝ Jy 0‖ * ‖b'‖ := by
    have h := norm_fderiv_apply_comp_sub_I_smul_le hℓd hJd hlin b'
    rwa [hJ0, hℓ0] at h
  set X := fderiv ℝ ℓ 0 b - Complex.I • fderiv ℝ ℓ 0 (J₀ b)
  have hmain := mul_norm_le_norm_stdFrameCoords_add
    stdComplexStructureCLM_comp_self X
  rw [sub_self, norm_zero, sub_zero, one_mul] at hmain
  -- The coordinates of `X` are twice the complex-linear part of the derivative of the reading.
  have hF (b' : StdSpace ι) :
      fderiv ℝ (D.quotientDelReading k y s) 0 b' = stdFrameCoords ι ℂ (fderiv ℝ ℓ 0 b') := by
    rw [quotientDelReading_def, ((stdFrameCoords ι ℂ).hasFDerivAt.comp 0 hℓd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hvec : stdFrameCoords ι ℂ X =
      (2 : ℝ) • complexLinearPartContinuousLinearMap J₀
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k y s) 0) b := by
    rw [complexLinearPartContinuousLinearMap_apply_apply, TauCeti.complexLinearPart_apply, coe_coe,
      coe_coe, hF, hF, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    simp [X, J₀]
  have hcomp : ‖X ∘L J₀ - Complex.I • X‖ ≤ 2 * (N * ‖fderiv ℝ Jy 0‖ * ‖b‖) := by
    have hX : X ∘L J₀ - Complex.I • X =
        (fderiv ℝ ℓ 0 b ∘L J₀ - Complex.I • fderiv ℝ ℓ 0 b) -
          Complex.I • (fderiv ℝ ℓ 0 (J₀ b) ∘L J₀ - Complex.I • fderiv ℝ ℓ 0 (J₀ b)) := by
      simp only [X, sub_comp, smul_comp]
      module
    rw [hX]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul, two_mul]
    refine add_le_add (hR b) ((hR _).trans_eq ?_)
    rw [stdComplexStructureCLM_apply, norm_stdComplexStructure]
  rw [hvec, norm_smul, Real.norm_two] at hmain
  calc ‖X‖ ≤ 2 * ‖complexLinearPartContinuousLinearMap J₀
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k y s) 0) b‖ +
        (1 + √(Fintype.card ι)) / 2 * (2 * (N * ‖fderiv ℝ Jy 0‖ * ‖b‖)) :=
        hmain.trans (by gcongr)
    _ = _ := by ring

/-- The step of `exists_norm_wirtingerDeriv_quotientDel_le` on the side of `quotientDel`: for
`e = complexToRealEuclideanIsometry ι`, `q = f / h`, `M2 = d²q_z` and `A` the complex-linear part
for `J₀`, the Wirtinger derivative at `e⁻¹ z`, in the direction `v`, of the vector of Wirtinger
derivatives of `(f ∘ e) / (h ∘ e)` has norm at most `√(card ι) / 2` times that of
`A (M2 (e v)) - i • A (M2 (J₀ (e v)))`: that vector is the coordinates of the flat `∂` of `q`
(`wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`), so its Wirtinger derivative is half
the coordinates of that map. -/
private theorem norm_wirtingerDeriv_quotientDel_comp_le [DecidableEq ι] {f h : StdSpace ι → ℂ}
    {z : StdSpace ι} (hd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ f w / h w)) z)
    (v : EuclideanSpace ℂ ι) :
    ‖wirtingerDeriv (quotientDel (f ∘ complexToRealEuclideanIsometry ι)
        (h ∘ complexToRealEuclideanIsometry ι)) ((complexToRealEuclideanIsometry ι).symm z) v‖ ≤
      2⁻¹ * (√(Fintype.card ι) *
        ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
            (fderiv ℝ (fderiv ℝ (fun w ↦ f w / h w)) z (complexToRealEuclideanIsometry ι v)) -
          Complex.I • complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
            (fderiv ℝ (fderiv ℝ (fun w ↦ f w / h w)) z
              (stdComplexStructureCLM ι (complexToRealEuclideanIsometry ι v)))‖) := by
  set e := complexToRealEuclideanIsometry ι
  set q := fun w ↦ f w / h w
  set A := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  set M2 := fderiv ℝ (fderiv ℝ q) z
  have hu : quotientDel (f ∘ e) (h ∘ e) = stdFrameCoords ι ℂ ∘ flatDel q ∘ e :=
    quotientDel_comp_complexToRealEuclideanIsometry f h
  have hflat : HasFDerivAt (flatDel q) (A ∘L M2) z := by
    rw [show flatDel q = fun p ↦ A (fderiv ℝ q p) from funext (flatDel_eq q)]
    exact A.hasFDerivAt.comp z hd.hasFDerivAt
  have hder : HasFDerivAt (quotientDel (f ∘ e) (h ∘ e))
      ((stdFrameCoords ι ℂ ∘L (A ∘L M2)) ∘L (e.toContinuousLinearEquiv : _ →L[ℝ] StdSpace ι))
      (e.symm z) := by
    rw [hu]
    refine ((stdFrameCoords ι ℂ).hasFDerivAt.comp _ ?_).comp _
      e.toContinuousLinearEquiv.hasFDerivAt
    simpa using hflat
  have hI : e (Complex.I • v) = stdComplexStructureCLM ι (e v) := by
    rw [← stdComplexStructure_complexToRealEuclideanIsometry, stdComplexStructureCLM_apply]
  rw [wirtingerDeriv_apply, hder.fderiv]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hI]
  rw [← stdFrameCoords_smul, ← map_sub, norm_smul, norm_inv, Complex.norm_two]
  gcongr
  exact (stdFrameCoords ι ℂ).le_of_opNorm_le (norm_stdFrameCoords_le ι ℂ) _

/-- The linear step of `exists_norm_wirtingerDeriv_quotientDel_le`: if `H v'` is
`A (M2 (T v')) ∘L T` up to `a * ‖v'‖`, and `T` sends `S w` to `w` and `J₀ (S w)` to `Jz w`, then
`(A (M2 w) - i • A (M2 (J₀ w))) ∘L T` is `H (S w) - i • H (J₀ (S w))` up to `2 a ‖S w‖` and
`‖M2‖ ‖Jz - J₀‖ ‖w‖ ‖T‖`. -/
private theorem norm_comp_sub_I_smul_le {T S Jz : StdSpace ι →L[ℝ] StdSpace ι}
    {H M2 : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ}
    {A : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] StdSpace ι →L[ℝ] ℂ} (hA : ∀ L, ‖A L‖ ≤ ‖L‖) {a : ℝ}
    (hE : ∀ v', ‖H v' - A (M2 (T v')) ∘L T‖ ≤ a * ‖v'‖) {w : StdSpace ι}
    (hTw : T (S w) = w) (hTJ : T (stdComplexStructureCLM ι (S w)) = Jz w) :
    ‖(A (M2 w) - Complex.I • A (M2 (stdComplexStructureCLM ι w))) ∘L T‖ ≤
      ‖H (S w) - Complex.I • H (stdComplexStructureCLM ι (S w))‖ + 2 * (a * ‖S w‖) +
        ‖M2‖ * (‖Jz - stdComplexStructureCLM ι‖ * ‖w‖) * ‖T‖ := by
  set J₀ := stdComplexStructureCLM ι
  have hXT : (A (M2 w) - Complex.I • A (M2 (J₀ w))) ∘L T =
      (H (S w) - Complex.I • H (J₀ (S w))) - (H (S w) - A (M2 (T (S w))) ∘L T) +
      Complex.I • (H (J₀ (S w)) - A (M2 (T (J₀ (S w)))) ∘L T) +
      Complex.I • (A (M2 (Jz w - J₀ w)) ∘L T) := by
    rw [hTw, hTJ]
    simp only [map_sub, sub_comp, smul_comp]
    module
  have h1 := hE (S w)
  have h2 := hE (J₀ (S w))
  rw [stdComplexStructureCLM_apply, norm_stdComplexStructure, ← stdComplexStructureCLM_apply] at h2
  have h3 : ‖A (M2 (Jz w - J₀ w)) ∘L T‖ ≤ ‖M2‖ * (‖Jz - J₀‖ * ‖w‖) * ‖T‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    gcongr
    refine (hA _).trans ((le_opNorm _ _).trans ?_)
    gcongr
    rw [← sub_apply]
    exact le_opNorm _ _
  rw [hXT]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans
    ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  linarith

/-- **The derivative of the flat `∂` of the quotient at `z`, bounded through the chart at `y`.**
On a boundaryless manifold, for `J` compatible with `σ`, rescaled unitary charts of radius
`ρ₀ > 0`, `c > 0` and `B`, there is `C ≥ 0` with the following property, for all large `k`. Let
`x` be a point, `z` a point with `‖z‖ ≤ 1`, `y = (D.chart k x)⁻¹ z` and `τ'` the transition from
the chart at `x` to the chart at `y`, and let `s` be a pair whose components have readings `r₀`
and `r₁` in the chart at `x` that are `C²` at `z`, with `2`-jet norms at most `B` there and
`c ≤ ‖r₀ z‖`. Let `e = complexToRealEuclideanIsometry ι`, `u` the vector of Wirtinger derivatives
of `(r₁ ∘ e) / (r₀ ∘ e)` (`SymplecticGeometry.quotientDel`), and `A` the complex-linear part, for
`J₀` and multiplication by `i`, of the derivative at `0` of the reading of `∂` of the quotient in
the chart at `y`. Then, for every `v`, the Wirtinger derivative of `u` at `e⁻¹ z` in the direction
`v` has norm at most `C` times `‖A (dτ'_z (e v))‖` plus `C` times the sum of the norm of that
reading at `0` and `k ^ (-1/2)`, times `‖v‖`. -/
theorem exists_norm_wirtingerDeriv_quotientDel_le [I.Boundaryless] [DecidableEq ι]
    (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ → ∀ v : EuclideanSpace ℂ ι,
      ‖wirtingerDeriv
          (quotientDel (D.reading k x (fun y ↦ (s y).2) ∘ complexToRealEuclideanIsometry ι)
            (D.reading k x (fun y ↦ (s y).1) ∘ complexToRealEuclideanIsometry ι))
          ((complexToRealEuclideanIsometry ι).symm z) v‖ ≤
        C * (‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
              EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
            (fderiv ℝ (D.quotientDelReading k ((D.chart k x).symm z) s) 0)
            (fderiv ℝ (D.chartTransition k ((D.chart k x).symm z) x) z
              (complexToRealEuclideanIsometry ι v))‖ +
          (‖D.quotientDelReading k ((D.chart k x).symm z) s 0‖ + (k : ℝ) ^ (-1 / 2 : ℝ)) *
            ‖v‖) := by
  obtain ⟨C₁, hC₁, hC₁k⟩ := D.exists_norm_fderiv_flatDelWith_quotientReading_zero_sub_le hJ hρ₀ hc B
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 2 hc B
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set Q' := max Q 0
  set C₀ := max (D.bound 1) 0
  set c' := √(Fintype.card ι)
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hc' : 0 ≤ c' := Real.sqrt_nonneg _
  set γ := (1 + c') * C₀ * √2 + 2 * √2 * C₁ + √2 * Q' * C₀
  have hγ : 0 ≤ γ := by positivity
  refine ⟨c' * √2 * (2 + γ), by positivity, ?_⟩
  filter_upwards [hC₁k, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk₁ hk hk1 x z hz s h₀ h₁ hB₀ hB₁ hc₀ v
  set e := complexToRealEuclideanIsometry ι
  set r₀ := D.reading k x fun y ↦ (s y).1
  set r₁ := D.reading k x fun y ↦ (s y).2
  set y := (D.chart k x).symm z
  set τ := D.chartTransition k x y
  set τ' := D.chartTransition k y x
  set T := fderiv ℝ τ 0
  set S := fderiv ℝ τ' z
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set q := D.quotientReading k x s
  set M2 := fderiv ℝ (fderiv ℝ q) z
  set J₀ := stdComplexStructureCLM ι
  set A := complexLinearPartContinuousLinearMap J₀ (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  set H := fderiv ℝ (flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
    (D.quotientReading k y s)) 0
  set At := complexLinearPartContinuousLinearMap J₀
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ (D.quotientDelReading k y s) 0)
  set N := ‖D.quotientDelReading k y s 0‖
  set K := (k : ℝ) ^ (-1 / 2 : ℝ)
  set w := e v
  have hN : 0 ≤ N := norm_nonneg _
  have hK : 0 ≤ K := by positivity
  have hKs : (√k)⁻¹ = K := Real.inv_sqrt_eq_rpow _
  have hw : ‖w‖ = ‖v‖ := e.norm_map v
  have hz₁ : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hk1)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz₁
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  have hy : y ∈ (D.chart k x).source := (D.chart k x).map_target hzt
  have h0 : 0 ∈ τ.source := D.zero_mem_chartTransition_source hk hy
  have hτ0 : τ 0 = z := D.chartTransition_symm_zero hk hzt
  have hzs : z ∈ τ'.source := D.mem_chartTransition_source_iff.2 ⟨hzt, D.mem_source hk y⟩
  have hτ'z : τ' z = 0 := D.chartTransition_chart_symm_apply_self hk x z
  -- The quotient reading `q` at `z`.
  have hqfun : q = fun w ↦ r₁ w / r₀ w := funext (D.quotientReading_def k x s)
  have hq : ContDiffAt ℝ 2 q z :=
    D.contDiffAt_quotientReading h₀ h₁ (norm_pos_iff.1 (hc.trans_le hc₀))
  have hqQ : jetNormAt ℝ 2 q z ≤ Q' := by
    rw [hqfun]; exact (hQ h₁ h₀ hB₁ hB₀ hc₀).trans (le_max_left _ _)
  have hM2 : ‖M2‖ ≤ Q' := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (norm_iteratedFDeriv_le_jetNormAt le_rfl q z).trans hqQ
  have hqd : DifferentiableAt ℝ (fderiv ℝ q) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA (L : StdSpace ι →L[ℝ] ℂ) : ‖A L‖ ≤ ‖L‖ :=
    norm_complexLinearPartContinuousLinearMap_le (fun v ↦ by simp [J₀, norm_stdComplexStructure])
      (fun w ↦ by simp) L
  -- The reading of the quotient in the chart at `y` is `C²` at `0`.
  have hqy : ContDiffAt ℝ 2 (D.quotientReading k y s) 0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (D.quotientReading_eventuallyEq_comp_chartTransition s h0)
    exact (hτ0 ▸ hq).comp 0 (D.contDiffAt_chartTransition h0)
  -- The two transitions, and the structures.
  have hTS : T ∘L S = ContinuousLinearMap.id ℝ (StdSpace ι) := by
    have h := D.fderiv_chartTransition_comp_fderiv_chartTransition hzs
    rwa [hτ'z] at h
  have hS : ‖S‖ ≤ √2 := D.norm_fderiv_chartTransition_chart_symm_le hk (hcmp hk x) hzt hz₁
  have hT : ‖T‖ ≤ √2 :=
    D.norm_fderiv_chartTransition_zero_le hk (hcmp hk x) hy
      (by rw [show D.chart k x y = z from (D.chart k x).right_inv hzt]; exact hz₁)
  have hTJ : T (J₀ (S w)) = Jx z w := by
    have h := (D.isComplexLinear_fderiv_chartTransition h0).apply (S w)
    rw [D.chartPushforward_zero_eq hk y, hτ0] at h
    simp only [coe_coe] at h
    rw [h, ← comp_apply T S, hTS, id_apply]
  have hTw : T (S w) = w := by rw [← comp_apply T S, hTS, id_apply]
  have hJz : ‖Jx z - J₀‖ ≤ C₀ * K := by
    refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
    rw [← hKs, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC₀ hz) (Real.sqrt_nonneg _)
  have hdJy : ‖fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0‖ ≤ C₀ := by
    have h0b : (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) := by
      have hk0 : 0 < √(k : ℝ) := by nlinarith [norm_nonneg z, hz.trans_lt hk1]
      exact mem_ball_self (mul_pos hρ₀ hk0)
    refine (D.norm_fderiv_chartPushforward_le hk y h0b).trans ?_
    calc D.bound 1 * (√k)⁻¹ ≤ C₀ * (√k)⁻¹ := by gcongr; exact le_max_left _ _
      _ ≤ C₀ * 1 := by gcongr; exact Real.inv_sqrt_natCast_le_one k
      _ = C₀ := mul_one _
  -- The left side is half the coordinates of `X = A (M2 w) - i • A (M2 (J₀ w))`.
  set X := A (M2 w) - Complex.I • A (M2 (J₀ w))
  have hlhs : ‖wirtingerDeriv (quotientDel (r₁ ∘ e) (r₀ ∘ e)) (e.symm z) v‖ ≤ 2⁻¹ * (c' * ‖X‖) := by
    have h := norm_wirtingerDeriv_quotientDel_comp_le (f := r₁) (h := r₀) (hqfun ▸ hqd) v
    rwa [← hqfun] at h
  -- `X ∘L T` against `H (S w) - i • H (J₀ (S w))`.
  have hE (v' : StdSpace ι) : ‖H v' - A (M2 (T v')) ∘L T‖ ≤ C₁ * (N + K) * ‖v'‖ :=
    hk₁ x z hz s h₀ h₁ hB₀ hB₁ hc₀ v'
  have hP : ‖X ∘L T‖ ≤ 2 * ‖At (S w)‖ + γ * ((N + K) * ‖v‖) := by
    have hSw : ‖S w‖ ≤ √2 * ‖v‖ := hw ▸ S.le_of_opNorm_le hS w
    have h0 := norm_comp_sub_I_smul_le hA hE hTw hTJ
    have h1 := D.norm_fderiv_flatDelWith_quotientReading_zero_sub_I_smul_le hk y s hqy (S w)
    have hNK : N * ‖v‖ ≤ (N + K) * ‖v‖ := by gcongr; linarith
    have hKv : K * ‖v‖ ≤ (N + K) * ‖v‖ := by gcongr; linarith
    have h1' : (1 + c') * N *
        ‖fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0‖ * ‖S w‖ ≤
          (1 + c') * C₀ * √2 * ((N + K) * ‖v‖) :=
      calc _ ≤ (1 + c') * N * C₀ * (√2 * ‖v‖) := by gcongr
        _ = (1 + c') * C₀ * √2 * (N * ‖v‖) := by ring
        _ ≤ _ := by gcongr
    have h2' : 2 * (C₁ * (N + K) * ‖S w‖) ≤ 2 * √2 * C₁ * ((N + K) * ‖v‖) :=
      calc _ ≤ 2 * (C₁ * (N + K) * (√2 * ‖v‖)) := by gcongr
        _ = _ := by ring
    have h3' : ‖M2‖ * (‖Jx z - J₀‖ * ‖w‖) * ‖T‖ ≤ √2 * Q' * C₀ * ((N + K) * ‖v‖) :=
      calc _ ≤ Q' * (C₀ * K * ‖v‖) * √2 := by rw [hw]; gcongr
        _ = √2 * Q' * C₀ * (K * ‖v‖) := by ring
        _ ≤ _ := by gcongr
    simp only [γ]
    linarith
  -- Removing `T`, whose right inverse `S` has norm at most `√2`.
  have hX : ‖X‖ ≤ √2 * ‖X ∘L T‖ := by
    have h : X = (X ∘L T) ∘L S := by rw [comp_assoc, hTS, comp_id]
    calc ‖X‖ = ‖(X ∘L T) ∘L S‖ := by rw [← h]
      _ ≤ ‖X ∘L T‖ * ‖S‖ := opNorm_comp_le _ _
      _ ≤ ‖X ∘L T‖ * √2 := by gcongr
      _ = _ := mul_comm _ _
  have key := hlhs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hX.trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg 2))) hc') (by norm_num))
  have hβ : 0 ≤ (N + K) * ‖v‖ := by positivity
  have hα := norm_nonneg (At (S w))
  generalize ‖At (S w)‖ = α at key hα ⊢
  generalize (N + K) * ‖v‖ = β at key hβ ⊢
  refine key.trans ?_
  have hs : 0 ≤ c' * √2 := by positivity
  nlinarith [mul_nonneg hs hα, mul_nonneg hs hβ, mul_nonneg (mul_nonneg hs hγ) hα,
    mul_nonneg (mul_nonneg hs hγ) hβ]

/-- **From the flat alternative at `z` to the transversality quantity at `y`.** On a boundaryless
manifold, for `J` compatible with `σ`, `ι` nonempty, rescaled unitary charts of radius `ρ₀ > 0`,
`c > 0` and `B`, there is a constant `C ≥ 1`, chosen before `k` and `θ`, with the following
property, for all large `k`. Let `x` be a point, `z` a point with `‖z‖ ≤ 1`,
`y = (D.chart k x)⁻¹ z`, and `s` a pair whose components have readings `r₀` and `r₁` in the chart
at `x` that are `C²` at `z`, with `2`-jet norms at most `B` there and `c ≤ ‖r₀ z‖`. Let
`e = complexToRealEuclideanIsometry ι`, `G` a function that does not vanish near `e⁻¹ z`, such
as a Gaussian, and `u` the vector of Wirtinger derivatives of `(r₁ ∘ e / G) / (r₀ ∘ e / G)`
(`SymplecticGeometry.quotientDel`). If `θ ≤ ‖u (e⁻¹ z)‖`, or `θ * ‖v‖` is at most the norm of
the Wirtinger derivative of `u` at `e⁻¹ z` in the direction `v` for every `v`, then
`θ / C - C * k ^ (-1/2)` is at most the transversality quantity of `∂` of the pencil quotient of
`s` at `y`.

In dimension zero the second alternative always holds, so `ι` must be nonempty. -/
theorem exists_le_quotientDelTransversalityQuantity_of_flat [I.Boundaryless] [DecidableEq ι]
    [Nonempty ι] (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ →
      ∀ G : EuclideanSpace ℂ ι → ℂ,
      (∀ᶠ w in 𝓝 ((complexToRealEuclideanIsometry ι).symm z), G w ≠ 0) → ∀ θ : ℝ,
      (let u := quotientDel
          (fun w ↦ D.reading k x (fun y ↦ (s y).2) (complexToRealEuclideanIsometry ι w) / G w)
          (fun w ↦ D.reading k x (fun y ↦ (s y).1) (complexToRealEuclideanIsometry ι w) / G w);
        θ ≤ ‖u ((complexToRealEuclideanIsometry ι).symm z)‖ ∨
          ∀ v, θ * ‖v‖ ≤ ‖wirtingerDeriv u ((complexToRealEuclideanIsometry ι).symm z) v‖) →
      θ / C - C * (k : ℝ) ^ (-1 / 2 : ℝ) ≤
        D.quotientDelTransversalityQuantity k s ((D.chart k x).symm z) := by
  obtain ⟨C₁, -, hC₁k⟩ :=
    D.exists_norm_quotientDel_le_norm_quotientDelReading_chart_symm_zero hρ₀ hc B
  obtain ⟨C₂, -, hC₂k⟩ := D.exists_norm_wirtingerDeriv_quotientDel_le hJ hρ₀ hc B
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set C₂' := max C₂ 1
  have hC₂' : 0 < C₂' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C := max C₁ 1 + 3 * C₂'
  have hC1 : 1 ≤ C := by linarith [le_max_right C₁ 1]
  have hCC₁ : C₁ ≤ C := by linarith [le_max_left C₁ 1]
  have hCC₂ : 3 * C₂' ≤ C := by linarith [le_max_right C₁ 1]
  refine ⟨C, hC1, ?_⟩
  filter_upwards [hC₁k, hC₂k, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk₁ hk₂ hk hk1 x z hz s h₀ h₁ hB₀ hB₁ hc₀ G hG θ halt
  set e := complexToRealEuclideanIsometry ι
  set y := (D.chart k x).symm z
  set N := ‖D.quotientDelReading k y s 0‖
  set K := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hK : 0 ≤ K := by positivity
  have hKC : K ≤ C * K := le_mul_of_one_le_left hK hC1
  have hQ0 := D.quotientDelTransversalityQuantity_nonneg k s y
  -- The common factor `G` cancels near `e⁻¹ z`.
  have hu : quotientDel (fun w ↦ D.reading k x (fun y ↦ (s y).2) (e w) / G w)
      (fun w ↦ D.reading k x (fun y ↦ (s y).1) (e w) / G w) =ᶠ[𝓝 (e.symm z)]
      quotientDel (D.reading k x (fun y ↦ (s y).2) ∘ e) (D.reading k x (fun y ↦ (s y).1) ∘ e) :=
    quotientDel_div_eventuallyEq hG
  dsimp only at halt
  rw [hu.eq_of_nhds, hu.wirtingerDeriv_eq] at halt
  rcases le_or_gt θ 0 with hθ | hθ
  · have : θ / C ≤ 0 := div_nonpos_of_nonpos_of_nonneg hθ (by linarith)
    linarith
  rcases halt with h | h
  · -- The value: `θ ≤ C₁ (N + K)`, and `N` is at most the quantity.
    have h1 := hk₁ x z hz s (h₀.of_le (by norm_num)) (h₁.of_le (by norm_num))
      ((jetNormAt_mono _ z (by norm_num : (1 : ℕ) ≤ 2)).trans hB₀)
      ((jetNormAt_mono _ z (by norm_num : (1 : ℕ) ≤ 2)).trans hB₁) hc₀
    have h2 : θ / C ≤ N + K := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (D.quotientDelReading k y s 0)]
    linarith [D.norm_le_quotientDelTransversalityQuantity k s y]
  -- The derivative: a lower bound for the complex-linear part `A` at `0` of the reading at `y`.
  rw [D.le_quotientDelTransversalityQuantity_iff]
  intro hN w
  have hz₁ : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hk1)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := ball_subset_ball (by gcongr) hz₁
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz₀
  set T := fderiv ℝ (D.chartTransition k x y) 0
  set S := fderiv ℝ (D.chartTransition k y x) z
  have hST : S ∘L T = ContinuousLinearMap.id ℝ (StdSpace ι) :=
    D.fderiv_chartTransition_comp_fderiv_chartTransition_zero hk hzt
  have hS : ‖S‖ ≤ √2 := D.norm_fderiv_chartTransition_chart_symm_le hk (hcmp hk x) hzt hz₁
  -- The direction `v = e⁻¹ (T w)`, sent by `S ∘ e` to `w`.
  set v := e.symm (T w)
  have hSv : S (e v) = w := by
    rw [LinearIsometryEquiv.apply_symm_apply, ← comp_apply S T, hST, id_apply]
  have hw : ‖w‖ ≤ √2 * ‖v‖ := by
    rw [← hSv, ← e.norm_map v]
    exact S.le_of_opNorm_le hS (e v)
  have h2 := hk₂ x z hz s h₀ h₁ hB₀ hB₁ hc₀ v
  rw [hSv] at h2
  have h3 := (h v).trans h2
  set a := ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ (D.quotientDelReading k y s) 0) w‖
  set η := θ / C - C * K
  have ha : 0 ≤ a := norm_nonneg _
  rcases le_or_gt η 0 with hη | hη
  · nlinarith [norm_nonneg w]
  have hNn : 0 ≤ N := norm_nonneg _
  have hvn : 0 ≤ ‖v‖ := norm_nonneg _
  -- `θ ‖v‖ ≤ C₂' (a + (N + K) ‖v‖)`, with `3 θ / C ≤ θ / C₂'` and `N < η`.
  have h4 : θ / C₂' * ‖v‖ ≤ a + (N + K) * ‖v‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC₂']
    have : C₂ ≤ C₂' := le_max_left _ _
    nlinarith [mul_nonneg hNn hvn, mul_nonneg hK hvn]
  have h5 : 3 * θ / C ≤ θ / C₂' := by
    rw [div_le_div_iff₀ (by linarith) hC₂']
    nlinarith
  have h6 : √2 * η ≤ θ / C₂' - N - K := by
    have : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h7 : 3 * θ / C = 3 * (θ / C) := mul_div_assoc _ _ _
    nlinarith
  calc η * ‖w‖ ≤ η * (√2 * ‖v‖) := by gcongr
    _ = √2 * η * ‖v‖ := by ring
    _ ≤ (θ / C₂' - N - K) * ‖v‖ := by gcongr
    _ ≤ a := by nlinarith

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
  have hty : ‖t y‖ ≤ m := D.norm_le_max_jetNorm hk 2 t y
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
    rw [← hswap, Prod.norm_swap]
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
