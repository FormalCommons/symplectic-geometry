/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.Normed.Operator.SmulRight
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.Complex.DbarFunction
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Complex
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ZeroInBall
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroDistance

/-!
# Critical points of the pencil quotient

This file is about the critical points of the pencil quotient
`SymplecticGeometry.pencilQuotient k (s k)` of a pair `s = (s⁰, s¹)` of asymptotically
holomorphic sequences of sections. It bounds `∂̄` of the quotient where the pair
is not small and its first component carries a fixed share of its norm, shows that `∂`
dominates `∂̄` where the pair is small and uniformly transverse, and proves estimates on the
reading `u = D.quotientDelReading k y (s k)` of `∂` of the quotient in the chart centred at a
point `y` where `∂̄` dominates, from which `∂` of the quotient has a unique zero in that chart
near `y`. It deduces that, where the first component carries a fixed share of the norm, the
zeros of `∂` of the quotient are uniformly separated and finite in number, and come close to
every point where `∂̄` dominates: the counterparts for the pencil quotient of the results of
`Weinstein/Complement/Transversality/Zeros.lean` for a single section.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_pencilQuotient_le`: for a
  pair of asymptotically holomorphic sequences and `η > 0`, there is `C` such that for `k` large,
  at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled `∂̄` of the pencil
  quotient, `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖`, is at most
  `C * k ^ (-1/2)`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_flatDbarWith_quotientReading_le`:
  under the same hypotheses, with `q` the reading of the pencil quotient in the chart centred at
  `y`, `q` is smooth at `0`, the derivative at `0` of the `∂̄` of `q` on the chart has norm at most
  `C * k ^ (-1/2)`, and that of `q` norm at most `C`.
* `SymplecticGeometry.norm_dbarFunction_pencilQuotient_lt_norm_delFunction`: at a single point
  `y` and a single `k`, with `(s y).1 ≠ 0`, `‖s y‖ ≤ 2 * ‖(s y).1‖` and both components of
  the pair differentiable at `y`, if the `(1,0)`-parts of the pair have a right inverse of
  rescaled norm at most `η⁻¹` and the rescaled `(0,1)`-parts of both components are below
  `η / 3`, then, for the pencil quotient `f`, `‖∂̄f y‖ < ‖∂f y‖`. It is the case `κ = 1` of
  `norm_dbarFunction_pencilQuotient_lt_mul_norm_delFunction`, which compares `‖∂̄f y‖` with
  `κ * ‖∂f y‖`. Both rest on the Leibniz rule `powerConnection_snd_eq` for `s¹ = f • s⁰`, the
  lower bound `one_le_norm_delFunction_mul` on `∂f` and the upper bound
  `ContinuousLinearMap.norm_mul_norm_le_of_eq_smul_add_smulRight` on `∂̄f`.
* `SymplecticGeometry.powerConnection_smul_fst_sub_smul_snd`: `D_k` is linear on the members
  `b • s⁰ - a • s¹` of the pencil, at a point where both components are differentiable.
* `SymplecticGeometry.powerConnection_smul_fst_sub_smul_snd_eq`: at a zero `y` of a member
  `u = b • s⁰ - a • s¹` of the pencil with `(s y).1 ≠ 0`, the Leibniz rule and `b = a * f y`
  give `D_k u = -a • (df_y ⊗ s⁰(y))` for the pencil quotient `f`.
  `SymplecticGeometry.norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart`
  deduces, for `![a, b] ≠ 0` (so that `a ≠ 0`), that `‖∂̄f y‖ < ‖∂f y‖` makes the `(0,1)`-part
  of `D_k u` at `y` smaller in norm than its `(1,0)`-part: the hypothesis of the zero-set criterion
  `dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt` at `y`, once the parts are written as
  the complex-antilinear and complex-linear parts. Its form
  `norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_swap` takes
  `(s y).2 ≠ 0` and the inequality for the pencil quotient of the swapped pair.
* `SymplecticGeometry.IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
  if the pair is moreover uniformly transverse with constant `η > 0`, then for every `κ > 0` and
  `k` large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and
  `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, `‖∂̄f y‖ < κ * ‖∂f y‖` for the pencil quotient `f`. Taking
  `κ ≤ 1`, `f` has no critical point there.
  `IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le` is its
  contrapositive: where moreover `κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, `η ≤ ‖s k y‖`.
  `IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero` and its form for the
  swapped pair give this at the zeros of `∂f`.
* `IsAsymptoticallyHolomorphic.exists_norm_quotientDelReading_zero_le`:
  there is `C` such that for `k` large, at every `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`
  and every `κ > 0` with `κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, `‖u 0‖ ≤ κ⁻¹ * C * k ^ (-1/2)`: by
  `norm_quotientDelReading_zero`, `‖u 0‖` is the rescaled `‖∂f y‖`, and the rescaled `‖∂̄f y‖`
  is `O(k ^ (-1/2))` by the first result.
* `IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart`:
  if `s` is moreover uniformly transverse in the sense of `∂` of the quotient with constants
  `η` and `η' > 0`, then for `k` large, at such points with `η ≤ ‖s k y‖`, the complex-linear
  part `A` of `fderiv ℝ u 0` has `η' * ‖v‖ ≤ ‖A v‖`, since `‖u 0‖ < η'` there
  (`le_quotientDelTransversalityQuantity_iff`). In dimension zero this holds since `v = 0`.
* `IsAsymptoticallyHolomorphic.exists_norm_complexAntilinearPart_fderiv_quotientDelReading_le`:
  on a boundaryless manifold with `ρ₀ > 0`, there is `C` such that for `k` large, at every `y`
  with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the complex-antilinear part of `fderiv ℝ u 0` has
  norm at most `C * k ^ (-1/2)`. At the centre the pushed-forward structure is `J₀`
  (`chartPushforward_zero_eq`), so
  `SymplecticGeometry.norm_complexAntilinearPart_fderiv_stdFrameCoords_flatDelWith_le` bounds
  that part by the derivative at `0` of `∂̄` of the quotient reading and the product of the
  derivatives of the structure and of the quotient reading, which
  `exists_norm_fderiv_flatDbarWith_quotientReading_le` and `norm_fderiv_chartPushforward_zero_le`
  bound.
* `IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_quotientDelReading_le`: for `η > 0`
  there are `R > 0` and `C ≥ 0` such that for `k` large, at every `y` with `η ≤ ‖(s k y).1‖`
  and on the ball of radius `R`, `u` is `C²` with `2`-jet norm at most `C`. On such a ball
  the readings of both components have bounded `3`-jets and that of the first has norm at
  least `η / 2`
  (`IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm`, in
  `AsymptoticallyHolomorphic/ChartChange.lean`), so
  `exists_forall_jetNormAt_quotientDelReading_le` applies.
* `IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientDelReading_sub_le`:
  there are `R > 0` and `c > 0` such that for `k` large, at every `y` with `η ≤ ‖(s k y).1‖`,
  and every `z` with `‖z‖ ≤ R`, `u` is differentiable at `z` and
  `‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ c * ‖z‖`.
  By the previous result the `2`-jet of `u` is bounded on the ball of radius `2 * R`, and
  `Convex.norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le` concludes. This follows the
  proof of `IsAsymptoticallyHolomorphic.exists_norm_fderiv_delReading_sub_le`, as the first two
  follow `IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le` and
  `IsUniformlyTransverseDel.eventually_mul_norm_le_norm_fderiv_delReading`.
* `IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_fderiv_quotientDelReading`:
  under the hypotheses of the lower bound on the complex-linear part, for `k` large,
  `η' / 2 * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖`, since the antilinear part is `O(k^(-1/2))`
  (`TauCeti.sub_mul_norm_le_norm_apply_of_complexLinearPartContinuousLinearMap`).
* `IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero`: the
  quantitative inverse function theorem, applied with the lower bound and the Lipschitz estimate
  in the form
  `SymplecticGeometry.exists_pos_forall_exists_mem_closedBall_of_eq_zero_iff_of_finrank_eq`.
  There is `r > 0` such that for `k` large, at every `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`
  where `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` and
  `‖u 0‖ ≤ η' / 2 * r / 2`, `∂f` vanishes at the image under the inverse chart of a unique point
  `z` of the closed ball of radius `r`, with `‖z‖ ≤ 2 * (η' / 2)⁻¹ * ‖u 0‖`;
  `quotientDelReading_eq_zero_iff` carries the zeros of `u` to those of `∂f`. This follows the
  proof of `IsUniformlyTransverseDel.exists_eventually_oneZeroPart_chart_symm_eq_zero`.
* `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero`,
  `IsUniformlyTransverseQuotientDel.eventually_finite_setOf_delFunction_eq_zero` and
  `IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart`:
  on a closed manifold, if the pair is uniformly transverse with constant `η`, and in the sense
  of `∂` of the pencil quotient with constants `η` and `η'`,
  then let `Δ k` be the set of `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and
  `∂f a = 0`. There is `ρ₁ > 0` such that for `k` large each point of `Δ k` is at
  `rescaledDist I k` at least `2 * ρ₁` from every other zero of `∂f`, so that `Δ k` is finite
  (`finite_of_le_rescaledDist`, for `M` preconnected); and for every `κ > 0`, `ρ > 0` and `k`
  large, every `y` with `(s k y).1 ≠ 0`, `‖(s k y).2‖ ≤ ‖(s k y).1‖` and
  `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` is at `rescaledDist I k` less than `ρ` from a point of `Δ k`. The
  separation applies the uniqueness of the zero in the chart centred at a point of `Δ k`, where
  `η ≤ ‖s k a‖` by the contrapositive above, and
  `exists_eventually_le_rescaledDist_of_chart_symm_mem`; the covering takes the zero in the
  chart centred at `y`, read at a point `z` so close to `0` that its image lies in `Δ k`, and
  applies `eventually_exists_rescaledDist_lt_of_exists_chart_symm_mem`.
  These follow the proofs of
  `IsUniformlyTransverseDel.exists_eventually_le_rescaledDist_of_oneZeroPart_eq_zero` and
  `IsUniformlyTransverseDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart`.
  That the image lies in `Δ k` is
  `IsAsymptoticallyHolomorphic.exists_eventually_norm_le_two_mul_norm_fst_chart_symm`: near a
  centre where `η ≤ ‖s k y‖` and the first component dominates, it keeps at least half of the
  norm, since by `exists_eventually_abs_norm_chart_symm_sub_norm_le` the norm of each component
  moves at most linearly in the chart.
* `IsUniformlyTransverseQuotientDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`: the
  combination of the three results above with what holds at each point `a` of `Δ k`. Since
  `∂f a = 0`, `∂̄` dominates there with `κ = 1`, so `η ≤ ‖s k a‖` by the contrapositive above,
  `exists_eventually_le_rescaledDist_of_le_norm_prod` keeps `a` at a fixed rescaled distance from
  the zeros of `s k`, and the two lower bounds on the derivative of the reading of `∂f` hold
  at `a`. It has the form of
  `IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`.

## Proof of the bound

Write `f⁰`, `f¹` for the readings of the components in the chart centred at `y` and `q` for the
reading of the pencil quotient, so that `q * f⁰ = f¹` near the centre, where `f⁰` does not vanish.
The germ identity
`SymplecticGeometry.RescaledUnitaryCharts.flatDbarWith_quotientReading_eventuallyEq` (the
connection terms of the two components cancel in the quotient) gives, at the centre,
`f⁰(0) • ∂̄q(0) = ∂̄f¹(0) - q(0) • ∂̄f⁰(0)`. The `∂̄` readings at the centre are
`O(k^(-1/2))` by asymptotic holomorphy, `|q(0)| = ‖s¹ y‖ / ‖s⁰ y‖ ≤ 2` and
`|f⁰(0)| = ‖s⁰ y‖ ≥ η / 4`, so `∂̄q(0)` is `O(k^(-1/2))`. The norm of `∂̄q(0)` is
`(2π k)^(-1/2)` times the operator norm of `∂̄` of the pencil quotient at `y`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDbarWith_comp_chart_symm_zero`), which gives
the bound.

## Proof of the bound on the derivative

Near the centre, `∂̄q = (f⁰)⁻¹ • (∂̄f¹ - q • ∂̄f⁰)`
(`SymplecticGeometry.RescaledUnitaryCharts.flatDbarWith_quotientReading_eventuallyEq`). The
derivative at `0` of a function is at most its `1`-jet norm there
(`SymplecticGeometry.norm_fderiv_le_jetNormAt`). The Leibniz bound
`SymplecticGeometry.jetNormAt_fun_smul_le` for jet norms, and the bound
`SymplecticGeometry.exists_jetNormAt_div_le` for the jets of the quotients `q = f¹ / f⁰` and
`1 / f⁰` where `|f⁰(0)| ≥ η / 4`, reduce both bounds to the `1`-jet bounds of asymptotic
holomorphy: those of `f⁰` and `f¹` are bounded, and those of `∂̄f⁰` and `∂̄f¹` are
`O(k^(-1/2))`.

## Proof of the domination where the pair is small

Write `f` for the pencil quotient, `∂sⁱ` and `∂̄sⁱ` for the `(1,0)`- and `(0,1)`-parts of the
covariant derivatives of the components at `y`. Near `y` the first component does not vanish
(`VectorBundle.eventually_ne_zero`), so `s¹ = f • s⁰` there, and the Leibniz rule
`IsCovariantDerivativeOn.leibniz_complex`, for the complex linear connection, gives
`∂s¹ = f(y) • ∂s⁰ + ∂f ⊗ s⁰(y)` and
`∂̄s¹ = f(y) • ∂̄s⁰ + ∂̄f ⊗ s⁰(y)`. Uniform transversality gives, since `‖s k y‖ < η`, a right
inverse `g` of the pair `(∂s⁰, ∂s¹)` of norm at most `(2π k)^(-1/2) η⁻¹`
(`SymplecticGeometry.le_pairTransversalityQuantity_iff`). The vector `v = g (0, s⁰(y))` has
`∂s⁰ v = 0` and `∂s¹ v = s⁰(y)`, so `∂f v = 1`, and
`η ≤ (2π k)^(-1/2) ‖∂f‖ ‖s⁰(y)‖`. On the other side
`‖∂̄f‖ ‖s⁰(y)‖ ≤ ‖∂̄s¹‖ + 2 ‖∂̄s⁰‖`, since `|f(y)| ≤ 2`, and the rescaled norms of `∂̄sⁱ` are
`O(k^(-1/2))` by asymptotic holomorphy
(`SymplecticGeometry.RescaledUnitaryCharts.exists_rpow_mul_norm_zeroOnePart_powerConnection_le`),
so for `k` large `(2π k)^(-1/2) ‖∂̄f‖ ‖s⁰(y)‖ < κ η`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Section 7.4
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff Topology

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

/-- **The derivative of `∂̄` of the pencil quotient reading at the centre is `O(k^(-1/2))`.**
Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences of sections and `η > 0`.
There is a constant `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the reading `q` of the pencil quotient in the chart centred
at `y` is smooth at `0`, and has `‖fderiv ℝ (flatDbarWith J_y q) 0‖ ≤ C * k ^ (-1/2)`, for `J_y`
the structure `J` pushed forward by the chart, and `‖fderiv ℝ q 0‖ ≤ C`. -/
theorem exists_norm_fderiv_flatDbarWith_quotientReading_le {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ContDiffAt ℝ ∞ (D.quotientReading k y (s k)) 0 ∧
        ‖fderiv ℝ (flatDbarWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
          (D.quotientReading k y (s k))) 0‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ‖fderiv ℝ (D.quotientReading k y (s k)) 0‖ ≤ C := by
  rw [isAsymptoticallyHolomorphic_def] at hs₀ hs₁
  obtain ⟨A₀, hA₀⟩ := hs₀.2 1
  obtain ⟨A₁, hA₁⟩ := hs₁.2 1
  -- `K` bounds the `1`-jets of the quotient reading and of the reciprocal of `f⁰`.
  obtain ⟨K, hK⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 1
    (by positivity : (0 : ℝ) < η / 4) (max (max A₀ A₁) 1)
  set K' := max K 0
  set B₀ := max A₀ 0
  set B₁ := max A₁ 0
  refine ⟨2 * K' * (B₁ + 2 * K' * B₀) + K', ?_⟩
  filter_upwards [hs₀.1, hs₁.1, hA₀, hA₁, Filter.eventually_ge_atTop k₀] with
    k h₀ h₁ hk₀ hk₁ hk y hy hy₁
  set f₀ := D.reading k y (fun y ↦ (s k y).1)
  set f₁ := D.reading k y (fun y ↦ (s k y).2)
  set R₀ := D.dbarReading k y (fun y ↦ (s k y).1)
  set R₁ := D.dbarReading k y (fun y ↦ (s k y).2)
  set q := D.quotientReading k y (s k)
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- The first component is at least `η / 4` at `y`.
  have hη₀ : η / 4 ≤ ‖f₀ 0‖ := D.div_four_le_norm_reading_fst_apply_zero hk hy hy₁
  have hne : f₀ 0 ≠ 0 := D.reading_fst_apply_zero_ne_zero hk hη hy hy₁
  have hq : ContDiffAt ℝ ∞ q 0 := D.contDiffAt_quotientReading (h₀ y).1 (h₁ y).1 hne
  -- The `1`-jet bounds.
  have hJ₀ : jetNormAt ℝ 1 f₀ 0 ≤ max (max A₀ A₁) 1 :=
    (D.jetNorm_def k 1 _ y ▸ (hk₀ y).1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hJ₁ : jetNormAt ℝ 1 f₁ 0 ≤ max (max A₀ A₁) 1 :=
    (D.jetNorm_def k 1 _ y ▸ (hk₁ y).1).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hqK : jetNormAt ℝ 1 q 0 ≤ K' := by
    rw [show q = fun w ↦ f₁ w / f₀ w from funext (D.quotientReading_def k y (s k))]
    exact (hK ((h₁ y).1.of_le h1) ((h₀ y).1.of_le h1) hJ₁ hJ₀ hη₀).trans (le_max_left _ _)
  have hinvK : jetNormAt ℝ 1 (fun w ↦ (f₀ w)⁻¹) 0 ≤ K' := by
    have h := hK contDiffAt_const ((h₀ y).1.of_le h1)
      ((jetNormAt_const 1 (1 : ℂ) 0).trans_le (by rw [norm_one]; exact le_max_right _ _))
      hJ₀ hη₀
    simp only [one_div] at h
    exact h.trans (le_max_left _ _)
  have : 0 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hR₀ : jetNormAt ℝ 1 R₀ 0 ≤ B₀ * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (D.dbarJetNorm_def k 1 _ y ▸ (hk₀ y).2).trans (by gcongr; exact le_max_left _ _)
  have hR₁ : jetNormAt ℝ 1 R₁ 0 ≤ B₁ * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (D.dbarJetNorm_def k 1 _ y ▸ (hk₁ y).2).trans (by gcongr; exact le_max_left _ _)
  refine ⟨hq, ?_, (norm_fderiv_le_jetNormAt le_rfl q 0).trans (hqK.trans ?_)⟩
  swap
  · have : 0 ≤ K' := le_max_right _ _
    have : 0 ≤ 2 * K' * (B₁ + 2 * K' * B₀) :=
      mul_nonneg (by positivity) (add_nonneg (le_max_right _ _)
        (mul_nonneg (by positivity) (le_max_right _ _)))
    linarith
  -- Near the centre, `∂̄q = (f⁰)⁻¹ • G` with `G = ∂̄f¹ - q • ∂̄f⁰`.
  have heq := D.flatDbarWith_quotientReading_eventuallyEq
    (ContDiffAt.eventually_differentiableAt (h₀ y).1 (by simp))
    (ContDiffAt.eventually_differentiableAt (h₁ y).1 (by simp)) hne
  set G := R₁ - fun z ↦ q z • R₀ z
  -- The `1`-jet of `(f⁰)⁻¹ • G` bounds the derivative at the centre.
  have hG : ContDiffAt ℝ 1 G 0 :=
    ((h₁ y).2.of_le h1).sub ((hq.of_le h1).smul ((h₀ y).2.of_le h1))
  have hJG : jetNormAt ℝ 1 G 0 ≤ (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (jetNormAt_sub_le ((h₁ y).2.of_le h1)
      ((hq.of_le h1).smul ((h₀ y).2.of_le h1))).trans ?_
    have hsm : jetNormAt ℝ 1 (q • R₀) 0 ≤ 2 ^ 1 * jetNormAt ℝ 1 q 0 * jetNormAt ℝ 1 R₀ 0 :=
      jetNormAt_fun_smul_le (hq.of_le h1) ((h₀ y).2.of_le h1)
    refine (add_le_add le_rfl hsm).trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) 1 R₀ 0
    calc jetNormAt ℝ 1 R₁ 0 + 2 ^ 1 * jetNormAt ℝ 1 q 0 * jetNormAt ℝ 1 R₀ 0
        ≤ B₁ * (k : ℝ) ^ (-1 / 2 : ℝ) + 2 ^ 1 * K' * (B₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
          gcongr
      _ = (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
  rw [heq.fderiv_eq]
  refine (norm_fderiv_le_jetNormAt le_rfl _ _).trans
    ((jetNormAt_fun_smul_le (((h₀ y).1.of_le h1).inv hne) hG).trans ?_)
  have := jetNormAt_nonneg (𝕜 := ℝ) 1 G 0
  calc 2 ^ 1 * jetNormAt ℝ 1 (fun w ↦ (f₀ w)⁻¹) 0 * jetNormAt ℝ 1 G 0
      ≤ 2 ^ 1 * K' * ((B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
        gcongr
    _ = 2 * K' * (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    _ ≤ (2 * K' * (B₁ + 2 * K' * B₀) + K') * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        have : 0 ≤ K' := le_max_right _ _
        gcongr
        linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The `∂̄` of the pencil quotient is `O(k^(-1/2))` where the first component dominates.**
Let the metric of `M` be `g(u, w) = σ(u, J w)`, and let `s = (s⁰, s¹)` be a pair of
asymptotically holomorphic sequences of sections and `η > 0`. There is a constant `C` such that,
for `k` large, at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled
operator norm `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖` of `∂̄` of the
pencil quotient is at most `C * k ^ (-1/2)`. -/
theorem exists_norm_zeroOnePart_pencilQuotient_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖ ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [isAsymptoticallyHolomorphic_def] at hs₀ hs₁
  obtain ⟨C₀, hC₀⟩ := hs₀.2 0
  obtain ⟨C₁, hC₁⟩ := hs₁.2 0
  refine ⟨4 * (C₁ + 2 * C₀) / η, ?_⟩
  filter_upwards [hs₀.1, hs₁.1, hC₀, hC₁, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k h₀ h₁ hk₀ hk₁ hk hk0 y hy hy₁
  set f₀ := D.reading k y (fun y ↦ (s k y).1)
  set q := D.quotientReading k y (s k)
  have hx := D.chart_symm_zero hk y
  -- The first component is at least `η / 4` at `y`.
  have hη₀ : η / 4 ≤ ‖f₀ 0‖ := D.div_four_le_norm_reading_fst_apply_zero hk hy hy₁
  have hne : f₀ 0 ≠ 0 := D.reading_fst_apply_zero_ne_zero hk hη hy hy₁
  have hgw (w : StdSpace ι) : pencilQuotient k (s k) ((D.chart k y).symm w) = q w :=
    (D.quotientReading_eq_pencilQuotient k y (s k) w).symm
  have hne₀ : (s k y).1 ≠ 0 := norm_pos_iff.1 (by linarith)
  -- The Leibniz rule at the centre.
  set dq := flatDbarWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) q 0
  have hL' : f₀ 0 • dq =
      D.dbarReading k y (fun y ↦ (s k y).2) 0 -
        q 0 • D.dbarReading k y (fun y ↦ (s k y).1) 0 := by
    have h : dq = _ := (D.flatDbarWith_quotientReading_eventuallyEq
      (ContDiffAt.eventually_differentiableAt (h₀ y).1 (by simp))
      (ContDiffAt.eventually_differentiableAt (h₁ y).1 (by simp)) hne).self_of_nhds
    rw [h, smul_inv_smul₀ hne]
  -- The bounds on the `∂̄` readings and on the quotient at the centre.
  have hb₀ : ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤ C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₀ y).2
    rwa [dbarJetNorm_zero] at this
  have hb₁ : ‖D.dbarReading k y (fun y ↦ (s k y).2) 0‖ ≤ C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₁ y).2
    rwa [dbarJetNorm_zero] at this
  have hq0 : ‖q 0‖ ≤ 2 := by
    rw [← hgw, hx]
    exact norm_pencilQuotient_le ((norm_snd_le (s k y)).trans hy₁) hne₀
  set B := (C₁ + 2 * C₀) * (k : ℝ) ^ (-1 / 2 : ℝ)
  have hB : ‖f₀ 0‖ * ‖dq‖ ≤ B := by
    rw [← norm_smul, hL']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖q 0‖ * ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤
        2 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul hq0 hb₀ (norm_nonneg _) zero_le_two
    simp only [B]
    linarith
  rw [← D.norm_flatDbarWith_comp_chart_symm_zero hg hk hk0, funext hgw]
  calc ‖dq‖ ≤ B / (η / 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖dq‖ * (η / 4) ≤ ‖dq‖ * ‖f₀ 0‖ := by gcongr
          _ ≤ B := by rw [mul_comm]; exact hB
    _ = 4 * (C₁ + 2 * C₀) / η * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        simp only [B]
        field_simp

end RescaledUnitaryCharts

/-! ### No critical points where the pair is small -/

section Small

open RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

omit [∀ x, Nonempty (P x)] in
/-- **The Leibniz rule for the pencil quotient.** Where the first component of the pair `s` does
not vanish and both components are differentiable at `y`, the pencil quotient `f`
satisfies `D_k s¹ = f(y) • D_k s⁰ + df_y ⊗ s⁰(y)` at `y`: near `y`, `s¹ = f • s⁰`. -/
theorem powerConnection_snd_eq {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    {y : M}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hne : (s y).1 ≠ 0) :
    powerConnection α k (fun y' ↦ (s y').2) y =
      pencilQuotient k s y • powerConnection α k (fun y' ↦ (s y').1) y +
        (mvfderiv I (pencilQuotient k s) y).smulRight (s y).1 := by
  -- Near `y`, the second component is the pencil quotient times the first.
  have hev : ∀ᶠ y' in 𝓝 y, (s y').2 = (pencilQuotient k s • fun y' ↦ (s y').1) y' := by
    filter_upwards [VectorBundle.eventually_ne_zero ℝ (b := id) (s := fun y' ↦ (s y').1)
      hd₀.continuousAt hne] with y' hy'
    exact (pencilQuotient_smul_fst hy').symm
  have hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' ((pencilQuotient k s • fun y' ↦ (s y').1) y'))
      y :=
    hd₁.congr_of_eventuallyEq
      (hev.mono fun y' h ↦ congrArg (TotalSpace.mk' (PowerModel k) y') h.symm)
  have hcov := (powerConnection α k).isCovariantDerivativeOnUniv
  rw [← hcov.leibniz_complex (isComplexLinearOperator_powerConnection α k) hd₀
    (mdifferentiableAt_pencilQuotient hd₀ hd₁ hne)]
  exact hcov.congr_of_eventuallyEq hd₁ hd Filter.univ_mem hev

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [∀ x, Nonempty (P x)] in
/-- **A right inverse of the `(1,0)`-parts bounds `∂` of the pencil quotient below.** If `g` is a
right inverse of the `(1,0)`-parts of the derivatives of the pair `s` at `y`, and
`∂s¹ = f(y) • ∂s⁰ + ∂f ⊗ s⁰(y)` there for the pencil quotient `f`, with `s⁰(y) ≠ 0`, then
`1 ≤ ‖∂f‖ ‖g‖ ‖s⁰(y)‖`: `∂f` takes the value `1` on the vector `g (0, s⁰(y))`. -/
theorem one_le_norm_delFunction_mul {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} (hne : (s y).1 ≠ 0)
    (hdel : J.oneZeroPart (powerConnection α k (fun y' ↦ (s y').2) y) =
      pencilQuotient k s y • J.oneZeroPart (powerConnection α k (fun y' ↦ (s y').1) y) +
        (J.delFunction (pencilQuotient k s) y).smulRight (s y).1)
    {g : PowerBundle P k y × PowerBundle P k y →L[ℝ] TangentSpace I y}
    (hg : pairOneZeroPart J α k s y ∘L g = ContinuousLinearMap.id ℝ _) :
    1 ≤ ‖J.delFunction (pencilQuotient k s) y‖ * (‖g‖ * ‖(s y).1‖) := by
  set w : PowerBundle P k y × PowerBundle P k y := (0, (s y).1)
  have hgw := congrArg (· w) hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, pairOneZeroPart_apply,
    w, Prod.mk.injEq] at hgw
  obtain ⟨h0, h1⟩ := hgw
  have hone : J.delFunction (pencilQuotient k s) y (g w) = 1 := by
    rw [hdel, add_apply, smul_apply, h0, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply] at h1
    exact smul_left_injective ℂ hne (h1.trans (one_smul ℂ _).symm)
  have hnw : ‖w‖ = ‖(s y).1‖ := by simp [w]
  calc (1 : ℝ) = ‖J.delFunction (pencilQuotient k s) y (g w)‖ := by rw [hone, norm_one]
    _ ≤ ‖J.delFunction (pencilQuotient k s) y‖ * (‖g‖ * ‖(s y).1‖) :=
        (J.delFunction _ y).le_opNorm_of_le (by rw [← hnw]; exact g.le_opNorm w)

omit [∀ x, Nonempty (P x)] in
/-- **`∂` of the pencil quotient dominates `∂̄` at a point, up to a factor.** Let `s` be a pair
of sections of `PowerBundle P k` and `y` a point with `(s y).1 ≠ 0` and
`‖s y‖ ≤ 2 * ‖(s y).1‖`, where both components are differentiable, and `f` the pencil
quotient. Write `c = (2π k)^(-1/2)`. If the `(1,0)`-parts of the derivatives of the pair at
`y` have a right inverse `g` with `‖g‖ ≤ c * η⁻¹`, and the rescaled `(0,1)`-parts of the
derivatives of the components satisfy `c * ‖∂̄s¹‖ + 2 * (c * ‖∂̄s⁰‖) < κ * η`, then
`‖∂̄f y‖ < κ * ‖∂f y‖`. -/
theorem norm_dbarFunction_pencilQuotient_lt_mul_norm_delFunction {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {η κ : ℝ}
    (hne : (s y).1 ≠ 0) (hy : ‖s y‖ ≤ 2 * ‖(s y).1‖)
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    {g : PowerBundle P k y × PowerBundle P k y →L[ℝ] TangentSpace I y}
    (hg : pairOneZeroPart J α k s y ∘L g = ContinuousLinearMap.id ℝ _)
    (hgn : ‖g‖ ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * η⁻¹)
    (hsum : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
          ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').2) y)‖ +
        2 * ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
          ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').1) y)‖) < κ * η) :
    ‖J.dbarFunction (pencilQuotient k s) y‖ < κ * ‖J.delFunction (pencilQuotient k s) y‖ := by
  set f := pencilQuotient k s
  set s₀ : Π y, PowerBundle P k y := fun y ↦ (s y).1
  set s₁ : Π y, PowerBundle P k y := fun y ↦ (s y).2
  set c := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  have hs₀y : 0 < ‖s₀ y‖ := norm_pos_iff.2 hne
  -- The Leibniz rule splits the `(1,0)`- and `(0,1)`-parts of `D_k s¹` at `y`.
  have hfs := powerConnection_snd_eq (α := α) hd₀ hd₁ hne
  have hdel : J.oneZeroPart (powerConnection α k s₁ y) =
      f y • J.oneZeroPart (powerConnection α k s₀ y) + (J.delFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.oneZeroPart_add, J.oneZeroPart_complex_smul, J.oneZeroPart_mvfderiv_smulRight]
  have hdbar : J.zeroOnePart (powerConnection α k s₁ y) =
      f y • J.zeroOnePart (powerConnection α k s₀ y) + (J.dbarFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.zeroOnePart_add, J.zeroOnePart_complex_smul, J.zeroOnePart_mvfderiv_smulRight]
  -- The right inverse bounds `∂f` below: `1 ≤ ‖∂f‖ c η⁻¹ ‖s⁰ y‖`, so `c > 0` and `η > 0`.
  have hlow : 1 ≤ ‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖) :=
    (one_le_norm_delFunction_mul hne hdel hg).trans (by gcongr)
  have hc₀ : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hcη : 0 < c * η⁻¹ := by
    by_contra h
    have : ‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hs₀y.le)
    linarith
  have hc : 0 < c := lt_of_le_of_ne hc₀ fun h ↦ by simp [← h] at hcη
  have hη : 0 < η := inv_pos.1 (pos_of_mul_pos_right hcη hc₀)
  -- The `(0,1)`-parts of the components bound `∂̄f` above: `c ‖∂̄f‖ ‖s⁰ y‖ < κ η`, as
  -- `‖f y‖ ≤ 2`.
  have hf2 : ‖f y‖ ≤ 2 := norm_pencilQuotient_le ((norm_snd_le (s y)).trans hy) hne
  have hupc : c * (‖J.dbarFunction f y‖ * ‖s₀ y‖) < κ * η := by
    refine lt_of_le_of_lt ?_ hsum
    calc c * (‖J.dbarFunction f y‖ * ‖s₀ y‖)
        ≤ c * (‖J.zeroOnePart (powerConnection α k s₁ y)‖ +
          2 * ‖J.zeroOnePart (powerConnection α k s₀ y)‖) := by
          gcongr
          exact (ContinuousLinearMap.norm_mul_norm_le_of_eq_smul_add_smulRight hdbar).trans
            (by gcongr)
      _ = _ := by ring
  have hκη : 0 ≤ κ * η := (by positivity : 0 ≤ c * (‖J.dbarFunction f y‖ * ‖s₀ y‖)).trans hupc.le
  -- Combining the two bounds.
  have hkey : (c * ‖s₀ y‖) * ‖J.dbarFunction f y‖ <
      (c * ‖s₀ y‖) * (κ * ‖J.delFunction f y‖) := by
    calc (c * ‖s₀ y‖) * ‖J.dbarFunction f y‖ = c * (‖J.dbarFunction f y‖ * ‖s₀ y‖) := by ring
      _ < κ * η := hupc
      _ ≤ κ * η * (‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖)) := by nlinarith
      _ = (c * ‖s₀ y‖) * (κ * ‖J.delFunction f y‖) := by field_simp
  exact lt_of_mul_lt_mul_left hkey (by positivity)

omit [∀ x, Nonempty (P x)] in
/-- **`∂` of the pencil quotient dominates `∂̄` at a point.** Let `s` be a pair of sections of
`PowerBundle P k` and `y` a point with `(s y).1 ≠ 0` and `‖s y‖ ≤ 2 * ‖(s y).1‖`, where both
components are differentiable, and `f` the pencil quotient. Write `c = (2π k)^(-1/2)`. If the
`(1,0)`-parts of the derivatives of the pair at `y` have a right inverse `g` with
`‖g‖ ≤ c * η⁻¹`, and the rescaled `(0,1)`-parts `c * ‖∂̄sⁱ‖` of the derivatives of both
components are less than `η / 3`, then `‖∂̄f y‖ < ‖∂f y‖`. -/
theorem norm_dbarFunction_pencilQuotient_lt_norm_delFunction {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {η : ℝ}
    (hne : (s y).1 ≠ 0) (hy : ‖s y‖ ≤ 2 * ‖(s y).1‖)
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    {g : PowerBundle P k y × PowerBundle P k y →L[ℝ] TangentSpace I y}
    (hg : pairOneZeroPart J α k s y ∘L g = ContinuousLinearMap.id ℝ _)
    (hgn : ‖g‖ ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * η⁻¹)
    (h₀ : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').1) y)‖ < η / 3)
    (h₁ : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').2) y)‖ < η / 3) :
    ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖ := by
  simpa using norm_dbarFunction_pencilQuotient_lt_mul_norm_delFunction (κ := 1) hne hy hd₀ hd₁ hg
    hgn (by linarith)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x, Nonempty (P x)] in
/-- **The derivative of a member of the pencil.** If both components of a pair `s = (s⁰, s¹)` of
sections of `PowerBundle P k` are differentiable at `y`, then
`D_k (b • s⁰ - a • s¹) = b • D_k s⁰ - a • D_k s¹` at `y`. -/
theorem powerConnection_smul_fst_sub_smul_snd {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {a b : ℂ}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y) :
    powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y =
      b • powerConnection α k (fun y' ↦ (s y').1) y -
        a • powerConnection α k (fun y' ↦ (s y').2) y := by
  have h : (fun y' ↦ b • (s y').1 - a • (s y').2) =
      b • (fun y' ↦ (s y').1) - a • fun y' ↦ (s y').2 :=
    funext fun y' ↦ by rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
  rw [h, (powerConnection α k).isCovariantDerivativeOnUniv.sub (hd₀.const_smul_section b)
    (hd₁.const_smul_section a), powerConnection_const_smul α k b hd₀,
    powerConnection_const_smul α k a hd₁]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x, Nonempty (P x)] in
/-- **The derivative of a member of the pencil at one of its zeros.** Let `s` be a pair of
sections of `PowerBundle P k`, `y` a point with `(s y).1 ≠ 0` where both components are
differentiable, and `f` the pencil quotient. If the section `u = b • s⁰ - a • s¹` vanishes at
`y`, then `D_k u = -a • (df_y ⊗ s⁰(y))` at `y`. -/
theorem powerConnection_smul_fst_sub_smul_snd_eq {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {a b : ℂ}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hne : (s y).1 ≠ 0) (hu : b • (s y).1 - a • (s y).2 = 0) :
    powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y =
      (-a) • (mvfderiv I (pencilQuotient k s) y).smulRight (s y).1 := by
  have hb : b = a * pencilQuotient k s y := by
    rw [← pencilQuotient_smul_fst hne, smul_smul, sub_eq_zero] at hu
    exact smul_left_injective ℂ hne hu
  rw [powerConnection_smul_fst_sub_smul_snd hd₀ hd₁, powerConnection_snd_eq hd₀ hd₁ hne, hb]
  module

omit [∀ x, Nonempty (P x)] in
/-- **`∂̄` of the pencil quotient below `∂` makes a member of the pencil transverse.** Let `s` be
a pair of sections of `PowerBundle P k`, `y` a point with `(s y).1 ≠ 0` where both components
are differentiable, and `f` the pencil quotient, with `‖∂̄f y‖ < ‖∂f y‖`. If `![a, b] ≠ 0` and
the section `u = b • s⁰ - a • s¹` vanishes at `y`, then the `(0,1)`-part of `D_k u` at `y` has
smaller norm than its `(1,0)`-part. -/
theorem norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {a b : ℂ}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hne : (s y).1 ≠ 0) (hab : ![a, b] ≠ 0) (hu : b • (s y).1 - a • (s y).2 = 0)
    (hlt : ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖) :
    ‖J.zeroOnePart (powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y)‖ <
      ‖J.oneZeroPart (powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y)‖ := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero, smul_eq_zero] at hu
    exact hab (by simp [hu.resolve_right hne])
  have hsmul (e : TangentSpace I y →L[ℝ] ℂ) :
      (-a) • e.smulRight (s y).1 = e.smulRight ((-a) • (s y).1) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply]
    exact smul_comm _ _ _
  rw [powerConnection_smul_fst_sub_smul_snd_eq hd₀ hd₁ hne hu, J.zeroOnePart_complex_smul,
    J.oneZeroPart_complex_smul, J.zeroOnePart_mvfderiv_smulRight,
    J.oneZeroPart_mvfderiv_smulRight, hsmul, hsmul, ContinuousLinearMap.norm_smulRight,
    ContinuousLinearMap.norm_smulRight]
  have : 0 < ‖(-a) • (s y).1‖ := norm_pos_iff.2 (smul_ne_zero (neg_ne_zero.2 ha) hne)
  gcongr

omit [∀ x, Nonempty (P x)] in
/-- **`∂̄` below `∂` for the swapped pencil quotient makes a member of the pencil transverse.**
Let `s` be a pair of sections of `PowerBundle P k`, `y` a point with `(s y).2 ≠ 0` where both
components are differentiable, and `f` the pencil quotient of the swapped pair, with
`‖∂̄f y‖ < ‖∂f y‖`. If `![a, b] ≠ 0` and the section `u = b • s⁰ - a • s¹` vanishes at `y`,
then the `(0,1)`-part of `D_k u` at `y` has smaller norm than its `(1,0)`-part. -/
theorem norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_swap {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} {a b : ℂ}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hne : (s y).2 ≠ 0) (hab : ![a, b] ≠ 0) (hu : b • (s y).1 - a • (s y).2 = 0)
    (hlt : ‖J.dbarFunction (pencilQuotient k fun y' ↦ (s y').swap) y‖ <
      ‖J.delFunction (pencilQuotient k fun y' ↦ (s y').swap) y‖) :
    ‖J.zeroOnePart (powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y)‖ <
      ‖J.oneZeroPart (powerConnection α k (fun y' ↦ b • (s y').1 - a • (s y').2) y)‖ := by
  -- For the swapped pair, `u = (-a) • s¹ - (-b) • s⁰`.
  have heq : (fun y' ↦ b • (s y').1 - a • (s y').2) =
      fun y' ↦ (-a) • ((s y').swap).1 - (-b) • ((s y').swap).2 := by
    ext y'
    simp only [Prod.fst_swap, Prod.snd_swap, neg_smul, sub_neg_eq_add]
    abel
  rw [heq]
  refine norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart
    (s := fun y' ↦ (s y').swap) hd₁ hd₀ hne (fun h ↦ hab ?_) ?_ hlt
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_eq_zero] at h0 h1
    simp [h0, h1]
  · simpa only [Prod.fst_swap, Prod.snd_swap, neg_smul, sub_neg_eq_add, neg_add_eq_sub] using hu

variable [FiniteDimensional ℝ E] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [∀ x, Nonempty (P x)] in
/-- **`∂` of the pencil quotient dominates where the pair is small.** Let `M` be compact, with a
continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form, and `D` rescaled
unitary charts of radius `ρ₀ > 0`. Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic
sequences which is uniformly transverse with constant `η > 0`, and let `κ > 0`. Then for `k`
large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and `‖s k y‖ ≤ 2 * ‖(s k y).1‖`,
the operator norm of `∂̄` of the pencil quotient at `y` is less than `κ` times that of `∂`.
Taking `κ ≤ 1`, the pencil quotient has no critical point there. -/
theorem IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, ‖s k y‖ < η → (s k y).1 ≠ 0 →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ‖J.dbarFunction (pencilQuotient k (s k)) y‖ <
        κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ := by
  obtain ⟨C₀, hC₀⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs₀
  obtain ⟨C₁, hC₁⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs₁
  filter_upwards [isUniformlyTransversePair_def.1 ht, hC₀, hC₁,
    hs₀.eventually_contMDiff D hρ₀, hs₁.eventually_contMDiff D hρ₀, Filter.eventually_ne_atTop 0,
    Real.eventually_mul_rpow_neg_half_lt (C₁ + 2 * C₀) (mul_pos hκ hη)]
    with k hk hk₀ hk₁ hc₀ hc₁ hk0 hsmall y hy hne hy₁
  obtain ⟨g, hg, hgn⟩ := (le_pairTransversalityQuantity_iff hk0 hη (s k) y).1 (hk y) hy
  refine norm_dbarFunction_pencilQuotient_lt_mul_norm_delFunction hne hy₁
    ((hc₀ y).mdifferentiableAt (by simp)) ((hc₁ y).mdifferentiableAt (by simp)) hg hgn
    (lt_of_le_of_lt ?_ hsmall)
  have := hk₀ y
  have := hk₁ y
  linarith

omit [∀ x, Nonempty (P x)] in
/-- **Where `∂̄` of the pencil quotient is not dominated, the pair is not small.** Under the
hypotheses of `IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`, for
`k` large, every point `y` with `(s k y).1 ≠ 0`, `‖s k y‖ ≤ 2 * ‖(s k y).1‖` and
`κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, for the pencil quotient `f`, has `η ≤ ‖s k y‖`. This holds in
particular at every point with these first two properties where `∂f` vanishes. -/
theorem IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, (s k y).1 ≠ 0 → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
        η ≤ ‖s k y‖ := by
  filter_upwards [IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart D hJ
    hα hρ₀ hη hκ hs₀ hs₁ ht] with k hk y hne hy₁ hd
  by_contra h
  exact (hk y (not_le.1 h) hne hy₁).not_ge hd

omit [∀ x, Nonempty (P x)] in
/-- **At a critical point of the pencil quotient, the pair is not small.** Under the hypotheses
of `IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`, for `k` large,
every point `y` with `(s k y).1 ≠ 0`, `‖s k y‖ ≤ 2 * ‖(s k y).1‖` and `∂f y = 0`, for the
pencil quotient `f` of `s k`, has `η ≤ ‖s k y‖`. -/
theorem IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, (s k y).1 ≠ 0 → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      J.delFunction (pencilQuotient k (s k)) y = 0 → η ≤ ‖s k y‖ := by
  filter_upwards [IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ
    hα hρ₀ hη one_pos hs₀ hs₁ ht] with k hk y hne hy₁ hy
  exact hk y hne hy₁ (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero hy 1)

omit [∀ x, Nonempty (P x)] in
/-- **At a critical point of the swapped pencil quotient, the pair is not small.** The form of
`IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero` for the pair with its
components exchanged: for `k` large, every point `y` with `(s k y).2 ≠ 0`,
`‖s k y‖ ≤ 2 * ‖(s k y).2‖` and `∂f y = 0`, for the pencil quotient `f` of the swapped pair,
has `η ≤ ‖s k y‖`. -/
theorem IsUniformlyTransversePair.eventually_le_norm_of_delFunction_pencilQuotient_swap_eq_zero
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, (s k y).2 ≠ 0 → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun y ↦ (s k y).swap) y = 0 → η ≤ ‖s k y‖ := by
  filter_upwards [IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero D hJ hα
    hρ₀ hη (s := fun k y ↦ (s k y).swap) hs₁ hs₀ ht.swap] with k hk y hne hy₂ hy
  simpa only [Prod.norm_swap] using
    hk y hne (by simpa only [Prod.norm_swap, Prod.fst_swap] using hy₂) hy

end Small

/-! ### The reading of `∂` of the pencil quotient where `∂̄` dominates -/

section Dominates

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The reading of `∂` of the pencil quotient at the centre, where `∂̄` dominates.** Let the
metric of `M` be `g(u, w) = σ(u, J w)`, let `s = (s⁰, s¹)` be a pair of asymptotically
holomorphic sequences and `η > 0`, and write `f` for the pencil quotient of `s k`. There is a
constant `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` and for every `κ > 0` with `κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, the
reading of `∂f` in the chart centred at `y` has norm at most `κ⁻¹ * C * k ^ (-1/2)` at `0`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_quotientDelReading_zero_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ∀ {κ : ℝ}, 0 < κ →
        κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
            ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
          ‖D.quotientDelReading k y (s k) 0‖ ≤ κ⁻¹ * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := D.exists_norm_zeroOnePart_pencilQuotient_le hg hη hs₀ hs₁
  refine ⟨C, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0]
    with k hCk hk hk0 y hy hy₁ κ hκ hd
  rw [D.norm_quotientDelReading_zero hg hk hk0]
  set a := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  have : 0 ≤ a := by positivity
  calc a * ‖J.delFunction (pencilQuotient k (s k)) y‖
      = κ⁻¹ * (a * (κ * ‖J.delFunction (pencilQuotient k (s k)) y‖)) := by
        field_simp
    _ ≤ κ⁻¹ * (a * ‖J.dbarFunction (pencilQuotient k (s k)) y‖) := by gcongr
    _ ≤ κ⁻¹ * (C * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCk y hy hy₁) (inv_nonneg.2 hκ.le)
    _ = κ⁻¹ * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- **Where `∂̄` dominates, the complex-linear part of the derivative of the reading of `∂` of the
pencil quotient is bounded below.** Under the hypotheses of
`IsAsymptoticallyHolomorphic.exists_norm_quotientDelReading_zero_le`, let the pair `s` be
uniformly transverse in the sense of `∂` of the pencil quotient with constants `η` and `η' > 0`,
and let `κ > 0`. Then for `k` large, at every point `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`
where `κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, the complex-linear part `A` (for `J₀` and multiplication by `i`)
of the derivative at `0` of the reading `u` of `∂f` in the chart centred at `y` satisfies
`η' * ‖v‖ ≤ ‖A v‖` for every `v`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {η η' κ : ℝ} (hη : 0 < η) (hη' : 0 < η') (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
        ∀ v, η' * ‖v‖ ≤
          ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
              EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
            (fderiv ℝ (D.quotientDelReading k y (s k)) 0) v‖ := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine Filter.Eventually.of_forall fun k y _ _ _ v ↦ ?_
    simp [Subsingleton.elim v 0]
  | inr _ =>
    obtain ⟨C, hC⟩ :=
      IsAsymptoticallyHolomorphic.exists_norm_quotientDelReading_zero_le D hg hη hs₀ hs₁
    filter_upwards [hC, (D.isUniformlyTransverseQuotientDel_def).1 ht,
      Real.eventually_mul_rpow_neg_half_lt (κ⁻¹ * C) hη'] with k hCk htk hsmall y hy hy₁ hd
    exact (D.le_quotientDelTransversalityQuantity_iff k (s k) y).1 ((htk y hy).1 hy₁)
      ((hCk y (by linarith) hy₁ hκ hd).trans_lt hsmall)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- **The antilinear part of the derivative of the reading of `∂` of the pencil quotient is
`O(k^(-1/2))`.** Let `M` be boundaryless, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically
holomorphic sequences and `η > 0`. There is a constant `C` such that, for `k` large, at every
point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the complex-antilinear part (for `J₀` on
`StdSpace ι` and multiplication by `i` on `EuclideanSpace ℂ ι`) of the derivative at `0` of the
reading of `∂` of the pencil quotient in the chart centred at `y` has norm at most
`C * k ^ (-1/2)`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_complexAntilinearPart_fderiv_quotientDelReading_le
    [I.Boundaryless] (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ‖complexAntilinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k y (s k)) 0)‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := D.exists_norm_fderiv_flatDbarWith_quotientReading_le hη hs₀ hs₁
  refine ⟨√(Fintype.card ι) * (C + D.bound 1 * C), ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0] with
    k hCk hk hk0 y hy hy₁
  set Jy := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  set q := D.quotientReading k y (s k)
  obtain ⟨hqs, hdq, hq⟩ := hCk y hy hy₁
  have hq2 : ContDiffAt ℝ 2 q 0 := hqs.of_le (by simp)
  have hdJ := D.norm_fderiv_chartPushforward_zero_le hρ₀ hk hk0 y
  have hb : 0 ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) := (norm_nonneg (fderiv ℝ Jy 0)).trans hdJ
  rw [D.quotientDelReading_def]
  refine (norm_complexAntilinearPart_fderiv_stdFrameCoords_flatDelWith_le
    (D.differentiableAt_chartPushforward_zero hk y)
    (D.chartPushforward_zero_eq hk y) hq2).trans ?_
  rw [mul_assoc]
  gcongr
  calc ‖fderiv ℝ (flatDbarWith Jy q) 0‖ + ‖fderiv ℝ Jy 0‖ * ‖fderiv ℝ q 0‖
      ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C := by
        gcongr
    _ = (C + D.bound 1 * C) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- **The `2`-jet of the reading of `∂` of the pencil quotient is uniformly bounded near the
centre.** Let `M` be a Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a
compatible pair, `α` a connection form and `ρ₀ > 0`. For a pair `s` of asymptotically
holomorphic sequences and `η > 0` there are `R > 0` and `C ≥ 0` such that, for `k` large, at every
centre `y` with `η ≤ ‖(s k y).1‖` and every `z` in the open ball of radius `R`, the reading of
`∂` of the pencil quotient in the chart centred at `y` is `C²` at `z` with `2`-jet norm at most
`C` there. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_quotientDelReading_le
    [T2Space M] [I.Boundaryless]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖(s k y).1‖ →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R,
        ContDiffAt ℝ 2 (D.quotientDelReading k y (s k)) z ∧
          jetNormAt ℝ 2 (D.quotientDelReading k y (s k)) z ≤ C := by
  obtain ⟨R₀, hR₀, B, -, hB⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm D hg hJ
      hα hρ₀ hη hs₀ hs₁ 3
  obtain ⟨C, hC⟩ := D.exists_forall_jetNormAt_quotientDelReading_le (half_pos hη) B
  refine ⟨min 1 R₀, lt_min one_pos hR₀, max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hB, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀] with
    k hkB hk hkρ y hy z hz
  obtain ⟨hc₀, hc₁, hj₀, hj₁, hl⟩ := hkB y hy z (Metric.ball_subset_ball (min_le_right _ _) hz)
  obtain ⟨-, hzk, hzt⟩ := D.mem_ball_and_mem_chart_target_of_norm_lt le_rfl hk y
    ((mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _) |>.trans hkρ)
  exact ⟨D.contDiffAt_quotientDelReading (n := 2) hzt (hc₀.of_le (by simp))
      (hc₁.of_le (by simp)) (norm_pos_iff.1 ((half_pos hη).trans_le hl)),
    (hC hk y (s k) hzk (hc₀.of_le (by simp)) (hc₁.of_le (by simp)) hj₀ hj₁ hl).trans
      (le_max_left _ _)⟩

/-- **The derivative of the reading of `∂` of the pencil quotient is uniformly Lipschitz near the
centre.** Let `M` be a Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a
compatible pair, `α` a connection form and `ρ₀ > 0`. For a pair `s` of asymptotically
holomorphic sequences and `η > 0` there are `R > 0` and `c > 0` such that, for `k` large, at
every centre `y` with `η ≤ ‖(s k y).1‖` and every `z` in the closed ball of radius `R`, the
reading `u` of `∂` of the pencil quotient in the chart centred at `y` is differentiable at `z`
and `‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ c * ‖z‖`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientDelReading_sub_le [T2Space M]
    [I.Boundaryless]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖(s k y).1‖ →
      ∀ z ∈ Metric.closedBall (0 : StdSpace ι) R,
        DifferentiableAt ℝ (D.quotientDelReading k y (s k)) z ∧
          ‖fderiv ℝ (D.quotientDelReading k y (s k)) z -
              fderiv ℝ (D.quotientDelReading k y (s k)) 0‖ ≤ c * ‖z‖ := by
  obtain ⟨R₀, hR₀, C, hC0, hC⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_quotientDelReading_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  -- The radius: on the ball of radius `2 * R`, `u` is `C²` with `2`-jet norm at most `C`.
  set R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  refine ⟨R, hR, C + 1, by positivity, ?_⟩
  filter_upwards [hC] with k hk y hy
  set u := D.quotientDelReading k y (s k)
  have hf : ∀ z ∈ Metric.ball (0 : StdSpace ι) (2 * R),
      ContDiffAt ℝ 2 u z ∧ ‖iteratedFDeriv ℝ 2 u z‖ ≤ C := by
    intro z hz
    obtain ⟨hcu, hju⟩ := hk y hy z (by rwa [show 2 * R = R₀ by ring] at hz)
    exact ⟨hcu, (norm_iteratedFDeriv_le_jetNormAt le_rfl u z).trans hju⟩
  intro z hz
  have hz2 : z ∈ Metric.ball (0 : StdSpace ι) (2 * R) :=
    Metric.closedBall_subset_ball (by linarith) hz
  refine ⟨(hf z hz2).1.differentiableAt (by norm_num), ?_⟩
  refine ((convex_ball (0 : StdSpace ι) (2 * R)).norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le
    (fun w hw ↦ (hf w hw).1) (fun w hw ↦ (hf w hw).2)
    (Metric.mem_ball_self (by positivity)) hz2).trans ?_
  rw [sub_zero]
  gcongr
  linarith

/-- **Where `∂̄` dominates, the derivative of the reading of `∂` of the pencil quotient is bounded
below.** Let `M` be boundaryless with the metric `g(v, w) = σ(v, J w)`, `ρ₀ > 0`, let the pair
`s` of asymptotically holomorphic sequences be uniformly transverse in the sense of `∂` of the
pencil quotient with constants `η > 0` and `η' > 0`, and let `κ > 0`. Then for `k` large, at
every point `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `κ * ‖∂f y‖ ≤ ‖∂̄f y‖`, the derivative
at `0` of the reading `u` of `∂f` in the chart centred at `y` satisfies
`η' / 2 * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for every `v`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_fderiv_quotientDelReading
    [I.Boundaryless]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hρ₀ : 0 < ρ₀) {η η' κ : ℝ} (hη : 0 < η) (hη' : 0 < η') (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
        ∀ v, η' / 2 * ‖v‖ ≤ ‖fderiv ℝ (D.quotientDelReading k y (s k)) 0 v‖ := by
  obtain ⟨C, hC⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_complexAntilinearPart_fderiv_quotientDelReading_le D
      hρ₀ hη hs₀ hs₁
  filter_upwards [hC, IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart
      D hg hη hη' hκ hs₀ hs₁ ht, Real.eventually_mul_rpow_neg_half_lt C (half_pos hη')]
    with k hCk hAk hsmall y hy hy₁ hd
  -- The complex-linear part is bounded below by `η'`, the antilinear part by `η' / 2` in norm.
  have h := sub_mul_norm_le_norm_apply_of_complexLinearPartContinuousLinearMap (hAk y hy hy₁ hd)
    ((hCk y (by linarith) hy₁).trans hsmall.le)
  intro v
  linarith [h v]

/-- **A unique zero of `∂` of the pencil quotient in the chart centred at a point where `∂̄`
dominates.** Let `M` be a Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)`
of a compatible pair, `α` a connection form and `ρ₀ > 0`, let the pair `s` of asymptotically
holomorphic sequences be uniformly transverse in the sense of `∂` of the pencil quotient with
constants `η > 0` and `η' > 0`, and let `κ > 0`. There is a radius `r > 0` such that, for `k`
large, at every point `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` and
the reading `u` of `∂f` in the chart centred at `y` has `‖u 0‖ ≤ η' / 2 * r / 2`, there is `z`
with `‖z‖ ≤ 2 * (η' / 2)⁻¹ * ‖u 0‖` at which `∂f` vanishes at `(D.chart k y).symm z`, and `z` is
the only point of the closed ball of radius `r` with this property. -/
theorem IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero
    [T2Space M] [I.Boundaryless]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' κ : ℝ}
    (hη : 0 < η) (hη' : 0 < η') (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ r > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
        ‖D.quotientDelReading k y (s k) 0‖ ≤ η' / 2 * r / 2 →
        ∃ z ∈ Metric.closedBall (0 : StdSpace ι)
            (2 * (η' / 2)⁻¹ * ‖D.quotientDelReading k y (s k) 0‖),
          J.delFunction (pencilQuotient k (s k)) ((D.chart k y).symm z) = 0 ∧
            ∀ w ∈ Metric.closedBall (0 : StdSpace ι) r,
              J.delFunction (pencilQuotient k (s k)) ((D.chart k y).symm w) = 0 → w = z := by
  obtain ⟨R, hR, c, hc, hcL⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientDelReading_sub_le D hg hJ hα hρ₀
      (half_pos hη) hs₀ hs₁
  obtain ⟨r, hr, hrR, hball⟩ :=
    exists_pos_forall_exists_mem_closedBall_of_eq_zero_iff_of_finrank_eq
      (finrank_euclideanSpace_sum_self_eq_finrank_euclideanSpace_complex ι) (lt_min hR one_pos)
      hc.le (half_pos hη')
  refine ⟨r, hr, ?_⟩
  filter_upwards [hcL,
    IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_fderiv_quotientDelReading D hg
      hρ₀ hη hη' hκ hs₀ hs₁ ht, D.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one hρ₀]
    with k hLk hDk hJk y hy hy₁ hd h0
  have hy₀ : η / 2 ≤ ‖(s k y).1‖ := by linarith
  have hrR' : Metric.closedBall (0 : StdSpace ι) (min R 1) ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine hball _ 0 _ (hDk y hy hy₁ hd) (fun z hz ↦ (hLk y hy₀ z (hrR' hz)).1)
    (fun z hz ↦ by simpa only [sub_zero] using (hLk y hy₀ z (hrR' hz)).2) h0 fun z hz ↦ ?_
  -- On the ball of radius `r`, the zeros of the reading are the zeros of `∂` of the quotient.
  have hz2 : ‖z‖ ≤ 2 := by
    linarith [mem_closedBall_zero_iff.1 hz, hrR.trans (min_le_right R 1)]
  exact D.quotientDelReading_eq_zero_iff
    (D.ball_subset_target hJk.1 y (hJk.2 y hz2).1) (hJk.2 y hz2).2

end RescaledUnitaryCharts

end Dominates

/-! ### Separation, finiteness and covering of the critical points of the pencil quotient -/

section Separation

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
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

omit [FiniteDimensional ℝ E] [CompactSpace M] [DecidableEq ι] [∀ x, Nonempty (P x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
include hg hJ hα hρ₀ hη hs₀ hs₁ in
/-- **The first component keeps a fixed share of the norm near a point where it dominates.**
Let `M` be Hausdorff and boundaryless, with the metric `g(v, w) = σ(v, J w)` of a compatible pair,
`α` a connection form and `ρ₀ > 0`, and let `s` be a pair of asymptotically holomorphic sequences.
For `η > 0` there is `R > 0` such that, for `k` large, at every centre `y` with `η ≤ ‖s k y‖` and
`‖(s k y).2‖ ≤ ‖(s k y).1‖`, and every `z` in the open ball of radius `R`, the point
`x = (D.chart k y).symm z` has `(s k x).1 ≠ 0` and `‖s k x‖ ≤ 2 * ‖(s k x).1‖`. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_norm_le_two_mul_norm_fst_chart_symm :
    ∃ R > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖s k y‖ → ‖(s k y).2‖ ≤ ‖(s k y).1‖ →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R, (s k ((D.chart k y).symm z)).1 ≠ 0 ∧
        ‖s k ((D.chart k y).symm z)‖ ≤ 2 * ‖(s k ((D.chart k y).symm z)).1‖ := by
  obtain ⟨B₀, hB₀, hB₀k⟩ :=
    hs₀.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 1
  obtain ⟨B₁, hB₁, hB₁k⟩ :=
    hs₁.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 1
  refine ⟨min 1 (η / (2 * (B₀ + B₁ + 1))), lt_min one_pos (div_pos hη (by linarith)), ?_⟩
  filter_upwards [hB₀k, hB₁k] with k hL₀ hL₁ y hyη hy₁ z hz
  have hz1 := Metric.ball_subset_ball (min_le_left _ _) hz
  have hBz : (B₀ + B₁ + 1) * ‖z‖ ≤ η / 2 :=
    calc (B₀ + B₁ + 1) * ‖z‖ ≤ (B₀ + B₁ + 1) * (η / (2 * (B₀ + B₁ + 1))) := by
          gcongr
          exact (mem_ball_zero_iff.1 hz).le.trans (min_le_right _ _)
      _ = η / 2 := by field_simp
  -- The norms of the components move by at most `Bᵢ * ‖z‖` from the centre.
  have h₀ := (abs_le.1 (hL₀ y z hz1)).1
  have h₁ := (abs_le.1 (hL₁ y z hz1)).2
  have hy : ‖s k y‖ ≤ ‖(s k y).1‖ := norm_prod_le_iff.2 ⟨le_rfl, hy₁⟩
  have := mul_nonneg hB₀ (norm_nonneg z)
  have := mul_nonneg hB₁ (norm_nonneg z)
  have := norm_nonneg z
  exact ⟨norm_pos_iff.1 (by linarith), norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩

include hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht

omit [∀ x, Nonempty (P x)] in
/-- **The zeros of `∂` of the pencil quotient are uniformly separated.** Let `M` be closed,
Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic sequences be
uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of `∂` of the
pencil quotient `f` with constants `η` and `η' > 0`. There is `ρ₁ > 0` such that, for `k` large,
every point `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and `∂f a = 0` is at rescaled
distance at least `2 * ρ₁` from every other zero `b` of `∂f`; in particular distinct points
with these three properties are. -/
theorem IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero
    [PreconnectedSpace M] :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b,
      (s k a).1 ≠ 0 → ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
        J.delFunction (pencilQuotient k (s k)) a = 0 →
      J.delFunction (pencilQuotient k (s k)) b = 0 →
      a ≠ b → 2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨r, hr, hU⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero D hg hJ hα
      hρ₀ hη hη' one_pos hs₀ hs₁ ht
  obtain ⟨ρ₁, hρ₁, hsep⟩ := D.exists_eventually_le_rescaledDist_of_chart_symm_mem hg hρ₀
    (S := fun k ↦ {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
      J.delFunction (pencilQuotient k (s k)) a = 0})
    (Z := fun k ↦ {a | J.delFunction (pencilQuotient k (s k)) a = 0}) hr (by
      filter_upwards [hU, IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero
          D hJ hα hρ₀ hη hs₀ hs₁ ht₁, Filter.eventually_ge_atTop k₀,
          Filter.eventually_ne_atTop 0]
        with k hUk hηk hk₀ hk0 a ⟨hne, ha₁, ha⟩ w hw hb
      -- At a critical point `a`, `∂̄` dominates trivially and the reading of `∂f` vanishes at
      -- `0`, so `0` is the only point of the ball where `∂f` vanishes.
      have hd := J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero ha 1
      have h0 : ‖D.quotientDelReading k a (s k) 0‖ = 0 := by
        rw [D.norm_quotientDelReading_zero hg hk₀ hk0, ha, ContinuousLinearMap.opNorm_zero,
          mul_zero]
      obtain ⟨z, -, -, huniq⟩ := hUk a (hηk a hne ha₁ ha) ha₁ hd (by rw [h0]; positivity)
      exact (huniq w hw hb).trans
        (huniq 0 (Metric.mem_closedBall_self hr.le) (by rwa [D.chart_symm_zero hk₀])).symm)
  exact ⟨ρ₁, hρ₁, by
    filter_upwards [hsep] with k hk a b hna ha₁ ha hb hab
      using hk a ⟨hna, ha₁, ha⟩ b hb hab⟩

omit [∀ x, Nonempty (P x)] in
/-- **The zeros of `∂` of the pencil quotient are finite in number.** Under the hypotheses
of `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero`,
for `k` large, the set of points `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and
`∂f a = 0` is finite. -/
theorem IsUniformlyTransverseQuotientDel.eventually_finite_setOf_delFunction_eq_zero
    [PreconnectedSpace M] :
    ∀ᶠ k : ℕ in Filter.atTop, {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
      J.delFunction (pencilQuotient k (s k)) a = 0}.Finite := by
  obtain ⟨ρ₁, hρ₁, hsep⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero D
      hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht
  filter_upwards [hsep] with k hk
  exact D.finite_of_le_rescaledDist hg hρ₀ (by positivity) fun a ha b hb hab ↦
    hk a b ha.1 ha.2.1 ha.2.2 hb.2.2 hab

omit [∀ x, Nonempty (P x)] in
/-- **A zero of `∂` of the pencil quotient near every point where `∂̄` dominates.** Under
the hypotheses of
`IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero`,
except that `M` need not be preconnected, let `κ > 0` and `ρ > 0`. For `k` large, every point `y`
with `(s k y).1 ≠ 0`, `‖(s k y).2‖ ≤ ‖(s k y).1‖` and `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` is at rescaled
distance less than `ρ` from a point `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and
`∂f a = 0`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart
    {κ : ℝ} (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y, (s k y).1 ≠ 0 → ‖(s k y).2‖ ≤ ‖(s k y).1‖ →
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
        ∃ a, (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
          J.delFunction (pencilQuotient k (s k)) a = 0 ∧ rescaledDist I k a y < ρ := by
  obtain ⟨r, hr, hU⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero D hg hJ hα
      hρ₀ hη hη' hκ hs₀ hs₁ ht
  obtain ⟨C, hC⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_quotientDelReading_zero_le D hg hη hs₀ hs₁
  obtain ⟨R, hR, hΔ⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_norm_le_two_mul_norm_fst_chart_symm D hg hJ hα
      hρ₀ hη hs₀ hs₁
  have hnear := D.eventually_exists_rescaledDist_lt_of_exists_chart_symm_mem hg hρ₀
    (S := fun k ↦ {y | (s k y).1 ≠ 0 ∧ ‖(s k y).2‖ ≤ ‖(s k y).1‖ ∧
      κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
        ‖J.dbarFunction (pencilQuotient k (s k)) y‖})
    (Z := fun k ↦ {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
      J.delFunction (pencilQuotient k (s k)) a = 0}) (fun ε hε ↦ by
      -- The zero is read at a point `z` so close to `0` that the conditions on the components
      -- carry over from `y` to it.
      set ε' := min ε R
      have hε' : 0 < ε' := lt_min hε hR
      filter_upwards [hU, hC, hΔ,
        IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη hκ
          hs₀ hs₁ ht₁,
        Real.eventually_mul_rpow_neg_half_lt (κ⁻¹ * C)
          (lt_min (by positivity : 0 < η' / 2 * r / 2) (by positivity : 0 < η' / 2 * ε' / 2))]
        with k hUk hCk hΔk hηk hsmall y ⟨hne, hy₁, hd⟩
      have hy : ‖s k y‖ ≤ ‖(s k y).1‖ := norm_prod_le_iff.2 ⟨le_rfl, hy₁⟩
      have hy₂ : ‖s k y‖ ≤ 2 * ‖(s k y).1‖ := hy.trans (by linarith [norm_nonneg (s k y).1])
      have hyη : η ≤ ‖s k y‖ := hηk y hne hy₂ hd
      have hu := (hCk y (by linarith) hy₂ hκ hd).trans_lt hsmall
      obtain ⟨z, hz, hz0, -⟩ := hUk y hyη hy₂ hd (hu.le.trans (min_le_left _ _))
      have hzε : ‖z‖ < ε' :=
        calc ‖z‖ ≤ 2 * (η' / 2)⁻¹ * ‖D.quotientDelReading k y (s k) 0‖ :=
              mem_closedBall_zero_iff.1 hz
          _ < 2 * (η' / 2)⁻¹ * (η' / 2 * ε' / 2) := by
              gcongr
              exact hu.trans_le (min_le_right _ _)
          _ = ε' := by field_simp
      obtain ⟨h₀, h₂⟩ := hΔk y hyη hy₁ z (mem_ball_zero_iff.2 (hzε.trans_le (min_le_right _ _)))
      exact ⟨z, hzε.trans_le (min_le_left _ _), h₀, h₂, hz0⟩) hρ
  filter_upwards [hnear] with k hk y hne hy₁ hd
  obtain ⟨a, ⟨ha₀, ha₁, ha⟩, hay⟩ := hk y ⟨hne, hy₁, hd⟩
  exact ⟨a, ha₀, ha₁, ha, hay⟩

omit [∀ x, Nonempty (P x)] in
/-- **The critical points of the pencil quotient where the first component dominates.** Let `M`
be closed, Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible
pair, `α` a connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic
sequences be uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of
`∂` of the pencil quotient `f` with constants `η` and `η' > 0`, and let `κ > 0`. Write `Δ k` for
the set of points `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and `∂f a = 0`. There
are `ρ₁ > 0` and `c > 0` such that, for every `ρ > 0` and all large `k`:
* `Δ k` is finite;
* distinct points of `Δ k` are at rescaled distance `rescaledDist I k` at least `2 * ρ₁`;
* every `a ∈ Δ k` has `η ≤ ‖s k a‖`, is at rescaled distance at least `c` from every zero of
  `s k`, and the derivative at `0` of the reading `u` of `∂f` in the chart centred at `a` has
  `η' * ‖v‖ ≤ ‖A v‖` for its complex-linear part `A` and `η' / 2 * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖`, for
  every `v`;
* every `y` with `(s k y).1 ≠ 0`, `‖(s k y).2‖ ≤ ‖(s k y).1‖` and `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` is at
  rescaled distance less than `ρ` from a point of `Δ k`. -/
theorem IsUniformlyTransverseQuotientDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart
    [PreconnectedSpace M] {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ₁ > 0, ∃ c > 0, ∀ ρ > 0, ∀ᶠ k : ℕ in Filter.atTop,
      {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
        J.delFunction (pencilQuotient k (s k)) a = 0}.Finite ∧
      ({a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
        J.delFunction (pencilQuotient k (s k)) a = 0}.Pairwise fun a b ↦
          2 * ρ₁ ≤ rescaledDist I k a b) ∧
      (∀ a, (s k a).1 ≠ 0 → ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
        J.delFunction (pencilQuotient k (s k)) a = 0 →
        η ≤ ‖s k a‖ ∧ (∀ b, s k b = 0 → c ≤ rescaledDist I k a b) ∧
        (∀ v, η' * ‖v‖ ≤
          ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
              EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
            (fderiv ℝ (D.quotientDelReading k a (s k)) 0) v‖) ∧
        ∀ v, η' / 2 * ‖v‖ ≤ ‖fderiv ℝ (D.quotientDelReading k a (s k)) 0 v‖) ∧
      ∀ y, (s k y).1 ≠ 0 → ‖(s k y).2‖ ≤ ‖(s k y).1‖ →
        κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ ≤
            ‖J.dbarFunction (pencilQuotient k (s k)) y‖ →
          ∃ a, (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
            J.delFunction (pencilQuotient k (s k)) a = 0 ∧ rescaledDist I k a y < ρ := by
  obtain ⟨ρ₁, hρ₁, hsep⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero D
      hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht
  obtain ⟨c, hc, hcB⟩ :=
    D.exists_eventually_le_rescaledDist_of_le_norm_prod hg hJ hα hρ₀ hs₀ hs₁ hη
  refine ⟨ρ₁, hρ₁, c, hc, fun ρ hρ ↦ ?_⟩
  filter_upwards [hsep, hcB,
    IsUniformlyTransverseQuotientDel.eventually_finite_setOf_delFunction_eq_zero D hg hJ hα hρ₀
      hη hη' hs₀ hs₁ ht₁ ht,
    IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero D hJ hα hρ₀ hη
      hs₀ hs₁ ht₁,
    IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart D hg hη hη'
      one_pos hs₀ hs₁ ht,
    IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_fderiv_quotientDelReading D hg
      hρ₀ hη hη' one_pos hs₀ hs₁ ht,
    IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart D
      hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht hκ hρ]
    with k hsepk hcBk hfin hηk hAk hDk hnear
  refine ⟨hfin, fun a ⟨ha₀, ha₁, ha⟩ b ⟨_, _, hb⟩ hab ↦ hsepk a b ha₀ ha₁ ha hb hab,
    fun a ha₀ ha₁ ha ↦ ?_, hnear⟩
  -- At a critical point, `∂̄` dominates `∂` trivially, with `κ = 1`.
  have hd := J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero ha 1
  have haη := hηk a ha₀ ha₁ ha
  exact ⟨haη, fun b hb ↦ hcBk a b haη hb, hAk a haη ha₁ hd, hDk a haη ha₁ hd⟩

end RescaledUnitaryCharts

end Separation

end SymplecticGeometry

end
