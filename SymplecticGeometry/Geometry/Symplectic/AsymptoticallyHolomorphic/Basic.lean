/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
import SymplecticGeometry.Analysis.Normed.Operator.NormApplyEq
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Asymptotically holomorphic sequences and uniform transversality

Let `D` be rescaled unitary charts (`SymplecticGeometry.RescaledUnitaryCharts`) for a principal
`Circle`-bundle `P`. The reading `D.reading k x s` of a section `s` of `PowerBundle P k` in the
chart at `x`, its `∂̄` reading `D.dbarReading k x s`, and their jet norms `D.jetNorm k r s x` and
`D.dbarJetNorm k r s x` at the centre of the chart are defined in
`SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading`. This file states
with them the estimates on sequences of sections, in the rescaled metrics `k ω(·, J ·)`, and the
transversality condition.

A sequence `s`, with `s k` a section of `PowerBundle P k`, is asymptotically holomorphic
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`) when, for large `k`, the
readings of `s k` and their `∂̄` readings are smooth at the centre of every chart, and, for each
order `r`, its `r`-jet norms are bounded and those of `∂̄` are `O(k ^ (-1/2))`, with one constant
for all large `k` and all centres. The smoothness is needed because `iteratedFDeriv` vanishes
where a function is not differentiable, so that the bounds alone would allow sections that are
nowhere continuous. The bounds are written with explicit constants and `∀ᶠ k in Filter.atTop`.
The zero sequence is asymptotically holomorphic; so are negatives, complex multiples, sums,
differences, and products with functions `g k` whose readings are smooth and satisfy the same
bounds.
A section whose reading at `x` is smooth at `0` is smooth at `x` as a map into the total space
(`SymplecticGeometry.RescaledUnitaryCharts.contMDiffAt_of_contDiffAt_reading`); hence, for `k`
large, the sections of an asymptotically holomorphic sequence are smooth
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff`).

At the centre `x` of the chart, the norm of `J.zeroOnePart (powerConnection α k s x) v` is that
of the `∂̄` reading at `0` on the image `u` of `v` under the derivative of the chart
(`SymplecticGeometry.RescaledUnitaryCharts.norm_zeroOnePart_powerConnection_apply`), so that
the `(0,1)`-part vanishes at `x` when the model `∂̄` of the reading vanishes at `0`
(`RescaledUnitaryCharts.zeroOnePart_powerConnection_eq_zero_of_modelDbar_reading`, in the
namespace `SymplecticGeometry`), and
`‖u‖ ^ 2 = 2π k σ(v, J v)` there
(`SymplecticGeometry.RescaledUnitaryCharts.eval₂_apply_self_eq_norm_sq`). On a compact manifold
with a continuous Riemannian metric and `σ` compatible with `J`, `σ(v, J v)` is at most a constant
times `‖v‖ ^ 2` (`TauCeti.SmoothTwoForm.Compatible.exists_eval₂_apply_le_mul_norm_sq`), so the
factor `√k` of the chart cancels the factor `k ^ (-1/2)` of the order-`0` bound on `∂̄`: for an
asymptotically holomorphic sequence, the operator norm of the `(0,1)`-part of
`powerConnection α k (s k)` for the Riemannian metric is bounded uniformly in `x` for large `k`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_powerConnection_le`), and
`(2π k)^(-1/2)` times it is `O(k ^ (-1/2))`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_rpow_mul_norm_zeroOnePart_powerConnection_le`).

Away from the centre, at a point `z` of the ball of radius `ρ₀ * √k`, the `(1,0)`-part
`J.oneZeroPart` of `D_k s` at `y = (D.chart k x).symm z` reads in the chart as Tau Ceti's
complex-linear part `TauCeti.complexLinearPart` of the connection reading `∇`, for the
pushed-forward structure `J_z` and multiplication by `i`
(`SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_apply`). Since
`J_z` differs from `J₀ = stdComplexStructure ι` by at most `D.bound 1 * ‖z‖ / √k`
(`TauCeti.norm_complexLinearPart_apply_sub_complexLinearPart_apply_le` turns this into a bound on
the change of the complex-linear part), and `√(σ(v, J v))` is at most `(2π k)^(-1/2)` times
`1 + C ‖z‖ / √k` times the norm of the image of `v` in the chart
(`SymplecticGeometry.RescaledUnitaryCharts.sqrt_eval₂_apply_le`), the model `∂` of the reading,
`SymplecticGeometry.modelDel`, which is the complex-linear part of `∇` for `J₀`, has operator
norm at most `(1 + C ‖z‖ / √k) (2π k)^(-1/2) ‖∂ s(y)‖ + ½ C ‖z‖ / √k ‖∇‖`,
for the metric `σ(·, J ·)` on `M` and `C = max (D.bound 1) 0`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_modelDel_reading_le` and
`SymplecticGeometry.RescaledUnitaryCharts.norm_modelDel_reading_le_of_inner_eq`).
A lower bound on the flat `∂` of a reading thus becomes a lower bound on the quantity that
uniform transversality uses.

At the centre `x` itself the pushed-forward structure is `J₀`, so the norm of
`J.oneZeroPart (powerConnection α k s x) v` is that of the model `∂` of the reading at `0` on the
image of `v` (`SymplecticGeometry.RescaledUnitaryCharts.norm_oneZeroPart_powerConnection_apply`).
For the metric `σ(·, J ·)`, the derivative of the chart at its centre is `√(2π k)` times an
isometry (`SymplecticGeometry.RescaledUnitaryCharts.norm_mvfderiv_chart_apply_self`). Hence a
continuous linear map on `T_x M` whose values have the norms of those of a map `L` on the
images of the tangent vectors has `(2π k)^(-1/2)` times its operator norm equal to `‖L‖`
(`SymplecticGeometry.RescaledUnitaryCharts.opNorm_eq_sqrt_mul_opNorm_of_norm_apply_eq` and
`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_opNorm_eq_of_norm_apply_eq`, from the two
comparisons `ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq` and
`ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective` of operator norms read
through a map that scales norms), so
`(2π k)^(-1/2) ‖∂ s(x)‖` is the operator norm of that model `∂`
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_oneZeroPart_powerConnection_eq`). In the
same way, for any function
`f : M → ℂ`, the norm at `0` of the flat `∂̄` `SymplecticGeometry.flatDbarWith` of its reading,
for the structure pushed forward by the chart, is `(2π k)^(-1/2)` times the operator norm of
Tau Ceti's `∂̄` of `f` at `x`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDbarWith_comp_chart_symm_zero`), and that of
the flat `∂` `SymplecticGeometry.flatDel` of its reading is `(2π k)^(-1/2)` times that of Tau
Ceti's `∂` of `f` at `x`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDel_comp_chart_symm_zero`). Both are the
readings of `∂̄` and `∂` through any chart, below, taken at the centre `z = 0`, where the
pushed-forward structure is `J₀`. The
model `∂` is additive, and its norm is at most that of the model connection, which at `0` is the
derivative of the reading, so `(2π k)^(-1/2) ‖∂ s(x)‖ ≤ D.jetNorm k 1 s x`
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm`).
Hence adding a section `t` to `s` changes the transversality
quantity `SymplecticGeometry.transversalityQuantity J α k s y`, which is
`max ‖s y‖ ((2π k)^(-1/2) ‖∂ s(y)‖)`, by at most `D.jetNorm k 1 t y`
(`SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`).
The model `∂̄` is bounded by the model connection in the same way, so the `1`-jet norm also
bounds the rescaled `∂̄ s(x)`
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_zeroOnePart_powerConnection_le_jetNorm`).

Off the centre, at `y = (D.chart k x).symm z`, Tau Ceti's `∂̄` and `∂` of `f` applied to `v` are the
flat `∂̄` and `∂` of the reading, for the pushed-forward structure `J_z`, applied to the image of
`v` under the derivative of the chart
(`SymplecticGeometry.dbarFunction_symm_apply` and `SymplecticGeometry.delFunction_symm_apply`,
which hold for any smooth chart). Since that derivative is surjective, `∂` of `f` vanishes at `y`
exactly when the flat `∂` of the reading vanishes at `z`
(`SymplecticGeometry.delFunction_symm_eq_zero_iff`, by
`ContinuousLinearMap.eq_zero_iff_of_apply_eq_zero_iff_of_surjective`). For the metric
`σ(·, J ·)`, that derivative is no longer `√(2π k)` times an isometry, but `2π k ‖v‖ ^ 2` is
`‖d v‖ ^ 2` up to `t ‖d v‖ ^ 2`, for `t = max (D.bound 1) 0 * ‖z‖ / √k`
(`SymplecticGeometry.RescaledUnitaryCharts.abs_mul_norm_sq_sub_norm_mvfderiv_chart_sq_le`). So
operator norms read through it change by factors between `√(1 - t)` and `√(1 + t)`, by the same
two comparisons
(`SymplecticGeometry.RescaledUnitaryCharts.sqrt_one_sub_mul_opNorm_le_of_norm_apply_eq` and
`SymplecticGeometry.RescaledUnitaryCharts.sqrt_mul_opNorm_le_sqrt_one_add_mul_of_norm_apply_eq`),
and for `t < 1` a comparison `√((1 + t) / (1 - t)) ‖∂̄‖ < ‖∂‖` of the flat operators of the
reading at `z` gives `‖∂̄ f(y)‖ < ‖∂ f(y)‖` on `M`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFunction_chart_symm_lt_norm_delFunction`).
Both comparisons of two operator norms through that derivative are stated once, for arbitrary
maps (`SymplecticGeometry.RescaledUnitaryCharts.opNorm_le_mul_opNorm_of_norm_apply_eq` and
`SymplecticGeometry.RescaledUnitaryCharts.opNorm_lt_opNorm_of_norm_apply_eq`). For a section `s`
of `PowerBundle P k`, the `(0,1)`- and `(1,0)`-parts of `D_k s` at `y` read through the
derivative of the chart as the `∂̄` reading and the model `∂` `SymplecticGeometry.modelDelWith`
of the reading at `z`, for `J_z`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_zeroOnePart_powerConnection_chart_symm_apply_eq`
and
`SymplecticGeometry.RescaledUnitaryCharts.norm_oneZeroPart_powerConnection_chart_symm_apply_eq`),
so the `(1,0)`-part vanishes at `y` exactly when that model `∂` vanishes at `z`
(`SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_eq_zero_iff`),
and `√((1 + t) / (1 - t)) ‖∂̄‖ ≤ κ ‖∂‖` for the readings at `z`, with `0 ≤ κ`, gives
`‖∂̄ s(y)‖ ≤ κ ‖∂ s(y)‖` on `M`
(`RescaledUnitaryCharts.norm_zeroOnePart_powerConnection_chart_symm_le_of_modelDelWith`, in the
namespace `SymplecticGeometry`).

A sequence
is uniformly transverse with constant `η`
(`SymplecticGeometry.IsUniformlyTransverse`) when, for large `k` and every `x`, its
transversality quantity is at least `η`: either `‖s k x‖`
or `(2π k)^(-1/2)` times the norm of the `(1,0)`-part of `powerConnection α k (s k) x` is at
least `η`, the norm of the tangent space being that of a Riemannian metric on `M`. A sequence
whose norm is at least `η` everywhere is uniformly transverse
(`SymplecticGeometry.IsUniformlyTransverse.of_le_norm`), and the notion is monotone in `η`.
Adding to a uniformly transverse sequence one whose `1`-jet norms are at most `ε`, both with
readings differentiable at the centres of the charts, keeps it
uniformly transverse, with `η - ε` in place of `η`
(`SymplecticGeometry.IsUniformlyTransverse.add_of_jetNorm_le`).

For a connection form `α` and a smooth section `s`, the `(1,0)`-part `∂ s` of `D_k s` is a
smooth section of the bundle of `PowerBundle P k`-valued one-forms
(`SymplecticGeometry.contMDiff_oneZeroPart_powerConnection`), by the smoothness of the covariant
derivative and of the `(1,0)`-projection
(`TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpace_oneZeroPart`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Lemma 1
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Metric
open scoped Topology

namespace SymplecticGeometry

/-! ### The transversality quantity -/

section TransversalityQuantity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **transversality quantity** of a section `s` of `PowerBundle P k` at `x`, for the almost
complex structure `J` and the connection form `α`: `max ‖s x‖ ((2π k)^(-1/2) ‖∂ s(x)‖)`, where
`∂ s(x)` is the `(1,0)`-part `J.oneZeroPart` of the covariant derivative `powerConnection α k s x`,
and its norm is the operator norm for the Riemannian metric on `M` and the norm of the fibre. -/
noncomputable def transversalityQuantity (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℕ)
    (s : Π y, PowerBundle P k y) (x : M) : ℝ :=
  max ‖s x‖ ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖)

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

theorem transversalityQuantity_def (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    transversalityQuantity J α k s x =
      max ‖s x‖ ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖) :=
  (rfl)

/-- The norm of a section at `x` is at most its transversality quantity there. -/
theorem norm_le_transversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    ‖s x‖ ≤ transversalityQuantity J α k s x := by
  rw [transversalityQuantity_def]
  exact le_max_left _ _

/-- `(2π k)^(-1/2)` times the norm of the `(1,0)`-part of `D_k s` at `x` is at most the
transversality quantity there. -/
theorem rpow_mul_norm_oneZeroPart_le_transversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y)
    (x : M) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ ≤
      transversalityQuantity J α k s x := by
  rw [transversalityQuantity_def]
  exact le_max_right _ _

theorem transversalityQuantity_nonneg (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    0 ≤ transversalityQuantity J α k s x :=
  (norm_nonneg _).trans (norm_le_transversalityQuantity k s x)

/-- A real number `a` is at most the transversality quantity of `s` at `x` exactly when it is
at most `‖s x‖` or at most `(2π k)^(-1/2)` times the norm of the `(1,0)`-part of `D_k s` at
`x`. -/
theorem le_transversalityQuantity_iff {a : ℝ} (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    a ≤ transversalityQuantity J α k s x ↔
      a ≤ ‖s x‖ ∨
        a ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
  rw [transversalityQuantity_def]
  exact le_max_iff

/-- At a zero of `s`, the transversality quantity is `(2π k)^(-1/2)` times the norm of the
`(1,0)`-part of `D_k s` there. -/
theorem transversalityQuantity_of_eq_zero {k : ℕ} {s : Π y, PowerBundle P k y} {x : M}
    (hx : s x = 0) :
    transversalityQuantity J α k s x =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
  rw [transversalityQuantity_def, hx, norm_zero]
  exact max_eq_right (by positivity)

/-- Where the `(1,0)`-part of `D_k s` vanishes, the transversality quantity of `s` is `‖s x‖`. -/
theorem transversalityQuantity_of_oneZeroPart_eq_zero {k : ℕ} {s : Π y, PowerBundle P k y} {x : M}
    (h0 : J.oneZeroPart (powerConnection α k s x) = 0) :
    transversalityQuantity J α k s x = ‖s x‖ := by
  rw [transversalityQuantity_def, h0]
  refine max_eq_left (le_trans (le_of_eq ?_) (norm_nonneg _))
  simp

end TransversalityQuantity

/-! ### Smoothness of `∂ s` -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

/-- For a connection form `α` and a smooth section `s` of `PowerBundle P k`, the `(1,0)`-part
`x ↦ ∂ s(x) = J.oneZeroPart (powerConnection α k s x)` is a smooth section of the bundle of
`PowerBundle P k`-valued one-forms. -/
theorem contMDiff_oneZeroPart_powerConnection (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (E →L[ℝ] PowerModel k)
        (E := fun y ↦ TangentSpace I y →L[ℝ] PowerBundle P k y) x
        (J.oneZeroPart (powerConnection α k s x)) := by
  have hD := (contMDiffCovariantDerivative_powerConnection α k hα).contMDiff.contMDiff
    (σ := s) (by simpa using hs.contMDiffOn)
  rw [contMDiffOn_univ] at hD
  exact (J.contMDiff_totalSpace_oneZeroPart le_rfl).comp hD

end Smooth


/-! ### `∂̄` and `∂` of a function read in a chart -/

section ChartReading

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] {J : SmoothAlmostComplexStructure I M}

/-- **`∂̄` of a function read in a chart.** Let `ψ` be a smooth chart of `M` with values in
`StdSpace ι`, `z` a point of its target and `y = ψ.symm z`. For any function `f : M → ℂ` and
tangent vector `v` at `y`, Tau Ceti's `∂̄` of `f` at `y`, applied to `v`, is the flat `∂̄`
`SymplecticGeometry.flatDbarWith` at `z` of the reading `w ↦ f (ψ.symm w)`, for the structure `J`
pushed forward by `ψ`, applied to the image of `v` under the derivative of `ψ`. -/
theorem dbarFunction_symm_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞)
    {z : StdSpace ι} (hz : z ∈ ψ.target) (f : M → ℂ) (v : TangentSpace I (ψ.symm z)) :
    J.dbarFunction f (ψ.symm z) v =
      flatDbarWith (J.chartPushforward ψ.toOpenPartialHomeomorph) (fun w ↦ f (ψ.symm w)) z
        (mvfderiv I ψ (ψ.symm z) v) := by
  have hy : ψ.symm z ∈ ψ.source := ψ.map_target hz
  have hz' : ψ (ψ.symm z) = z := ψ.right_inv hz
  rw [J.dbarFunction_apply, ψ.mvfderiv_apply_eq_fderiv_comp_symm (by simp) hy f v,
    ψ.mvfderiv_apply_eq_fderiv_comp_symm (by simp) hy f (J _ v),
    ← J.chartPushforward_apply_mvfderiv ψ hy v, hz',
    flatDbarWith_apply, Function.comp_def, smul_eq_mul]

/-- **`∂` of a function read in a chart.** Let `ψ` be a smooth chart of `M` with values in
`StdSpace ι`, `z` a point of its target and `y = ψ.symm z`. For any function `f : M → ℂ` and
tangent vector `v` at `y`, Tau Ceti's `∂` of `f` at `y`, applied to `v`, is the flat `∂`
`SymplecticGeometry.flatDelWith` at `z` of the reading `w ↦ f (ψ.symm w)`, for the structure `J`
pushed forward by `ψ`, applied to the image of `v` under the derivative of `ψ`. -/
theorem delFunction_symm_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞)
    {z : StdSpace ι} (hz : z ∈ ψ.target) (f : M → ℂ) (v : TangentSpace I (ψ.symm z)) :
    J.delFunction f (ψ.symm z) v =
      flatDelWith (J.chartPushforward ψ.toOpenPartialHomeomorph) (fun w ↦ f (ψ.symm w)) z
        (mvfderiv I ψ (ψ.symm z) v) := by
  have hy : ψ.symm z ∈ ψ.source := ψ.map_target hz
  have hz' : ψ (ψ.symm z) = z := ψ.right_inv hz
  rw [J.delFunction_apply, ψ.mvfderiv_apply_eq_fderiv_comp_symm (by simp) hy f v,
    ψ.mvfderiv_apply_eq_fderiv_comp_symm (by simp) hy f (J _ v),
    ← J.chartPushforward_apply_mvfderiv ψ hy v, hz',
    flatDelWith_apply, Function.comp_def, smul_eq_mul]

/-- **Where `∂` of a function vanishes, read in a chart.** Let `ψ` be a smooth chart of `M` with
values in `StdSpace ι` and `z` a point of its target. For any function `f : M → ℂ`, Tau Ceti's `∂`
of `f` vanishes at `ψ.symm z` if and only if the flat `∂` `SymplecticGeometry.flatDelWith` at `z`
of the reading `w ↦ f (ψ.symm w)`, for the structure `J` pushed forward by `ψ`, vanishes. -/
theorem delFunction_symm_eq_zero_iff
    (ψ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞) {z : StdSpace ι}
    (hz : z ∈ ψ.target) (f : M → ℂ) :
    J.delFunction f (ψ.symm z) = 0 ↔
      flatDelWith (J.chartPushforward ψ.toOpenPartialHomeomorph) (fun w ↦ f (ψ.symm w)) z = 0 :=
  ContinuousLinearMap.eq_zero_iff_of_apply_eq_zero_iff_of_surjective
    (ψ.bijective_mvfderiv (by simp) (ψ.map_target hz)).surjective
    fun v ↦ (congrArg (· = 0) (delFunction_symm_apply ψ hz f v)).to_iff

end ChartReading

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

/-- At the centre of the chart, where the structure pushed forward by the chart is `J₀`, the `∂̄`
reading of `s` is the model `∂̄` (`SymplecticGeometry.modelDbar`) of its reading. -/
theorem dbarReading_zero_eq_modelDbar {k : ℕ} (hk : k₀ ≤ k) (x : M) (s : Π y, PowerBundle P k y) :
    D.dbarReading k x s 0 = modelDbar (D.reading k x s) 0 := by
  rw [dbarReading_def, modelDbar_def, modelDbarWith_def, modelDbarWith_def,
    D.chartPushforward_zero_eq hk x]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- At the centre of the chart at `x` the structure pushed forward by the chart is `J₀`, so for
`k₀ ≤ k` the model `∂` for it agrees there with the model `∂` for `J₀`
(`SymplecticGeometry.modelDel`). -/
theorem modelDelWith_chartPushforward_zero {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (f : StdSpace ι → ℂ) :
    modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) f 0 =
      modelDel f 0 := by
  rw [modelDelWith_def, modelDel_def, modelDelWith_def, D.chartPushforward_zero_eq hk x]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- At the centre of the chart at `x` the structure pushed forward by the chart is `J₀`, so for
`k₀ ≤ k` the flat `∂` for it agrees there with the flat `∂` for `J₀`
(`SymplecticGeometry.flatDel`). -/
theorem flatDelWith_chartPushforward_zero {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (f : StdSpace ι → ℂ) :
    flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) f 0 =
      flatDel f 0 := by
  rw [flatDelWith_def, D.chartPushforward_zero_eq hk x, flatDel_eq]

/-! ### Asymptotically holomorphic sequences -/

/-- A sequence `s` of sections, `s k` of `PowerBundle P k`, is **asymptotically holomorphic**
for the rescaled unitary charts `D` when, for `k` large, the reading of `s k` and its `∂̄`
reading are smooth at the centre of the chart at every point `x`, and, for every order `r`,
there is a constant `C` such that, for `k` large and every point `x`, the `r`-jet norm of `s k`
at `x` is at most `C` and that of `∂̄ (s k)` at most `C * k ^ (-1/2)`. -/
def IsAsymptoticallyHolomorphic (s : ∀ k : ℕ, Π y, PowerBundle P k y) : Prop :=
  (∀ᶠ k in Filter.atTop, ∀ x : M,
    ContDiffAt ℝ ∞ (D.reading k x (s k)) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x (s k)) 0) ∧
  ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ x : M,
    D.jetNorm k r (s k) x ≤ C ∧ D.dbarJetNorm k r (s k) x ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ)

theorem isAsymptoticallyHolomorphic_def (s : ∀ k : ℕ, Π y, PowerBundle P k y) :
    D.IsAsymptoticallyHolomorphic s ↔
      (∀ᶠ k in Filter.atTop, ∀ x : M,
        ContDiffAt ℝ ∞ (D.reading k x (s k)) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x (s k)) 0) ∧
      ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ x : M,
        D.jetNorm k r (s k) x ≤ C ∧ D.dbarJetNorm k r (s k) x ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  Iff.rfl

/-- The zero sequence of sections is asymptotically holomorphic. -/
theorem isAsymptoticallyHolomorphic_zero :
    D.IsAsymptoticallyHolomorphic fun k ↦ (0 : Π y, PowerBundle P k y) := by
  refine ⟨Filter.Eventually.of_forall fun k x ↦ ?_, fun _ ↦
    ⟨0, Filter.Eventually.of_forall fun _ _ ↦ by simp⟩⟩
  rw [reading_zero, funext (D.dbarReading_zero k x)]
  exact ⟨contDiffAt_const, contDiffAt_const⟩

variable {D} in
/-- Asymptotic holomorphy depends only on the sections for `k` large: a sequence that agrees
with an asymptotically holomorphic one for all large `k` is asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.congr {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    D.IsAsymptoticallyHolomorphic t := by
  rw [isAsymptoticallyHolomorphic_def] at hs ⊢
  refine ⟨(hs.1.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk, fun r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hs.2 r
  exact ⟨C, (hC.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk⟩

/-- The negative of an asymptotically holomorphic sequence is asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.neg {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) : D.IsAsymptoticallyHolomorphic fun k ↦ -s k := by
  refine ⟨hs.1.mono fun k hk x ↦ D.contDiffAt_reading_and_dbarReading_neg (hk x), fun r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hs.2 r
  exact ⟨C, hC.mono fun k hk x ↦ by simpa using hk x⟩

/-- A complex multiple of an asymptotically holomorphic sequence is asymptotically
holomorphic. -/
theorem IsAsymptoticallyHolomorphic.const_smul {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (c : ℂ) :
    D.IsAsymptoticallyHolomorphic fun k ↦ c • s k := by
  refine ⟨hs.1.mono fun k hk x ↦ D.contDiffAt_reading_and_dbarReading_const_smul (hk x) c,
    fun r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hs.2 r
  refine ⟨‖c‖ * C, hC.mono fun k hk x ↦ ?_⟩
  rw [jetNorm_smul, dbarJetNorm_smul, mul_assoc]
  exact ⟨by gcongr; exact (hk x).1, by gcongr; exact (hk x).2⟩

/-- Multiplying an asymptotically holomorphic sequence `s` by complex scalars `c k`, one for
each `k`, whose norms are at most a constant `B` for `k` large, gives an asymptotically
holomorphic sequence. -/
theorem IsAsymptoticallyHolomorphic.smul_of_eventually_norm_le
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    {c : ℕ → ℂ} {B : ℝ} (hc : ∀ᶠ k in Filter.atTop, ‖c k‖ ≤ B) :
    D.IsAsymptoticallyHolomorphic fun k ↦ c k • s k := by
  refine ⟨hs.1.mono fun k hk x ↦ D.contDiffAt_reading_and_dbarReading_const_smul (hk x) (c k),
    fun r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hs.2 r
  refine ⟨B * C, (hC.and hc).mono fun k ⟨hk, hck⟩ x ↦ ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans hck
  rw [jetNorm_smul, dbarJetNorm_smul, mul_assoc]
  exact ⟨mul_le_mul hck (hk x).1 (D.jetNorm_nonneg k r (s k) x) hB,
    mul_le_mul hck (hk x).2 (D.dbarJetNorm_nonneg k r (s k) x) hB⟩

/-- The **sum of asymptotically holomorphic sequences** is asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.add {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (ht : D.IsAsymptoticallyHolomorphic t) :
    D.IsAsymptoticallyHolomorphic fun k ↦ s k + t k := by
  refine ⟨(hs.1.and ht.1).mono fun k ⟨hks, hkt⟩ x ↦
    D.contDiffAt_reading_and_dbarReading_add (hks x) (hkt x), fun r ↦ ?_⟩
  obtain ⟨Cs, hCs⟩ := hs.2 r
  obtain ⟨Ct, hCt⟩ := ht.2 r
  exact ⟨Cs + Ct, (((hCs.and hCt).and hs.1).and ht.1).mono fun k ⟨⟨⟨hks, hkt⟩, hks'⟩, hkt'⟩ x ↦
    D.jetNorm_and_dbarJetNorm_add_le_add (hks' x) (hkt' x) (hks x) (hkt x)⟩

/-- The **difference of asymptotically holomorphic sequences** is asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.sub {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (ht : D.IsAsymptoticallyHolomorphic t) :
    D.IsAsymptoticallyHolomorphic fun k ↦ s k - t k :=
  (hs.add D (ht.neg D)).congr (.of_forall fun k ↦ (sub_eq_add_neg (s k) (t k)).symm)

/-- For `k` large, the readings of the sections of an asymptotically holomorphic sequence are
differentiable at the centre of every chart. -/
theorem IsAsymptoticallyHolomorphic.eventually_differentiableAt_reading
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (s k)) 0 :=
  hs.1.mono fun _ hk x ↦ (hk x).1.differentiableAt (by simp)

/-- The **product of an asymptotically holomorphic sequence with a sequence of bounded
functions**: let `g k : M → ℂ` be functions whose readings `G = g k ∘ (D.chart k x).symm` and
their `∂̄` are, for `k` large, smooth at `0` for every `x`, and have, for every order `r` and
uniformly in `x` for `k` large, `r`-jet norms at `0` at most a constant and `∂̄` jet norms at `0`
at most a constant times `k ^ (-1/2)`. If `s` is asymptotically holomorphic, then
`fun k y ↦ g k y • s k y` is asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.fun_smul {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    {g : ℕ → M → ℂ} (hs : D.IsAsymptoticallyHolomorphic s)
    (hg : ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ x : M,
      jetNormAt ℝ r (fun z ↦ g k ((D.chart k x).symm z)) 0 ≤ C ∧
        jetNormAt ℝ r (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          fun z ↦ g k ((D.chart k x).symm z)) 0 ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hg' : ∀ᶠ k in Filter.atTop, ∀ x : M,
      ContDiffAt ℝ ∞ (fun z ↦ g k ((D.chart k x).symm z)) 0 ∧
        ContDiffAt ℝ ∞ (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          fun z ↦ g k ((D.chart k x).symm z)) 0) :
    D.IsAsymptoticallyHolomorphic fun k y ↦ g k y • s k y := by
  refine ⟨(hs.1.and hg').mono fun k ⟨hks, hkg⟩ x ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨hf, hdf⟩ := hks x
    obtain ⟨hG, hdG⟩ := hkg x
    rw [reading_fun_smul]
    refine ⟨hG.smul hf, ((hG.smul hdf).add (hf.smul hdG)).congr_of_eventuallyEq
      (D.dbarReading_fun_smul_eventuallyEq ?_ ?_)⟩
    · exact hG.eventually_differentiableAt (by exact_mod_cast le_top)
    · exact hf.eventually_differentiableAt (by exact_mod_cast le_top)
  obtain ⟨Cs, hCs⟩ := hs.2 r
  obtain ⟨Cg, hCg⟩ := hg r
  set c : ℝ := 2 ^ r
  have : 0 ≤ c := by positivity
  refine ⟨2 * c * Cg * Cs,
    (((hCs.and hCg).and hs.1).and hg').mono fun k ⟨⟨⟨hks, hkg⟩, hks'⟩, hkg'⟩ x ↦ ?_⟩
  obtain ⟨hf, hdf⟩ := hks' x
  obtain ⟨hG, hdG⟩ := hkg' x
  obtain ⟨hJf, hJdf⟩ := hks x
  obtain ⟨hJG, hJdG⟩ := hkg x
  have hr : (r : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have : 0 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hCs₀ : 0 ≤ Cs := (D.jetNorm_nonneg k r (s k) x).trans hJf
  have hCg₀ : 0 ≤ Cg := (jetNormAt_nonneg r _ 0).trans hJG
  have := D.dbarJetNorm_nonneg k r (s k) x
  have := D.jetNorm_nonneg k r (s k) x
  have := jetNormAt_nonneg (𝕜 := ℝ) r
    (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
      fun z ↦ g k ((D.chart k x).symm z)) 0
  have := jetNormAt_nonneg (𝕜 := ℝ) r (fun z ↦ g k ((D.chart k x).symm z)) 0
  constructor
  · refine (D.jetNorm_fun_smul_le (hG.of_le hr) (hf.of_le hr)).trans ?_
    calc c * jetNormAt ℝ r (fun z ↦ g k ((D.chart k x).symm z)) 0 * D.jetNorm k r (s k) x
        ≤ c * Cg * Cs := by gcongr
      _ ≤ 2 * c * Cg * Cs := by
        have : 0 ≤ c * Cg * Cs := by positivity
        linarith
  · refine (D.dbarJetNorm_fun_smul_le
      (hG.eventually_differentiableAt (by exact_mod_cast le_top))
      (hf.eventually_differentiableAt (by exact_mod_cast le_top))
      (hG.of_le hr) (hf.of_le hr) (hdG.of_le hr) (hdf.of_le hr)).trans ?_
    calc c * (jetNormAt ℝ r (fun z ↦ g k ((D.chart k x).symm z)) 0 * D.dbarJetNorm k r (s k) x +
          D.jetNorm k r (s k) x *
            jetNormAt ℝ r (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
              fun z ↦ g k ((D.chart k x).symm z)) 0)
        ≤ c * (Cg * (Cs * (k : ℝ) ^ (-1 / 2 : ℝ)) + Cs * (Cg * (k : ℝ) ^ (-1 / 2 : ℝ))) := by
          gcongr
      _ = 2 * c * Cg * Cs * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- **Asymptotically holomorphic sequences are smooth for large `k`.** For `0 < ρ₀`, if `s` is
asymptotically holomorphic, then for `k` large each `s k` is smooth, as a map into the total space
of `PowerBundle P k`. -/
theorem IsAsymptoticallyHolomorphic.eventually_contMDiff (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∀ᶠ k : ℕ in Filter.atTop, ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) := by
  filter_upwards [hs.1, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0]
    with k hks hk hk0 x
  exact D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (hks x).1

/-- For `0 < ρ₀` and `k` large, the sections of an asymptotically holomorphic sequence are
differentiable, as maps into the total space of `PowerBundle P k`. -/
theorem IsAsymptoticallyHolomorphic.eventually_mdifferentiable (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∀ᶠ k : ℕ in Filter.atTop, MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) :=
  (hs.eventually_contMDiff D hρ₀).mono fun _ hk ↦ hk.mdifferentiable (by simp)

/-! ### The `(0,1)`-part of the connection at the centre of a chart -/

/-- **`∂̄ s` at the centre of a chart.** For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if the reading of
`s` in the chart centred at `x` is differentiable at `0`, then the `(0,1)`-part
`J.zeroOnePart` of `D_k s` at `x`, evaluated on a tangent vector `v`, has the norm of the `∂̄`
reading at `0` evaluated on the image of `v` under the derivative of the chart. -/
theorem norm_zeroOnePart_powerConnection_apply
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0)
    (v : TangentSpace I x) :
    ‖J.zeroOnePart (powerConnection α k s x) v‖ =
      ‖D.dbarReading k x s 0 (mvfderiv I (D.chart k x) x v)‖ := by
  have hz : (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) := zero_mem_ball hρ₀ hk0
  have h := D.zeroOnePart_powerConnection_chart_symm_apply hα hk hz hs
    (mvfderiv I (D.chart k x) x v)
  rw [D.mfderiv_chart_symm_zero_apply_mvfderiv_apply hk x, D.chart_symm_zero hk x] at h
  rw [h, AssociatedBundle.norm_mk, LinearIsometryEquiv.norm_map]

/-- **A vanishing `∂̄ s` at the centre of a chart.** For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if
the reading of `s` in the chart centred at `x` is differentiable at `0` and its model `∂̄`
vanishes at `0`, then the `(0,1)`-part `J.zeroOnePart` of `D_k s` vanishes at `x`. -/
theorem zeroOnePart_powerConnection_eq_zero_of_modelDbar_reading
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0)
    (h0 : modelDbar (D.reading k x s) 0 = 0) :
    J.zeroOnePart (powerConnection α k s x) = 0 := by
  ext v
  rw [zero_apply, ← norm_eq_zero, D.norm_zeroOnePart_powerConnection_apply hα hρ₀ hk hk0 hs,
    D.dbarReading_zero_eq_modelDbar hk, h0, zero_apply, norm_zero]

/-- **`∂ s` at the centre of a chart, in the frame.** For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if
the reading of `s` in the chart centred at `x` is differentiable at `0`, then the coordinate in the
frame `D.frame k x x` of the `(1,0)`-part `J.oneZeroPart` of `D_k s` at `x`, evaluated on a tangent
vector `v`, is the model `∂` `SymplecticGeometry.modelDel` of the reading at `0` evaluated on the
image of `v` under the derivative of the chart. -/
theorem frameEquiv_oneZeroPart_powerConnection_apply
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0)
    (v : TangentSpace I x) :
    PowerBundle.frameEquiv (D.frame k x x) (J.oneZeroPart (powerConnection α k s x) v) =
      modelDel (D.reading k x s) 0 (mvfderiv I (D.chart k x) x v) := by
  have hz : (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) := zero_mem_ball hρ₀ hk0
  have h := D.oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs
    (mvfderiv I (D.chart k x) x v)
  rw [D.mfderiv_chart_symm_zero_apply_mvfderiv_apply hk x, D.chart_symm_zero hk x,
    D.chartPushforward_zero_eq hk x, coe_stdComplexStructureCLM] at h
  rw [h, PowerBundle.frameEquiv_mk, LinearIsometryEquiv.apply_symm_apply,
    modelDel_apply_eq_complexLinearPart, connectionReading_def]

/-- **`∂ s` at the centre of a chart.** For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if the reading of
`s` in the chart centred at `x` is differentiable at `0`, then the `(1,0)`-part
`J.oneZeroPart` of `D_k s` at `x`, evaluated on a tangent vector `v`, has the norm of the model
`∂` `SymplecticGeometry.modelDel` of the reading at `0` evaluated on the image of `v` under the
derivative of the chart. -/
theorem norm_oneZeroPart_powerConnection_apply
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0)
    (v : TangentSpace I x) :
    ‖J.oneZeroPart (powerConnection α k s x) v‖ =
      ‖modelDel (D.reading k x s) 0 (mvfderiv I (D.chart k x) x v)‖ := by
  rw [← D.frameEquiv_oneZeroPart_powerConnection_apply hα hρ₀ hk hk0 hs v,
    LinearIsometryEquiv.norm_map]

/-! ### The `(1,0)`-part of the connection away from the centre of a chart -/

/-- **The model `∂` and the structure of the chart.** For `z` in the ball of radius `ρ₀ * √k`, the
complex-linear part of `∇ = D.connectionReading k x s z` for `J_z` and `i` differs on `u` from
`modelDel (D.reading k x s) z u` by at most `½ (C ‖z‖ / √k) ‖∇‖ ‖u‖`, `C = max (D.bound 1) 0`. -/
theorem norm_complexLinearPart_sub_modelDel_apply_le {k : ℕ} (hk : k₀ ≤ k)
    (x : M) (s : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (u : StdSpace ι) :
    ‖complexLinearPart
          (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z :
            StdSpace ι →ₗ[ℝ] StdSpace ι)
          (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
          (D.connectionReading k x s z : StdSpace ι →ₗ[ℝ] ℂ) u -
        modelDel (D.reading k x s) z u‖ ≤
      2⁻¹ * (max (D.bound 1) 0 * ‖z‖ / √k) * ‖D.connectionReading k x s z‖ * ‖u‖ := by
  set Jz := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  rw [modelDel_apply_eq_complexLinearPart, ← connectionReading_def, norm_sub_rev]
  have h := norm_complexLinearPart_apply_sub_complexLinearPart_apply_le
    (stdComplexStructureCLM ι) Jz
    (J' := (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap)
    (fun w ↦ by simp [AlmostComplexStructure.ofComplexModule_apply])
    (D.connectionReading k x s z) u
  rw [coe_stdComplexStructureCLM, norm_sub_rev (stdComplexStructureCLM ι)] at h
  have := mul_le_mul_of_nonneg_left (D.norm_chartPushforward_sub_le hk x hz)
    (mul_nonneg (norm_nonneg (D.connectionReading k x s z)) (norm_nonneg u))
  linarith

/-- **The flat `∂` reading is controlled by `∂ s`.** Let `k₀ ≤ k`, `z` a point of the ball of
radius `ρ₀ * √k` where the reading of `s` is differentiable, `y = (D.chart k x).symm z`, and
`A ≥ 0` with `‖∂ s(y) v‖ ≤ A √(σ(v, J v))` for every tangent vector `v` at `y`, where `∂ s` is the
`(1,0)`-part `J.oneZeroPart` of `D_k s`. Let `∇` be the connection read in the chart at `z` and
`C = max (D.bound 1) 0`. Then the model `∂` `SymplecticGeometry.modelDel` of the reading of `s`
at `z`, the complex-linear part of `∇` for the standard structure `J₀ = stdComplexStructure ι`
and multiplication by `i`, has operator norm at most
`(1 + C ‖z‖ / √k) (2π k)^(-1/2) A + ½ C ‖z‖ / √k ‖∇‖`. -/
theorem norm_modelDel_reading_le
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ v : TangentSpace I ((D.chart k x).symm z),
      ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z)) v‖ ≤
        A * √(σ.eval₂ ((D.chart k x).symm z) v (J ((D.chart k x).symm z) v))) :
    ‖modelDel (D.reading k x s) z‖ ≤
      (1 + max (D.bound 1) 0 * ‖z‖ / √k) * ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) * A) +
        2⁻¹ * (max (D.bound 1) 0 * ‖z‖ / √k) * ‖D.connectionReading k x s z‖ := by
  set L := D.connectionReading k x s z
  set t := max (D.bound 1) 0 * ‖z‖ / √k
  set p := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  -- For the structure `J_z` of the chart, the complex-linear part is `∂ s` read in the chart.
  have h1 : ‖complexLinearPart
      (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (L : StdSpace ι →ₗ[ℝ] ℂ) u‖ ≤
        (1 + t) * (p * A) * ‖u‖ := by
    rw [← D.norm_oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs u]
    calc _ ≤ A * √(σ.eval₂ ((D.chart k x).symm z) _ (J ((D.chart k x).symm z) _)) := hA _
      _ ≤ A * (p * ((1 + t) * ‖u‖)) := by
          gcongr; exact D.sqrt_eval₂_mfderiv_chart_symm_apply_le hk x hz u
      _ = (1 + t) * (p * A) * ‖u‖ := by ring
  calc _ ≤ _ + _ := norm_le_insert _ _
    _ ≤ (1 + t) * (p * A) * ‖u‖ + 2⁻¹ * t * ‖L‖ * ‖u‖ :=
        add_le_add h1 (D.norm_complexLinearPart_sub_modelDel_apply_le hk x s hz u)
    _ = ((1 + t) * (p * A) + 2⁻¹ * t * ‖L‖) * ‖u‖ := by ring

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The `(0,1)`-part of the connection on an asymptotically holomorphic sequence is bounded.**
Let `M` be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α` a
connection form and `ρ₀ > 0`. For an asymptotically holomorphic sequence `s`, there is a
constant `C` such that, for `k` large and every point `x`, the `(0,1)`-part
`J.zeroOnePart (powerConnection α k (s k) x)` has operator norm at most `C`, for the norm of the
Riemannian metric on the tangent space and the norm of the fibre. -/
theorem exists_norm_zeroOnePart_powerConnection_le [FiniteDimensional ℝ E] [CompactSpace M]
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      ‖J.zeroOnePart (powerConnection α k (s k) x)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hs.2 0
  obtain ⟨C₂, hC₂⟩ := hJ.exists_eval₂_apply_le_mul_norm_sq isCompact_univ
  set A := max C₁ 0
  set B := max C₂ 0
  refine ⟨A * √(2 * Real.pi * B), ((hs.1.and hC₁).and (Filter.eventually_ge_atTop (max k₀ 1))).mono
    fun k ⟨⟨hsk, hk⟩, hkk⟩ x ↦ ?_⟩
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hkk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hkk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [D.norm_zeroOnePart_powerConnection_apply hα hρ₀ hk₀ (by omega)
    ((hsk x).1.differentiableAt (by simp))]
  set u := mvfderiv I (D.chart k x) x v
  set a := ‖D.dbarReading k x (s k) 0‖
  have ha : a ≤ A * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk x).2
    rw [dbarJetNorm_zero] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  have hu : ‖u‖ ^ 2 ≤ 2 * Real.pi * k * B * ‖v‖ ^ 2 := by
    rw [← D.eval₂_apply_self_eq_norm_sq hk₀ x v, mul_assoc _ B]
    gcongr
    exact (hC₂ x (Set.mem_univ x) v).trans (by gcongr; exact le_max_left _ _)
  have hkpow : ((k : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * k = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add_one hkpos.ne']
    norm_num
  have : 0 ≤ A := le_max_right _ _
  have : 0 ≤ B := le_max_right _ _
  refine (D.dbarReading k x (s k) 0).le_opNorm u |>.trans ?_
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc a ^ 2 * ‖u‖ ^ 2 ≤ (A * (k : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * (2 * Real.pi * k * B * ‖v‖ ^ 2) := by
        gcongr
    _ = A ^ 2 * (((k : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * k) * (2 * Real.pi * B) * ‖v‖ ^ 2 := by ring
    _ = A ^ 2 * (2 * Real.pi * B) * ‖v‖ ^ 2 := by rw [hkpow, mul_one]

/-- **The rescaled `∂̄` of an asymptotically holomorphic sequence is `O(k ^ (-1/2))`.** Under the
hypotheses of `exists_norm_zeroOnePart_powerConnection_le`, there is a constant `C` such that,
for `k` large and every point `x`, `(2π k)^(-1/2)` times the operator norm of the `(0,1)`-part
`J.zeroOnePart (powerConnection α k (s k) x)` is at most `C * k ^ (-1/2)`. This is the scaling
of `SymplecticGeometry.IsUniformlyTransverse`. -/
theorem exists_rpow_mul_norm_zeroOnePart_powerConnection_le [FiniteDimensional ℝ E]
    [CompactSpace M] (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hρ₀ : 0 < ρ₀) {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k (s k) x)‖ ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := D.exists_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs
  refine ⟨(2 * Real.pi) ^ (-1 / 2 : ℝ) * C, hC.mono fun k hk x ↦ ?_⟩
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg k), mul_assoc, mul_assoc,
    mul_comm C]
  gcongr
  exact hk x

/-- **The rescaled `∂̄` of an asymptotically holomorphic sequence is eventually small.** Under the
hypotheses of `exists_norm_zeroOnePart_powerConnection_le`, for every `η > 0`, for `k` large and
every point `x`, `(2π k)^(-1/2)` times the operator norm of the `(0,1)`-part
`J.zeroOnePart (powerConnection α k (s k) x)` is less than `η`. -/
theorem eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt [FiniteDimensional ℝ E]
    [CompactSpace M] (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hρ₀ : 0 < ρ₀) {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k (s k) x)‖ < η := by
  obtain ⟨C, hC⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs
  filter_upwards [hC, Real.eventually_mul_rpow_neg_half_lt C hη] with k hCk hsk x
  exact (hCk x).trans_lt hsk

end Riemannian

/-- **The flat `∂` reading is controlled by `∂ s`, for the metric of `(σ, J)`.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`, as for Tau Ceti's `TauCeti.SmoothTwoForm.Compatible.metric`. For
`k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k` where the reading of `s` is
differentiable, `y = (D.chart k x).symm z`, `∇` the connection read in the chart at `z` and
`C = max (D.bound 1) 0`, the model `∂` `SymplecticGeometry.modelDel` of the reading of `s` at
`z`, the complex-linear part of `∇` for the standard structure `J₀ = stdComplexStructure ι` and
multiplication by `i`, has operator norm at most
`(1 + C ‖z‖ / √k) (2π k)^(-1/2) ‖∂ s(y)‖ + ½ C ‖z‖ / √k ‖∇‖`, where `∂ s(y)` is the
`(1,0)`-part `J.oneZeroPart` of `D_k s` at `y`, with its operator norm. -/
theorem norm_modelDel_reading_le_of_inner_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    ‖modelDel (D.reading k x s) z‖ ≤
      (1 + max (D.bound 1) 0 * ‖z‖ / √k) * ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
          ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))‖) +
        2⁻¹ * (max (D.bound 1) 0 * ‖z‖ / √k) * ‖D.connectionReading k x s z‖ :=
  D.norm_modelDel_reading_le hα hk hz hs (by positivity) fun v ↦
    (ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [norm_eq_sqrt_real_inner v, hg])

/-- **`∂̄ s` at a point of a chart, through the derivative of the chart.** For `k₀ ≤ k`, at a point
`z` of the ball of radius `ρ₀ * √k` where the reading of `s` is differentiable, the `(0,1)`-part
`J.zeroOnePart` of `D_k s` at `y = (D.chart k x).symm z`, evaluated on a tangent vector `v` at
`y`, has the norm of the `∂̄` reading at `z` evaluated on the image of `v` under the derivative of
the chart. -/
theorem norm_zeroOnePart_powerConnection_chart_symm_apply_eq
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (v : TangentSpace I ((D.chart k x).symm z)) :
    ‖J.zeroOnePart (powerConnection α k s ((D.chart k x).symm z)) v‖ =
      ‖D.dbarReading k x s z (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖ := by
  conv_lhs => rw [← (D.chart k x).mfderiv_symm_apply_mvfderiv_apply_of_mem_target (by simp)
    (D.ball_subset_target hk x hz) v]
  rw [D.zeroOnePart_powerConnection_chart_symm_apply hα hk hz hs, AssociatedBundle.norm_mk,
    LinearIsometryEquiv.norm_map]

/-- **`∂ s` at a point of a chart, through the derivative of the chart.** For `k₀ ≤ k`, at a point
`z` of the ball of radius `ρ₀ * √k` where the reading of `s` is differentiable, the `(1,0)`-part
`J.oneZeroPart` of `D_k s` at `y = (D.chart k x).symm z`, evaluated on a tangent vector `v` at
`y`, has the norm of the model `∂` `SymplecticGeometry.modelDelWith` of the reading at `z`, for
the structure `J_z` pushed forward by the chart, evaluated on the image of `v` under the
derivative of the chart. That model `∂` is the complex-linear part of
`D.connectionReading k x s z` for `J_z` and multiplication by `i`. -/
theorem norm_oneZeroPart_powerConnection_chart_symm_apply_eq
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (v : TangentSpace I ((D.chart k x).symm z)) :
    ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z)) v‖ =
      ‖modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.reading k x s) z (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖ := by
  conv_lhs => rw [← (D.chart k x).mfderiv_symm_apply_mvfderiv_apply_of_mem_target (by simp)
    (D.ball_subset_target hk x hz) v]
  rw [D.norm_oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs,
    modelDelWith_apply_eq_complexLinearPart, connectionReading_def]

/-- **Where `∂ s` vanishes at a point of a chart.** For `k₀ ≤ k`, at a point `z` of the ball of
radius `ρ₀ * √k` where the reading of `s` is differentiable, the `(1,0)`-part `J.oneZeroPart` of
`D_k s` vanishes at `(D.chart k x).symm z` if and only if the model `∂`
`SymplecticGeometry.modelDelWith` of the reading at `z`, for the structure pushed forward by the
chart, vanishes. -/
theorem oneZeroPart_powerConnection_chart_symm_eq_zero_iff
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z)) = 0 ↔
      modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.reading k x s) z = 0 :=
  ContinuousLinearMap.eq_zero_iff_of_apply_eq_zero_iff_of_surjective
    ((D.chart k x).bijective_mvfderiv (by simp)
      ((D.chart k x).map_target (D.ball_subset_target hk x hz))).surjective
    fun v ↦ norm_eq_zero.symm.trans <| (congrArg (· = 0)
      (D.norm_oneZeroPart_powerConnection_chart_symm_apply_eq hα hk hz hs v)).to_iff.trans
        norm_eq_zero

/-! ### The transversality quantity at the centre of a chart -/

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **The derivative of a chart at its centre, for the metric of `(σ, J)`.** Let the metric of
`M` be `g(u, w) = σ(u, J w)`. For `k₀ ≤ k`, the derivative at `x` of the chart centred at `x`
multiplies the norm of every tangent vector by `√(2π k)`. -/
theorem norm_mvfderiv_chart_apply_self
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) (v : TangentSpace I x) :
    ‖mvfderiv I (D.chart k x) x v‖ = √(2 * Real.pi * k) * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← D.eval₂_apply_self_eq_norm_sq hk x v, ← hg,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Operator norms through the derivative of a chart at its centre.** Let the metric of `M` be
`g(u, w) = σ(u, J w)` and `k₀ ≤ k`. If a continuous linear map `A` on `T_x M` and a continuous
linear map `L` on `StdSpace ι` satisfy `‖A v‖ = ‖L (d v)‖` for every tangent vector `v`, where `d`
is the derivative at `x` of the chart centred at `x`, then `‖A‖ = √(2π k) * ‖L‖`. -/
theorem opNorm_eq_sqrt_mul_opNorm_of_norm_apply_eq {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) {x : M} {A : TangentSpace I x →L[ℝ] F} {L : StdSpace ι →L[ℝ] G}
    (h : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) x v)‖) :
    ‖A‖ = √(2 * Real.pi * k) * ‖L‖ := by
  have hd (v : TangentSpace I x) :
      1 * ‖mvfderiv I (D.chart k x) x v‖ ^ 2 = 2 * Real.pi * k * ‖v‖ ^ 2 := by
    rw [one_mul, D.norm_mvfderiv_chart_apply_self hg hk, mul_pow, Real.sq_sqrt (by positivity)]
  have hsurj := ((D.chart k x).bijective_mvfderiv (by simp) (D.mem_source hk x)).surjective
  have h₁ := ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq (fun v ↦ (hd v).le) h
  have h₂ := ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective hsurj
    (fun v ↦ (hd v).ge) h
  rw [Real.sqrt_one, one_mul] at h₁ h₂
  exact le_antisymm h₁ h₂

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Rescaled operator norms through the derivative of a chart at its centre.** Let the metric of
`M` be `g(u, w) = σ(u, J w)` and `k₀ ≤ k` with `k ≠ 0`. If a continuous linear map `A` on `T_x M`
and a continuous linear map `L` on `StdSpace ι` satisfy `‖A v‖ = ‖L (d v)‖` for every tangent
vector `v`, where `d` is the derivative at `x` of the chart centred at `x`, then
`(2π k)^(-1/2) * ‖A‖ = ‖L‖`. -/
theorem rpow_mul_opNorm_eq_of_norm_apply_eq {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {A : TangentSpace I x →L[ℝ] F}
    {L : StdSpace ι →L[ℝ] G} (h : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) x v)‖) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖A‖ = ‖L‖ := by
  have hkpos : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  rw [D.opNorm_eq_sqrt_mul_opNorm_of_norm_apply_eq hg hk h, Real.sqrt_eq_rpow, ← mul_assoc,
    ← Real.rpow_add hkpos]
  norm_num

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **`∂̄` of a function at the centre of a chart.** Let the metric of `M` be
`g(u, w) = σ(u, J w)` and `k₀ ≤ k` with `k ≠ 0`. For any function `f : M → ℂ`, the flat `∂̄`
`SymplecticGeometry.flatDbarWith`, for the structure `J` pushed forward by the chart centred at
`x`, of the reading `w ↦ f ((D.chart k x).symm w)` has norm at `0` equal to `(2π k)^(-1/2)`
times the operator norm of Tau Ceti's `∂̄` of `f` at `x`, `J.dbarFunction f x`. -/
theorem norm_flatDbarWith_comp_chart_symm_zero
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {f : M → ℂ} :
    ‖flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (fun w ↦ f ((D.chart k x).symm w)) 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.dbarFunction f x‖ := by
  have h := dbarFunction_symm_apply (J := J) (D.chart k x) (D.zero_mem_chart_target hk x) f
  rw [D.chart_symm_zero hk x] at h
  exact (D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0 fun v ↦ by rw [h v]).symm

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **`∂` of a function at the centre of a chart.** Let the metric of `M` be
`g(u, w) = σ(u, J w)` and `k₀ ≤ k` with `k ≠ 0`. For any function `f : M → ℂ`, the flat `∂`
`SymplecticGeometry.flatDel` of its reading
`w ↦ f ((D.chart k x).symm w)` in the chart centred at `x` has norm at `0` equal to
`(2π k)^(-1/2)` times the operator norm of Tau Ceti's `∂` of `f` at `x`, `J.delFunction f x`. -/
theorem norm_flatDel_comp_chart_symm_zero
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {f : M → ℂ} :
    ‖flatDel (fun w ↦ f ((D.chart k x).symm w)) 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.delFunction f x‖ := by
  have h := delFunction_symm_apply (J := J) (D.chart k x) (D.zero_mem_chart_target hk x) f
  rw [D.chart_symm_zero hk x] at h
  exact (D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0 fun v ↦ by
    rw [h v, D.flatDelWith_chartPushforward_zero hk x]).symm

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **The derivative of a chart off its centre, for the metric of `(σ, J)`.** Let the metric of
`M` be `g(u, w) = σ(u, J w)` and `k₀ ≤ k`. At `y = (D.chart k x).symm z`, for `z` in the ball of
radius `ρ₀ * √k`, and for a tangent vector `v` at `y` with image `u` under the derivative of the
chart, `2π k ‖v‖ ^ 2` differs from `‖u‖ ^ 2` by at most `t * ‖u‖ ^ 2`, for
`t = max (D.bound 1) 0 * ‖z‖ / √k`. -/
theorem abs_mul_norm_sq_sub_norm_mvfderiv_chart_sq_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (v : TangentSpace I ((D.chart k x).symm z)) :
    |2 * Real.pi * k * ‖v‖ ^ 2 - ‖mvfderiv I (D.chart k x) ((D.chart k x).symm z) v‖ ^ 2| ≤
      max (D.bound 1) 0 * ‖z‖ / √k *
        ‖mvfderiv I (D.chart k x) ((D.chart k x).symm z) v‖ ^ 2 := by
  have hzt := D.ball_subset_target hk x hz
  have hz' : D.chart k x ((D.chart k x).symm z) = z := (D.chart k x).right_inv hzt
  have hy : (D.chart k x).symm z ∈ (D.chart k x).source := (D.chart k x).map_target hzt
  have h := D.abs_eval₂_apply_sub_norm_sq_le hk x hy (by rw [hz']; exact hz) v
  rw [← hg, real_inner_self_eq_norm_sq, hz'] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  simp only [div_eq_mul_inv, mul_right_comm _ (√(k : ℝ))⁻¹]
  gcongr
  exact le_max_left _ _

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Operator norms through the derivative of a chart off its centre, from above.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k`,
`y = (D.chart k x).symm z` and `t = max (D.bound 1) 0 * ‖z‖ / √k`. If a continuous linear map `A`
on `T_y M` and a continuous linear map `L` on `StdSpace ι` satisfy `‖A v‖ = ‖L (d v)‖` for every
tangent vector `v`, where `d` is the derivative of the chart at `y`, then
`√(1 - t) * ‖A‖ ≤ √(2π k) * ‖L‖`. -/
theorem sqrt_one_sub_mul_opNorm_le_of_norm_apply_eq {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    {A : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F} {L : StdSpace ι →L[ℝ] G}
    (h : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖) :
    √(1 - max (D.bound 1) 0 * ‖z‖ / √k) * ‖A‖ ≤ √(2 * Real.pi * k) * ‖L‖ :=
  ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq (fun v ↦ by
    have := (abs_le.1 (D.abs_mul_norm_sq_sub_norm_mvfderiv_chart_sq_le hg hk x hz v)).1
    rw [sub_mul, one_mul]
    linarith) h

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Operator norms through the derivative of a chart off its centre, from below.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k`,
`y = (D.chart k x).symm z` and `t = max (D.bound 1) 0 * ‖z‖ / √k`. If a continuous linear map `A`
on `T_y M` and a continuous linear map `L` on `StdSpace ι` satisfy `‖A v‖ = ‖L (d v)‖` for every
tangent vector `v`, where `d` is the derivative of the chart at `y`, then
`√(2π k) * ‖L‖ ≤ √(1 + t) * ‖A‖`. -/
theorem sqrt_mul_opNorm_le_sqrt_one_add_mul_of_norm_apply_eq {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    {A : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F} {L : StdSpace ι →L[ℝ] G}
    (h : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖) :
    √(2 * Real.pi * k) * ‖L‖ ≤ √(1 + max (D.bound 1) 0 * ‖z‖ / √k) * ‖A‖ := by
  have hy : (D.chart k x).symm z ∈ (D.chart k x).source :=
    (D.chart k x).map_target (D.ball_subset_target hk x hz)
  refine ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective
    ((D.chart k x).bijective_mvfderiv (by simp) hy).surjective (fun v ↦ ?_) h
  have := (abs_le.1 (D.abs_mul_norm_sq_sub_norm_mvfderiv_chart_sq_le hg hk x hz v)).2
  rw [add_mul, one_mul]
  linarith

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Comparing two operator norms through the derivative of a chart.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k`,
`y = (D.chart k x).symm z`, `t = max (D.bound 1) 0 * ‖z‖ / √k < 1` and `0 ≤ κ`. Let `A`, `B` be
continuous linear maps on `T_y M` and `L`, `ℓ` continuous linear maps on `StdSpace ι` with
`‖A v‖ = ‖L (d v)‖` and `‖B v‖ = ‖ℓ (d v)‖` for every tangent vector `v`, where `d` is the
derivative of the chart at `y`. If `√((1 + t) / (1 - t)) * ‖L‖ ≤ κ * ‖ℓ‖`, then
`‖A‖ ≤ κ * ‖B‖`. -/
theorem opNorm_le_mul_opNorm_of_norm_apply_eq {F G F' G' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (ht : max (D.bound 1) 0 * ‖z‖ / √k < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    {A : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F}
    {B : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F'}
    {L : StdSpace ι →L[ℝ] G} {ℓ : StdSpace ι →L[ℝ] G'}
    (hA : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖)
    (hB : ∀ v, ‖B v‖ = ‖ℓ (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖)
    (h : √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) * ‖L‖ ≤
      κ * ‖ℓ‖) :
    ‖A‖ ≤ κ * ‖B‖ := by
  set t := max (D.bound 1) 0 * ‖z‖ / √k
  set c := √(2 * Real.pi * k)
  have h₁ := D.sqrt_one_sub_mul_opNorm_le_of_norm_apply_eq hg hk x hz hA
  have h₂ := D.sqrt_mul_opNorm_le_sqrt_one_add_mul_of_norm_apply_eq hg hk x hz hB
  have ht₀ : 0 ≤ t := by positivity
  have hm : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hp : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  rw [Real.sqrt_div' _ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hm] at h
  refine le_of_mul_le_mul_left (a := √(1 - t) * √(1 + t)) ?_ (by positivity)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h hc,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hκ hm.le)]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Comparing two operator norms strictly through the derivative of a chart.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k`,
`y = (D.chart k x).symm z` and `t = max (D.bound 1) 0 * ‖z‖ / √k < 1`. Let `A`, `B` be continuous
linear maps on `T_y M` and `L`, `ℓ` continuous linear maps on `StdSpace ι` with
`‖A v‖ = ‖L (d v)‖` and `‖B v‖ = ‖ℓ (d v)‖` for every tangent vector `v`, where `d` is the
derivative of the chart at `y`. If `√((1 + t) / (1 - t)) * ‖L‖ < ‖ℓ‖`, then `‖A‖ < ‖B‖`. -/
theorem opNorm_lt_opNorm_of_norm_apply_eq {F G F' G' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (ht : max (D.bound 1) 0 * ‖z‖ / √k < 1)
    {A : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F}
    {B : TangentSpace I ((D.chart k x).symm z) →L[ℝ] F'}
    {L : StdSpace ι →L[ℝ] G} {ℓ : StdSpace ι →L[ℝ] G'}
    (hA : ∀ v, ‖A v‖ = ‖L (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖)
    (hB : ∀ v, ‖B v‖ = ‖ℓ (mvfderiv I (D.chart k x) ((D.chart k x).symm z) v)‖)
    (h : √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) * ‖L‖ <
      ‖ℓ‖) :
    ‖A‖ < ‖B‖ := by
  set t := max (D.bound 1) 0 * ‖z‖ / √k
  set c := √(2 * Real.pi * k)
  have h₁ := D.sqrt_one_sub_mul_opNorm_le_of_norm_apply_eq hg hk x hz hA
  have h₂ := D.sqrt_mul_opNorm_le_sqrt_one_add_mul_of_norm_apply_eq hg hk x hz hB
  have ht₀ : 0 ≤ t := by positivity
  have hc : 0 < c := by
    have h0 : 0 < ρ₀ * √k := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hz)
    have hk0 : (0 : ℝ) < k := by
      by_contra hn
      rw [Real.sqrt_eq_zero'.2 (not_lt.1 hn), mul_zero] at h0
      exact lt_irrefl 0 h0
    positivity
  have hm : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hp : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  rw [Real.sqrt_div' _ (by linarith), div_mul_eq_mul_div, div_lt_iff₀ hm] at h
  refine lt_of_mul_lt_mul_left (a := √(1 - t) * √(1 + t)) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁ hp.le, mul_lt_mul_of_pos_left h hc,
    mul_le_mul_of_nonneg_left h₂ hm.le]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **`∂̄ < ∂` at a point of a chart, from the chart reading.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k`,
`y = (D.chart k x).symm z`, `J_z` the structure `J` pushed forward by the chart and
`t = max (D.bound 1) 0 * ‖z‖ / √k < 1`. For a function `f : M → ℂ` with reading
`φ = fun w ↦ f ((D.chart k x).symm w)`, if
`√((1 + t) / (1 - t)) * ‖flatDbarWith J_z φ z‖ < ‖flatDelWith J_z φ z‖`, then Tau Ceti's `∂̄` and
`∂` of `f` at `y` satisfy `‖J.dbarFunction f y‖ < ‖J.delFunction f y‖`. -/
theorem norm_dbarFunction_chart_symm_lt_norm_delFunction
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k))
    (ht : max (D.bound 1) 0 * ‖z‖ / √k < 1) {f : M → ℂ}
    (h : √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) *
        ‖flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (fun w ↦ f ((D.chart k x).symm w)) z‖ <
      ‖flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (fun w ↦ f ((D.chart k x).symm w)) z‖) :
    ‖J.dbarFunction f ((D.chart k x).symm z)‖ < ‖J.delFunction f ((D.chart k x).symm z)‖ := by
  have hzt := D.ball_subset_target hk x hz
  exact D.opNorm_lt_opNorm_of_norm_apply_eq hg hk x hz ht
    (fun v ↦ by rw [dbarFunction_symm_apply (D.chart k x) hzt f v])
    (fun v ↦ by rw [delFunction_symm_apply (D.chart k x) hzt f v]) h

/-- **`∂̄ s ≤ κ ∂ s` at a point of a chart, from the chart reading.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k` where the reading of
`s` is differentiable, `y = (D.chart k x).symm z`, `J_z` the structure `J` pushed forward by the
chart, `t = max (D.bound 1) 0 * ‖z‖ / √k < 1` and `0 ≤ κ`. If
`√((1 + t) / (1 - t)) * ‖D.dbarReading k x s z‖ ≤ κ * ‖ℓ‖` for the model `∂`
`ℓ = SymplecticGeometry.modelDelWith J_z (D.reading k x s) z`, the complex-linear part of
`D.connectionReading k x s z` for `J_z`, then the `(0,1)`- and `(1,0)`-parts of `D_k s` at `y`
satisfy `‖J.zeroOnePart (powerConnection α k s y)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s y)‖`.
-/
theorem norm_zeroOnePart_powerConnection_chart_symm_le_of_modelDelWith
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (ht : max (D.bound 1) 0 * ‖z‖ / √k < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) *
        ‖D.dbarReading k x s z‖ ≤
      κ * ‖modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.reading k x s) z‖) :
    ‖J.zeroOnePart (powerConnection α k s ((D.chart k x).symm z))‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))‖ :=
  D.opNorm_le_mul_opNorm_of_norm_apply_eq hg hk x hz ht hκ
    (D.norm_zeroOnePart_powerConnection_chart_symm_apply_eq hα hk hz hs)
    (D.norm_oneZeroPart_powerConnection_chart_symm_apply_eq hα hk hz hs) h

/-- **The rescaled `∂ s` at the centre of a chart, for the metric of `(σ, J)`.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`. For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if the reading of `s` in
the chart centred at `x` is differentiable at `0`, then `(2π k)^(-1/2)` times the operator norm
of the `(1,0)`-part `J.oneZeroPart` of `D_k s` at `x` is the operator norm of the model `∂`
`SymplecticGeometry.modelDel` of the reading at `0`: the derivative of the chart at its centre is
`√(2π k)` times an isometry. -/
theorem rpow_mul_norm_oneZeroPart_powerConnection_eq
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ =
      ‖modelDel (D.reading k x s) 0‖ :=
  D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0
    (D.norm_oneZeroPart_powerConnection_apply hα hρ₀ hk hk0 hs)

/-- **The `1`-jet norm bounds the rescaled `∂ s` at the centre of a chart.** Let the metric of
`M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. If the reading of `s` in the
chart centred at `x` is differentiable at `0`, then `(2π k)^(-1/2)` times the operator norm of
the `(1,0)`-part of `D_k s` at `x` is at most the `1`-jet norm `D.jetNorm k 1 s x`. -/
theorem rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ ≤
      D.jetNorm k 1 s x := by
  rw [D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs, jetNorm_def]
  exact norm_modelDel_le_jetNormAt le_rfl _

/-- **The rescaled `∂̄ s` at the centre of a chart, for the metric of `(σ, J)`.** Let the metric
of `M` be `g(u, w) = σ(u, J w)`. For `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, if the reading of `s` in
the chart centred at `x` is differentiable at `0`, then `(2π k)^(-1/2)` times the operator norm
of the `(0,1)`-part `J.zeroOnePart` of `D_k s` at `x` is the operator norm of the `∂̄` reading of
`s` at `0`. -/
theorem rpow_mul_norm_zeroOnePart_powerConnection_eq
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ =
      ‖D.dbarReading k x s 0‖ :=
  D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0
    (D.norm_zeroOnePart_powerConnection_apply hα hρ₀ hk hk0 hs)

/-- **The `1`-jet norm bounds the rescaled `∂̄ s` at the centre of a chart.** Let the metric of
`M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. If the reading of `s` in the
chart centred at `x` is differentiable at `0`, then `(2π k)^(-1/2)` times the operator norm of
the `(0,1)`-part of `D_k s` at `x` is at most the `1`-jet norm `D.jetNorm k 1 s x`. -/
theorem rpow_mul_norm_zeroOnePart_powerConnection_le_jetNorm
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      D.jetNorm k 1 s x := by
  rw [D.rpow_mul_norm_zeroOnePart_powerConnection_eq hg hα hρ₀ hk hk0 hs,
    D.dbarReading_zero_eq_modelDbar hk, jetNorm_def]
  exact norm_modelDbar_le_jetNormAt le_rfl _

/-- **Stability of the transversality quantity.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, let `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`, and let `s` and `t` be sections of
`PowerBundle P k` whose readings in the chart centred at `y` are differentiable at `0`. Then the
transversality quantity `SymplecticGeometry.transversalityQuantity J α k` at `y` changes by at
most the `1`-jet norm `D.jetNorm k 1 t y` when `t` is added to `s`. -/
theorem abs_transversalityQuantity_add_sub_le_jetNorm
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {y : M}
    {s t : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k y s) 0)
    (ht : DifferentiableAt ℝ (D.reading k y t) 0) :
    |transversalityQuantity J α k (s + t) y - transversalityQuantity J α k s y| ≤
      D.jetNorm k 1 t y := by
  have hst : DifferentiableAt ℝ (D.reading k y (s + t)) 0 := by
    rw [reading_add]
    exact hs.add ht
  rw [transversalityQuantity_def, transversalityQuantity_def,
    D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hst,
    D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs, reading_add,
    modelDel_add hs ht]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [Pi.add_apply]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact D.norm_le_jetNorm hk 1 t y
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left, ← D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 ht]
    exact D.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0 ht

end Riemannian

end RescaledUnitaryCharts

/-! ### Uniformly transverse sequences -/

section Transverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A sequence `s` of sections, `s k` of `PowerBundle P k`, is **uniformly transverse** with
constant `η` for the almost complex structure `J` and the connection form `α` when, for `k` large
and every point `x`, `η` is at most the transversality quantity
`SymplecticGeometry.transversalityQuantity J α k (s k) x`, that is,
`η ≤ max ‖s k x‖ ((2π k)^(-1/2) ‖∂ (s k) x‖)` with `∂ (s k) x` the `(1,0)`-part of
`powerConnection α k (s k) x`. -/
def IsUniformlyTransverse (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (η : ℝ)
    (s : ∀ k : ℕ, Π y, PowerBundle P k y) : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ transversalityQuantity J α k (s k) x

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

theorem isUniformlyTransverse_def {η : ℝ} {s : ∀ k : ℕ, Π y, PowerBundle P k y} :
    IsUniformlyTransverse J α η s ↔
      ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ transversalityQuantity J α k (s k) x :=
  Iff.rfl

/-- A sequence whose norm is at least `η` everywhere, for `k` large, is uniformly transverse with
constant `η`. -/
theorem IsUniformlyTransverse.of_le_norm {η : ℝ} {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ ‖s k x‖) : IsUniformlyTransverse J α η s :=
  hs.mono fun k hk x ↦ (hk x).trans (norm_le_transversalityQuantity k (s k) x)

/-- If `s` is uniformly transverse with constant `η`, then for `k` large, at every point `x`
where the `(1,0)`-part of `powerConnection α k (s k) x` vanishes, `η ≤ ‖s k x‖`. -/
theorem IsUniformlyTransverse.eventually_le_norm_of_oneZeroPart_eq_zero {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      J.oneZeroPart (powerConnection α k (s k) x) = 0 → η ≤ ‖s k x‖ := by
  filter_upwards [isUniformlyTransverse_def.1 ht] with k hk x h0
  exact (hk x).trans_eq (transversalityQuantity_of_oneZeroPart_eq_zero h0)

/-- Uniform transversality depends only on the sections for `k` large: a sequence that agrees
with a uniformly transverse one for all large `k` is uniformly transverse with the same
constant. -/
theorem IsUniformlyTransverse.congr {η : ℝ} {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : IsUniformlyTransverse J α η s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    IsUniformlyTransverse J α η t := by
  rw [isUniformlyTransverse_def] at hs ⊢
  exact (hs.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk

/-- Uniform transversality with a constant `η` gives it with every smaller constant. -/
theorem IsUniformlyTransverse.mono {η η' : ℝ} {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : IsUniformlyTransverse J α η s) (hη : η' ≤ η) : IsUniformlyTransverse J α η' s :=
  Filter.Eventually.mono hs fun _ hk x ↦ hη.trans (hk x)

/-- **Adding a small section keeps uniform transversality.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `α` a connection form and `D` rescaled unitary charts of radius `ρ₀ > 0`.
If `s` is uniformly transverse with constant `η`, and, for `k` large and every `x`, the readings
of `s k` and `t k` in the chart centred at `x` are differentiable at `0` and the `1`-jet norm
`D.jetNorm k 1 (t k) x` is at most `ε`, then `s + t` is uniformly transverse with constant
`η - ε`. -/
theorem IsUniformlyTransverse.add_of_jetNorm_le {σ : SmoothTwoForm I M} {ι : Type*} [Fintype ι]
    {k₀ : ℕ} {ρ₀ : ℝ} (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η ε : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : IsUniformlyTransverse J α η s)
    (hsd : ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (s k)) 0)
    (htd : ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (t k)) 0)
    (hε : ∀ᶠ k in Filter.atTop, ∀ x : M, D.jetNorm k 1 (t k) x ≤ ε) :
    IsUniformlyTransverse J α (η - ε) (s + t) := by
  filter_upwards [hs, hsd, htd, hε, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k hk hsk htk hεk hk₀ hk0 x
  have h := D.abs_transversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk₀ hk0 (hsk x) (htk x)
  rw [Pi.add_apply]
  linarith [(abs_le.1 h).1, hk x, hεk x]

/-- **Subtracting a small section keeps uniform transversality.** Under the hypotheses of
`SymplecticGeometry.IsUniformlyTransverse.add_of_jetNorm_le`, `s - t` is uniformly transverse
with constant `η - ε`. -/
theorem IsUniformlyTransverse.sub_of_jetNorm_le {σ : SmoothTwoForm I M} {ι : Type*} [Fintype ι]
    {k₀ : ℕ} {ρ₀ : ℝ} (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η ε : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : IsUniformlyTransverse J α η s)
    (hsd : ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (s k)) 0)
    (htd : ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (t k)) 0)
    (hε : ∀ᶠ k in Filter.atTop, ∀ x : M, D.jetNorm k 1 (t k) x ≤ ε) :
    IsUniformlyTransverse J α (η - ε) (s - t) := by
  rw [sub_eq_add_neg s t]
  refine hs.add_of_jetNorm_le D hg hα hρ₀ hsd (htd.mono fun k hk x ↦ ?_) (hε.mono fun k hk x ↦ ?_)
  · rw [Pi.neg_apply, D.reading_neg]
    exact (hk x).neg
  · rw [Pi.neg_apply, D.jetNorm_neg]
    exact hk x

end Transverse

end SymplecticGeometry

end
