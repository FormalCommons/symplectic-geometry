/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
public import SymplecticGeometry.Analysis.Normed.Operator.RightInverse
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CoordRatio
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.ComplexBasis

/-!
# The quotient of the two components of a pair, and its derivative

A pair `s = (s⁰, s¹)` of sections of the same line bundle `PowerBundle P k` has a quotient
`s¹ / s⁰`, which is a complex function on the base: where `s⁰ y ≠ 0`, it is the scalar `c` with
`c • s⁰ y = s¹ y`, since the fibre is a complex line. Here a pair is a section `s` with fibres
`PowerBundle P k y × PowerBundle P k y`, as in `Lefschetz/Transversality/Pair/Basic.lean`.

The **pencil quotient** `SymplecticGeometry.pencilQuotient k s : M → ℂ` is
`y ↦ ⟪(s y).1, (s y).2⟫ / ‖(s y).1‖ ^ 2`, which is `0` where `(s y).1 = 0`. It needs no
connection and no frame. In the affine chart of `ℂP¹` where the first coordinate is nonzero,
the map `y ↦ [s⁰ y : s¹ y]` of Donaldson's pencil is this quotient.

## Main results

* `SymplecticGeometry.pencilQuotient_smul_fst`: where `(s y).1 ≠ 0`,
  `pencilQuotient k s y • (s y).1 = (s y).2`.
* `SymplecticGeometry.pencilQuotient_swap`: the quotient of the swapped pair is the inverse of
  the quotient.
* `SymplecticGeometry.norm_pencilQuotient`: the norm of the quotient is `‖(s y).2‖ / ‖(s y).1‖`;
  `SymplecticGeometry.norm_pencilQuotient_le` bounds it by `c` where `(s y).1 ≠ 0` and
  `‖(s y).2‖ ≤ c * ‖(s y).1‖`.
* `SymplecticGeometry.pencilQuotient_eventuallyEq`: pairs that agree eventually along a filter
  have pencil quotients that do.
* `SymplecticGeometry.mdifferentiableAt_pencilQuotient`: the quotient is differentiable at a
  point where both components are, as maps into the total space, and the first is nonzero, by
  `Bundle.Trivialization.mdifferentiableAt_of_eventually_eq_smul`.

The first three follow from the facts on inner product spaces of dimension one
`inner_div_norm_sq_smul_of_finrank_eq_one`, `inner_div_norm_sq_eq_inv_of_finrank_eq_one` and
`norm_inner_div_norm_sq_of_finrank_eq_one` (`Analysis/InnerProductSpace/Basic.lean`), applied
to the fibres, which are complex lines (`SymplecticGeometry.PowerBundle.finrank_eq_one`). The
last needs no chart: in the trivialization of `PowerBundle P k` at the point, which is complex
linear on the fibres, the quotient is the quotient of the coordinates of the two components, so
it follows from `Bundle.Trivialization.mdifferentiableAt_of_eventually_eq_smul`
(`Geometry/Manifold/VectorBundle/CoordRatio.lean`) with the functional `PowerModel.toComplex`
and `SymplecticGeometry.pencilQuotient_smul_fst`.

## The reading in a chart

For rescaled unitary charts `D` (`SymplecticGeometry.RescaledUnitaryCharts`), the reading
`D.quotientReading k x s : StdSpace ι → ℂ` of the pair in the chart `D.chart k x` is the quotient
of the readings `D.reading k x` of its components. Both components are read in the same unitary
frame, which therefore cancels:
`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_eq_pencilQuotient` identifies the
reading at `z` with the pencil quotient at `(D.chart k x).symm z`, for every `z`. Since the
reading is complex linear,
`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_snd` computes the effect of
subtracting a section `t` from the second component.
Pairs with the same germ at `(D.chart k x).symm z` have readings with the same germ at `z`
(`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_eventuallyEq`).
By `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_quotientReading`, the reading is as
smooth as the readings of the components where that of the first is nonzero, and by
`SymplecticGeometry.RescaledUnitaryCharts.differentiableAt_quotientReading` it is differentiable
where they are. Its `r`-jet is bounded, uniformly in `k`, the centre and the pair, where the
readings of the components have `r`-jets bounded by `B` and that of the first has norm at least
`c > 0` (`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_quotientReading_le`, from
`SymplecticGeometry.exists_jetNormAt_div_le`). The pencil quotient is then differentiable at the
corresponding point of `M`
(`SymplecticGeometry.RescaledUnitaryCharts.mdifferentiableAt_pencilQuotient_chart_symm`, by Tau
Ceti's `IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff`).
Near a point where the readings of the components are differentiable and that of the first is
nonzero, `SymplecticGeometry.RescaledUnitaryCharts.flatDbarWith_quotientReading_eventuallyEq` writes
the `∂̄` of the reading of the quotient through the `∂̄` readings of the components, by the
Leibniz rule `SymplecticGeometry.RescaledUnitaryCharts.dbarReading_fun_smul_eventuallyEq` for
`s¹ = q • s⁰`.

## The reading of `∂` of the quotient

`D.quotientDelReading k x s : StdSpace ι → EuclideanSpace ℂ ι` reads the `(1,0)`-part of the
derivative of the quotient: at `z`, it is the vector of values of the flat `∂`
`SymplecticGeometry.flatDelWith` of `D.quotientReading k x s` at `z`, the complex-linear part of
its derivative for the structure `J` pushed forward by the chart and multiplication by `i` on
`ℂ`, on the real images `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of
the complex basis vectors (`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_apply`
gives the coordinates by Tau Ceti's `TauCeti.complexLinearPart`). On a boundaryless manifold
it loses one order of smoothness: where the readings of both components are `C^(n + 1)` and
that of the first is nonzero, it is `C^n`
(`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_quotientDelReading`), since the pushed-forward
structure is smooth on the target of the chart (`SymplecticGeometry.contDiffAt_flatDelWith`).

## Zeros

The complex-linear part above is the flat `∂` of the reading of the quotient, and for any
function on `M`, Tau Ceti's `∂`, `TauCeti.SmoothAlmostComplexStructure.delFunction`, vanishes at
`(D.chart k x).symm z` exactly when the flat `∂` of its reading vanishes at `z`
(`SymplecticGeometry.delFunction_symm_eq_zero_iff`, since the derivative of the chart is
surjective). Where the pushed-forward structure is within distance `1` of `J₀`, which holds for
`k` large and `‖z‖ ≤ 2`, the vectors `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`
span for it, by `stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff`,
so the reading of `∂` vanishes at `z` exactly when `∂` of the pencil quotient vanishes at
`(D.chart k x).symm z`
(`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_eq_zero_iff`). The same argument for
the `(1,0)`-part of the derivative of a section is
`SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_eq_zero_iff`;
both go through `ContinuousLinearMap.eq_zero_iff_of_apply_eq_zero_iff_of_surjective`. At the
centre `0` the pushed-forward structure is `J₀` and the inverse chart sends `0` to `x`, so the
reading of `∂` vanishes at `0` exactly when `∂` of the pencil quotient vanishes at `x`
(`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_zero_eq_zero_iff`).

## At the centre of the chart

Since the reading of the quotient is the pencil quotient composed with the inverse chart, its
derivative at a point of the target of the chart is that of the pencil quotient composed with
that of the inverse chart (`SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading`).
At the centre `0`, the pushed-forward structure is `J₀`, so the coordinates of the reading of `∂`
are the values of the flat `∂` `SymplecticGeometry.flatDel` of the reading of the quotient
(`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_zero_apply`); since the vectors
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` are the images of the complex
standard basis, the norm of the reading is the operator norm of that flat `∂`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_quotientDelReading_zero_eq_norm_flatDel`, from
`EuclideanSpace.norm_toLp_apply_single` and the Wirtinger derivatives of `FlatDbar.lean`). For the
metric `σ(·, J ·)` the derivative of the chart at its centre is `√(2π k)` times an isometry, so
this norm is `(2π k)^(-1/2)` times the operator norm of `∂` of the pencil quotient at `x`,
`TauCeti.SmoothAlmostComplexStructure.delFunction`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_quotientDelReading_zero`, from
`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDel_comp_chart_symm_zero`, the same statement
for the reading of any function).

## Uniform transversality of `∂` of the quotient

`D.quotientDelTransversalityQuantity k s x` is the larger of `‖u 0‖`, for the reading
`u = D.quotientDelReading k x s`, and the reciprocal of the least norm of a right inverse of the
complex-linear part of `fderiv ℝ u 0`, for `J₀` on the source and multiplication by `i` on the
target: `ContinuousLinearMap.maxNormInvRightInverseNorm` of the two, as
`SymplecticGeometry.RescaledUnitaryCharts.delTransversalityQuantity` is for sections with the
whole derivative. Its lower bounds are characterized in the same way, by
`ContinuousLinearMap.le_maxNormInvRightInverseNorm_iff`
(`SymplecticGeometry.RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_iff`); the
forward direction needs no nonempty `ι`
(`mul_norm_le_norm_complexLinearPart_of_le_quotientDelTransversalityQuantity`).
`D.IsUniformlyTransverseQuotientDel ε η s` asks, for `k` large, that the quantity be at least
`η` at every point where `ε ≤ ‖s k y‖`, for the pair where its first component carries at least
half of the norm, and for the swapped pair where the second does. It is monotone in `ε` and `η`
(`SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel.mono`) and symmetric
in the two components
(`SymplecticGeometry.RescaledUnitaryCharts.isUniformlyTransverseQuotientDel_swap`).

## Jets

The reading of `∂` is a fixed continuous linear map, the coordinates on the vectors `eᵢ`, applied
to the flat `∂` of the reading of the quotient for the pushed-forward structure `J_w`. So, by
`SymplecticGeometry.jetNormAt_flatDelWith_le`, its `2`-jet is bounded by the `3`-jet of the
quotient and the `2`-jet of `J_w`. The first is bounded, where the readings of both components
have `3`-jet at most `B` and that of the first has norm at least `c > 0`, by the uniform bound on
the jets of the quotient reading
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_quotientReading_le`; the
second is bounded on the ball of radius `ρ₀ * √k`, uniformly in `k ≥ k₀`, by
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_le`. This gives
`SymplecticGeometry.RescaledUnitaryCharts.exists_forall_jetNormAt_quotientDelReading_le`. The
argument is modelled on the proof of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_delReading_le` for the reading of `∂`
of a section.
## Stability under `C²` perturbations

The transversality quantity of `∂` of the quotient involves the derivative of the reading of `∂`,
so second derivatives of the readings of the pair. Adding a pair `t` to `s` changes the reading of
the quotient by `(r₂ + t₂) / (r₁ + t₁) - r₂ / r₁`, whose `2`-jet at `0` is linear in the `2`-jets
of the readings `tᵢ` of `t` where the reading `r₁` of the first component of `s` is bounded below
(`SymplecticGeometry.exists_jetNormAt_add_div_add_sub_div_le`). Since the flat `∂` loses one order
(`SymplecticGeometry.jetNormAt_flatDelWith_le`), the complex-linear part does not increase norms
(`TauCeti.norm_complexLinearPartContinuousLinearMap_le`), and
`ContinuousLinearMap.maxNormInvRightInverseNorm` moves by at most the size of the change of its
arguments (`ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le`), the quantity changes
by at most a constant times the `2`-jet norms of the components of `t`
(`RescaledUnitaryCharts.exists_abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm`).
The argument follows the proof of
`RescaledUnitaryCharts.abs_pairTransversalityQuantity_add_sub_le_jetNorm`.

Where `(s y).1` is small this bound fails, so the cut-off quantity
`D.quotientDelCutQuantity ε k s y` is the smaller of `ε / 16` and the largest of the
transversality quantity, `ε - ‖s y‖` and `‖s y‖ - 3 * ‖(s y).1‖`. It is `ε / 16` where
`4 * ‖(s y).1‖ ≤ ε` (`RescaledUnitaryCharts.quotientDelCutQuantity_eq_of_four_mul_norm_fst_le`),
so it moves by at most a constant times the `2`-jet norms of `t` at every point; for large `t`
this holds since the cut-off quantity lies in `[0, ε / 16]`
(`RescaledUnitaryCharts.exists_abs_quotientDelCutQuantity_add_sub_le_jetNorm`). Where
`ε ≤ ‖s y‖ ≤ 3 * ‖(s y).1‖`, a lower bound of the cut-off quantity is one of the transversality
quantity
(`RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity`).
If `‖s x‖ < 3 * ε / 4` or `‖(s x).1‖ < ‖s x‖ / 5`, and the readings of the components in the
chart at `x` have `1`-jet norms at most `B` on the ball of radius `11 / 10`, the mean value
inequality keeps one of the first two terms at least `ε / 16` on a ball of radius depending only
on `ε` and `B`, so the cut-off quantity is `ε / 16` there
(`RescaledUnitaryCharts.exists_forall_quotientDelCutQuantity_eq_of_norm_lt`).

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)] [FiberBundle Circle P]
  [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]

/-- The **pencil quotient** of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`: the
complex function `y ↦ ⟪s⁰ y, s¹ y⟫ / ‖s⁰ y‖ ^ 2`, which is the quotient `s¹ y / s⁰ y` where
`s⁰ y ≠ 0` and `0` where `s⁰ y = 0`. -/
noncomputable def pencilQuotient (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    M → ℂ :=
  fun y ↦ inner ℂ (s y).1 (s y).2 / (‖(s y).1‖ ^ 2 : ℂ)

theorem pencilQuotient_def (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    pencilQuotient k s = fun y ↦ inner ℂ (s y).1 (s y).2 / (‖(s y).1‖ ^ 2 : ℂ) :=
  (rfl)

variable {k : ℤ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}

/-- The pencil quotient vanishes where the first component of the pair does. -/
theorem pencilQuotient_eq_zero_of_fst_eq_zero (h : (s y).1 = 0) : pencilQuotient k s y = 0 := by
  simp [pencilQuotient_def, h]

/-- Where the first component of the pair is nonzero, the pencil quotient is the scalar that
carries it to the second component. -/
theorem pencilQuotient_smul_fst (h : (s y).1 ≠ 0) : pencilQuotient k s y • (s y).1 = (s y).2 :=
  inner_div_norm_sq_smul_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) h _

/-- The pencil quotient is nonzero where both components of the pair are nonzero. -/
theorem pencilQuotient_ne_zero (h₀ : (s y).1 ≠ 0) (h₁ : (s y).2 ≠ 0) :
    pencilQuotient k s y ≠ 0 := fun h ↦ h₁ (by
  rw [← pencilQuotient_smul_fst h₀, h, zero_smul])

/-- The pencil quotient of the swapped pair `(s¹, s⁰)` is the inverse of that of `(s⁰, s¹)`.
Where either component vanishes, both are `0`. -/
@[simp]
theorem pencilQuotient_swap (y : M) :
    pencilQuotient k (fun y ↦ (s y).swap) y = (pencilQuotient k s y)⁻¹ :=
  inner_div_norm_sq_eq_inv_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) _ _

/-- The norm of the pencil quotient is the quotient `‖s¹ y‖ / ‖s⁰ y‖` of the norms of the
components (both are `0` where `s⁰ y = 0`). -/
@[simp]
theorem norm_pencilQuotient (y : M) : ‖pencilQuotient k s y‖ = ‖(s y).2‖ / ‖(s y).1‖ :=
  norm_inner_div_norm_sq_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) _ _

/-- Where the first component of the pair is nonzero and `‖(s y).2‖ ≤ c * ‖(s y).1‖`, the
pencil quotient has norm at most `c`. -/
theorem norm_pencilQuotient_le {c : ℝ} (h : ‖(s y).2‖ ≤ c * ‖(s y).1‖) (hne : (s y).1 ≠ 0) :
    ‖pencilQuotient k s y‖ ≤ c := by
  rwa [norm_pencilQuotient, div_le_iff₀ (norm_pos_iff.2 hne)]

/-- Pairs that agree eventually along a filter have pencil quotients that agree eventually along
it; in particular, the germ of the pencil quotient at `y` depends only on that of the pair. -/
theorem pencilQuotient_eventuallyEq {l : Filter M}
    {t : Π y, PowerBundle P k y × PowerBundle P k y} (h : ∀ᶠ y in l, s y = t y) :
    pencilQuotient k s =ᶠ[l] pencilQuotient k t :=
  h.mono fun y hy ↦ by simp only [pencilQuotient_def, hy]

section Differentiable

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [ContMDiffFiberBundle 1 Circle P I (𝓡 1)]

/-- **The pencil quotient is differentiable where the first component does not vanish.** If both
components of the pair `s` are differentiable at `y`, as maps into the total space of
`PowerBundle P k`, and `(s y).1 ≠ 0`, then the pencil quotient is differentiable at `y`: in the
trivialization at `y` it is the quotient of the coordinates of the two components. -/
theorem mdifferentiableAt_pencilQuotient
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hne : (s y).1 ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k s) y := by
  set e := trivializationAt (PowerModel k) (PowerBundle P k) y
  have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ y
  refine e.mdifferentiableAt_of_eventually_eq_smul hy hd₀ hd₁
    ((PowerModel.toComplex (k := k)).toContinuousLinearEquiv : PowerModel k →L[ℂ] ℂ) ?_
    (.of_forall fun y' h ↦ (pencilQuotient_smul_fst h).symm)
  simpa using (e.snd_apply_ne_zero_iff ℂ (v := ⟨y, (s y).1⟩) hy).2 hne

end Differentiable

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

/-- The **reading of the pencil quotient** of a pair `s = (s⁰, s¹)` of sections of
`PowerBundle P k` in the chart `D.chart k x`: the function `z ↦ f₁ z / f₀ z` on `StdSpace ι`,
where `fᵢ` is the reading `D.reading k x` of `sⁱ`. It is `0` where `f₀ z = 0`. -/
noncomputable def quotientReading (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : StdSpace ι → ℂ :=
  fun z ↦ D.reading k x (fun y ↦ (s y).2) z / D.reading k x (fun y ↦ (s y).1) z

theorem quotientReading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (z : StdSpace ι) :
    D.quotientReading k x s z =
      D.reading k x (fun y ↦ (s y).2) z / D.reading k x (fun y ↦ (s y).1) z :=
  (rfl)

/-- The reading of the pencil quotient is the pencil quotient read in the chart: at `z`, it is
`pencilQuotient k s` at the point `(D.chart k x).symm z`, since both components are read in the
same unitary frame. -/
theorem quotientReading_eq_pencilQuotient (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) :
    D.quotientReading k x s z = pencilQuotient k s ((D.chart k x).symm z) := by
  rw [quotientReading_def, pencilQuotient_def, ← RCLike.inner_div_norm_sq, inner_reading,
    norm_reading, RCLike.ofReal_eq_complex_ofReal]

/-- For `z` in the target of the chart, pairs with the same germ at `(D.chart k x).symm z` have
readings of their pencil quotients with the same germ at `z`. -/
theorem quotientReading_eventuallyEq {k : ℕ} {x : M}
    {s t : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target) (h : ∀ᶠ y in 𝓝 ((D.chart k x).symm z), s y = t y) :
    D.quotientReading k x s =ᶠ[𝓝 z] D.quotientReading k x t := by
  filter_upwards [D.reading_eventuallyEq hz (h.mono fun y hy ↦ congrArg Prod.fst hy),
    D.reading_eventuallyEq hz (h.mono fun y hy ↦ congrArg Prod.snd hy)] with w h₀ h₁
  rw [quotientReading_def, quotientReading_def, h₀, h₁]

/-- Subtracting a section `t` from the second component of the pair subtracts the reading of `t`
divided by that of the first component from the reading of the pencil quotient. -/
theorem quotientReading_sub_snd (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (t : Π y, PowerBundle P k y)
    (z : StdSpace ι) :
    D.quotientReading k x (fun y ↦ ((s y).1, (s y).2 - t y)) z =
      D.quotientReading k x s z - D.reading k x t z / D.reading k x (fun y ↦ (s y).1) z := by
  simp only [quotientReading_def]
  rw [← Pi.sub_def, reading_sub, Pi.sub_apply, sub_div]

/-- At a point where the readings of both components of the pair are `C^n` and the reading of
the first is nonzero, the reading of the pencil quotient is `C^n`. -/
theorem contDiffAt_quotientReading {n : WithTop ℕ∞} {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (h₀ : ContDiffAt ℝ n (D.reading k x (fun y ↦ (s y).1)) z)
    (h₁ : ContDiffAt ℝ n (D.reading k x (fun y ↦ (s y).2)) z)
    (hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    ContDiffAt ℝ n (D.quotientReading k x s) z :=
  (h₁.mul (h₀.inv hne)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
    (D.quotientReading_def k x s w).trans (div_eq_mul_inv _ _))

/-- At a point where the readings of both components of the pair are differentiable and the
reading of the first is nonzero, the reading of the pencil quotient is differentiable. -/
theorem differentiableAt_quotientReading {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (h₀ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).1)) z)
    (h₁ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).2)) z)
    (hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    DifferentiableAt ℝ (D.quotientReading k x s) z :=
  (h₁.mul (h₀.inv hne)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
    (D.quotientReading_def k x s w).trans (div_eq_mul_inv _ _))

/-- **The jets of the reading of the pencil quotient.** For an order `r`, `c > 0` and `B`, there
is `Q ≥ 0`, independent of `k`, of the centre `x`, of the pair `s` and of the point `z`, such that
the `r`-jet norm of `D.quotientReading k x s` at `z` is at most `Q` wherever the readings of both
components are `C^r` at `z` with `r`-jet norms at most `B` there, and that of the first has norm
at least `c` at `z`. -/
theorem exists_jetNormAt_quotientReading_le (r : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {k : ℕ} {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
      {z : StdSpace ι},
      ContDiffAt ℝ r (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ r (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ r (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ r (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ →
      jetNormAt ℝ r (D.quotientReading k x s) z ≤ Q := by
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) r hc B
  refine ⟨max Q 0, le_max_right _ _, fun {k x s z} h₀ h₁ hB₀ hB₁ hc₀ ↦ ?_⟩
  rw [funext (D.quotientReading_def k x s)]
  exact (hQ h₁ h₀ hB₁ hB₀ hc₀).trans (le_max_left _ _)

/-- **`∂̄` of the reading of the pencil quotient.** Near a point `z₀` where the readings `f⁰`,
`f¹` of the components are differentiable nearby and `f⁰ z₀ ≠ 0`, the `∂̄` on the chart of the
reading `q` of the pencil quotient is `(f⁰)⁻¹ • (∂̄f¹ - q • ∂̄f⁰)`, where `∂̄fⁱ` are the `∂̄`
readings of the components: the connection terms of the two components cancel. -/
theorem flatDbarWith_quotientReading_eventuallyEq {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z₀ : StdSpace ι}
    (h₀ : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).1)) z)
    (h₁ : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).2)) z)
    (hne : D.reading k x (fun y ↦ (s y).1) z₀ ≠ 0) :
    flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.quotientReading k x s) =ᶠ[𝓝 z₀] fun z ↦
      (D.reading k x (fun y ↦ (s y).1) z)⁻¹ • (D.dbarReading k x (fun y ↦ (s y).2) z -
        D.quotientReading k x s z • D.dbarReading k x (fun y ↦ (s y).1) z) := by
  have hc := h₀.self_of_nhds.continuousAt.eventually_ne hne
  have hgq : (fun w ↦ pencilQuotient k s ((D.chart k x).symm w)) = D.quotientReading k x s :=
    funext fun w ↦ (D.quotientReading_eq_pencilQuotient k x s w).symm
  -- Near `z₀`, the reading of `q • s⁰` is that of `s¹`.
  have hev : D.reading k x (fun y ↦ pencilQuotient k s y • (s y).1) =ᶠ[𝓝 z₀]
      D.reading k x (fun y ↦ (s y).2) := by
    filter_upwards [hc] with w hw
    rw [reading_fun_smul]
    dsimp only
    rw [← D.quotientReading_eq_pencilQuotient, D.quotientReading_def, smul_eq_mul,
      div_mul_cancel₀ _ hw]
  have hL := D.dbarReading_fun_smul_eventuallyEq (g := pencilQuotient k s) (s := fun y ↦ (s y).1)
    (by
      rw [hgq]
      filter_upwards [h₀, h₁, hc] with z hz₀ hz₁ hz
      exact D.differentiableAt_quotientReading hz₀ hz₁ hz)
    h₀
  filter_upwards [hL, D.dbarReading_eventuallyEq hev, hc] with z hz₁ hz₂ hz
  rw [hgq, ← D.quotientReading_eq_pencilQuotient] at hz₁
  rw [← hz₂, hz₁, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul]

/-- The **reading of `∂` of the pencil quotient** in the chart `D.chart k x`: the vector of
`EuclideanSpace ℂ ι` whose coordinates at `z` are the values of the flat `∂`
`SymplecticGeometry.flatDelWith` of `D.quotientReading k x s` at `z`, for the structure `J`
pushed forward by the chart, that is of the complex-linear part of
`fderiv ℝ (D.quotientReading k x s) z` for that structure at `z` and multiplication by `i` on
`ℂ`, on the images `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex
basis vectors. -/
noncomputable def quotientDelReading [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : StdSpace ι → EuclideanSpace ℂ ι :=
  stdFrameCoords ι ℂ ∘
    flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.quotientReading k x s)

/-- The reading of `∂` of the pencil quotient is the flat `∂` `SymplecticGeometry.flatDelWith` of
`D.quotientReading k x s`, for the structure `J` pushed forward by the chart, followed by the
coordinates `SymplecticGeometry.stdFrameCoords` on the vectors
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem quotientDelReading_def [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    D.quotientDelReading k x s = stdFrameCoords ι ℂ ∘
      flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.quotientReading k x s) :=
  (rfl)

/-- At a point `z` where the flat `∂` of `D.quotientReading k x s`, for the structure `J` pushed
forward by the chart, is differentiable, the reading of `∂` of the pencil quotient has derivative
the coordinates `SymplecticGeometry.stdFrameCoords` of the derivative of that flat `∂`. -/
theorem hasFDerivAt_quotientDelReading [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (h : DifferentiableAt ℝ (flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
      (D.quotientReading k x s)) z) :
    HasFDerivAt (D.quotientDelReading k x s)
      (stdFrameCoords ι ℂ ∘L fderiv ℝ (flatDelWith
        (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.quotientReading k x s)) z)
      z := by
  rw [quotientDelReading_def]
  exact (stdFrameCoords ι ℂ).hasFDerivAt.comp z h.hasFDerivAt

/-- The `i`-th coordinate of the reading of `∂` of the pencil quotient at `z` is the value of Tau
Ceti's complex-linear part `TauCeti.complexLinearPart` of `fderiv ℝ (D.quotientReading k x s) z`,
for the structure `J` pushed forward by the chart at `z` and multiplication by `i` on `ℂ`, at
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem quotientDelReading_apply [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) (i : ι) :
    D.quotientDelReading k x s z i =
      complexLinearPart
        (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z : StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (fderiv ℝ (D.quotientReading k x s) z : StdSpace ι →ₗ[ℝ] ℂ)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [quotientDelReading_def, Function.comp_apply, stdFrameCoords_apply_apply, flatDelWith_def,
    complexLinearPartContinuousLinearMap_smulIEquiv_apply_apply]

/-- On a boundaryless manifold, at a point `z` of the target of the chart where the readings of
both components of the pair are `C^(n + 1)` and the reading of the first is nonzero, the reading
of `∂` of the pencil quotient is `C^n`. -/
theorem contDiffAt_quotientDelReading [I.Boundaryless] [DecidableEq ι] {n : ℕ∞} {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target)
    (h₀ : ContDiffAt ℝ (n + 1) (D.reading k x (fun y ↦ (s y).1)) z)
    (h₁ : ContDiffAt ℝ (n + 1) (D.reading k x (fun y ↦ (s y).2)) z)
    (hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    ContDiffAt ℝ n (D.quotientDelReading k x s) z := by
  have hq : ContDiffAt ℝ (n + 1) (D.quotientReading k x s) z :=
    D.contDiffAt_quotientReading h₀ h₁ hne
  have hJ : ContDiffAt ℝ n (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) z :=
    (J.contDiffAt_chartPushforward (D.chart k x) hz).of_le (by exact_mod_cast le_top)
  have hℓ := contDiffAt_flatDelWith hJ hq
  rw [quotientDelReading_def]
  exact (stdFrameCoords ι ℂ).contDiff.contDiffAt.comp z hℓ

/-- At a point `z` of the target of the chart `D.chart k x` where the reading of the pencil
quotient is differentiable, the pencil quotient is differentiable at `(D.chart k x).symm z`. -/
theorem mdifferentiableAt_pencilQuotient_chart_symm {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target) (hf : DifferentiableAt ℝ (D.quotientReading k x s) z) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k s) ((D.chart k x).symm z) := by
  rw [funext (D.quotientReading_eq_pencilQuotient k x s)] at hf
  exact (((D.chart k x).symm.isLocalDiffeomorphAt _ _ _ hz).mdifferentiableAt_comp_iff
    (by simp)).1 hf.mdifferentiableAt

/-- **The chain rule in the chart.** At a point `z` of the target of the chart `D.chart k x`, the
derivative of the reading of the pencil quotient is the derivative of the pencil quotient at
`(D.chart k x).symm z` composed with that of the inverse chart at `z`. Where the pencil quotient
is not differentiable, both sides are zero. -/
theorem fderiv_quotientReading {k : ℕ} {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ (D.chart k x).target) :
    fderiv ℝ (D.quotientReading k x s) z =
      (mfderiv I 𝓘(ℝ, ℂ) (pencilQuotient k s) ((D.chart k x).symm z)).comp
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z) := by
  rw [show D.quotientReading k x s = pencilQuotient k s ∘ (D.chart k x).symm from
    funext (D.quotientReading_eq_pencilQuotient k x s)]
  exact (D.chart k x).fderiv_comp_symm (by simp) _ hz

/-- **The reading of `∂` of the pencil quotient vanishes exactly where `∂` of the quotient
does.** At a point `z` of the target of the chart `D.chart k x` where the structure `J_z` pushed
forward by the chart is within distance `1` of `J₀` in operator norm, the reading of `∂` of the
pencil quotient at `z` is zero if and only if `∂` of the pencil quotient,
`J.delFunction (pencilQuotient k s)`, vanishes at `(D.chart k x).symm z`. For `k` large and
`‖z‖ ≤ 2`, `z` lies in the target and `J_z` is that close to `J₀`, by
`SymplecticGeometry.RescaledUnitaryCharts.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one`
and `SymplecticGeometry.RescaledUnitaryCharts.ball_subset_target`. -/
theorem quotientDelReading_eq_zero_iff [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target)
    (hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ < 1) :
    D.quotientDelReading k x s z = 0 ↔
      J.delFunction (pencilQuotient k s) ((D.chart k x).symm z) = 0 := by
  -- The reading of `∂` vanishes exactly when the complex-linear part of the derivative does,
  -- since `J_z` squares to `-1` and is close to `J₀`; that part is the flat `∂` of the reading.
  rw [quotientDelReading_def, Function.comp_apply, flatDelWith_def,
    stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff
      (J.chartPushforward_mul_self _ hz) hJ, delFunction_symm_eq_zero_iff (D.chart k x) hz,
    flatDelWith_def, funext (D.quotientReading_eq_pencilQuotient k x s)]

/-- **The reading of `∂` of the pencil quotient vanishes at the centre exactly where `∂` of the
quotient vanishes at `x`.** For `k₀ ≤ k`, the reading of `∂` of the pencil quotient in the chart
centred at `x` is zero at `0` if and only if `J.delFunction (pencilQuotient k s)` vanishes at
`x`. -/
theorem quotientDelReading_zero_eq_zero_iff [DecidableEq ι] {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} :
    D.quotientDelReading k x s 0 = 0 ↔ J.delFunction (pencilQuotient k s) x = 0 := by
  rw [D.quotientDelReading_eq_zero_iff (D.zero_mem_chart_target hk x)
    (by rw [D.chartPushforward_zero_eq hk x, sub_self, norm_zero]; exact one_pos),
    D.chart_symm_zero hk x]

/-- At the centre of the chart, where the pushed-forward structure is `J₀`, the coordinates of
the reading of `∂` of the pencil quotient are the values of the flat `∂`
`SymplecticGeometry.flatDel` of the reading of the quotient at `0` on the images
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex basis vectors. -/
theorem quotientDelReading_zero_apply [DecidableEq ι] {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (i : ι) :
    D.quotientDelReading k x s 0 i =
      flatDel (D.quotientReading k x s) 0
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [quotientDelReading_def, Function.comp_apply, stdFrameCoords_apply_apply,
    D.flatDelWith_chartPushforward_zero hk x]

/-- The reading of `∂` of the pencil quotient at the centre of the chart has the operator norm of
the flat `∂` `SymplecticGeometry.flatDel` of the reading of the quotient at `0`. -/
theorem norm_quotientDelReading_zero_eq_norm_flatDel [DecidableEq ι] {k : ℕ} (hk : k₀ ≤ k)
    (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    ‖D.quotientDelReading k x s 0‖ = ‖flatDel (D.quotientReading k x s) 0‖ := by
  set f := D.quotientReading k x s
  have h : D.quotientDelReading k x s 0 = WithLp.toLp 2 fun i ↦
      wirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) 0 (EuclideanSpace.single i 1) := by
    ext i
    rw [D.quotientDelReading_zero_apply hk, PiLp.toLp_apply,
      wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply, map_zero]
  rw [h, EuclideanSpace.norm_toLp_apply_single,
    norm_wirtingerDeriv_comp_complexToRealEuclideanIsometry, map_zero]

/-- **The reading of `∂` of the pencil quotient at the centre of a chart.** Let the metric of `M`
be `g(u, w) = σ(u, J w)`. For `k₀ ≤ k` with `k ≠ 0`, the reading of `∂` of the pencil quotient in
the chart centred at `x` has, at `0`, norm `(2π k)^(-1/2)` times the operator norm of `∂` of the
pencil quotient at `x`, `J.delFunction (pencilQuotient k s) x`. -/
theorem norm_quotientDelReading_zero [DecidableEq ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y} :
    ‖D.quotientDelReading k x s 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.delFunction (pencilQuotient k s) x‖ := by
  rw [D.norm_quotientDelReading_zero_eq_norm_flatDel hk,
    ← D.norm_flatDel_comp_chart_symm_zero hg hk hk0]
  simp_rw [← D.quotientReading_eq_pencilQuotient]

/-- The **transversality quantity of `∂` of the pencil quotient** of a pair `s` at `x`: the
larger of the norm of the reading `u = D.quotientDelReading k x s` at the centre `0` and the
reciprocal of the least norm of a right inverse (`ContinuousLinearMap.rightInverseNorm`) of the
complex-linear part of `fderiv ℝ u 0`, for the standard structure `J₀` on `StdSpace ι` and
multiplication by `i` on `EuclideanSpace ℂ ι`
(`ContinuousLinearMap.maxNormInvRightInverseNorm`). -/
noncomputable def quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) : ℝ :=
  ContinuousLinearMap.maxNormInvRightInverseNorm (D.quotientDelReading k x s 0)
    (complexLinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
        EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
      (fderiv ℝ (D.quotientDelReading k x s) 0))

theorem quotientDelTransversalityQuantity_def [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    D.quotientDelTransversalityQuantity k s x =
      ContinuousLinearMap.maxNormInvRightInverseNorm (D.quotientDelReading k x s 0)
        (complexLinearPartContinuousLinearMap
          (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) 0)) :=
  (rfl)

/-- The norm of the reading of `∂` of the pencil quotient at the centre is at most the
transversality quantity. -/
theorem norm_le_quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖D.quotientDelReading k x s 0‖ ≤ D.quotientDelTransversalityQuantity k s x :=
  ContinuousLinearMap.norm_le_maxNormInvRightInverseNorm _ _

/-- The reciprocal of the least norm of a right inverse of the complex-linear part (for `J₀` and
multiplication by `i`) of the derivative at the centre of the reading of `∂` of the pencil
quotient is at most the transversality quantity. -/
theorem inv_rightInverseNorm_le_quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    (ContinuousLinearMap.rightInverseNorm
      (complexLinearPartContinuousLinearMap
        (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0)))⁻¹ ≤
      D.quotientDelTransversalityQuantity k s x :=
  ContinuousLinearMap.inv_rightInverseNorm_le_maxNormInvRightInverseNorm _ _

theorem quotientDelTransversalityQuantity_nonneg [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    0 ≤ D.quotientDelTransversalityQuantity k s x :=
  ContinuousLinearMap.maxNormInvRightInverseNorm_nonneg _ _

/-- In dimension zero the transversality quantity of `∂` of the pencil quotient is `0`. -/
theorem quotientDelTransversalityQuantity_of_isEmpty [DecidableEq ι] [IsEmpty ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    D.quotientDelTransversalityQuantity k s x = 0 :=
  ContinuousLinearMap.maxNormInvRightInverseNorm_of_subsingleton _ _

/-- **The transversality quantity of `∂` of the pencil quotient and lower bounds.** For `ι`
nonempty, `η` is at most the transversality quantity at `x` exactly when, if the reading
`u = D.quotientDelReading k x s` has `‖u 0‖ < η`, the complex-linear part `A` of
`fderiv ℝ u 0` (for `J₀` and multiplication by `i`) is bounded below by `η`:
`η * ‖v‖ ≤ ‖A v‖` for every `v`. -/
theorem le_quotientDelTransversalityQuantity_iff [DecidableEq ι] [Nonempty ι] {η : ℝ} (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    η ≤ D.quotientDelTransversalityQuantity k s x ↔
      (‖D.quotientDelReading k x s 0‖ < η → ∀ v, η * ‖v‖ ≤
        ‖complexLinearPartContinuousLinearMap
          (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) 0) v‖) :=
  ContinuousLinearMap.le_maxNormInvRightInverseNorm_iff
    (finrank_euclideanSpace_sum_self_eq_finrank_euclideanSpace_complex ι)

/-- **A lower bound from the transversality quantity of `∂` of the pencil quotient.** If `η` is
at most the transversality quantity at `x` and the reading `u = D.quotientDelReading k x s` has
`‖u 0‖ < η`, then the complex-linear part `A` of `fderiv ℝ u 0` (for `J₀` and multiplication by
`i`) satisfies `η * ‖v‖ ≤ ‖A v‖` for every `v`. This holds in every dimension. -/
theorem mul_norm_le_norm_complexLinearPart_of_le_quotientDelTransversalityQuantity
    [DecidableEq ι] {η : ℝ} {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {x : M}
    (h : η ≤ D.quotientDelTransversalityQuantity k s x)
    (hu : ‖D.quotientDelReading k x s 0‖ < η) (v : StdSpace ι) :
    η * ‖v‖ ≤
      ‖complexLinearPartContinuousLinearMap
        (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0) v‖ :=
  ContinuousLinearMap.mul_norm_le_of_le_maxNormInvRightInverseNorm
    (finrank_euclideanSpace_sum_self_eq_finrank_euclideanSpace_complex ι) h hu v

/-- A sequence `s` of pairs, `s k` a pair of sections of `PowerBundle P k`, is **uniformly
transverse in the sense of `∂` of the pencil quotient** with constants `ε` and `η` when, for `k`
large, at every point `y` where `ε ≤ ‖s k y‖`: if `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, then `η` is at
most the transversality quantity of `∂` of the quotient of `s k` at `y`, and if
`‖s k y‖ ≤ 2 * ‖(s k y).2‖`, then `η` is at most that of the swapped pair. -/
def IsUniformlyTransverseQuotientDel [DecidableEq ι] (ε η : ℝ)
    (s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y) : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ y : M, ε ≤ ‖s k y‖ →
    (‖s k y‖ ≤ 2 * ‖(s k y).1‖ → η ≤ D.quotientDelTransversalityQuantity k (s k) y) ∧
    (‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      η ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s k y).swap) y)

theorem isUniformlyTransverseQuotientDel_def [DecidableEq ι] {ε η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y} :
    D.IsUniformlyTransverseQuotientDel ε η s ↔
      ∀ᶠ k in Filter.atTop, ∀ y : M, ε ≤ ‖s k y‖ →
        (‖s k y‖ ≤ 2 * ‖(s k y).1‖ → η ≤ D.quotientDelTransversalityQuantity k (s k) y) ∧
        (‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
          η ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s k y).swap) y) :=
  Iff.rfl

variable {D} in
/-- Uniform transversality in the sense of `∂` of the pencil quotient with constants `ε` and `η`
gives it with every larger `ε` and every smaller `η`. -/
theorem IsUniformlyTransverseQuotientDel.mono [DecidableEq ι] {ε ε' η η' : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : D.IsUniformlyTransverseQuotientDel ε η s) (hε : ε ≤ ε') (hη : η' ≤ η) :
    D.IsUniformlyTransverseQuotientDel ε' η' s :=
  Filter.Eventually.mono hs fun _ hk y hy ↦
    (hk y (hε.trans hy)).imp (fun h h' ↦ hη.trans (h h')) fun h h' ↦ hη.trans (h h')

variable {D} in
/-- Uniform transversality in the sense of `∂` of the pencil quotient depends only on the pairs
for `k` large. -/
theorem IsUniformlyTransverseQuotientDel.congr [DecidableEq ι] {ε η : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : D.IsUniformlyTransverseQuotientDel ε η s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    D.IsUniformlyTransverseQuotientDel ε η t :=
  Filter.Eventually.mono (hs.and hst) fun _ ⟨hk, he⟩ ↦ he ▸ hk

/-- Uniform transversality in the sense of `∂` of the pencil quotient is symmetric in the two
components of the pairs. -/
theorem isUniformlyTransverseQuotientDel_swap [DecidableEq ι] {ε η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y} :
    D.IsUniformlyTransverseQuotientDel ε η (fun k y ↦ (s k y).swap) ↔
      D.IsUniformlyTransverseQuotientDel ε η s := by
  simp only [isUniformlyTransverseQuotientDel_def, Prod.norm_swap, Prod.fst_swap, Prod.snd_swap,
    Prod.swap_swap]
  exact Filter.eventually_congr (.of_forall fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ and_comm)

/-! ### Jets of the reading of `∂` of the quotient -/

/-- **The `2`-jet of the reading of `∂` of the quotient.** On a boundaryless manifold, for `c > 0`
and `B` there is a constant `C`, independent of `k ≥ k₀`, of the centre `x` and of the pair `s`,
such that at every point `z` of the ball of radius `ρ₀ * √k` where the readings of both
components are `C^3` with `3`-jet norms at most `B`, and the reading of the first component has
norm at least `c`, the `2`-jet norm of `D.quotientDelReading k x s` at `z` is at most `C`. -/
theorem exists_forall_jetNormAt_quotientDelReading_le [I.Boundaryless] [DecidableEq ι] {c : ℝ}
    (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
      {z : StdSpace ι}, z ∈ Metric.ball 0 (ρ₀ * √k) →
      ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z →
      ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z →
      jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z ≤ B →
      jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z ≤ B →
      c ≤ ‖D.reading k x (fun y ↦ (s y).1) z‖ →
      jetNormAt ℝ 2 (D.quotientDelReading k x s) z ≤ C := by
  obtain ⟨Jb, hJb⟩ := D.exists_jetNormAt_chartPushforward_le 2
  obtain ⟨Q, hQ0, hQ⟩ := D.exists_jetNormAt_quotientReading_le 3 hc B
  set T := stdFrameCoords ι ℂ
  refine ⟨‖T‖ * (2 ^ 2 * Q * max 1 Jb), fun {k} hk x s z hz h₀ h₁ hB₀ hB₁ hcz ↦ ?_⟩
  set q := D.quotientReading k x s
  set Jp := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  have hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0 := norm_pos_iff.1 (hc.trans_le hcz)
  have hq : ContDiffAt ℝ (2 + 1 : ℕ) q z := D.contDiffAt_quotientReading h₀ h₁ hne
  have hjq : jetNormAt ℝ 3 q z ≤ Q := hQ h₀ h₁ hB₀ hB₁ hcz
  have hJc : ContDiffAt ℝ 2 Jp z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hz)).of_le (by simp)
  rw [quotientDelReading_def]
  refine (jetNormAt_comp_left_le T (contDiffAt_flatDelWith hJc (by exact_mod_cast hq))).trans ?_
  gcongr
  refine (jetNormAt_flatDelWith_le hJc hq).trans ?_
  gcongr
  exact hJb hk x hz

/-! ### Stability under `C²` perturbations -/

/-- **Stability of the transversality quantity of `∂` of the quotient.** On a boundaryless
manifold, for `ρ₀ > 0`, `c > 0` and `B` there is a constant `C ≥ 0`, independent of `k ≥ k₀`
with `k ≠ 0`, of the point `y` and of the pairs `s` and `t`, with the following property. Let the
readings in the chart centred at `y` of the components of `s` and `t` be `C²` at `0`, those of `s`
with `2`-jet norms at most `B` there, let `c ≤ ‖(s y).1‖`, and let the `2`-jet norms of the
components of `t` at `y` be at most `c / 2`. Then the transversality quantity of `∂` of the
quotient at `y` changes by at most `C` times the larger of those `2`-jet norms of `t` when `t` is
added to `s`. -/
theorem exists_abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm [I.Boundaryless]
    [DecidableEq ι] (hρ₀ : 0 < ρ₀) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 →
      ∀ (y : M) (s t : Π y, PowerBundle P k y × PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).2) 0 →
      D.jetNorm k 2 (fun y ↦ (s y).1) y ≤ B → D.jetNorm k 2 (fun y ↦ (s y).2) y ≤ B →
      c ≤ ‖(s y).1‖ →
      D.jetNorm k 2 (fun y ↦ (t y).1) y ≤ c / 2 → D.jetNorm k 2 (fun y ↦ (t y).2) y ≤ c / 2 →
      |D.quotientDelTransversalityQuantity k (s + t) y -
          D.quotientDelTransversalityQuantity k s y| ≤
        C * max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y) := by
  obtain ⟨Jb, hJb⟩ := D.exists_jetNormAt_chartPushforward_le 1
  obtain ⟨K, hK⟩ := exists_jetNormAt_add_div_add_sub_div_le (E := StdSpace ι) (𝕜' := ℂ) 2 hc B
  set T := stdFrameCoords ι ℂ
  refine ⟨max 0 (‖T‖ * (2 * K * max 1 Jb)), le_max_left _ _,
    fun {k} hk hk0 y s t hs₁ hs₂ ht₁ ht₂ hB₁ hB₂ hcs ht₁c ht₂c ↦ ?_⟩
  simp only [jetNorm_def] at hB₁ hB₂ ht₁c ht₂c ⊢
  have hcz : c ≤ ‖D.reading k y (fun y ↦ (s y).1) 0‖ := by
    rw [D.norm_reading_apply_zero hk]
    exact hcs
  have hr₁ : D.reading k y (fun y ↦ ((s + t) y).1) =
      D.reading k y (fun y ↦ (s y).1) + D.reading k y (fun y ↦ (t y).1) := by
    rw [← reading_add]
    exact congrArg (D.reading k y) (funext fun w ↦ by simp)
  have hr₂ : D.reading k y (fun y ↦ ((s + t) y).2) =
      D.reading k y (fun y ↦ (s y).2) + D.reading k y (fun y ↦ (t y).2) := by
    rw [← reading_add]
    exact congrArg (D.reading k y) (funext fun w ↦ by simp)
  set m := max (jetNormAt ℝ 2 (D.reading k y fun y ↦ (t y).1) 0)
    (jetNormAt ℝ 2 (D.reading k y fun y ↦ (t y).2) 0)
  set r₁ := D.reading k y fun y ↦ (s y).1
  set r₂ := D.reading k y fun y ↦ (s y).2
  set t₁ := D.reading k y fun y ↦ (t y).1
  set t₂ := D.reading k y fun y ↦ (t y).2
  set Jp := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  have h0 : (0 : StdSpace ι) ∈ Metric.ball 0 (ρ₀ * √k) := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    exact Metric.mem_ball_self (by positivity)
  have hz := D.zero_mem_chart_target hk y
  have hJc : ContDiffAt ℝ 1 Jp 0 :=
    (J.contDiffAt_chartPushforward (D.chart k y) hz).of_le (by simp)
  -- The change of the reading of the quotient, and its `2`-jet.
  set Δ := fun w ↦ (r₂ w + t₂ w) / (r₁ w + t₁ w) - r₂ w / r₁ w
  have hΔ : jetNormAt ℝ 2 Δ 0 ≤ K * m := by
    have h := hK hs₂ hs₁ ht₂ ht₁ hB₂ hB₁ hcz ht₁c
    rwa [max_comm] at h
  have hne₁ : r₁ 0 ≠ 0 := norm_pos_iff.1 (hc.trans_le hcz)
  have hne₁' : (r₁ + t₁) 0 ≠ 0 := by
    have ht : ‖t₁ 0‖ ≤ c / 2 := (norm_le_jetNormAt 2 t₁ 0).trans ht₁c
    have := norm_sub_le_norm_add (r₁ 0) (t₁ 0)
    exact norm_pos_iff.1 (by rw [Pi.add_apply]; linarith)
  have hq : ContDiffAt ℝ 2 (D.quotientReading k y s) 0 := D.contDiffAt_quotientReading hs₁ hs₂ hne₁
  have hq' : ContDiffAt ℝ 2 (D.quotientReading k y (s + t)) 0 :=
    D.contDiffAt_quotientReading (by rw [hr₁]; exact hs₁.add ht₁) (by rw [hr₂]; exact hs₂.add ht₂)
      (by rw [hr₁]; exact hne₁')
  have hqq : D.quotientReading k y (s + t) - D.quotientReading k y s = Δ := by
    funext w
    rw [Pi.sub_apply, quotientReading_def, quotientReading_def, hr₁, hr₂, Pi.add_apply,
      Pi.add_apply]
  have hΔc : ContDiffAt ℝ 2 Δ 0 := hqq ▸ hq'.sub hq
  -- The readings of `∂` of the quotients, and their difference near `0`.
  have hu (p : Π y, PowerBundle P k y × PowerBundle P k y) :
      D.quotientDelReading k y p = T ∘ flatDelWith Jp (D.quotientReading k y p) :=
    D.quotientDelReading_def k y p
  have hdiff : D.quotientDelReading k y (s + t) - D.quotientDelReading k y s =ᶠ[nhds 0]
      T ∘ flatDelWith Jp Δ := by
    filter_upwards [hq.eventually (by simp), hq'.eventually (by simp)] with w hw hw'
    have hd : DifferentiableAt ℝ (-D.quotientReading k y s) w :=
      (hw.differentiableAt (by simp)).neg
    rw [Pi.sub_apply, hu, hu, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← map_sub, ← hqq, sub_eq_add_neg (D.quotientReading k y (s + t)),
      flatDelWith_add (hw'.differentiableAt (by simp)) hd, flatDelWith_neg, ← sub_eq_add_neg]
  have hj : jetNormAt ℝ 1 (D.quotientDelReading k y (s + t) - D.quotientDelReading k y s) 0 ≤
      max 0 (‖T‖ * (2 * K * max 1 Jb)) * m := by
    rw [jetNormAt_congr_of_eventuallyEq 1 hdiff]
    refine (jetNormAt_comp_left_le T (contDiffAt_flatDelWith (n := 1) hJc
      (by exact_mod_cast hΔc))).trans ?_
    have h1 := jetNormAt_flatDelWith_le (r := 1) hJc (by exact_mod_cast hΔc)
    norm_num at h1
    have := (jetNormAt_nonneg _ _ _).trans hΔ
    calc ‖T‖ * jetNormAt ℝ 1 (flatDelWith Jp Δ) 0 ≤ ‖T‖ * (2 * (K * m) * max 1 Jb) := by
          gcongr
          refine h1.trans ?_
          gcongr
          exact hJb hk y h0
      _ = ‖T‖ * (2 * K * max 1 Jb) * m := by ring
      _ ≤ _ := by
          gcongr
          · exact le_max_of_le_left (jetNormAt_nonneg _ _ _)
          · exact le_max_right _ _
  have hd₀ : DifferentiableAt ℝ (D.quotientDelReading k y s) 0 :=
    (D.contDiffAt_quotientDelReading (n := 1) hz (by exact_mod_cast hs₁)
      (by exact_mod_cast hs₂) hne₁).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ (D.quotientDelReading k y (s + t)) 0 :=
    (D.contDiffAt_quotientDelReading (n := 1) hz (by rw [hr₁]; exact_mod_cast hs₁.add ht₁)
      (by rw [hr₂]; exact_mod_cast hs₂.add ht₂) (by rw [hr₁]; exact hne₁')).differentiableAt
      (by simp)
  -- The reading for `s + t` is that for `s` plus the difference, at `0` and in `fderiv`.
  have e0 : D.quotientDelReading k y (s + t) 0 = D.quotientDelReading k y s 0 +
      (D.quotientDelReading k y (s + t) - D.quotientDelReading k y s) 0 := by
    rw [Pi.sub_apply, add_sub_cancel]
  have e1 : fderiv ℝ (D.quotientDelReading k y (s + t)) 0 =
      fderiv ℝ (D.quotientDelReading k y s) 0 +
        fderiv ℝ (D.quotientDelReading k y (s + t) - D.quotientDelReading k y s) 0 := by
    rw [fderiv_sub hd₁ hd₀, add_sub_cancel]
  rw [quotientDelTransversalityQuantity_def, quotientDelTransversalityQuantity_def, e0, e1,
    map_add]
  refine (ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le _ _ _ _).trans
    (max_le ((norm_le_jetNormAt 1 _ 0).trans hj) ?_)
  refine (norm_complexLinearPartContinuousLinearMap_le
    (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp [norm_smul]) _).trans ?_
  exact (norm_fderiv_le_jetNormAt le_rfl _ 0).trans hj

/-- The **cut-off transversality quantity of `∂` of the quotient** of a pair `s` at `y`, for a
constant `ε`: the smaller of `ε / 16` and the largest of `ε - ‖s y‖`, `‖s y‖ - 3 * ‖(s y).1‖` and
the transversality quantity `D.quotientDelTransversalityQuantity k s y`. Where the first component
`(s y).1` is small, the transversality quantity is not stable under small perturbations, but the
first two terms make the cut-off quantity equal to `ε / 16`. -/
noncomputable def quotientDelCutQuantity [DecidableEq ι] (ε : ℝ) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) : ℝ :=
  min (ε / 16) (max (max (ε - ‖s y‖) (‖s y‖ - 3 * ‖(s y).1‖))
    (D.quotientDelTransversalityQuantity k s y))

theorem quotientDelCutQuantity_def [DecidableEq ι] (ε : ℝ) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) :
    D.quotientDelCutQuantity ε k s y =
      min (ε / 16) (max (max (ε - ‖s y‖) (‖s y‖ - 3 * ‖(s y).1‖))
        (D.quotientDelTransversalityQuantity k s y)) :=
  (rfl)

/-- The cut-off quantity is nonnegative, for `ε ≥ 0`. -/
theorem quotientDelCutQuantity_nonneg [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) :
    0 ≤ D.quotientDelCutQuantity ε k s y := by
  rw [quotientDelCutQuantity_def]
  exact le_min (by positivity)
    (le_max_of_le_right (D.quotientDelTransversalityQuantity_nonneg k s y))

/-- The cut-off quantity is at most `ε / 16`. -/
theorem quotientDelCutQuantity_le [DecidableEq ι] (ε : ℝ) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) :
    D.quotientDelCutQuantity ε k s y ≤ ε / 16 := by
  rw [quotientDelCutQuantity_def]
  exact min_le_left _ _

/-- Where the first component of the pair is small, `4 * ‖(s y).1‖ ≤ ε`, the cut-off quantity is
`ε / 16`, for `ε ≥ 0`. -/
theorem quotientDelCutQuantity_eq_of_four_mul_norm_fst_le [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}
    (h : 4 * ‖(s y).1‖ ≤ ε) : D.quotientDelCutQuantity ε k s y = ε / 16 := by
  rw [quotientDelCutQuantity_def]
  refine min_eq_left (le_max_of_le_left ?_)
  rcases le_total (ε - ‖s y‖) (‖s y‖ - 3 * ‖(s y).1‖) with h' | h'
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- A lower bound `b` of the cut-off quantity at `y` is one of the transversality quantity of `∂`
of the quotient at `y`, where `ε ≤ ‖s y‖ ≤ 3 * ‖(s y).1‖`. -/
theorem le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity [DecidableEq ι]
    {ε b : ℝ} {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}
    (hs : ε ≤ ‖s y‖) (hs₁ : ‖s y‖ ≤ 3 * ‖(s y).1‖) (hb : b ≤ D.quotientDelCutQuantity ε k s y) :
    b ≤ D.quotientDelTransversalityQuantity k s y := by
  rw [quotientDelCutQuantity_def] at hb
  have := D.quotientDelTransversalityQuantity_nonneg k s y
  exact (hb.trans (min_le_right _ _)).trans
    (max_le (max_le (by linarith) (by linarith)) le_rfl)

/-- **The cut-off quantity near a centre where the pair is small.** For `ε > 0` and `B` there
is a radius `r ∈ (0, 1]`, depending only on `ε` and `B`, with the following property. Let
`k₀ ≤ k`, let the readings in the chart centred at `x` of both components of the pair `s` be
differentiable on the ball of radius `11 / 10` with `1`-jet norms at most `B` there, and let
either `‖s x‖ < 3 * ε / 4` or `‖(s x).1‖ < ‖s x‖ / 5`. Then the cut-off quantity is `ε / 16`
at every point of the image under the inverse chart of the closed ball of radius `r`. -/
theorem exists_forall_quotientDelCutQuantity_eq_of_norm_lt [DecidableEq ι] {ε : ℝ}
    (hε : 0 < ε) (B : ℝ) :
    ∃ r > 0, r ≤ 1 ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ z ∈ Metric.ball (0 : StdSpace ι) (11 / 10),
        ContDiffAt ℝ 1 (D.reading k x fun y ↦ (s y).1) z ∧
          jetNormAt ℝ 1 (D.reading k x fun y ↦ (s y).1) z ≤ B) →
      (∀ z ∈ Metric.ball (0 : StdSpace ι) (11 / 10),
        ContDiffAt ℝ 1 (D.reading k x fun y ↦ (s y).2) z ∧
          jetNormAt ℝ 1 (D.reading k x fun y ↦ (s y).2) z ≤ B) →
      (‖s x‖ < 3 * ε / 4 ∨ ‖(s x).1‖ < ‖s x‖ / 5) →
      ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r,
        D.quotientDelCutQuantity ε k s ((D.chart k x).symm z) = ε / 16 := by
  set B' := max B 1
  have hB' : 0 < B' := lt_max_of_lt_right one_pos
  refine ⟨min 1 (ε / (20 * B')), lt_min one_pos (by positivity), min_le_left _ _,
    fun {k} hk x s h₁ h₂ hs z hz ↦ ?_⟩
  have hz' : z ∈ Metric.ball (0 : StdSpace ι) (11 / 10) :=
    Metric.closedBall_subset_ball (by linarith [min_le_left 1 (ε / (20 * B'))]) hz
  have hzr : B' * ‖z‖ ≤ ε / 20 := by
    rw [mem_closedBall_zero_iff] at hz
    calc B' * ‖z‖ ≤ B' * (ε / (20 * B')) := by gcongr; exact hz.trans (min_le_right _ _)
      _ = ε / 20 := by field_simp
  -- Each component moves by at most `ε / 20` from the centre, by the mean value inequality.
  have hmv (f : StdSpace ι → ℂ)
      (hf : ∀ w ∈ Metric.ball (0 : StdSpace ι) (11 / 10),
        ContDiffAt ℝ 1 f w ∧ jetNormAt ℝ 1 f w ≤ B) : |‖f z‖ - ‖f 0‖| ≤ ε / 20 := by
    have h := Convex.abs_norm_image_sub_norm_image_le_of_jetNormAt_le
      (convex_ball (0 : StdSpace ι) (11 / 10)) le_rfl
      (fun w hw ↦ ((hf w hw).1.differentiableAt one_ne_zero))
      (fun w hw ↦ (hf w hw).2.trans (le_max_left B 1))
      (Metric.mem_ball_self (by norm_num)) hz'
    rw [sub_zero] at h
    exact h.trans hzr
  have e₁ := hmv _ h₁
  have e₂ := hmv _ h₂
  rw [D.norm_reading_apply_zero hk] at e₁ e₂
  rw [D.norm_reading] at e₁ e₂
  set y := (D.chart k x).symm z
  rw [Prod.norm_def] at hs
  rw [quotientDelCutQuantity_def, Prod.norm_def]
  refine min_eq_left (le_max_of_le_left ?_)
  obtain ⟨e₁l, e₁r⟩ := abs_le.1 e₁
  obtain ⟨e₂l, e₂r⟩ := abs_le.1 e₂
  have := le_max_left ‖(s x).1‖ ‖(s x).2‖
  have := le_max_right ‖(s x).1‖ ‖(s x).2‖
  have := le_max_left ‖(s y).1‖ ‖(s y).2‖
  have := le_max_right ‖(s y).1‖ ‖(s y).2‖
  have hmax : max ‖(s y).1‖ ‖(s y).2‖ ≤ max ‖(s x).1‖ ‖(s x).2‖ + ε / 20 :=
    max_le (by linarith) (by linarith)
  have hmax' : max ‖(s x).1‖ ‖(s x).2‖ ≤ max ‖(s y).1‖ ‖(s y).2‖ + ε / 20 :=
    max_le (by linarith) (by linarith)
  rcases hs with hs | hs
  · exact le_max_of_le_left (by linarith)
  · rcases lt_or_ge (max ‖(s x).1‖ ‖(s x).2‖) (3 * ε / 4) with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

/-- **Stability of the cut-off quantity.** On a boundaryless manifold, for `ρ₀ > 0`, `ε > 0` and
`B` there is a constant `C ≥ 0`, independent of `k ≥ k₀` with `k ≠ 0`, of the point `y` and of
the pairs `s` and `t`, with the following property. Let the readings in the chart centred at `y`
of the components of `s` and `t` be `C²` at `0`, those of `s` with `2`-jet norms at most `B`
there. Then the cut-off quantity at `y` changes by at most `C` times the larger of the `2`-jet
norms of the components of `t` at `y` when `t` is added to `s`. -/
theorem exists_abs_quotientDelCutQuantity_add_sub_le_jetNorm [I.Boundaryless] [DecidableEq ι]
    (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 →
      ∀ (y : M) (s t : Π y, PowerBundle P k y × PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).2) 0 →
      D.jetNorm k 2 (fun y ↦ (s y).1) y ≤ B → D.jetNorm k 2 (fun y ↦ (s y).2) y ≤ B →
      |D.quotientDelCutQuantity ε k (s + t) y - D.quotientDelCutQuantity ε k s y| ≤
        C * max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y) := by
  obtain ⟨C₁, -, hC₁⟩ :=
    D.exists_abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm hρ₀ (c := ε / 8)
      (by positivity) B
  refine ⟨max 4 C₁, le_max_of_le_left (by norm_num),
    fun {k} hk hk0 y s t hs₁ hs₂ ht₁ ht₂ hB₁ hB₂ ↦ ?_⟩
  set m := max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y)
  have hm : 0 ≤ m := (D.jetNorm_nonneg k 2 _ y).trans (le_max_left _ _)
  have hCm : 0 ≤ max 4 C₁ * m := mul_nonneg (le_max_of_le_left (by norm_num)) hm
  -- A perturbation larger than `ε / 64` moves the quantity, which lies in `[0, ε / 16]`, by at
  -- most `ε / 16 ≤ 4 * m`.
  rcases lt_or_ge (ε / 64) m with hmε | hmε
  · have : 4 * m ≤ max 4 C₁ * m := mul_le_mul_of_nonneg_right (le_max_left _ _) hm
    rw [abs_le]
    constructor <;> linarith [D.quotientDelCutQuantity_nonneg hε.le k (s + t) y,
      D.quotientDelCutQuantity_nonneg hε.le k s y, D.quotientDelCutQuantity_le ε k (s + t) y,
      D.quotientDelCutQuantity_le ε k s y]
  have ht₁ε : D.jetNorm k 2 (fun y ↦ (t y).1) y ≤ ε / 64 := (le_max_left _ _).trans hmε
  have ht₂ε : D.jetNorm k 2 (fun y ↦ (t y).2) y ≤ ε / 64 := (le_max_right _ _).trans hmε
  have hty : ‖t y‖ ≤ m := D.norm_le_max_jetNorm hk 2 t y
  have hn : |‖(s + t) y‖ - ‖s y‖| ≤ m := by
    rw [Pi.add_apply]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact hty
  have hn₁ : |‖((s + t) y).1‖ - ‖(s y).1‖| ≤ m := by
    rw [Pi.add_apply, Prod.fst_add]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact (norm_fst_le _).trans hty
  obtain ⟨hnl, hnr⟩ := abs_le.1 hn
  obtain ⟨hn₁l, hn₁r⟩ := abs_le.1 hn₁
  rcases lt_or_ge ‖(s y).1‖ (ε / 8) with h | h
  · rw [D.quotientDelCutQuantity_eq_of_four_mul_norm_fst_le hε.le (by linarith),
      D.quotientDelCutQuantity_eq_of_four_mul_norm_fst_le hε.le (by linarith), sub_self,
      abs_zero]
    exact hCm
  · have hQ := hC₁ hk hk0 y s t hs₁ hs₂ ht₁ ht₂ hB₁ hB₂ h (by linarith) (by linarith)
    rw [quotientDelCutQuantity_def, quotientDelCutQuantity_def]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; exact hCm)
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ((abs_max_sub_max_le_max _ _ _ _).trans
        (max_le ?_ ?_)) (hQ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)))))
    · rw [sub_sub_sub_cancel_left, abs_le]
      constructor <;> nlinarith [le_max_left 4 C₁]
    · rw [abs_le]
      constructor <;> nlinarith [le_max_left 4 C₁]

end RescaledUnitaryCharts

end SymplecticGeometry

end
