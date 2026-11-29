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
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.ComplexBasis
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import Mathlib.Analysis.Calculus.ContDiff.WithLp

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
* `SymplecticGeometry.norm_pencilQuotient`: the norm of the quotient is `‖(s y).2‖ / ‖(s y).1‖`.

They follow from the facts on inner product spaces of dimension one
`inner_div_norm_sq_smul_of_finrank_eq_one`, `inner_div_norm_sq_eq_inv_of_finrank_eq_one` and
`norm_inner_div_norm_sq_of_finrank_eq_one` (`Analysis/InnerProductSpace/Basic.lean`), applied
to the fibres, which are complex lines (`SymplecticGeometry.PowerBundle.finrank_eq_one`).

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
By `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_quotientReading`, the reading is as
smooth as the readings of the components where that of the first is nonzero, and by
`SymplecticGeometry.RescaledUnitaryCharts.differentiableAt_quotientReading` it is differentiable
where they are.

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

Since the inverse chart carries the pushed-forward structure to `J`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_symm_apply_chartPushforward_apply`), the chain rule
in the chart identifies the complex-linear part above with `∂` of the pencil quotient,
`TauCeti.SmoothAlmostComplexStructure.delFunction`, read through the derivative of the inverse
chart. Where the pushed-forward structure is within distance `1` of `J₀`, which holds for `k` large
and `‖z‖ ≤ 2`, the vectors `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` span for
it (`SymplecticGeometry.eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero`), so
the reading of `∂` vanishes at `z` exactly when `∂` of the pencil quotient vanishes at
`(D.chart k x).symm z`
(`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_eq_zero_iff`). The argument follows
the proof of `SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff` for the reading of a
section.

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
`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_opNorm_eq_of_norm_apply_eq`, as for the
reading of a section).

## Uniform transversality of `∂` of the quotient

`D.quotientDelTransversalityQuantity k s x` is the larger of `‖u 0‖`, for the reading
`u = D.quotientDelReading k x s`, and the reciprocal of the least norm of a right inverse of the
complex-linear part of `fderiv ℝ u 0`, for `J₀` on the source and multiplication by `i` on the
target. It has the shape of `SymplecticGeometry.RescaledUnitaryCharts.delTransversalityQuantity`
for sections, with the complex-linear part in place of the whole derivative, and its lower
bounds are characterized in the same way, by
`ContinuousLinearMap.le_max_inv_rightInverseNorm_iff`
(`SymplecticGeometry.RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_iff`).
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
the jets of a quotient `SymplecticGeometry.exists_jetNormAt_div_le`; the
second is bounded on the ball of radius `ρ₀ * √k`, uniformly in `k ≥ k₀`, by
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_le`. This gives
`SymplecticGeometry.RescaledUnitaryCharts.exists_forall_jetNormAt_quotientDelReading_le`. The
argument is modelled on the proof of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_delReading_le` for the reading of `∂`
of a section.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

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

/-- The **reading of `∂` of the pencil quotient** in the chart `D.chart k x`: the vector of
`EuclideanSpace ℂ ι` whose coordinates at `z` are the values of the flat `∂`
`SymplecticGeometry.flatDelWith` of `D.quotientReading k x s` at `z`, for the structure `J`
pushed forward by the chart, that is of the complex-linear part of
`fderiv ℝ (D.quotientReading k x s) z` for that structure at `z` and multiplication by `i` on
`ℂ`, on the images `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex
basis vectors. -/
noncomputable def quotientDelReading [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
    (D.quotientReading k x s) z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))

theorem quotientDelReading_def [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) :
    D.quotientDelReading k x s z =
      WithLp.toLp 2 fun i ↦
        flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.quotientReading k x s) z
          (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :=
  (rfl)

/-- The reading of `∂` of the pencil quotient is the flat `∂` `SymplecticGeometry.flatDelWith` of
`D.quotientReading k x s`, for the structure `J` pushed forward by the chart, followed by the
coordinates `SymplecticGeometry.stdFrameCoords` on the vectors
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem quotientDelReading_eq_comp [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    D.quotientDelReading k x s = stdFrameCoords ι ∘
      flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.quotientReading k x s) :=
  funext fun z ↦ (D.quotientDelReading_def k x s z).trans (stdFrameCoords_apply _).symm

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
  rw [quotientDelReading_def, PiLp.toLp_apply, flatDelWith_def,
    complexLinearPartContinuousLinearMap_apply_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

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
  rw [funext (D.quotientDelReading_def k x s)]
  exact contDiffAt_piLp' _ fun i ↦ by
    simpa only [PiLp.toLp_apply] using hℓ.clm_apply contDiffAt_const

/-- **The chain rule in the chart.** At a point `z` of the target of the chart `D.chart k x`
where the reading of the pencil quotient is differentiable, its derivative is the derivative of
the pencil quotient at `(D.chart k x).symm z` composed with that of the inverse chart at `z`. -/
theorem fderiv_quotientReading {k : ℕ} {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (hf : DifferentiableAt ℝ (D.quotientReading k x s) z) :
    fderiv ℝ (D.quotientReading k x s) z =
      (mfderiv I 𝓘(ℝ, ℂ) (pencilQuotient k s) ((D.chart k x).symm z)).comp
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z) := by
  have hy : (D.chart k x).symm z ∈ (D.chart k x).source := (D.chart k x).map_target hz
  have hfeq : D.quotientReading k x s = pencilQuotient k s ∘ (D.chart k x).symm :=
    funext (D.quotientReading_eq_pencilQuotient k x s)
  -- Near `(D.chart k x).symm z`, the pencil quotient is the reading composed with the chart.
  have hev : D.quotientReading k x s ∘ D.chart k x =ᶠ[nhds ((D.chart k x).symm z)]
      pencilQuotient k s := by
    filter_upwards [(D.chart k x).open_source.mem_nhds hy] with y hy'
    rw [Function.comp_apply, D.quotientReading_eq_pencilQuotient]
    exact congrArg (pencilQuotient k s) ((D.chart k x).left_inv hy')
  have hf' : DifferentiableAt ℝ (D.quotientReading k x s) (D.chart k x ((D.chart k x).symm z)) :=
    by convert hf using 1; exact (D.chart k x).right_inv hz
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k s) ((D.chart k x).symm z) :=
    (hf'.mdifferentiableAt.comp _
      ((D.chart k x).mdifferentiableAt (by simp) hy)).congr_of_eventuallyEq hev.symm
  have h := mfderiv_comp z hp ((D.chart k x).symm.mdifferentiableAt (by simp) hz)
  rw [← hfeq, mfderiv_eq_fderiv] at h
  exact h

/-- **The reading of `∂` of the pencil quotient vanishes exactly where `∂` of the quotient
does.** At a point `z` of the target of the chart `D.chart k x` where the readings of both
components of the pair are differentiable, that of the first is nonzero, and the structure `J_z`
pushed forward by the chart is within distance `1` of `J₀` in operator norm, the reading of `∂` of
the pencil quotient at `z` is zero if and only if `∂` of the pencil quotient,
`J.delFunction (pencilQuotient k s)`, vanishes at `(D.chart k x).symm z`. For `k` large and
`‖z‖ ≤ 2`, `z` lies in the target and `J_z` is that close to `J₀`, by
`SymplecticGeometry.RescaledUnitaryCharts.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one`
and `SymplecticGeometry.RescaledUnitaryCharts.ball_subset_target`. -/
theorem quotientDelReading_eq_zero_iff [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target)
    (h₀ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).1)) z)
    (h₁ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).2)) z)
    (hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ < 1) :
    D.quotientDelReading k x s z = 0 ↔
      J.delFunction (pencilQuotient k s) ((D.chart k x).symm z) = 0 := by
  set f := D.quotientReading k x s
  set Jz := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  set ℓ := complexLinearPartContinuousLinearMap Jz (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
    (fderiv ℝ f z)
  have hf : DifferentiableAt ℝ f z := D.differentiableAt_quotientReading h₀ h₁ hne
  -- `J_z` squares to `-1`, so the complex-linear part `ℓ` is complex linear for `J_z`.
  have hℓJ := isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap
    ((D.chart k x).toContinuousLinearMap_pushforwardAt J hz ▸
      ((D.chart k x).pushforwardAt J hz).toContinuousLinearMap_mul_self) (fderiv ℝ f z)
  have hdi (i : ι) : D.quotientDelReading k x s z i =
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
    rw [quotientDelReading_def, PiLp.toLp_apply, flatDelWith_def]
  have hdel : D.quotientDelReading k x s z = 0 ↔ ℓ = 0 := by
    refine ⟨fun h0 ↦ eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero hJ hℓJ
      fun i ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← hdi, h0, PiLp.zero_apply]
    · ext i
      rw [hdi, h0, zero_apply, PiLp.zero_apply]
  -- `ℓ` is `∂` of the pencil quotient read through the derivative of the inverse chart.
  have hpart (u : StdSpace ι) :
      J.delFunction (pencilQuotient k s) ((D.chart k x).symm z)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u) = ℓ u := by
    have hd (w : StdSpace ι) : mvfderiv I (pencilQuotient k s) ((D.chart k x).symm z)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z w) = fderiv ℝ f z w := by
      rw [mvfderiv_apply_eq_mfderiv_apply, D.fderiv_quotientReading hz hf]
      -- `ContinuousLinearMap.comp_apply`; it does not rewrite here, since the two derivatives
      -- differ in the base point of their tangent spaces.
      rfl
    rw [J.delFunction_apply, ← J.mfderiv_symm_apply_chartPushforward_apply (D.chart k x) hz, hd,
      hd, complexLinearPartContinuousLinearMap_apply_apply,
      Complex.toLinearMap_smulIEquiv_eq_ofComplexModule, complexLinearPart_apply]
    simp [Jz]
  rw [hdel]
  constructor
  · intro h0
    ext v
    rw [← (D.chart k x).mfderiv_symm_apply_mfderiv_apply_of_mem_target (by simp) hz v]
    exact (hpart _).trans (((ContinuousLinearMap.ext_iff.1 h0 _).trans (zero_apply _)).trans
      (zero_apply _).symm)
  · intro h0
    ext u
    rw [← hpart, h0, zero_apply, zero_apply]

/-- At the centre of the chart, where the pushed-forward structure is `J₀`, the coordinates of
the reading of `∂` of the pencil quotient are the values of the flat `∂`
`SymplecticGeometry.flatDel` of the reading of the quotient at `0` on the images
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex basis vectors. -/
theorem quotientDelReading_zero_apply [DecidableEq ι] {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (i : ι) :
    D.quotientDelReading k x s 0 i =
      flatDel (D.quotientReading k x s) 0
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  have hJ : J.chartPushforward (D.chart k x).toOpenPartialHomeomorph 0 =
      LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap :=
    ContinuousLinearMap.ext (D.chartPushforward_zero hk x)
  rw [quotientDelReading_def, PiLp.toLp_apply, flatDelWith_def, hJ, flatDel_eq]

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
be `g(u, w) = σ(u, J w)`. For `k₀ ≤ k` with `k ≠ 0`, if the reading of the pencil quotient in the
chart centred at `x` is differentiable at `0`, then the reading of `∂` of the pencil quotient at
`0` has norm `(2π k)^(-1/2)` times the operator norm of `∂` of the pencil quotient at `x`,
`J.delFunction (pencilQuotient k s) x`. -/
theorem norm_quotientDelReading_zero [DecidableEq ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hf : DifferentiableAt ℝ (D.quotientReading k x s) 0) :
    ‖D.quotientDelReading k x s 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.delFunction (pencilQuotient k s) x‖ := by
  set f := D.quotientReading k x s
  have hz := D.zero_mem_chart_target hk x
  have hx := D.chart_symm_zero hk x
  -- `Φ` is the derivative of the inverse chart at the centre, a map into `T_x M`.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : StdSpace ι →L[ℝ] TangentSpace I x,
      Φ = mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm 0 := ⟨_, rfl⟩
  -- The derivative of the pencil quotient at `x`, after `Φ`, is `df_0`.
  have hd (u : StdSpace ι) : mvfderiv I (pencilQuotient k s) x (Φ u) = fderiv ℝ f 0 u := by
    have h := D.fderiv_quotientReading hz hf
    rw [hx] at h
    rw [mvfderiv_apply_eq_mfderiv_apply, hΦ, h]
    -- `ContinuousLinearMap.comp_apply`; it does not rewrite here, since `Φ` and the derivative of
    -- the inverse chart differ in the base point of their tangent spaces.
    rfl
  -- At the centre, `Φ` carries `J₀` to `J`.
  have hJ (u : StdSpace ι) : J x (Φ u) = Φ (stdComplexStructure ι u) := by
    have h := J.mfderiv_symm_apply_chartPushforward_apply (D.chart k x) hz u
    rw [D.chartPushforward_zero hk x, hx] at h
    rw [hΦ]
    exact h.symm
  -- The derivative of the chart at its centre inverts `Φ`.
  have hinv (v : TangentSpace I x) : Φ (mvfderiv I (D.chart k x) x v) = v := by
    rw [hΦ]
    exact D.mfderiv_chart_symm_zero_apply_mvfderiv_apply hk x v
  have hη (u : StdSpace ι) :
      J.delFunction (pencilQuotient k s) x (Φ u) =
        flatDel f 0 u := by
    rw [J.delFunction_apply, hJ, hd, hd, flatDel_apply, smul_eq_mul]
  have h (v : TangentSpace I x) : ‖J.delFunction (pencilQuotient k s) x v‖ =
      ‖flatDel f 0 (mvfderiv I (D.chart k x) x v)‖ := by
    rw [← hη, hinv]
  rw [D.norm_quotientDelReading_zero_eq_norm_flatDel hk,
    D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0 h]

/-- The **transversality quantity of `∂` of the pencil quotient** of a pair `s` at `x`: the
larger of the norm of the reading `u = D.quotientDelReading k x s` at the centre `0` and the
reciprocal of the least norm of a right inverse (`ContinuousLinearMap.rightInverseNorm`) of the
complex-linear part of `fderiv ℝ u 0`, for the standard structure `J₀` on `StdSpace ι` and
multiplication by `i` on `EuclideanSpace ℂ ι`. -/
noncomputable def quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) : ℝ :=
  max ‖D.quotientDelReading k x s 0‖
    (ContinuousLinearMap.rightInverseNorm
      (complexLinearPartContinuousLinearMap
        (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0)))⁻¹

theorem quotientDelTransversalityQuantity_def [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    D.quotientDelTransversalityQuantity k s x =
      max ‖D.quotientDelReading k x s 0‖
        (ContinuousLinearMap.rightInverseNorm
          (complexLinearPartContinuousLinearMap
            (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
            (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
              EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
            (fderiv ℝ (D.quotientDelReading k x s) 0)))⁻¹ :=
  (rfl)

/-- The norm of the reading of `∂` of the pencil quotient at the centre is at most the
transversality quantity. -/
theorem norm_le_quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖D.quotientDelReading k x s 0‖ ≤ D.quotientDelTransversalityQuantity k s x := by
  rw [quotientDelTransversalityQuantity_def]
  exact le_max_left _ _

/-- The reciprocal of the least norm of a right inverse of the complex-linear part (for `J₀` and
multiplication by `i`) of the derivative at the centre of the reading of `∂` of the pencil
quotient is at most the transversality quantity. -/
theorem inv_rightInverseNorm_le_quotientDelTransversalityQuantity [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    (ContinuousLinearMap.rightInverseNorm
      (complexLinearPartContinuousLinearMap
        (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0)))⁻¹ ≤
      D.quotientDelTransversalityQuantity k s x := by
  rw [quotientDelTransversalityQuantity_def]
  exact le_max_right _ _

theorem quotientDelTransversalityQuantity_nonneg [DecidableEq ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    0 ≤ D.quotientDelTransversalityQuantity k s x :=
  (norm_nonneg _).trans (D.norm_le_quotientDelTransversalityQuantity k s x)

/-- In dimension zero the transversality quantity of `∂` of the pencil quotient is `0`. -/
theorem quotientDelTransversalityQuantity_of_isEmpty [DecidableEq ι] [IsEmpty ι] (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    D.quotientDelTransversalityQuantity k s x = 0 := by
  rw [quotientDelTransversalityQuantity_def, Subsingleton.elim (D.quotientDelReading k x s 0) 0,
    norm_zero, ContinuousLinearMap.rightInverseNorm_eq_zero_of_subsingleton, inv_zero, max_self]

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
          (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) 0) v‖) := by
  rw [quotientDelTransversalityQuantity_def, ContinuousLinearMap.le_max_inv_rightInverseNorm_iff
    (complexToRealEuclideanIsometry ι).toLinearEquiv.finrank_eq.symm]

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
  have hn (k : ℕ) (y : M) : ‖(s k y).swap‖ = ‖s k y‖ := by
    rw [Prod.norm_def, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]
  simp only [isUniformlyTransverseQuotientDel_def, hn, Prod.fst_swap, Prod.snd_swap,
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
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 3 hc B
  set T := stdFrameCoords ι
  refine ⟨‖T‖ * (2 ^ 2 * Q * max 1 Jb), fun {k} hk x s z hz h₀ h₁ hB₀ hB₁ hcz ↦ ?_⟩
  set q := D.quotientReading k x s
  set Jp := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  have hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0 := norm_pos_iff.1 (hc.trans_le hcz)
  have hq : ContDiffAt ℝ (2 + 1 : ℕ) q z := D.contDiffAt_quotientReading h₀ h₁ hne
  have hjq : jetNormAt ℝ 3 q z ≤ Q := by
    have h := hQ h₁ h₀ hB₁ hB₀ hcz
    rwa [← funext (D.quotientReading_def k x s)] at h
  have hJc : ContDiffAt ℝ 2 Jp z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hz)).of_le (by simp)
  rw [quotientDelReading_eq_comp]
  refine (jetNormAt_comp_left_le T (contDiffAt_flatDelWith hJc (by exact_mod_cast hq))).trans ?_
  gcongr
  refine (jetNormAt_flatDelWith_le hJc hq).trans ?_
  have := (jetNormAt_nonneg (𝕜 := ℝ) _ _ _).trans hjq
  gcongr
  exact hJb hk x hz

end RescaledUnitaryCharts

end SymplecticGeometry

end
