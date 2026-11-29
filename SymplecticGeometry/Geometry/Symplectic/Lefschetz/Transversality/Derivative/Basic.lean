/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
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
smooth as the readings of the components where that of the first is nonzero.

## The reading of `∂` of the quotient

`D.quotientDelReading k x s : StdSpace ι → EuclideanSpace ℂ ι` reads the `(1,0)`-part of the
derivative of the quotient: at `z`, it is the vector of values of the complex-linear part
`TauCeti.complexLinearPartContinuousLinearMap` of `fderiv ℝ (D.quotientReading k x s) z`, for the
structure `J` pushed forward by the chart at `z` and multiplication by `i` on `ℂ`, on the real
images `complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex basis
vectors (`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_apply` gives the coordinates
by Tau Ceti's `TauCeti.complexLinearPart`). On a boundaryless manifold it loses one order of
smoothness: where the readings of both components are `C^(n + 1)` and that of the first is
nonzero, it is `C^n`
(`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_quotientDelReading`), since the pushed-forward
structure is smooth on the target of the chart and the complex-linear part of a smooth field of
operators is smooth (`ContDiffAt.complexLinearPartContinuousLinearMap`).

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

/-- The **reading of `∂` of the pencil quotient** in the chart `D.chart k x`: the vector of
`EuclideanSpace ℂ ι` whose coordinates at `z` are the values of the complex-linear part `ℓ_z` of
`fderiv ℝ (D.quotientReading k x s) z`, for the structure `J` pushed forward by the chart at `z`
and multiplication by `i` on `ℂ`, on the images
`complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of the complex basis vectors. -/
noncomputable def quotientDelReading [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ complexLinearPartContinuousLinearMap
    (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z) (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
    (fderiv ℝ (D.quotientReading k x s) z)
    (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))

theorem quotientDelReading_def [DecidableEq ι] (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) :
    D.quotientDelReading k x s z =
      WithLp.toLp 2 fun i ↦ complexLinearPartContinuousLinearMap
        (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z)
        (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ (D.quotientReading k x s) z)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :=
  (rfl)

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
  rw [quotientDelReading_def, PiLp.toLp_apply, complexLinearPartContinuousLinearMap_apply_apply,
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
  have hℓ := hJ.complexLinearPartContinuousLinearMap (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
    (hq.fderiv_right le_rfl)
  rw [funext (D.quotientDelReading_def k x s)]
  exact contDiffAt_piLp' _ fun i ↦ by
    simpa only [PiLp.toLp_apply] using hℓ.clm_apply contDiffAt_const

end RescaledUnitaryCharts

end SymplecticGeometry

end
