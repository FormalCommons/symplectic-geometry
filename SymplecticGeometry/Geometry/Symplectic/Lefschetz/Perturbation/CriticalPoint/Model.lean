/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import SymplecticGeometry.Analysis.Calculus.FDeriv.Bilinear
import SymplecticGeometry.Geometry.Manifold.Complex.DbarFunction
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Cutoff
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap
import SymplecticGeometry.Analysis.Matrix.QuadraticForm
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The quadratic model of the pencil quotient at a point

For rescaled unitary charts `D` and a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, let
`q = D.quotientReading k x s` be the reading of the pencil quotient in the chart centred at `x`
and `u = D.quotientDelReading k x s` the reading of its `∂`. This file defines the quadratic
model of `q` at the centre, the function that the perturbation near a critical point of the
pencil quotient makes `q` equal to, shows that the matrix of its quadratic part is nearly
symmetric, works out the derivatives of the model, and bounds the error `q - quotientModel` and
its first two derivatives near a critical point. Finally it bounds `∂` and `∂̄` of the model for
the structure `J` read in the chart. The change of the second component that makes `q` equal to
the model near a critical point is in
`SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction`.

* `SymplecticGeometry.RescaledUnitaryCharts.quotientHessian`: the matrix `H` whose column `j` is
  the value, on the real image of the `j`-th complex basis vector, of the complex-linear part
  (for `J₀` on `StdSpace ι` and multiplication by `i` on `EuclideanSpace ℂ ι`) of
  `fderiv ℝ u 0`. Since `u` reads `∂q`, `H i j` approximates `∂²q / ∂zᵢ ∂zⱼ` at `0`. By
  `SymplecticGeometry.RescaledUnitaryCharts.quotientHessian_mulVec`, `H *ᵥ w` is the value of
  that complex-linear part at the real image of `w`.
* `SymplecticGeometry.RescaledUnitaryCharts.quotientModel`: for `c : ℂ`, the function
  `z ↦ q 0 + c + Q z` with `Q z = (1 / 2) * H.toQuadraticForm' w`, for
  `w = (complexToRealEuclidean ι).symm z` the complex coordinates of `z`.
* `SymplecticGeometry.RescaledUnitaryCharts.quotientHessianForm`: the real continuous bilinear
  form on `StdSpace ι` of the symmetrised matrix `½ (H + Hᵀ)` in complex coordinates, so that
  `quotientModel` is `z ↦ q 0 + c + ½ F z z` for this form `F`.


## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.quotientHessian_eq`: on a boundaryless manifold,
  where `q` is `C²` at `0` and `x` is the centre of a chart of `D` (`k₀ ≤ k`), `H i j` is the
  value at `(eⱼ, eᵢ)` of the complex-linear part of the derivative at `0` of the flat `∂` of
  `q`, for the structure pushed forward by the chart.
* `IsAsymptoticallyHolomorphic.exists_norm_sub_transpose_le`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: on a boundaryless manifold with `ρ₀ > 0`, for a
  pair of asymptotically holomorphic sequences and `η > 0`, there is `C` such that for `k`
  large, at every centre `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the matrix `H` is within
  `C * k ^ (-1/2)` of its transpose, entry by entry. The second derivative of `q` is symmetric,
  so by `SymplecticGeometry.norm_complexLinearPart_fderiv_flatDelWith_apply_sub_le` only the
  derivative of the pushed-forward structure at `0` breaks the symmetry, and it is
  `O(k ^ (-1/2))`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_fderiv_chartPushforward_zero_le`),
  while `q` is smooth at `0` and `‖fderiv ℝ q 0‖` is bounded
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_flatDbarWith_quotientReading_le`).
  Applied to the swapped pair `fun k y ↦ (s k y).swap`, it gives the same bound where the second
  component dominates.
* `IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: for `ι = Fin 2` and with the hypotheses above and
  `η' > 0`, for `k` large, at such a centre `a` where the complex-linear part of
  `fderiv ℝ (D.quotientDelReading k a (s k)) 0` is bounded below by `η'`, the model is
  `z ↦ q 0 + c + LefschetzModel.quadric (A w)` for a complex-linear automorphism `A` of `ℂ²`.
  Read through `quotientHessian_mulVec`, the lower bound makes `H` bounded below by `η' / 2` in
  the sup norm; once `C * k ^ (-1/2) < η' / 2`, the near symmetry above and
  `Matrix.separatingLeft_associated_toQuadraticForm'_of_le_norm_mulVec` make the bilinear form of
  the quadratic part separating, and `LefschetzModel.exists_linearEquiv_quadric_comp` gives `A`.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiff_quotientModel`,
  `SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientModel`,
  `SymplecticGeometry.RescaledUnitaryCharts.fderiv_fderiv_quotientModel` and
  `SymplecticGeometry.RescaledUnitaryCharts.iteratedFDeriv_three_quotientModel`: the model is
  smooth, its derivative at `z` is `F z`, so it vanishes at `0`, its second derivative is `F` at
  every point, and its third derivative is `0`. The derivative and the smoothness of the
  diagonal `z ↦ B z z` of a bounded bilinear map are Tau Ceti's
  `ContinuousLinearMap.hasFDerivAt_apply_self` and
  `ContinuousLinearMap.contDiff_apply_self`. The third derivative is taken through norms, as in
  the proof of Tau Ceti's private `iteratedFDeriv_three_halfSq`
  (`TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/FlatBoundary/Corrector.lean`).
* `SymplecticGeometry.RescaledUnitaryCharts.jetNormAt_quotientModel_le`: every jet norm of the
  model at `z` is at most `‖q 0 + c‖ + ‖F‖ * (‖z‖ ^ 2 / 2 + ‖z‖ + 1)`.
* `IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientReading_sub_quotientModel_le`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: with the metric `g(v, w) = σ(v, J w)` and
  the hypotheses above, at a centre `y` where `∂` of the pencil quotient also vanishes, the
  error `E = q - quotientModel k y (s k) 0` has `‖fderiv ℝ E 0‖` and `‖fderiv ℝ (fderiv ℝ E) 0‖`
  at most `C * k ^ (-1/2)`. It combines two facts that hold for each fixed `k`:
  * `SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading_zero_eq_flatDbarWith`: where
    `∂` of the pencil quotient vanishes at `y`, the derivative of `q` at `0` is its flat `∂̄`.
    The derivative is the sum of the flat `∂` and the flat `∂̄`
    (`SymplecticGeometry.flatDelWith_add_flatDbarWith`), and the first is the reading of `∂` of
    the pencil quotient
    (`SymplecticGeometry.RescaledUnitaryCharts.norm_quotientDelReading_zero`). The flat `∂̄` is
    the rescaled `∂̄` of the pencil quotient
    (`SymplecticGeometry.RescaledUnitaryCharts.norm_flatDbarWith_comp_chart_symm_zero`), which is
    `O(k ^ (-1/2))`
    (`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_pencilQuotient_le`).
  * `RescaledUnitaryCharts.norm_fderiv_fderiv_quotientReading_sub_quotientModel_le`, in the
    namespace `SymplecticGeometry`:
    where `q` is `C²` at `0`, the second derivative of the error at `0` is bounded by the
    derivatives at `0` of the flat `∂̄` of `q` and of the pushed-forward structure, through
    `SymplecticGeometry.norm_fderiv_fderiv_apply_sub_toLinearMap₂'_le`. These are
    `O(k ^ (-1/2))` by the bounds used for the near symmetry of `H`.
* `IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: with the hypotheses above, on a Hausdorff
  manifold and for a compatible pair and a connection form, there are `R > 0` and `C` such that
  for `k` large, at such a centre `y`, the error `E` satisfies on the ball of radius `R`
  `‖E z‖ ≤ C * (k ^ (-1/2) * ‖z‖ + ‖z‖ ^ 3)`, `‖dE z‖ ≤ C * (k ^ (-1/2) + ‖z‖ ^ 2)` and
  `‖d²E z‖ ≤ C * (k ^ (-1/2) + ‖z‖)`. The third derivative of `E` is that of `q`, bounded on a
  ball where the readings of the components have bounded `3`-jets and the first stays away
  from `0`
  (`IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm`), by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_quotientReading_le`; since
  `E 0 = 0`, `SymplecticGeometry.norm_sub_le_of_norm_iteratedFDeriv_three_le`,
  `SymplecticGeometry.norm_fderiv_le_of_norm_iteratedFDeriv_three_le` and
  `SymplecticGeometry.norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le` carry the bounds at
  `0` out to the ball.
* `SymplecticGeometry.RescaledUnitaryCharts.flatDel_quotientModel` and
  `SymplecticGeometry.RescaledUnitaryCharts.flatDbar_quotientModel`: the symmetrised complex
  Hessian `F z` is complex linear for `J₀`
  (`SymplecticGeometry.RescaledUnitaryCharts.isComplexLinear_quotientHessianForm`), so the
  model is holomorphic for `J₀` and its flat `∂` at `z` is `F z`. For another field `J'` of
  structures, the `∂` and `∂̄` for `J'` move by at most `½ ‖F z‖ ‖J' z - J₀‖`
  (`SymplecticGeometry.norm_flatDelWith_sub_flatDel_le`,
  `SymplecticGeometry.norm_flatDbarWith_sub_flatDbar_le`).
  The coordinates of `F z` on the complex frame are `½ (Hᵀ w + H w)`, so they lie within
  `½ (card ι) ^ 2 * m * ‖z‖` of `H w`, the value at `z` of the complex-linear part of
  `fderiv ℝ u 0`, when the entries of `H - Hᵀ` are at most `m`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_stdFrameCoords_quotientHessianForm_sub_le`).
* `IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_flatDelWith_quotientModel`, in
  the namespace `SymplecticGeometry.RescaledUnitaryCharts`: for a pair that is uniformly
  transverse in the sense of `∂` of the pencil quotient with constants `η` and `η'`, for `k`
  large, at a centre `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient
  vanishes, for every `c` and `‖z‖ ≤ 1`, the flat `∂` of `quotientModel k y (s k) c` for the
  structure pushed forward by the chart has norm at least `η' / 2 * ‖z‖`. The complex-linear
  part of `fderiv ℝ u 0` is bounded below by `η'`
  (`IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart`), `H` is
  nearly symmetric, and the pushed-forward structure is within `O(k ^ (-1/2))` of `J₀`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_chartPushforward_sub_le_of_norm_le_one`).
* `IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: with the hypotheses of the error bounds, there is
  `C` such that, for `k` large, at a centre `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, for
  every `c` and `‖z‖ ≤ 1`, the flat `∂̄` of `quotientModel k y (s k) c` for the structure pushed
  forward by the chart has norm at most `C * k ^ (-1/2) * ‖z‖`. Here `‖F z‖` is at most a
  constant times `‖z‖`, since the `2`-jet of `u` at `0` is bounded
  (`IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_quotientDelReading_le`).


## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10 and §7.4
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Matrix

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- The **complex Hessian of the pencil quotient** at the centre of the chart `D.chart k x`: the
complex matrix whose column `j` is the value, on
`complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1)`, of the complex-linear part, for
`J₀` on `StdSpace ι` and multiplication by `i` on `EuclideanSpace ℂ ι`, of the derivative at `0`
of the reading `D.quotientDelReading k x s` of `∂` of the pencil quotient. -/
noncomputable def quotientHessian (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : Matrix ι ι ℂ :=
  fun i j ↦ complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ (D.quotientDelReading k x s) 0)
    (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1)) i

theorem quotientHessian_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (i j : ι) :
    D.quotientHessian k x s i j =
      complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1)) i :=
  (rfl)

/-- The complex Hessian of the pencil quotient times a vector `w : ι → ℂ` is the value at the
real image `complexToRealEuclidean ι w` of the complex-linear part, for `J₀` and multiplication
by `i`, of the derivative at `0` of `D.quotientDelReading k x s`. -/
theorem quotientHessian_mulVec (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (w : ι → ℂ) :
    D.quotientHessian k x s *ᵥ w = WithLp.ofLp
      (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k x s) 0) (complexToRealEuclidean ι w)) := by
  set A := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ (D.quotientDelReading k x s) 0)
  -- `A` read on `ι → ℂ` through `complexToRealEuclidean ι` is complex linear.
  have hI (u : ι → ℂ) : A (complexToRealEuclidean ι (Complex.I • u)) =
      Complex.I • A (complexToRealEuclidean ι u) := by
    rw [← stdComplexStructure_complexToRealEuclidean, ← stdComplexStructureCLM_apply,
      ← comp_apply, complexLinearPartContinuousLinearMap_smulIEquiv_comp_eq_I_smul
        stdComplexStructureCLM_comp_self, smul_apply]
  -- So is its reading `u` with values in `ι → ℂ`, whose matrix is the complex Hessian.
  have hHA (i j : ι) : D.quotientHessian k x s i j =
      A (complexToRealEuclidean ι (Pi.single j 1)) i := by
    rw [quotientHessian_apply, complexToRealEuclideanIsometry_apply, PiLp.ofLp_single]
  clear_value A
  set u : (ι → ℂ) →ₗ[ℝ] ι → ℂ := (WithLp.linearEquiv 2 ℝ (ι → ℂ)).toLinearMap ∘ₗ
    (A : StdSpace ι →ₗ[ℝ] EuclideanSpace ℂ ι) ∘ₗ
      (complexToRealEuclidean ι : (ι → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι)) with hu_def
  have hu_apply (v : ι → ℂ) : u v = WithLp.ofLp (A (complexToRealEuclidean ι v)) := by
    simp [hu_def]
  have hu (v : ι → ℂ) : u (Complex.I • v) = Complex.I • u v := by
    rw [hu_apply, hu_apply, hI, WithLp.ofLp_smul]
  have hH : D.quotientHessian k x s = LinearMap.toMatrix' (u.complexOfMapISmul hu) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, LinearMap.coe_complexOfMapISmul, hu_apply, hHA]
  rw [hH, LinearMap.toMatrix'_mulVec, LinearMap.coe_complexOfMapISmul, hu_apply]

/-- The **quadratic model of the pencil quotient** at the centre of the chart `D.chart k x`,
shifted by `c : ℂ`: the function `z ↦ q 0 + c + (1 / 2) * H.toQuadraticForm' w` on
`StdSpace ι`, where `q = D.quotientReading k x s`, `H = D.quotientHessian k x s` and
`w = (complexToRealEuclidean ι).symm z` are the complex coordinates of `z`. -/
noncomputable def quotientModel (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (c : ℂ) : StdSpace ι → ℂ :=
  fun z ↦ D.quotientReading k x s 0 + c +
    (1 / 2 : ℂ) * (D.quotientHessian k x s).toQuadraticForm' ((complexToRealEuclidean ι).symm z)

theorem quotientModel_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (c : ℂ) (z : StdSpace ι) :
    D.quotientModel k x s c z = D.quotientReading k x s 0 + c +
      (1 / 2 : ℂ) *
        (D.quotientHessian k x s).toQuadraticForm' ((complexToRealEuclidean ι).symm z) :=
  (rfl)

/-- The quadratic model at the centre takes the value `q 0 + c` there, for
`q = D.quotientReading k x s`. -/
@[simp]
theorem quotientModel_zero (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (c : ℂ) : D.quotientModel k x s c 0 = D.quotientReading k x s 0 + c := by
  simp [quotientModel_def]

/-- **The complex Hessian through the flat `∂`.** Let `M` be boundaryless, `k₀ ≤ k`, and let the
reading `D.quotientReading k x s` of the pencil quotient be `C²` at `0`. Then the entry `(i, j)`
of `D.quotientHessian k x s` is the value at `(eⱼ, eᵢ)`, for
`eₗ = complexToRealEuclideanIsometry ι (EuclideanSpace.single l 1)`, of the complex-linear part,
for `J₀` and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the derivative at `0` of the flat
`∂` of `D.quotientReading k x s`, for the structure `J` pushed forward by the chart. -/
theorem quotientHessian_eq [I.Boundaryless] {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hq2 : ContDiffAt ℝ 2 (D.quotientReading k x s) 0) (i j : ι) :
    D.quotientHessian k x s i j =
      complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
        (fderiv ℝ (flatDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.quotientReading k x s)) 0)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1))
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (D.quotientReading k x s)) 0 :=
    (hq2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hJd := D.differentiableAt_chartPushforward_zero hk x
  rw [quotientHessian_apply,
    (D.hasFDerivAt_quotientDelReading (hasFDerivAt_flatDelWith hJd hdf).differentiableAt).fderiv,
    (isComplexLinear_stdFrameCoords ι ℂ).complexLinearPartContinuousLinearMap_comp, comp_apply,
    stdFrameCoords_apply_apply]

/-- **The complex Hessian of the pencil quotient is nearly symmetric.** Let `M` be boundaryless,
`ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and `η > 0`. There is a
constant `C` such that, for `k` large, at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`,
every entry of the difference of the complex Hessian `D.quotientHessian k y (s k)` and its
transpose has norm at most `C * k ^ (-1/2)`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_sub_transpose_le [I.Boundaryless] (hρ₀ : 0 < ρ₀)
    {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ∀ i j, ‖(D.quotientHessian k y (s k) - (D.quotientHessian k y (s k))ᵀ) i j‖ ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := D.exists_norm_fderiv_flatDbarWith_quotientReading_le hη hs₀ hs₁
  refine ⟨D.bound 1 * C, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0] with
    k hCk hk hk0 y hy hy₁ i j
  obtain ⟨hqs, -, hq⟩ := hCk y hy hy₁
  have hq2 : ContDiffAt ℝ 2 (D.quotientReading k y (s k)) 0 := hqs.of_le (by simp)
  have hdJ := D.norm_fderiv_chartPushforward_zero_le hρ₀ hk hk0 y
  have hb : 0 ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (norm_nonneg (fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0)).trans hdJ
  rw [Matrix.sub_apply, Matrix.transpose_apply, D.quotientHessian_eq hk hq2,
    D.quotientHessian_eq hk hq2]
  refine (norm_complexLinearPart_fderiv_flatDelWith_apply_sub_le
    (D.differentiableAt_chartPushforward_zero hk y)
    (D.chartPushforward_zero_eq hk y) hq2 _ _).trans ?_
  simp only [norm_complexToRealEuclideanIsometry_single_one, mul_one]
  calc _ ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C :=
      mul_le_mul hdJ hq (norm_nonneg _) hb
    _ = D.bound 1 * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-! ### The model as the quadric in linear coordinates -/

/-- **The quadratic model is the quadric in linear coordinates.** Let `M` be boundaryless,
`ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and `η, η' > 0`. For
`k` large, at every point `a` with `η / 2 ≤ ‖s k a‖ ≤ 2 * ‖(s k a).1‖` where the complex-linear
part `L` of the derivative at `0` of the reading `D.quotientDelReading k a (s k)` of `∂` of the
pencil quotient satisfies `η' * ‖v‖ ≤ ‖L v‖` for every `v`, there is a complex-linear
automorphism `A` of `ℂ²` such that for every `c : ℂ` the quadratic model
`D.quotientModel k a (s k) c` is `z ↦ q 0 + c + quadric (A w)`, for
`q = D.quotientReading k a (s k)` and `w = (complexToRealEuclidean (Fin 2)).symm z`. -/
theorem IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) (hρ₀ : 0 < ρ₀) {η η' : ℝ} (hη : 0 < η)
    (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖s k a‖ → ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
      (∀ v, η' * ‖v‖ ≤
        ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM (Fin 2))
          (Complex.smulIEquiv (EuclideanSpace ℂ (Fin 2)) :
            EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
          (fderiv ℝ (D.quotientDelReading k a (s k)) 0) v‖) →
      ∃ A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), ∀ c z, D.quotientModel k a (s k) c z =
        D.quotientReading k a (s k) 0 + c +
          LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)) := by
  obtain ⟨C, hC⟩ := IsAsymptoticallyHolomorphic.exists_norm_sub_transpose_le D hρ₀ hη hs₀ hs₁
  filter_upwards [hC, Real.eventually_mul_rpow_neg_half_lt C (half_pos hη')]
    with k hCk hk a ha ha₁ hL
  set H := D.quotientHessian k a (s k)
  -- The lower bound on the complex-linear part gives `η' / 2 * ‖w‖ ≤ ‖H *ᵥ w‖` in the sup
  -- norm on `Fin 2 → ℂ`, through `quotientHessian_mulVec`.
  have hH (w : Fin 2 → ℂ) : η' / 2 * ‖w‖ ≤ ‖H *ᵥ w‖ := by
    set x := complexLinearPartContinuousLinearMap (stdComplexStructureCLM (Fin 2))
      (Complex.smulIEquiv (EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
      (fderiv ℝ (D.quotientDelReading k a (s k)) 0) (complexToRealEuclidean (Fin 2) w)
    have hw : ‖w‖ ≤ ‖complexToRealEuclidean (Fin 2) w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        simpa using norm_complexToRealEuclidean_symm_apply_le (complexToRealEuclidean (Fin 2) w) i
    have hx : ‖x‖ ≤ 2 * ‖WithLp.ofLp x‖ := by
      simpa using PiLp.norm_le_card_mul_of_norm_apply_le (x := x)
        fun i ↦ norm_le_pi_norm (WithLp.ofLp x) i
    rw [D.quotientHessian_mulVec]
    nlinarith [hL (complexToRealEuclidean (Fin 2) w)]
  have hsep := H.separatingLeft_associated_toQuadraticForm'_of_le_norm_mulVec hH (hCk a ha ha₁)
    (by rw [Fintype.card_fin]; push_cast; linarith)
  obtain ⟨A, hA⟩ := LefschetzModel.exists_linearEquiv_quadric_comp
    ((1 / 2 : ℂ) • H.toQuadraticForm') (by
      rw [map_smul]
      exact fun v hv ↦ hsep v fun w ↦ by simpa using hv w)
  refine ⟨A, fun c z ↦ ?_⟩
  rw [quotientModel_def, ← Function.comp_apply (f := LefschetzModel.quadric), ← hA,
    _root_.smul_apply, smul_eq_mul]

/-! ### Calculus of the quadratic model -/

/-- The **symmetrised complex Hessian** of the pencil quotient at the centre of the chart
`D.chart k x`, as a real continuous bilinear form on `StdSpace ι`: the symmetrisation
`ContinuousLinearMap.symmetrizeBilinear` of the form `β a v = H.toLinearMap₂' (w a) (w v)`, for
`H = D.quotientHessian k x s` and `w = (complexToRealEuclidean ι).symm` the complex coordinates.
By `SymplecticGeometry.RescaledUnitaryCharts.quotientHessianForm_apply`, its value at `(a, v)` is
`½ (β a v + β v a)`. -/
noncomputable def quotientHessianForm (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ :=
  (symmetrizeBilinear ((LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ι → ℂ) →ₗ[ℝ] ℂ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      (Matrix.toLinearMap₂' ℂ (D.quotientHessian k x s)).restrictScalars₁₂ ℝ ℝ)).bilinearComp
    ((complexToRealEuclidean ι).symm : StdSpace ι →L[ℝ] ι → ℂ)
    ((complexToRealEuclidean ι).symm : StdSpace ι →L[ℝ] ι → ℂ))).val

/-- The symmetrised complex Hessian at `(a, v)` is `½ (β a v + β v a)`, for
`β a v = H.toLinearMap₂' (w a) (w v)`, `H = D.quotientHessian k x s` and
`w = (complexToRealEuclidean ι).symm`. -/
theorem quotientHessianForm_apply (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (a v : StdSpace ι) :
    D.quotientHessianForm k x s a v =
      2⁻¹ * (Matrix.toLinearMap₂' ℂ (D.quotientHessian k x s) ((complexToRealEuclidean ι).symm a)
        ((complexToRealEuclidean ι).symm v) + Matrix.toLinearMap₂' ℂ (D.quotientHessian k x s)
          ((complexToRealEuclidean ι).symm v) ((complexToRealEuclidean ι).symm a)) := by
  rw [quotientHessianForm, symmetrizeBilinear_apply]
  simp [Complex.real_smul, mul_add]

/-- The symmetrised complex Hessian is a symmetric bilinear form. -/
theorem quotientHessianForm_comm (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (a v : StdSpace ι) :
    D.quotientHessianForm k x s a v = D.quotientHessianForm k x s v a :=
  (mem_symmetricBilinearMaps _ _ _ _).1 (symmetrizeBilinear _).property a v

/-- The quadratic model at `z` is `q 0 + c + ½ F z z`, for `q = D.quotientReading k x s` and
`F = D.quotientHessianForm k x s` the symmetrised complex Hessian. -/
theorem quotientModel_eq_quotientHessianForm (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) (z : StdSpace ι) :
    D.quotientModel k x s c z = D.quotientReading k x s 0 + c +
      2⁻¹ * D.quotientHessianForm k x s z z := by
  rw [quotientModel_def, quotientHessianForm_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply]
  ring

/-- The derivative of the quadratic model at `z` is `v ↦ F z v`, for
`F = D.quotientHessianForm k x s` the symmetrised complex Hessian. -/
theorem hasFDerivAt_quotientModel (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) (z : StdSpace ι) :
    HasFDerivAt (D.quotientModel k x s c) (D.quotientHessianForm k x s z) z := by
  set F := D.quotientHessianForm k x s
  rw [funext (D.quotientModel_eq_quotientHessianForm k x s c)]
  convert ((F.hasFDerivAt_apply_self z).const_mul (2⁻¹ : ℂ)).const_add _ using 1
  ext v
  simp [F, D.quotientHessianForm_comm k x s v z]
  ring

/-- The derivative of the quadratic model is the symmetrised complex Hessian
`D.quotientHessianForm k x s`. -/
@[simp]
theorem fderiv_quotientModel (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) :
    fderiv ℝ (D.quotientModel k x s c) = D.quotientHessianForm k x s :=
  funext fun z ↦ (D.hasFDerivAt_quotientModel k x s c z).fderiv

/-- The quadratic model is smooth: it is a constant plus a continuous quadratic function. -/
theorem contDiff_quotientModel {n : WithTop ℕ∞} (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) :
    ContDiff ℝ n (D.quotientModel k x s c) := by
  rw [funext (D.quotientModel_eq_quotientHessianForm k x s c)]
  exact contDiff_const.add (contDiff_const.mul (D.quotientHessianForm k x s).contDiff_apply_self)

/-- The quadratic model is critical at the centre. -/
theorem fderiv_quotientModel_zero (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) :
    fderiv ℝ (D.quotientModel k x s c) 0 = 0 := by
  rw [fderiv_quotientModel, map_zero]

/-- The second derivative of the quadratic model is constant, equal at every point to the
symmetrised complex Hessian `D.quotientHessianForm k x s`. -/
theorem fderiv_fderiv_quotientModel (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) (z : StdSpace ι) :
    fderiv ℝ (fderiv ℝ (D.quotientModel k x s c)) z = D.quotientHessianForm k x s := by
  rw [fderiv_quotientModel, ContinuousLinearMap.fderiv]

/-- The third derivative of the quadratic model vanishes everywhere. -/
@[simp]
theorem iteratedFDeriv_three_quotientModel (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) (z : StdSpace ι) :
    iteratedFDeriv ℝ 3 (D.quotientModel k x s c) z = 0 :=
  congrFun (iteratedFDeriv_eq_zero_of_fderiv_fderiv_eq_const
    (D.fderiv_fderiv_quotientModel k x s c) (by norm_num)) z

/-- **The jets of the quadratic model.** Every jet norm of the quadratic model at `z` is at most
`‖q 0 + c‖ + ‖F‖ * (‖z‖ ^ 2 / 2 + ‖z‖ + 1)`, for `q = D.quotientReading k x s` and
`F = D.quotientHessianForm k x s` the symmetrised complex Hessian. -/
theorem jetNormAt_quotientModel_le (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (c : ℂ) (r : ℕ) (z : StdSpace ι) :
    jetNormAt ℝ r (D.quotientModel k x s c) z ≤ ‖D.quotientReading k x s 0 + c‖ +
      ‖D.quotientHessianForm k x s‖ * (‖z‖ ^ 2 / 2 + ‖z‖ + 1) := by
  set F := D.quotientHessianForm k x s
  have hF : 0 ≤ ‖F‖ := norm_nonneg F
  have hv : ‖D.quotientModel k x s c z‖ ≤ ‖D.quotientReading k x s 0 + c‖ + ‖F‖ * ‖z‖ ^ 2 / 2 := by
    rw [quotientModel_eq_quotientHessianForm]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have := F.le_opNorm₂ z z
    linarith
  have hz := norm_nonneg z
  cases r with
  | zero =>
    rw [jetNormAt_zero]
    nlinarith
  | succ r =>
    rw [jetNormAt_succ, fderiv_quotientModel]
    have h₁ := jetNormAt_continuousLinearMap_le F r z
    have h₂ := F.le_opNorm z
    nlinarith

/-! ### `∂` and `∂̄` of the quadratic model -/

/-- The symmetrised complex Hessian at `z` is complex linear for `J₀` and multiplication by `i`
on `ℂ`: `F z (J₀ v) = i * F z v`, for `F = D.quotientHessianForm k x s`. -/
theorem isComplexLinear_quotientHessianForm (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) :
    IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (D.quotientHessianForm k x s z : StdSpace ι →ₗ[ℝ] ℂ) := by
  refine isComplexLinear_iff.2 (LinearMap.ext fun v ↦ ?_)
  simp [AlmostComplexStructure.ofComplexModule_apply, quotientHessianForm_apply]
  ring

/-- The flat `∂` of the quadratic model at `z` is the symmetrised complex Hessian at `z`. -/
@[simp]
theorem flatDel_quotientModel (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (c : ℂ) (z : StdSpace ι) :
    flatDel (D.quotientModel k x s c) z = D.quotientHessianForm k x s z := by
  rw [flatDel_eq, fderiv_quotientModel]
  refine IsComplexLinear.complexLinearPartContinuousLinearMap_smulIEquiv_eq ?_
  rw [coe_stdComplexStructureCLM]
  exact D.isComplexLinear_quotientHessianForm k x s z

/-- The quadratic model is holomorphic for `J₀`: its flat `∂̄` vanishes at every point. -/
@[simp]
theorem flatDbar_quotientModel (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (c : ℂ) (z : StdSpace ι) : flatDbar (D.quotientModel k x s c) z = 0 := by
  rw [flatDbar_eq, fderiv_quotientModel]
  refine IsComplexLinear.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq_zero ?_
  rw [coe_stdComplexStructureCLM]
  exact D.isComplexLinear_quotientHessianForm k x s z

/-- The coordinates `stdFrameCoords ι ℂ` of the symmetrised complex Hessian at `z`: the `i`-th
one is `½ ((w ᵥ* H) i + (H *ᵥ w) i)`, for `H = D.quotientHessian k x s` and
`w = (complexToRealEuclidean ι).symm z` the complex coordinates of `z`. -/
theorem stdFrameCoords_quotientHessianForm_apply (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι) (i : ι) :
    stdFrameCoords ι ℂ (D.quotientHessianForm k x s z) i =
      2⁻¹ * (((complexToRealEuclidean ι).symm z ᵥ* D.quotientHessian k x s) i +
        (D.quotientHessian k x s *ᵥ (complexToRealEuclidean ι).symm z) i) := by
  rw [stdFrameCoords_apply_apply, quotientHessianForm_apply, complexToRealEuclideanIsometry_apply,
    PiLp.ofLp_single, ContinuousLinearEquiv.symm_apply_apply]
  simp [Matrix.toLinearMap₂'_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_comm]

/-- **The coordinates of the symmetrised complex Hessian against the complex Hessian.** If every
entry of `H - Hᵀ`, for `H = D.quotientHessian k x s`, has norm at most `m`, then the coordinates
`stdFrameCoords ι ℂ (F z)` of the symmetrised complex Hessian at `z` are within
`½ (card ι) ^ 2 * m * ‖z‖` of `A z`, for `A` the complex-linear part, for `J₀` and multiplication
by `i`, of the derivative at `0` of the reading `D.quotientDelReading k x s` of `∂` of the pencil
quotient. -/
theorem norm_stdFrameCoords_quotientHessianForm_sub_le {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {m : ℝ}
    (hm : ∀ i j, ‖(D.quotientHessian k x s - (D.quotientHessian k x s)ᵀ) i j‖ ≤ m)
    (z : StdSpace ι) :
    ‖stdFrameCoords ι ℂ (D.quotientHessianForm k x s z) -
        complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
          (fderiv ℝ (D.quotientDelReading k x s) 0) z‖ ≤
      2⁻¹ * (Fintype.card ι ^ 2 * m * ‖z‖) := by
  set H := D.quotientHessian k x s
  set w := (complexToRealEuclidean ι).symm z
  have hAz : complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
      (fderiv ℝ (D.quotientDelReading k x s) 0) z = WithLp.toLp 2 (H *ᵥ w) := by
    rw [D.quotientHessian_mulVec, ContinuousLinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]
  rw [hAz]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  have hi (i : ι) : ‖(stdFrameCoords ι ℂ (D.quotientHessianForm k x s z) -
      WithLp.toLp 2 (H *ᵥ w)) i‖ ≤ 2⁻¹ * (Fintype.card ι * m * ‖z‖) := by
    have he : (stdFrameCoords ι ℂ (D.quotientHessianForm k x s z) - WithLp.toLp 2 (H *ᵥ w)) i =
        2⁻¹ * ∑ j, w j * (H - Hᵀ) j i := by
      rw [PiLp.sub_apply, stdFrameCoords_quotientHessianForm_apply, PiLp.toLp_apply]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ j, w j * H i j = ∑ j, H i j * w j from
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
      ring
    rw [he, norm_mul, norm_inv, Complex.norm_ofNat]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖w j * (H - Hᵀ) j i‖ ≤ ∑ _j : ι, ‖z‖ * m := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (norm_complexToRealEuclidean_symm_apply_le z j) (hm j i)
            (norm_nonneg _) (norm_nonneg _)
      _ = Fintype.card ι * m * ‖z‖ := by simp; ring
  calc ∑ i, ‖(stdFrameCoords ι ℂ (D.quotientHessianForm k x s z) - WithLp.toLp 2 (H *ᵥ w)) i‖
      ≤ ∑ _i : ι, 2⁻¹ * (Fintype.card ι * m * ‖z‖) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = 2⁻¹ * (Fintype.card ι ^ 2 * m * ‖z‖) := by simp; ring

/-! ### The error of the model at the centre -/

omit [DecidableEq ι] in
/-- At a point `y` where `∂` of the pencil quotient vanishes, the derivative at `0` of the
reading `q = D.quotientReading k y s` is the flat `∂̄` `SymplecticGeometry.flatDbarWith` at `0`
of `q` for the structure pushed forward by the chart. -/
theorem fderiv_quotientReading_zero_eq_flatDbarWith
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {y : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hdel : J.delFunction (pencilQuotient k s) y = 0) :
    fderiv ℝ (D.quotientReading k y s) 0 =
      flatDbarWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
        (D.quotientReading k y s) 0 := by
  classical
  set J' := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  have hJ0 : J' 0 = stdComplexStructureCLM ι := D.chartPushforward_zero_eq hk y
  have hdel0 : flatDelWith J' (D.quotientReading k y s) 0 = 0 := by
    rw [← norm_eq_zero, flatDelWith_def, hJ0, ← flatDel_eq,
      ← D.norm_quotientDelReading_zero_eq_norm_flatDel hk,
      D.norm_quotientDelReading_zero hg hk hk0, hdel]
    simp
  rw [← flatDelWith_add_flatDbarWith J', hdel0, zero_add]

/-- Where the reading `q = D.quotientReading k x s` is `C²` at `0`, the second derivative at
`0` of the error `q - D.quotientModel k x s c` has norm at most
`(2 + card ι) * (‖d(∂̄_{J'} q)₀‖ + ‖dJ'₀‖ * ‖dq₀‖)`, for `∂̄_{J'}` the flat `∂̄` for `J'`. -/
theorem norm_fderiv_fderiv_quotientReading_sub_quotientModel_le [I.Boundaryless] {k : ℕ}
    (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y} (c : ℂ)
    (hq2 : ContDiffAt ℝ 2 (D.quotientReading k x s) 0) :
    ‖fderiv ℝ (fderiv ℝ (D.quotientReading k x s - D.quotientModel k x s c)) 0‖ ≤
      (2 + Fintype.card ι : ℝ) *
        (‖fderiv ℝ (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (D.quotientReading k x s)) 0‖ +
          ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0‖ *
            ‖fderiv ℝ (D.quotientReading k x s) 0‖) := by
  rw [TauCeti.fderiv_fderiv_sub hq2 (D.contDiff_quotientModel k x s c).contDiffAt]
  refine opNorm_le_bound₂ _ (by positivity) fun a v ↦ ?_
  rw [sub_apply, sub_apply, fderiv_fderiv_quotientModel, quotientHessianForm_apply]
  exact norm_fderiv_fderiv_apply_sub_toLinearMap₂'_le
    (D.differentiableAt_chartPushforward_zero hk x)
    (D.chartPushforward_zero_eq hk x) hq2 (D.quotientHessian_eq hk hq2) a v

/-- **The error of the quadratic model at a critical point.** Let `M` be boundaryless with the
metric `g(v, w) = σ(v, J w)`, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic
sequences and `η > 0`. There is a constant `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, the error
`E = D.quotientReading k y (s k) - D.quotientModel k y (s k) 0` has first and second derivatives
at `0` of norm at most `C * k ^ (-1/2)`. Applied to the swapped pair `fun k y ↦ (s k y).swap`, it
gives the same bounds where the second component dominates. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientReading_sub_quotientModel_le
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      J.delFunction (pencilQuotient k (s k)) y = 0 →
      ‖fderiv ℝ (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) 0‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ‖fderiv ℝ (fderiv ℝ (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0)) 0‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := D.exists_norm_fderiv_flatDbarWith_quotientReading_le hη hs₀ hs₁
  obtain ⟨C₂, hC₂⟩ := D.exists_norm_zeroOnePart_pencilQuotient_le hg hη hs₀ hs₁
  refine ⟨max C₂ ((2 + Fintype.card ι) * (C₁ + D.bound 1 * C₁)), ?_⟩
  filter_upwards [hC₁, hC₂, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0] with
    k hCk hCk₂ hk hk0 y hy hy₁ hdel
  obtain ⟨hqs, hdq, hq⟩ := hCk y hy hy₁
  have hq2 : ContDiffAt ℝ 2 (D.quotientReading k y (s k)) 0 := hqs.of_le (by simp)
  have hdJ := D.norm_fderiv_chartPushforward_zero_le hρ₀ hk hk0 y
  set q := D.quotientReading k y (s k)
  have hkr : 0 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  constructor
  · -- The model is critical at `0`, and the derivative of `q` there is its rescaled `∂̄`.
    rw [fderiv_sub (hq2.differentiableAt (by norm_num))
        ((D.contDiff_quotientModel (n := 1) k y (s k) 0).differentiable one_ne_zero 0),
      fderiv_quotientModel_zero, sub_zero,
      D.fderiv_quotientReading_zero_eq_flatDbarWith hg hk hk0 hdel,
      funext (D.quotientReading_eq_pencilQuotient k y (s k)),
      D.norm_flatDbarWith_comp_chart_symm_zero hg hk hk0]
    exact (hCk₂ y hy hy₁).trans (by gcongr; exact le_max_left _ _)
  · refine (D.norm_fderiv_fderiv_quotientReading_sub_quotientModel_le hk 0 hq2).trans ?_
    have h1 : ‖fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0‖ *
        ‖fderiv ℝ q 0‖ ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C₁ :=
      mul_le_mul hdJ hq (norm_nonneg _)
        ((norm_nonneg (fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0)).trans
          hdJ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hkr)
    calc _ ≤ (2 + Fintype.card ι : ℝ) * (C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) +
          D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C₁) :=
          mul_le_mul_of_nonneg_left (add_le_add hdq h1) (by positivity)
      _ = _ := by ring

/-! ### The error of the model near the centre -/

/-- **The error of the quadratic model near a critical point.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and
`η > 0`. There are `R > 0` and `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, the error
`E = D.quotientReading k y (s k) - D.quotientModel k y (s k) 0` satisfies, at every `z` of the
ball of radius `R`, `‖E z‖ ≤ C * (k ^ (-1/2) * ‖z‖ + ‖z‖ ^ 3)`,
`‖fderiv ℝ E z‖ ≤ C * (k ^ (-1/2) + ‖z‖ ^ 2)` and
`‖iteratedFDeriv ℝ 2 E z‖ ≤ C * (k ^ (-1/2) + ‖z‖)`. Applied to the swapped pair
`fun k y ↦ (s k y).swap`, it gives the same bounds where the second component dominates. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R,
        ‖(D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) * ‖z‖ + ‖z‖ ^ 3) ∧
          ‖fderiv ℝ (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) + ‖z‖ ^ 2) ∧
          ‖iteratedFDeriv ℝ 2 (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) + ‖z‖) := by
  obtain ⟨C₀, hC₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientReading_sub_quotientModel_le D hg hρ₀
      hη hs₀ hs₁
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₀, hR₀, B, -, hB⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm D hg hJ
      hα hρ₀ hη4 hs₀ hs₁ 3
  obtain ⟨Q, hQ0, hQ⟩ := D.exists_jetNormAt_quotientReading_le 3 (half_pos hη4) B
  -- On the ball of radius `R`, the readings have bounded `3`-jets and the first stays away
  -- from `0`.
  set R := min 1 R₀
  have hR1 : R ≤ 1 := min_le_left _ _
  set C := max C₀ 0
  refine ⟨R, lt_min one_pos hR₀, 2 * C + Q, ?_⟩
  filter_upwards [hC₀, hB] with k hCk hkB y hy hy₁ hdel z hz
  set q := D.quotientReading k y (s k)
  set Er := q - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hy₀ : η / 4 ≤ ‖(s k y).1‖ := by linarith
  -- The error is `C³` on the ball, with third derivative that of `q`, at most `Q`.
  have hE : ∀ w ∈ Metric.ball (0 : StdSpace ι) R,
      ContDiffAt ℝ 3 Er w ∧ ‖iteratedFDeriv ℝ 3 Er w‖ ≤ Q := by
    intro w hw
    obtain ⟨hc₀, hc₁, hj₀, hj₁, hlw⟩ :=
      hkB y hy₀ w (Metric.ball_subset_ball (min_le_right _ _) hw)
    have h3₀ : ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s k y).1) w := hc₀.of_le (by simp)
    have h3₁ : ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s k y).2) w := hc₁.of_le (by simp)
    have hq3 : ContDiffAt ℝ 3 q w := D.contDiffAt_quotientReading h3₀ h3₁
      (norm_pos_iff.1 ((half_pos hη4).trans_le hlw))
    have hm3 : ContDiffAt ℝ 3 (D.quotientModel k y (s k) 0) w :=
      (D.contDiff_quotientModel k y (s k) 0).contDiffAt
    refine ⟨hq3.sub hm3, ?_⟩
    rw [iteratedFDeriv_sub_apply hq3 hm3, iteratedFDeriv_three_quotientModel, sub_zero]
    exact (norm_iteratedFDeriv_le_jetNormAt le_rfl q w).trans (hQ h3₀ h3₁ hj₀ hj₁ hlw)
  -- The bounds at the centre.
  obtain ⟨ha, hb⟩ := hCk y hy hy₁ hdel
  have ha' : ‖fderiv ℝ Er 0‖ ≤ C * κ := ha.trans (by gcongr; exact le_max_left _ _)
  have hb' : ‖iteratedFDeriv ℝ 2 Er 0‖ ≤ C * κ := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
    exact hb.trans (by gcongr; exact le_max_left _ _)
  have hE0 : Er 0 = 0 := by simp [Er, q]
  -- They are carried to `z` along the closed ball of radius `‖z‖`.
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hsub : Metric.closedBall (0 : StdSpace ι) ‖z‖ ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hzR
  have hf3 : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) ‖z‖, ContDiffAt ℝ 3 Er w :=
    fun w hw ↦ (hE w (hsub hw)).1
  have hA : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) ‖z‖, ‖iteratedFDeriv ℝ 3 Er w‖ ≤ Q :=
    fun w hw ↦ (hE w (hsub hw)).2
  have hzc : z ∈ Metric.closedBall (0 : StdSpace ι) ‖z‖ := by simp
  have h2 := norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le (k := 2) hf3 hb' hA hzc
  have h1 := norm_fderiv_le_of_norm_iteratedFDeriv_three_le hf3 ha' hb' hA hzc
  have h0 := norm_sub_le_of_norm_iteratedFDeriv_three_le hf3 ha' hb' hA hzc
  rw [hE0, sub_zero] at h0
  have hC : 0 ≤ C := le_max_right _ _
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz1 : ‖z‖ ≤ 1 := hzR.le.trans hR1
  have hCκz : C * κ * ‖z‖ ≤ C * κ := mul_le_of_le_one_right (by positivity) hz1
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩
  · have : C * κ * ‖z‖ * ‖z‖ ≤ C * κ * ‖z‖ := mul_le_of_le_one_right (by positivity) hz1
    nlinarith [mul_nonneg hC (pow_nonneg hz0 3), mul_nonneg (mul_nonneg hQ0 hκ) hz0]
  · nlinarith [mul_nonneg hQ0 (pow_nonneg hz0 2), mul_nonneg hC hκ]
  · nlinarith [mul_nonneg hQ0 hz0, mul_nonneg hC hκ]

/-! ### `∂` and `∂̄` of the quadratic model for the structure read in the chart -/

/-- **`∂` of the quadratic model grows linearly.** Let `M` be boundaryless with the metric
`g(v, w) = σ(v, J w)`, `ρ₀ > 0`, and let the pair `s = (s⁰, s¹)` of asymptotically holomorphic
sequences be uniformly transverse in the sense of `∂` of the pencil quotient with constants
`η > 0` and `η' > 0`. Then for `k` large, at every point `y` with
`η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every `c : ℂ` and
every `z` with `‖z‖ ≤ 1`, the flat `∂` of the quadratic model `D.quotientModel k y (s k) c` at
`z`, for the structure `J` pushed forward by the chart `D.chart k y`, has norm at least
`η' / 2 * ‖z‖`. Applied to the swapped pair `fun k y ↦ (s k y).swap`, it gives the same bound
where the second component dominates. -/
theorem IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_flatDelWith_quotientModel
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hρ₀ : 0 < ρ₀) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      J.delFunction (pencilQuotient k (s k)) y = 0 → ∀ (c : ℂ) (z : StdSpace ι), ‖z‖ ≤ 1 →
        η' / 2 * ‖z‖ ≤ ‖flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
          (D.quotientModel k y (s k) c) z‖ := by
  obtain ⟨C₁, hC₁⟩ := IsAsymptoticallyHolomorphic.exists_norm_sub_transpose_le D hρ₀ hη hs₀ hs₁
  filter_upwards [hC₁,
    IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_complexLinearPart
      D hg hη hη' one_pos hs₀ hs₁ ht, Filter.eventually_ge_atTop k₀,
    Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt (2⁻¹ * (Fintype.card ι ^ 2 * C₁)) (by positivity :
      0 < η' / 4),
    Real.eventually_mul_rpow_neg_half_lt (max (D.bound 1) 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with k hTk hAk hk hkρ hsm₁ hsm₂ y hy hy₁ hdel c z hz
  set F := D.quotientHessianForm k y (s k)
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  -- `∂` of the quotient vanishes at `y`, so the complex-linear part `A` is bounded below by `η'`.
  have hA :=
    hAk y hy hy₁ (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero hdel 1) z
  -- The symmetrised Hessian at `z` is within `η' / 4 * ‖z‖` of `A z`.
  have hd := D.norm_stdFrameCoords_quotientHessianForm_sub_le (hTk y (by linarith) hy₁) z
  have hd' : 2⁻¹ * (Fintype.card ι ^ 2 * (C₁ * κ) * ‖z‖) ≤ η' / 4 * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hsm₁.le hz0
    linarith
  have hF : 3 * η' / 4 * ‖z‖ ≤ ‖F z‖ := by
    rw [← norm_stdFrameCoords_of_isComplexLinear
      (D.isComplexLinear_quotientHessianForm k y (s k) z)]
    have := norm_sub_norm_le
      (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (D.quotientDelReading k y (s k)) 0) z) (stdFrameCoords ι ℂ (F z))
    rw [norm_sub_rev] at this
    linarith
  -- The pushed-forward structure is within `1 / 2` of `J₀` at `z`.
  have hJ := D.norm_chartPushforward_sub_le_of_norm_le_one hk y
    (mem_ball_zero_iff.2 (hz.trans_lt hkρ)) hz
  have hW := norm_flatDelWith_sub_flatDel_le
    (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) (D.quotientModel k y (s k) c) z
  rw [flatDel_quotientModel, fderiv_quotientModel] at hW
  have hW' : ‖flatDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
      (D.quotientModel k y (s k) c) z - F z‖ ≤ ‖F z‖ / 4 := by
    refine hW.trans ?_
    have := mul_le_mul_of_nonneg_left (hJ.trans hsm₂.le) (norm_nonneg (F z))
    linarith
  have := norm_sub_norm_le (F z) (flatDelWith (J.chartPushforward
    (D.chart k y).toOpenPartialHomeomorph) (D.quotientModel k y (s k) c) z)
  rw [norm_sub_rev] at this
  nlinarith

/-- **`∂̄` of the quadratic model is small.** Let `M` be a Hausdorff boundaryless manifold with
the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form, `ρ₀ > 0`,
`s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and `η > 0`. There is a constant `C`
such that, for `k` large, at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, for every
`c : ℂ` and every `z` with `‖z‖ ≤ 1`, the flat `∂̄` of the quadratic model
`D.quotientModel k y (s k) c` at `z`, for the structure `J` pushed forward by the chart
`D.chart k y`, has norm at most `C * k ^ (-1/2) * ‖z‖`. Applied to the swapped pair
`fun k y ↦ (s k y).swap`, it gives the same bound where the second component dominates. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ∀ (c : ℂ) (z : StdSpace ι), ‖z‖ ≤ 1 →
        ‖flatDbarWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
          (D.quotientModel k y (s k) c) z‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) * ‖z‖ := by
  obtain ⟨C₁, hC₁⟩ := IsAsymptoticallyHolomorphic.exists_norm_sub_transpose_le D hρ₀ hη hs₀ hs₁
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₀, hR₀, Cu, hCu0, hCu⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_quotientDelReading_le D hg hJ hα hρ₀
      hη4 hs₀ hs₁
  set Cb := max (D.bound 1) 0
  refine ⟨2⁻¹ * (Cu + 1) * Cb, ?_⟩
  filter_upwards [hC₁, hCu, Filter.eventually_ge_atTop k₀,
    Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt (2⁻¹ * (Fintype.card ι ^ 2 * C₁)) one_pos]
    with k hTk hku hk hkρ hsm y hy hy₁ c z hz
  set F := D.quotientHessianForm k y (s k)
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  set u := D.quotientDelReading k y (s k)
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  -- The derivative of `u` at `0` is bounded by its `2`-jet norm, at most `Cu`.
  have hdu : ‖fderiv ℝ u 0‖ ≤ Cu :=
    (norm_fderiv_le_jetNormAt (by norm_num) u 0).trans
      (hku y (by linarith) 0 (Metric.mem_ball_self hR₀)).2
  set A := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ u 0)
  have hAz : ‖A z‖ ≤ Cu * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right ((norm_complexLinearPartContinuousLinearMap_le
      (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp [norm_smul]) _).trans hdu) hz0)
  -- The symmetrised Hessian at `z` is within `‖z‖` of `A z`.
  have hd := D.norm_stdFrameCoords_quotientHessianForm_sub_le (hTk y hy hy₁) z
  have hd' : 2⁻¹ * (Fintype.card ι ^ 2 * (C₁ * κ) * ‖z‖) ≤ ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hsm.le hz0
    linarith
  have hF : ‖F z‖ ≤ (Cu + 1) * ‖z‖ := by
    rw [← norm_stdFrameCoords_of_isComplexLinear
      (D.isComplexLinear_quotientHessianForm k y (s k) z)]
    have := norm_le_norm_add_norm_sub' (stdFrameCoords ι ℂ (F z)) (A z)
    linarith
  -- The pushed-forward structure is within `Cb * κ` of `J₀` at `z`.
  have hJz := D.norm_chartPushforward_sub_le_of_norm_le_one hk y
    (mem_ball_zero_iff.2 (hz.trans_lt hkρ)) hz
  -- The flat `∂̄` of the model for `J₀` vanishes.
  have hW := norm_flatDbarWith_sub_flatDbar_le
    (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) (D.quotientModel k y (s k) c) z
  rw [flatDbar_quotientModel, sub_zero, fderiv_quotientModel] at hW
  refine hW.trans ?_
  calc 2⁻¹ * (‖F z‖ * ‖J.chartPushforward (D.chart k y).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖) ≤ 2⁻¹ * ((Cu + 1) * ‖z‖ * (Cb * κ)) := by
        gcongr
    _ = 2⁻¹ * (Cu + 1) * Cb * κ * ‖z‖ := by ring


end RescaledUnitaryCharts

end SymplecticGeometry

end
