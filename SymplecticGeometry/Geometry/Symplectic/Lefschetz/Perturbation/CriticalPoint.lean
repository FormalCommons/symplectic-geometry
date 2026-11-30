/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.Bilinear
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Cutoff
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Model
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import SymplecticGeometry.Analysis.Matrix.QuadraticForm
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear

/-!
# The quadratic model of the pencil quotient at a point

For rescaled unitary charts `D` and a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, let
`q = D.quotientReading k x s` be the reading of the pencil quotient in the chart centred at `x`
and `u = D.quotientDelReading k x s` the reading of its `∂`. This file defines the quadratic
model of `q` at the centre, the function that the perturbation near a critical point of the
pencil quotient makes `q` equal to, shows that the matrix of its quadratic part is nearly
symmetric, works out the derivatives of the model, bounds the error
`q - quotientModel` and its first two derivatives near a critical point, and gives the change
of the second component that makes `q` equal to the model near the centre. Finally it bounds
`∂` and `∂̄` of the model for the structure `J` read in the chart.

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
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_dbarFun_quotientReading_le`).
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
* `IsAsymptoticallyHolomorphic.exists_norm_fderiv_quotientReading_sub_quotientModel_le`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: with the metric `g(v, w) = σ(v, J w)` and
  the hypotheses above, at a centre `y` where `∂` of the pencil quotient also vanishes, the
  error `E = q - quotientModel k y (s k) 0` has `‖fderiv ℝ E 0‖` and `‖fderiv ℝ (fderiv ℝ E) 0‖`
  at most `C * k ^ (-1/2)`. It combines two facts that hold for each fixed `k`:
  * `SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading_zero_eq_dbarFun`: where `∂`
    of the pencil quotient vanishes at `y`, the derivative of `q` at `0` is its flat `∂̄`.
    The derivative is the sum of the flat `∂` and the flat `∂̄`
    (`SymplecticGeometry.flatDelWith_add_flatDbarWith`), and the first is the reading of `∂` of
    the pencil quotient
    (`SymplecticGeometry.RescaledUnitaryCharts.norm_quotientDelReading_zero`). The flat `∂̄` is
    the rescaled `∂̄` of the pencil quotient
    (`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFun_comp_chart_symm_zero`), which is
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
  ball where the readings of the components have bounded `3`-jets
  (`IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le`) and the first stays away from `0`
  (`IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`), by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_quotientReading_le`; since
  `E 0 = 0`, `SymplecticGeometry.norm_sub_le_of_norm_iteratedFDeriv_three_le`,
  `SymplecticGeometry.norm_fderiv_le_of_norm_iteratedFDeriv_three_le` and
  `SymplecticGeometry.norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le` carry the bounds at
  `0` out to the ball.
* `SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection`: for a radius `r` and
  `c : ℂ`, the section extended by zero from `χ * (E - c) * f⁰` in the chart at `x`, for
  `χ = SymplecticGeometry.chartCutoff r`, `E = q - quotientModel k x s 0` and `f⁰` the
  reading of `s⁰`. It vanishes off the image of the ball of radius `r`
  (`SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection_apply_eq_zero`).
* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_criticalPointCorrection_apply`:
  at a point `z` of the chart where `f⁰` does not vanish, subtracting the correction from
  `s¹` makes the reading of the pencil quotient `quotientModel k x s c z + (1 - χ z) * (E z - c)`,
  since the reading of the quotient loses `χ * (E - c)`
  (`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_snd`).
* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_criticalPointCorrection_eqOn`:
  where `f⁰` does not vanish on the closed ball of radius `r / 2`, on which `χ = 1`, the reading
  of the pencil quotient of the corrected pair is `quotientModel k x s c` there.
* `exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`: with the
  hypotheses of the error bounds, there are `0 < R ≤ 1` and `C ≥ 0` such that for `k` large,
  on the ball of radius `R` about such a centre, `E` is `C²`, `f⁰` does not vanish, and
  `‖Dⁱ (E - c) z‖ ≤ A * r ^ (2 - i)` for `i ≤ 2`, `‖z‖ ≤ r ≤ R` and
  `A = C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)`
  (`SymplecticGeometry.norm_iteratedFDeriv_sub_const_le_mul_pow`).
* `SymplecticGeometry.RescaledUnitaryCharts.criticalPointChart`: for a radius `ρ` and a
  complex-linear automorphism `A` of `ι → ℂ`, the chart `D.chart k x` restricted to the
  preimage of the ball of radius `ρ`, followed by `(complexToRealEuclidean ι).symm` and `A`. Where
  the chart pushes an almost complex structure `J'` forward to `J₀`, it is pseudoholomorphic
  from `J'` (`SymplecticGeometry.RescaledUnitaryCharts.isPseudoholomorphicAt_criticalPointChart`,
  through `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_comp_of_fderiv`).
* `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointChart`: where the
  reading of a pencil quotient is `b + quadric ∘ A` on the ball, this chart is a
  `SymplecticGeometry.IsLefschetzChart` of any map to `ℂℙ¹` whose affine coordinate is that
  pencil quotient, with critical value `b`.
* `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection`: for
  `ι = Fin 2`, with `A` as in `exists_linearEquiv_quotientModel_eq` and `J'` pushed forward to
  `J₀` on the ball of radius `r / 4`, the chart of radius `r / 4` is a Lefschetz chart, for the
  affine chart `affineChart 0` and with critical value `q 0 + c`, of the pencil map of the pair
  corrected by `criticalPointCorrection`: its affine coordinate is the pencil quotient
  (`SymplecticGeometry.affineChart_pencilMap`), whose reading is the model there.
  `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection_swap` is the
  same for the swapped pair and `affineChart 1`
  (`SymplecticGeometry.affineChart_one_pencilMap`).
* `IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: with the hypotheses of the error bounds, there are
  `R > 0` and `C` such that for `k` large, `0 < r ≤ R` and every `c`, the correction at such
  a centre has `2`-jet norm at most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)` everywhere. On the
  closed ball of radius `r`, the previous result bounds `‖Dⁱ (E - c)‖` by `A * r ^ (2 - i)`,
  so by Tau Ceti's Leibniz bound
  `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_forall_le` the product with `f⁰`,
  whose `2`-jet is bounded, satisfies the same bounds up to a constant, and the bound on
  sections cut off at radius `r`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chartCutoff_mul_le`,
  with `n = 2`) gives the bound on the section.
* `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le`, in
  the namespace `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`: with the
  same hypotheses, there are `R > 0` and `C` such that for `k` large, `0 < r ≤ R`, every `c`
  and `‖z‖ < r`, the reading `q'` of the pencil quotient of the corrected pair is
  differentiable at `z` and
  `‖d(q' - quotientModel k y s c) z‖ ≤ C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)`. Near `z`, where the
  reading of `s⁰` does not vanish, `q' - quotientModel k y s c` is `(1 - χ) • (E - c)`, so its
  derivative is at most `‖dχ‖ * ‖E - c‖ + ‖d(E - c)‖`, with `‖dχ‖ ≤ C / r`
  (`SymplecticGeometry.exists_norm_iteratedFDeriv_chartCutoff_le`) and the bounds on `E - c` of
  the setup on the critical ball above.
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
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_forall_jetNormAt_quotientDelReading_le`).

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
  obtain ⟨C, hC⟩ := D.exists_norm_fderiv_dbarFun_quotientReading_le hη hs₀ hs₁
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
reading `q = D.quotientReading k y s` is the rescaled `∂̄` `D.dbarFun k y q 0`, that is, the
flat `∂̄` at `0` of `q` for the structure pushed forward by the chart. -/
theorem fderiv_quotientReading_zero_eq_dbarFun [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {y : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hdel : J.delFunction (pencilQuotient k s) y = 0) :
    fderiv ℝ (D.quotientReading k y s) 0 = D.dbarFun k y (D.quotientReading k y s) 0 := by
  classical
  set J' := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  have hJ0 : J' 0 = stdComplexStructureCLM ι := D.chartPushforward_zero_eq hk y
  have hdel0 : flatDelWith J' (D.quotientReading k y s) 0 = 0 := by
    rw [← norm_eq_zero, flatDelWith_def, hJ0, ← flatDel_eq,
      ← D.norm_quotientDelReading_zero_eq_norm_flatDel hk,
      D.norm_quotientDelReading_zero hg hk hk0, hdel]
    simp
  rw [D.dbarFun_def, ← flatDelWith_add_flatDbarWith J', hdel0, zero_add]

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
  obtain ⟨C₁, hC₁⟩ := D.exists_norm_fderiv_dbarFun_quotientReading_le hη hs₀ hs₁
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
      fderiv_quotientModel_zero, sub_zero, D.fderiv_quotientReading_zero_eq_dbarFun hg hk hk0 hdel,
      funext (D.quotientReading_eq_pencilQuotient k y (s k)),
      D.norm_dbarFun_comp_chart_symm_zero hg hk hk0]
    exact (hCk₂ y hy hy₁).trans (by gcongr; exact le_max_left _ _)
  · refine (D.norm_fderiv_fderiv_quotientReading_sub_quotientModel_le hk 0 hq2).trans ?_
    have hdbar : fderiv ℝ (flatDbarWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
        q) 0 = fderiv ℝ (D.dbarFun k y q) 0 := by
      rw [funext (D.dbarFun_def k y q)]
    have h1 : ‖fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0‖ *
        ‖fderiv ℝ q 0‖ ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C₁ :=
      mul_le_mul hdJ hq (norm_nonneg _)
        ((norm_nonneg (fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0)).trans
          hdJ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hkr)
    calc _ ≤ (2 + Fintype.card ι : ℝ) * (C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) +
          D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C₁) :=
          mul_le_mul_of_nonneg_left (add_le_add (hdbar ▸ hdq) h1) (by positivity)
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
  obtain ⟨B₀, -, hB₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₀ 1 3
  obtain ⟨B₁, -, hB₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₁ 1 3
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₀, hR₀, hlow⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ hη4 hs₀
  obtain ⟨Q, hQ0, hQ⟩ := D.exists_jetNormAt_quotientReading_le 3 (half_pos hη4) (max B₀ B₁)
  -- On the ball of radius `R`, the readings have bounded `3`-jets and the first stays away
  -- from `0`.
  set R := min 1 R₀
  have hR1 : R ≤ 1 := min_le_left _ _
  set C := max C₀ 0
  refine ⟨R, lt_min one_pos hR₀, 2 * C + Q, ?_⟩
  filter_upwards [hC₀, hB₀, hB₁, hlow] with k hCk hk₀ hk₁ hkl y hy hy₁ hdel z hz
  set q := D.quotientReading k y (s k)
  set Er := q - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hy₀ : η / 4 ≤ ‖(s k y).1‖ := by linarith
  -- The error is `C³` on the ball, with third derivative that of `q`, at most `Q`.
  have hE : ∀ w ∈ Metric.ball (0 : StdSpace ι) R,
      ContDiffAt ℝ 3 Er w ∧ ‖iteratedFDeriv ℝ 3 Er w‖ ≤ Q := by
    intro w hw
    have hw1 : w ∈ Metric.ball (0 : StdSpace ι) 1 := Metric.ball_subset_ball hR1 hw
    obtain ⟨hc₀, -, hj₀, -⟩ := hk₀ y w hw1
    obtain ⟨hc₁, -, hj₁, -⟩ := hk₁ y w hw1
    have hlw := hkl y hy₀ w (Metric.ball_subset_ball (min_le_right _ _) hw)
    have h3₀ : ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s k y).1) w := hc₀.of_le (by simp)
    have h3₁ : ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s k y).2) w := hc₁.of_le (by simp)
    have hq3 : ContDiffAt ℝ 3 q w := D.contDiffAt_quotientReading h3₀ h3₁
      (norm_pos_iff.1 ((half_pos hη4).trans_le hlw))
    have hm3 : ContDiffAt ℝ 3 (D.quotientModel k y (s k) 0) w :=
      (D.contDiff_quotientModel k y (s k) 0).contDiffAt
    refine ⟨hq3.sub hm3, ?_⟩
    rw [iteratedFDeriv_sub_apply hq3 hm3, iteratedFDeriv_three_quotientModel, sub_zero]
    exact (norm_iteratedFDeriv_le_jetNormAt le_rfl q w).trans (hQ h3₀ h3₁
      (hj₀.trans (le_max_left _ _)) (hj₁.trans (le_max_right _ _)) hlw)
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

/-- The **correction at a critical point** `x` of the pencil quotient of a pair
`s = (s⁰, s¹)`, at radius `r` and with shift `c : ℂ`: the section extended by zero from
`z ↦ χ z * ((E z - c) * f⁰ z)` in the chart at `x`, where `χ = chartCutoff r`, `f⁰` is the
reading of `s⁰` and `E = D.quotientReading k x s - D.quotientModel k x s 0` is the error of the
quadratic model. -/
noncomputable def criticalPointCorrection (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : Π y, PowerBundle P k y :=
  D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
    (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
      D.reading k x (fun y ↦ (s y).1) z)

theorem criticalPointCorrection_def (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    D.criticalPointCorrection k x r c s = D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
      (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
        D.reading k x (fun y ↦ (s y).1) z) :=
  (rfl)

/-- For `k₀ ≤ k` and `‖z‖ < ρ₀ * √k`, the reading at `x` of the correction at `x` is
`χ z * ((E z - c) * f⁰ z)`, for `χ = chartCutoff r`, `E` the error of the quadratic model and
`f⁰` the reading of the first component. -/
theorem reading_criticalPointCorrection {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < ρ₀ * √k) :
    D.reading k x (D.criticalPointCorrection k x r c s) z = (chartCutoff r z : ℂ) *
      (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
        D.reading k x (fun y ↦ (s y).1) z) := by
  rw [criticalPointCorrection_def, D.reading_sectionOfReading hk x _ (mem_ball_zero_iff.2 hz)]

/-- For `r > 0`, the correction at `x` vanishes at the points that are not the image under
`(D.chart k x).symm` of a point of the open ball of radius `r`. -/
theorem criticalPointCorrection_apply_eq_zero {k : ℕ} {x : M} {r : ℝ} (hr : 0 < r) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {y : M}
    (hy : y ∉ (D.chart k x).symm '' Metric.ball 0 r) :
    D.criticalPointCorrection k x r c s y = 0 := by
  rw [criticalPointCorrection_def]
  refine D.sectionOfReading_apply_eq_zero_of_notMem_image fun ⟨z, hz, hzy⟩ ↦ hy ⟨z, ?_, hzy⟩
  rw [mem_ball_zero_iff]
  by_contra h
  exact hz (by simp [chartCutoff_of_le_norm hr (not_lt.1 h)])

/-- **The pencil quotient after the correction at a critical point, pointwise.** For `k₀ ≤ k`
and `‖z‖ < ρ₀ * √k`, if the reading at `x` of the first component of `s` does not vanish at `z`,
then the reading at `z` of the pencil quotient of the pair
`(s⁰, s¹ - D.criticalPointCorrection k x r c s)` is
`D.quotientModel k x s c z + (1 - χ z) * (E z - c)`, for `χ = chartCutoff r` and
`E = D.quotientReading k x s - D.quotientModel k x s 0` the error of the quadratic model. -/
theorem quotientReading_sub_criticalPointCorrection_apply {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ)
    (c : ℂ) (s : Π y, PowerBundle P k y × PowerBundle P k y) {z : StdSpace ι}
    (hz : ‖z‖ < ρ₀ * √k) (hs : D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    D.quotientReading k x (fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k x r c s y)) z =
      D.quotientModel k x s c z + (1 - (chartCutoff r z : ℂ)) *
        ((D.quotientReading k x s - D.quotientModel k x s 0) z - c) := by
  rw [quotientReading_sub_snd, D.reading_criticalPointCorrection hk x r c s hz, mul_div_assoc,
    mul_div_cancel_right₀ _ hs, Pi.sub_apply, quotientModel_def, quotientModel_def]
  ring

/-- **The pencil quotient after the correction at a critical point.** For `k₀ ≤ k` and
`r / 2 < ρ₀ * √k`, if the reading at `x` of the first component of `s` does not vanish on the
closed ball of radius `r / 2`, then on that ball the reading at `x` of the pencil quotient of the
pair `(s⁰, s¹ - D.criticalPointCorrection k x r c s)` is the quadratic model
`D.quotientModel k x s c`. Applied to the swapped pair `fun y ↦ (s y).swap`, it gives the same
where the second component does not vanish. -/
theorem quotientReading_sub_criticalPointCorrection_eqOn {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ}
    (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) (r / 2),
      D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    Set.EqOn
      (D.quotientReading k x fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k x r c s y))
      (D.quotientModel k x s c) (Metric.closedBall 0 (r / 2)) := by
  intro z hz
  rw [D.quotientReading_sub_criticalPointCorrection_apply hk x r c s
      (mem_ball_zero_iff.1 (Metric.closedBall_subset_ball hrk hz)) (hs z hz),
    chartCutoff_eqOn_closedBall r hz, Pi.one_apply, Complex.ofReal_one, sub_self, zero_mul,
    add_zero]

/-! ### The Lefschetz chart at a critical point -/

section LefschetzChart

open Projectivization
open scoped LinearAlgebra.Projectivization

/-- The **chart at a critical point** `x`, of radius `ρ` and normalized by a complex-linear
automorphism `A` of `ι → ℂ`: the chart `D.chart k x`, restricted to the points it sends into
the open ball of radius `ρ` about `0`, followed by the identification
`(complexToRealEuclidean ι).symm` of `StdSpace ι` with `ι → ℂ` and by `A`. -/
noncomputable def criticalPointChart (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    PartialDiffeomorph I 𝓘(ℝ, ι → ℂ) M (ι → ℂ) ∞ :=
  ((D.chart k x).restrOpen ((D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ)
      ((D.chart k x).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        (D.chart k x).open_source Metric.isOpen_ball)).trans
    ((complexToRealEuclidean ι).symm.trans
      (A.toContinuousLinearEquiv.restrictScalars ℝ)).toDiffeomorph.toPartialDiffeomorph

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
theorem criticalPointChart_def (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    D.criticalPointChart k x ρ A =
      ((D.chart k x).restrOpen ((D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ)
          ((D.chart k x).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
            (D.chart k x).open_source Metric.isOpen_ball)).trans
        ((complexToRealEuclidean ι).symm.trans
          (A.toContinuousLinearEquiv.restrictScalars ℝ)).toDiffeomorph.toPartialDiffeomorph :=
  (rfl)

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- The source of the chart at a critical point of radius `ρ` is the set of points of the
source of `D.chart k x` that this chart sends into the open ball of radius `ρ`. -/
@[simp]
theorem criticalPointChart_source (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).source =
      (D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ := by
  simp [criticalPointChart_def]

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- The chart at a critical point sends `y` to `A w`, for `w` the complex coordinates
`(complexToRealEuclidean ι).symm` of the image of `y` under `D.chart k x`. -/
@[simp]
theorem criticalPointChart_apply (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (y : M) :
    D.criticalPointChart k x ρ A y = A ((complexToRealEuclidean ι).symm (D.chart k x y)) := by
  simp [criticalPointChart_def]

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- The target of the chart at a critical point of radius `ρ` is the set of `w` whose image
`complexToRealEuclidean ι (A.symm w)` lies in the target of `D.chart k x` and in the open ball
of radius `ρ`. -/
@[simp]
theorem criticalPointChart_target (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).target =
      (fun w ↦ complexToRealEuclidean ι (A.symm w)) ⁻¹'
        ((D.chart k x).target ∩ Metric.ball 0 ρ) := by
  ext w
  simp +contextual [criticalPointChart_def, (D.chart k x).toPartialEquiv.right_inv,
    (D.chart k x).map_target]

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- The inverse of the chart at a critical point sends `w` to the image under the inverse of
`D.chart k x` of `complexToRealEuclidean ι (A.symm w)`. -/
theorem criticalPointChart_symm_apply (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (w : ι → ℂ) :
    (D.criticalPointChart k x ρ A).symm w =
      (D.chart k x).symm (complexToRealEuclidean ι (A.symm w)) := by
  simp [criticalPointChart_def]

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- At a point `y` of the source of `D.chart k x` where `D.chart k x` pushes an almost complex
structure `J'` forward to the standard structure `J₀`, the chart at a critical point, of any
radius, is pseudoholomorphic at `y` from `J'` to multiplication by `i` on `ι → ℂ`. -/
theorem isPseudoholomorphicAt_criticalPointChart {k : ℕ} {x : M} {ρ : ℝ}
    {A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} {J' : SmoothAlmostComplexStructure I M} {y : M}
    (hy : y ∈ (D.chart k x).source)
    (hJ' : J'.chartPushforward (D.chart k x).toOpenPartialHomeomorph (D.chart k x y) =
      stdComplexStructureCLM ι) :
    IsPseudoholomorphicAt J' (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → ℂ))
      (D.criticalPointChart k x ρ A) y := by
  set L : StdSpace ι →L[ℝ] (ι → ℂ) := (A.toContinuousLinearEquiv.restrictScalars ℝ :
    (ι → ℂ) →L[ℝ] (ι → ℂ)).comp (complexToRealEuclidean ι).symm.toContinuousLinearMap
  have h : ⇑(D.criticalPointChart k x ρ A) = L ∘ D.chart k x := by
    funext y
    simp [L]
  rw [h]
  refine J'.isPseudoholomorphicAt_comp_of_fderiv (D.chart k x) hy L.differentiableAt
    fun w ↦ ?_
  rw [L.fderiv, hJ']
  simp [L]

/-- **A chart in which the pencil quotient is the quadric is a Lefschetz chart.** Let `k₀ ≤ k`,
`ρ > 0`, `t` a pair of sections whose first component has a reading at `a` that does not vanish
on the ball of radius `ρ`, and on which the reading at `a` of the pencil quotient of `t` is
`z ↦ b + quadric (A w)`, for `w = (complexToRealEuclidean (Fin 2)).symm z`. Let `f` be a map to
the projective line that, wherever the first component of `t` does not vanish, lies in the
affine open `affineOpen i` with affine coordinate the pencil quotient of `t`. If
`D.chart k a` pushes `J'` forward to `J₀` on the ball, then the chart
`D.criticalPointChart k a ρ A` is a Lefschetz chart of `f` at `a` for `J'` and the affine chart
`affineChart i`, with critical value `b` in that chart. -/
theorem isLefschetzChart_criticalPointChart (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) {a : M} {ρ : ℝ} (hρ : 0 < ρ) {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    {J' : SmoothAlmostComplexStructure I M} {f : M → ℙ ℂ (Fin 2 → ℂ)} {i : Fin 2}
    {t : Π y, PowerBundle P k y × PowerBundle P k y} {b : ℂ}
    (hf : ∀ y, (t y).1 ≠ 0 → f y ∈ affineOpen i ∧ affineChart i (f y) 0 = pencilQuotient k t y)
    (ht : ∀ z ∈ Metric.ball 0 ρ, D.reading k a (fun y ↦ (t y).1) z ≠ 0)
    (hq : ∀ z ∈ Metric.ball 0 ρ, D.quotientReading k a t z =
      b + LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    (hJ' : ∀ z ∈ Metric.ball 0 ρ, J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
      stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' f a (D.criticalPointChart k a ρ A) i ∧ affineChart i (f a) 0 = b := by
  have hsymm {y : M} (hy : y ∈ (D.chart k a).source) : (D.chart k a).symm (D.chart k a y) = y :=
    (D.chart k a).left_inv hy
  -- On the source, the first component does not vanish, and the affine coordinate of `f` is the
  -- pencil quotient read in the chart.
  have hmem {y : M} (hy : y ∈ (D.criticalPointChart k a ρ A).source) :
      f y ∈ affineOpen i ∧ affineChart i (f y) 0 =
        b + LefschetzModel.quadric (D.criticalPointChart k a ρ A y) := by
    rw [criticalPointChart_source] at hy
    have ht' : (t y).1 ≠ 0 := by
      have h := ht _ hy.2
      rwa [Ne, reading_eq_zero_iff, hsymm hy.1] at h
    refine ⟨(hf y ht').1, ?_⟩
    rw [(hf y ht').2, criticalPointChart_apply, ← hq _ hy.2, quotientReading_eq_pencilQuotient,
      hsymm hy.1]
  have ha : a ∈ (D.criticalPointChart k a ρ A).source := by
    simp [D.mem_source hk a, D.apply_self hk a, hρ]
  have hb : affineChart i (f a) 0 = b := by
    simpa [D.apply_self hk a] using (hmem ha).2
  refine ⟨⟨ha, by simp [D.apply_self hk a], fun y hy ↦ (hmem hy).1, fun y hy ↦ ?_,
    fun y hy ↦ by rw [hb, (hmem hy).2]⟩, hb⟩
  rw [criticalPointChart_source] at hy
  exact D.isPseudoholomorphicAt_criticalPointChart hy.1 (hJ' _ hy.2)

/-- **The Lefschetz chart at a corrected critical point.** Let `k₀ ≤ k`, `0 < r` with
`r / 2 < ρ₀ * √k`, and `s` a pair of sections whose first component has a reading at `a` that
does not vanish on the closed ball of radius `r / 2`. Let `A` be a complex-linear automorphism
of `ℂ²` such that the quadratic model `D.quotientModel k a s c` is
`z ↦ q 0 + c + quadric (A w)`, for `q = D.quotientReading k a s` and
`w = (complexToRealEuclidean (Fin 2)).symm z`, and `J'` an almost complex structure that
`D.chart k a` pushes forward to `J₀` on the ball of radius `r / 4`. Then, for `π` the pencil
map of the pair `(s⁰, s¹ - D.criticalPointCorrection k a r c s)`, the chart
`D.criticalPointChart k a (r / 4) A` is a Lefschetz chart of `π` at `a` for `J'` and the affine
chart `affineChart 0`, and the critical value `π a` has affine coordinate `q 0 + c`. -/
theorem isLefschetzChart_criticalPointCorrection
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {a : M} {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k a (fun y ↦ (s y).1) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k a s c z = D.quotientReading k a s 0 + c +
      LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ Metric.ball 0 (r / 4),
      J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J'
        (pencilMap k fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) a
        (D.criticalPointChart k a (r / 4) A) 0 ∧
      affineChart 0
          (pencilMap k (fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) a)
          0 =
        D.quotientReading k a s 0 + c := by
  have hball : Metric.ball (0 : StdSpace (Fin 2)) (r / 4) ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  refine D.isLefschetzChart_criticalPointChart hk (by positivity)
    (t := fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y))
    (fun y hy ↦ ⟨pencilMap_mem_affineOpen hy, congrFun (affineChart_pencilMap
      (s := fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) hy) 0⟩)
    (fun z hz ↦ hs z (hball hz)) (fun z hz ↦ ?_) hJ'
  rw [D.quotientReading_sub_criticalPointCorrection_eqOn hk a hrk c hs (hball hz), hA]

/-- **The Lefschetz chart at a corrected critical point, where the second component
dominates.** `isLefschetzChart_criticalPointCorrection` for the swapped pair
`fun y ↦ (s y).swap`: if the reading at `a` of the second component of `s` does not vanish on
the closed ball of radius `r / 2`, and `A` puts the quadratic model of the swapped pair in the
form `z ↦ q 0 + c + quadric (A w)`, for `q` the reading at `a` of the pencil quotient of the
swapped pair, then for `π` the pencil map of
`(s⁰ - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap), s¹)` the chart
`D.criticalPointChart k a (r / 4) A` is a Lefschetz chart of `π` at `a` for `J'` and the affine
chart `affineChart 1`, and `π a` has affine coordinate `q 0 + c` there. -/
theorem isLefschetzChart_criticalPointCorrection_swap
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {a : M} {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k a (fun y ↦ (s y).2) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k a (fun y ↦ (s y).swap) c z =
      D.quotientReading k a (fun y ↦ (s y).swap) 0 + c +
        LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ Metric.ball 0 (r / 4),
      J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' (pencilMap k fun y ↦
          ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) a
        (D.criticalPointChart k a (r / 4) A) 1 ∧
      affineChart 1 (pencilMap k (fun y ↦
          ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) a) 0 =
        D.quotientReading k a (fun y ↦ (s y).swap) 0 + c := by
  have hball : Metric.ball (0 : StdSpace (Fin 2)) (r / 4) ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  -- The swap of the corrected pair is the corrected swapped pair, up to `Prod.swap` reducing on
  -- a pair.
  refine D.isLefschetzChart_criticalPointChart hk (by positivity)
    (t := fun y ↦ ((s y).2, (s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y))
    (fun y hy ↦ ⟨pencilMap_mem_affineOpen_one hy, congrFun (affineChart_one_pencilMap (s := fun y ↦
      ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) hy) 0⟩)
    (fun z hz ↦ hs z (hball hz)) (fun z hz ↦ ?_) hJ'
  exact (D.quotientReading_sub_criticalPointCorrection_eqOn (s := fun y ↦ (s y).swap) hk a hrk c
    hs (hball hz)).trans (hA z)

end LefschetzChart

/-- **The error of a model at scale `r`.** Let `0 < r ≤ 1`, `0 ≤ C`, `0 ≤ κ` and `‖z‖ ≤ r`, and
let `f` be `C²` at `z` with `‖f z‖ ≤ C * (κ * ‖z‖ + ‖z‖ ^ 3)`, `‖df z‖ ≤ C * (κ + ‖z‖ ^ 2)` and
`‖d²f z‖ ≤ C * (κ + ‖z‖)`. Then for every `c` and `i ≤ 2`, the `i`-th derivative of `f - c` at
`z` has norm at most `(C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - i)`. -/
theorem _root_.SymplecticGeometry.norm_iteratedFDeriv_sub_const_le_mul_pow {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {z : V} {r C κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hz : ‖z‖ ≤ r) (hf : ContDiffAt ℝ 2 f z) (h0 : ‖f z‖ ≤ C * (κ * ‖z‖ + ‖z‖ ^ 3))
    (h1 : ‖fderiv ℝ f z‖ ≤ C * (κ + ‖z‖ ^ 2)) (h2 : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C * (κ + ‖z‖))
    (c : F) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun w ↦ f w - c) z‖ ≤
      (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - i) := by
  have hκr : κ ≤ κ / r := le_div_self hκ hr hr1
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  interval_cases i
  · have hA : (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - 0) =
        (C + 1) * (r ^ 3 + κ * r + ‖c‖) := by
      field_simp
    rw [norm_iteratedFDeriv_zero, hA]
    have hE : ‖f z‖ ≤ C * (κ * r + r ^ 3) := h0.trans (by gcongr ?_ * (κ * ?_ + ?_ ^ 3))
    calc ‖f z - c‖ ≤ ‖f z‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ _ := by nlinarith [mul_nonneg hC hc0, pow_nonneg hr.le 3, mul_nonneg hκ hr.le,
          mul_nonneg hC (mul_nonneg hκ hr.le)]
  · have hA : (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - 1) =
        (C + 1) * (r ^ 2 + κ + ‖c‖ / r) := by
      simp only [Nat.add_one_sub_one, pow_one]; field_simp
    rw [norm_iteratedFDeriv_one, fderiv_sub_const, hA]
    have hE : ‖fderiv ℝ f z‖ ≤ C * (κ + r ^ 2) := h1.trans (by gcongr ?_ * (κ + ?_ ^ 2))
    have : 0 ≤ ‖c‖ / r := by positivity
    nlinarith [mul_nonneg hC (pow_nonneg hr.le 2), mul_nonneg hC this]
  · rw [fun_iteratedFDeriv_sub_apply hf contDiffAt_const,
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, sub_zero]
    have hE : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C * (κ / r + r) := h2.trans (by gcongr ?_ * (?_ + ?_))
    have : 0 ≤ ‖c‖ / r ^ 2 := by positivity
    simp only [Nat.sub_self, pow_zero, mul_one]
    nlinarith [mul_nonneg hC this, div_nonneg hκ hr.le]

namespace IsAsymptoticallyHolomorphic

/-- **The error of the quadratic model on the critical ball.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and
`η > 0`. There are `0 < R ≤ 1` and `C ≥ 0` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, at every `z` of the
ball of radius `R` the error `E = D.quotientReading k y (s k) - D.quotientModel k y (s k) 0` is
`C²`, the reading of `s⁰` does not vanish, and for every `c : ℂ`, every `r ≤ R` with
`0 < r` and `‖z‖ ≤ r`, and every `i ≤ 2`, the `i`-th derivative of `E - c` at `z` has norm at
most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2) * r ^ (2 - i)`. Applied to the swapped pair
`fun k y ↦ (s k y).swap`, it gives the same where the second component dominates. -/
theorem exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, R ≤ 1 ∧ ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R,
        ContDiffAt ℝ 2 (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z ∧
        D.reading k y (fun y ↦ (s k y).1) z ≠ 0 ∧
        ∀ (r : ℝ) (c : ℂ), 0 < r → ‖z‖ ≤ r → r ≤ R → ∀ i ≤ 2,
          ‖iteratedFDeriv ℝ i
              (fun w ↦ (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) w - c) z‖ ≤
            C * (r + (k : ℝ) ^ (-1 / 2 : ℝ) / r + ‖c‖ / r ^ 2) * r ^ (2 - i) := by
  obtain ⟨R₁, hR₁, C₁, hC₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨B₀, -, hB₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₀ 1 2
  obtain ⟨B₁, -, hB₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₁ 1 2
  obtain ⟨R₀, hR₀, hlow⟩ := IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading
    D hg hJ hα hρ₀ (by positivity : 0 < η / 4) hs₀
  set C := max C₁ 0
  have hC : 0 ≤ C := le_max_right _ _
  set R := min 1 (min R₀ R₁)
  obtain ⟨hR1, hRR₀, hRR₁⟩ : R ≤ 1 ∧ R ≤ R₀ ∧ R ≤ R₁ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨R, lt_min one_pos (lt_min hR₀ hR₁), hR1, C + 1, by positivity, ?_⟩
  filter_upwards [hC₁, hB₀, hB₁, hlow] with k hCk hk₀ hk₁ hkl y hy hy₁ hdel z hz
  have hz1 : z ∈ Metric.ball (0 : StdSpace ι) 1 := Metric.ball_subset_ball hR1 hz
  obtain ⟨hc₀, -, -, -⟩ := hk₀ y z hz1
  obtain ⟨hc₁, -, -, -⟩ := hk₁ y z hz1
  have hlz := hkl y (by linarith) z (Metric.ball_subset_ball hRR₀ hz)
  have hne : D.reading k y (fun y ↦ (s k y).1) z ≠ 0 :=
    norm_pos_iff.1 ((by positivity : 0 < η / 4 / 2).trans_le hlz)
  have hE : ContDiffAt ℝ 2 (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z :=
    (D.contDiffAt_quotientReading (hc₀.of_le (by simp)) (hc₁.of_le (by simp)) hne).sub
      (D.contDiff_quotientModel k y (s k) 0).contDiffAt
  refine ⟨hE, hne, fun r c hr hzr hrR i hi ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hCk y hy hy₁ hdel z (Metric.ball_subset_ball hRR₁ hz)
  have hCC : C₁ ≤ C := le_max_left _ _
  exact norm_iteratedFDeriv_sub_const_le_mul_pow hr (hrR.trans hR1) hC
    (Real.rpow_nonneg (Nat.cast_nonneg k) _) hzr hE
    (h0.trans (mul_le_mul_of_nonneg_right hCC (by positivity)))
    (h1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))) c hi

/-- **The size of the correction at a critical point.** Let `M` be a Hausdorff boundaryless
manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form,
`ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and `η > 0`. There are
`R > 0` and `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`0 < r ≤ R` and every `c : ℂ`, the correction `D.criticalPointCorrection k y r c (s k)` has
`2`-jet norm at most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)` at every point. Applied to the
swapped pair `fun k y ↦ (s k y).swap`, it gives the same bound where the second component
dominates. -/
theorem exists_jetNorm_criticalPointCorrection_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ x : M,
        D.jetNorm k 2 (D.criticalPointCorrection k y r c (s k)) x ≤
          C * (r + (k : ℝ) ^ (-1 / 2 : ℝ) / r + ‖c‖ / r ^ 2) := by
  obtain ⟨R, hR, hR1, C, hC, hE⟩ :=
    exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨B₀, hB₀0, hB₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₀ 1 2
  obtain ⟨C₂, -, hC₂⟩ := D.exists_jetNorm_sectionOfReading_chartCutoff_mul_le hg hJ hα hρ₀ 2
  refine ⟨R / 2, half_pos hR, C₂ * (4 * B₀ * C), ?_⟩
  filter_upwards [hE, hB₀, hC₂] with k hEk hk₀ hC₂k
  intro y hy hy₁ hdel r c hr hrR x
  set f := D.reading k y fun y ↦ (s k y).1
  set Er := D.quotientReading k y (s k) - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hrR' : r < R := hrR.trans_lt (half_lt_self hR)
  have hr1 : r < 1 := hrR'.trans_le hR1
  have hball : Metric.closedBall (0 : StdSpace ι) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR'
  -- On the closed ball of radius `r`, the error and `f` are `C²`, and `f` has `2`-jet norm at
  -- most `B₀`.
  have hpt : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ 2 Er z ∧ ContDiffAt ℝ 2 f z ∧ jetNormAt ℝ 2 f z ≤ B₀ := by
    intro z hz
    obtain ⟨hc₀, -, hj₀, -⟩ := hk₀ y z (Metric.closedBall_subset_ball hr1 hz)
    exact ⟨(hEk y hy hy₁ hdel z (hball hz)).1, hc₀.of_le (by simp), hj₀⟩
  -- The derivatives of `E - c` on that ball.
  set A := C * (r + κ / r + ‖c‖ / r ^ 2)
  have hh : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun w ↦ Er w - c) z‖ ≤ A * r ^ (2 - i) := fun z hz ↦
    (hEk y hy hy₁ hdel z (hball hz)).2.2 r c hr (mem_closedBall_zero_iff.1 hz) hrR'.le
  -- By the Leibniz rule, `(E - c) * f` has `j`-th derivative at most `4 * A * B₀ * r ^ (2 - j)`.
  have hprod : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun w ↦ (Er w - c) * f w) z‖ ≤ 4 * A * B₀ * r ^ (2 - j) := by
    intro z hz j hj
    have hjn : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
    have h := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
      (((hpt z hz).1.sub (contDiffAt_const (c := c))).of_le hjn) ((hpt z hz).2.1.of_le hjn)
      (M₁ := A * r ^ (2 - j)) (fun i hi ↦ (hh z hz i (hi.trans hj)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le (by omega))
          (by positivity)))
      (fun i hi ↦ (norm_iteratedFDeriv_le_jetNormAt (hi.trans hj) f z).trans (hpt z hz).2.2)
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hj
    simp only [ContinuousLinearMap.mul_apply'] at h
    calc _ ≤ 1 * 2 ^ 2 * (A * r ^ (2 - j)) * B₀ := h.trans (by gcongr; exact opNorm_mul_le _ _)
      _ = 4 * A * B₀ * r ^ (2 - j) := by ring
  rw [criticalPointCorrection_def]
  exact (hC₂k y (A := 4 * A * B₀) hr hr1.le (fun z hz ↦ ((hpt z hz).1.sub contDiffAt_const).mul
    (hpt z hz).2.1) hprod x).trans_eq (by simp only [A]; ring)

/-- **The corrected pencil quotient against the model on the critical ball.** Let `M` be a
Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and
`η > 0`. There are `R > 0` and `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`0 < r ≤ R`, every `c : ℂ` and every `z` with `‖z‖ < r`, the reading `q'` at `y` of the pencil
quotient of the pair `(s⁰, s¹ - D.criticalPointCorrection k y r c (s k))` is differentiable at
`z`, and the derivative at `z` of `q' - D.quotientModel k y (s k) c` has norm at most
`C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)`. Applied to the swapped pair `fun k y ↦ (s k y).swap`, it
gives the same where the second component dominates. -/
theorem exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ z : StdSpace ι, ‖z‖ < r →
        DifferentiableAt ℝ (D.quotientReading k y fun x ↦
          ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)) z ∧
        ‖fderiv ℝ ((D.quotientReading k y fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)) -
              D.quotientModel k y (s k) c) z‖ ≤
          C * ((k : ℝ) ^ (-1 / 2 : ℝ) + r ^ 2 + ‖c‖ / r) := by
  obtain ⟨R, hR, hR1, C, -, hE⟩ :=
    exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_iteratedFDeriv_chartCutoff_le (V := StdSpace ι) 1
  refine ⟨R, hR, (1 + Cχ) * C, ?_⟩
  filter_upwards [hE, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hEk hk hks
  intro y hy hy₁ hdel r c hr hrR z hz
  set q' := D.quotientReading k y fun x ↦
    ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x) with hq'
  set Er := D.quotientReading k y (s k) - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  set χ : StdSpace ι → ℝ := chartCutoff r
  -- On the ball of radius `R`, the error is `C²`, and `q'` minus the model is `(1 - χ) • (E - c)`.
  have hU : ∀ w ∈ Metric.ball (0 : StdSpace ι) R, ContDiffAt ℝ 2 Er w ∧
      q' w - D.quotientModel k y (s k) c w = (1 - χ w) • (Er w - c) := by
    intro w hw
    obtain ⟨hEw, hne, -⟩ := hEk y hy hy₁ hdel w hw
    have hwk : ‖w‖ < ρ₀ * √k := ((mem_ball_zero_iff.1 hw).trans_le hR1).trans hks
    refine ⟨hEw, ?_⟩
    rw [hq', D.quotientReading_sub_criticalPointCorrection_apply hk y r c (s k) hwk hne,
      add_sub_cancel_left, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  have hzR : z ∈ Metric.ball (0 : StdSpace ι) R := mem_ball_zero_iff.2 (hz.trans_le hrR)
  have hev : q' - D.quotientModel k y (s k) c =ᶠ[nhds z] fun w ↦ (1 - χ w) • (Er w - c) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzR) fun w hw ↦ (hU w hw).2
  have hEd : HasFDerivAt (fun w ↦ Er w - c) (fderiv ℝ (fun w ↦ Er w - c) z) z :=
    (((hU z hzR).1.sub contDiffAt_const).differentiableAt two_ne_zero).hasFDerivAt
  have hχd : HasFDerivAt χ (fderiv ℝ χ z) z :=
    ((contDiff_chartCutoff (n := 1) r).differentiable one_ne_zero z).hasFDerivAt
  have hd := ((hχd.const_sub 1).smul hEd).congr_of_eventuallyEq hev
  have hq'd := hd.differentiableAt.add
    ((D.contDiff_quotientModel (n := 1) k y (s k) c).differentiable one_ne_zero z)
  rw [sub_add_cancel] at hq'd
  refine ⟨hq'd, ?_⟩
  -- The bounds on `E - c`, its derivative and that of `χ` at `z`.
  set A := C * (r + κ / r + ‖c‖ / r ^ 2)
  have hh := (hEk y hy hy₁ hdel z hzR).2.2 r c hr hz.le hrR
  have hE0 : ‖Er z - c‖ ≤ A * r ^ 2 := by
    simpa only [norm_iteratedFDeriv_zero] using hh 0 (by norm_num)
  have hE1 : ‖fderiv ℝ (fun w ↦ Er w - c) z‖ ≤ A * r := by
    simpa only [norm_iteratedFDeriv_one, Nat.reduceSub, pow_one] using hh 1 (by norm_num)
  have hχ1 : ‖fderiv ℝ χ z‖ ≤ Cχ / r := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hCχ 1 le_rfl r hr z
  have hχ0 : ‖1 - χ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [chartCutoff_nonneg r z, chartCutoff_le_one r z]
  rw [hd.fderiv]
  calc _ ≤ ‖1 - χ z‖ * ‖fderiv ℝ (fun w ↦ Er w - c) z‖ + ‖fderiv ℝ χ z‖ * ‖Er z - c‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_smul (1 - χ z) _).le ?_)
        rw [norm_smulRight_apply, norm_neg]
    _ ≤ 1 * (A * r) + Cχ / r * (A * r ^ 2) := by gcongr
    _ = (1 + Cχ) * C * (κ + r ^ 2 + ‖c‖ / r) := by
        simp only [A]
        field_simp
        ring

end IsAsymptoticallyHolomorphic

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
  have hA := hAk y hy hy₁ (by
    rw [hdel, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact ContinuousLinearMap.opNorm_nonneg _) z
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
  obtain ⟨B₀, -, hB₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₀ 1 3
  obtain ⟨B₁, -, hB₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₁ 1 3
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₀, hR₀, hlow⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ hη4 hs₀
  obtain ⟨Cu, hCu⟩ := D.exists_forall_jetNormAt_quotientDelReading_le (half_pos hη4) (max B₀ B₁)
  set Cb := max (D.bound 1) 0
  refine ⟨2⁻¹ * (max Cu 0 + 1) * Cb, ?_⟩
  filter_upwards [hC₁, hB₀, hB₁, hlow, Filter.eventually_ge_atTop k₀,
    Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt (2⁻¹ * (Fintype.card ι ^ 2 * C₁)) one_pos]
    with k hTk hk₀ hk₁ hkl hk hkρ hsm y hy hy₁ c z hz
  set F := D.quotientHessianForm k y (s k)
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  set u := D.quotientDelReading k y (s k)
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  -- The derivative of `u` at `0` is bounded by its `2`-jet norm, at most `Cu`.
  have h0 : (0 : StdSpace ι) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨hc₀, -, hj₀, -⟩ := hk₀ y 0 h0
  obtain ⟨hc₁, -, hj₁, -⟩ := hk₁ y 0 h0
  have hl0 := hkl y (by linarith) 0 (Metric.mem_ball_self hR₀)
  have hdu : ‖fderiv ℝ u 0‖ ≤ max Cu 0 :=
    (norm_fderiv_le_jetNormAt (by norm_num) u 0).trans ((hCu hk y (s k)
      (Metric.mem_ball_self (by positivity)) (hc₀.of_le (by simp)) (hc₁.of_le (by simp))
      (hj₀.trans (le_max_left _ _)) (hj₁.trans (le_max_right _ _)) hl0).trans (le_max_left _ _))
  set A := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (fderiv ℝ u 0)
  have hAz : ‖A z‖ ≤ max Cu 0 * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right ((norm_complexLinearPartContinuousLinearMap_le
      (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp [norm_smul]) _).trans hdu) hz0)
  -- The symmetrised Hessian at `z` is within `‖z‖` of `A z`.
  have hd := D.norm_stdFrameCoords_quotientHessianForm_sub_le (hTk y hy hy₁) z
  have hd' : 2⁻¹ * (Fintype.card ι ^ 2 * (C₁ * κ) * ‖z‖) ≤ ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hsm.le hz0
    linarith
  have hF : ‖F z‖ ≤ (max Cu 0 + 1) * ‖z‖ := by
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
        stdComplexStructureCLM ι‖) ≤ 2⁻¹ * ((max Cu 0 + 1) * ‖z‖ * (Cb * κ)) := by
        gcongr
    _ = 2⁻¹ * (max Cu 0 + 1) * Cb * κ * ‖z‖ := by ring

end RescaledUnitaryCharts

end SymplecticGeometry

end
