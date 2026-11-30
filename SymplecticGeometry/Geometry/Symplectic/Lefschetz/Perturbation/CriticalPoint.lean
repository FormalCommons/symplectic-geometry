/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The quadratic model of the pencil quotient at a point

For rescaled unitary charts `D` and a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, let
`q = D.quotientReading k x s` be the reading of the pencil quotient in the chart centred at `x`
and `u = D.quotientDelReading k x s` the reading of its `∂`. This file defines the quadratic
model of `q` at the centre, the function that the perturbation near a critical point of the
pencil quotient makes `q` equal to, shows that the matrix of its quadratic part is nearly
symmetric, works out the derivatives of the model, and bounds the first two derivatives at `0`
of the error `q - quotientModel` at a critical point.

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
  while `‖fderiv ℝ q 0‖` is bounded. Both bounds, and the smoothness of `q` at `0`, come from
  `IsAsymptoticallyHolomorphic.exists_contDiffAt_quotientReading_norm_fderiv_le`, in the same
  namespace, on which
  `IsAsymptoticallyHolomorphic.exists_norm_complexAntilinearPart_fderiv_quotientDelReading_le`
  rests too.
  Applied to the swapped pair `fun k y ↦ (s k y).swap`, it gives the same bound where the second
  component dominates.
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

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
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
  obtain ⟨C, hC⟩ :=
    IsAsymptoticallyHolomorphic.exists_contDiffAt_quotientReading_norm_fderiv_le D hρ₀ hη hs₀ hs₁
  refine ⟨D.bound 1 * C, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀] with k hCk hk y hy hy₁ i j
  obtain ⟨hq2, hJd, hdJ, -, hq⟩ := hCk y hy hy₁
  have hb : 0 ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (norm_nonneg (fderiv ℝ (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph) 0)).trans hdJ
  have he (l : ι) : ‖complexToRealEuclideanIsometry ι (EuclideanSpace.single l (1 : ℂ))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
  rw [Matrix.sub_apply, Matrix.transpose_apply, D.quotientHessian_eq hk hq2,
    D.quotientHessian_eq hk hq2]
  refine (norm_complexLinearPart_fderiv_flatDelWith_apply_sub_le hJd
    (D.chartPushforward_zero_eq hk y) hq2 _ _).trans ?_
  rw [he, he, mul_one, mul_one]
  calc _ ≤ D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C :=
      mul_le_mul hdJ hq (norm_nonneg _) hb
    _ = D.bound 1 * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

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
    iteratedFDeriv ℝ 3 (D.quotientModel k x s c) z = 0 := by
  have h : fderiv ℝ (fderiv ℝ (D.quotientModel k x s c)) =
      fun _ ↦ D.quotientHessianForm k x s :=
    funext (D.fderiv_fderiv_quotientModel k x s c)
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, h,
    iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]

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

/-- Where the reading `q = D.quotientReading k x s` is `C²` at `0` and the structure `J'`
pushed forward by the chart is differentiable at `0`, the second derivative at `0` of the
error `q - D.quotientModel k x s c` has norm at most
`(2 + card ι) * (‖d(∂̄_{J'} q)₀‖ + ‖dJ'₀‖ * ‖dq₀‖)`, for `∂̄_{J'}` the flat `∂̄` for `J'`. -/
theorem norm_fderiv_fderiv_quotientReading_sub_quotientModel_le [I.Boundaryless] {k : ℕ}
    (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y} (c : ℂ)
    (hq2 : ContDiffAt ℝ 2 (D.quotientReading k x s) 0)
    (hJd : DifferentiableAt ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0) :
    ‖fderiv ℝ (fderiv ℝ (D.quotientReading k x s - D.quotientModel k x s c)) 0‖ ≤
      (2 + Fintype.card ι : ℝ) *
        (‖fderiv ℝ (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (D.quotientReading k x s)) 0‖ +
          ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0‖ *
            ‖fderiv ℝ (D.quotientReading k x s) 0‖) := by
  set q := D.quotientReading k x s
  set Q := D.quotientModel k x s c
  -- Near `0`, the derivative of the error is that of `q` minus that of the model.
  have hE : fderiv ℝ (q - Q) =ᶠ[nhds 0] fderiv ℝ q - fderiv ℝ Q := by
    filter_upwards [(hq2.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)] with
      z hz
    rw [fderiv_sub hz ((D.contDiff_quotientModel (n := 1) k x s c).differentiable
      one_ne_zero z), Pi.sub_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ q) 0 :=
    (hq2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdQ : DifferentiableAt ℝ (fderiv ℝ Q) 0 :=
    ((D.contDiff_quotientModel (n := 2) k x s c).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero 0
  rw [hE.fderiv_eq, fderiv_sub hdf hdQ]
  refine opNorm_le_bound₂ _ (by positivity) fun a v ↦ ?_
  rw [sub_apply, sub_apply, fderiv_fderiv_quotientModel, quotientHessianForm_apply]
  exact norm_fderiv_fderiv_apply_sub_toLinearMap₂'_le hJd (D.chartPushforward_zero_eq hk x) hq2
    (D.quotientHessian_eq hk hq2) a v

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
  obtain ⟨C₁, hC₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_contDiffAt_quotientReading_norm_fderiv_le D hρ₀ hη hs₀ hs₁
  obtain ⟨C₂, hC₂⟩ := D.exists_norm_zeroOnePart_pencilQuotient_le hg hη hs₀ hs₁
  refine ⟨max C₂ ((2 + Fintype.card ι) * (C₁ + D.bound 1 * C₁)), ?_⟩
  filter_upwards [hC₁, hC₂, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0] with
    k hCk hCk₂ hk hk0 y hy hy₁ hdel
  obtain ⟨hq2, hJd, hdJ, hdq, hq⟩ := hCk y hy hy₁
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
  · refine (D.norm_fderiv_fderiv_quotientReading_sub_quotientModel_le hk 0 hq2 hJd).trans ?_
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

end RescaledUnitaryCharts

end SymplecticGeometry

end
