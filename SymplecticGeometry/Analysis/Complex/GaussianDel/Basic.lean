/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# The Gaussian `(1,0)`-derivative

For `c : ℝ` and `f : ℂⁿ → ℂ`, the map `gaussianDel c f : ℂⁿ → ℂⁿ` has the components
`z ↦ ∂f/∂z_i (z) - c z̄_i f(z)`. For `c = 1 / 2` it is the model `∂` of `f G` for the Gaussian
`G = exp (-‖z‖ ^ 2 / 4)` of the library's frame, divided by `G` and read in the complex
coordinates of `ℂⁿ`; it is the map whose real transversality to `0` the local step of Giroux's
Lemma 14 controls [Giroux2017, Section B].

## Main definitions

* `SymplecticGeometry.gaussianDel`: the map above, on `EuclideanSpace ℂ σ`, with the Wirtinger
  derivatives `TauCeti.wirtingerDeriv f z (EuclideanSpace.single i 1)`.

## Main results

* `SymplecticGeometry.gaussianDel_add`, `gaussianDel_sub`, `gaussianDel_smul`,
  `gaussianDel_zero`: `gaussianDel c f z` is complex linear in `f`, at points where the functions
  are real differentiable.
* `SymplecticGeometry.contDiffAt_gaussianDel`: `gaussianDel c f` is `C^n` where `f` is
  `C^(n+1)`.
* `SymplecticGeometry.fderiv_gaussianDel_apply`: for `f` of class `C²` at `z`, the `i`-th
  component of the real derivative of `gaussianDel c f` at `z`, in the direction `v`, is
  `D(∂f/∂z_i)(z) v - c (v̄_i f(z) + z̄_i Df(z) v)`.
* `SymplecticGeometry.gaussianConnectionForm_complexToRealEuclideanIsometry`: read through the
  isometry `e = TauCeti.complexToRealEuclideanIsometry ι`, the connection form of the Gaussian is
  `v ↦ -⟪u, v⟫ / 2`, with the Hermitian product of `ℂⁿ`.
* `SymplecticGeometry.modelDel_mul_gaussian_complexToRealEuclideanIsometry_single`: for the
  Gaussian `G`, the model `∂` of `q G` at `e u` on the vector `e (EuclideanSpace.single i 1)` is
  `G (e u)` times the `i`-th component of `gaussianDel (1 / 2) (q ∘ e) u`. It combines
  `SymplecticGeometry.modelDel_mul_gaussian` with
  `SymplecticGeometry.wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`.

## Implementation notes

`gaussianDel` is stated in coordinates on `EuclideanSpace ℂ σ`, as
`SymplecticGeometry.transversalityMap` is, rather than for the Gaussian of a frame on
`StdSpace ι`: the constant `c` is a parameter, and the frame's normalization is `c = 1 / 2`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open TauCeti ComplexConjugate ContinuousLinearMap

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The **Gaussian `(1,0)`-derivative** of `f : ℂⁿ → ℂ` with constant `c`: the map
`ℂⁿ → ℂⁿ` whose `i`-th component at `z` is `∂f/∂z_i (z) - c z̄_i f(z)`, with the Wirtinger
derivative `∂f/∂z_i (z) = wirtingerDeriv f z (EuclideanSpace.single i 1)`. It is a version in
coordinates of the model `∂` of `f G` divided by a Gaussian `G`; the library's Gaussian
`exp (-‖z‖ ^ 2 / 4)` gives `c = 1 / 2`
(`modelDel_mul_gaussian_complexToRealEuclideanIsometry_single`). -/
noncomputable def gaussianDel (c : ℝ) (f : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ σ :=
  WithLp.toLp 2 fun i ↦ wirtingerDeriv f z (EuclideanSpace.single i 1) - c * conj (z i) * f z

theorem gaussianDel_def (c : ℝ) (f : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    gaussianDel c f z = WithLp.toLp 2 fun i ↦
      wirtingerDeriv f z (EuclideanSpace.single i 1) - c * conj (z i) * f z :=
  (rfl)

@[simp]
theorem gaussianDel_apply (c : ℝ) (f : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ)
    (i : σ) :
    gaussianDel c f z i = wirtingerDeriv f z (EuclideanSpace.single i 1) - c * conj (z i) * f z :=
  (rfl)

/-- `gaussianDel c` is additive at points where both functions are real differentiable. -/
theorem gaussianDel_add (c : ℝ) {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gaussianDel c (f + g) z = gaussianDel c f z + gaussianDel c g z := by
  ext i
  simp only [gaussianDel_apply, wirtingerDeriv_add hf hg, PiLp.add_apply,
    add_apply, Pi.add_apply]
  ring

/-- `gaussianDel c` commutes with subtraction at points where both functions are real
differentiable. -/
theorem gaussianDel_sub (c : ℝ) {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gaussianDel c (f - g) z = gaussianDel c f z - gaussianDel c g z := by
  ext i
  simp only [gaussianDel_apply, wirtingerDeriv_sub hf hg, PiLp.sub_apply,
    sub_apply, Pi.sub_apply]
  ring

/-- `gaussianDel c` commutes with multiplication by a complex constant. -/
theorem gaussianDel_smul (c : ℝ) (a : ℂ) (f : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    gaussianDel c (a • f) z = a • gaussianDel c f z := by
  ext i
  simp only [gaussianDel_apply, wirtingerDeriv_const_smul, PiLp.smul_apply,
    smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `gaussianDel c` of the zero function is zero. -/
@[simp]
theorem gaussianDel_zero (c : ℝ) : gaussianDel c (0 : EuclideanSpace ℂ σ → ℂ) = 0 := by
  funext z
  simpa using gaussianDel_smul c 0 0 z

/-- `gaussianDel c f` is `C^n` at `z` where `f` is `C^(n+1)`. -/
theorem contDiffAt_gaussianDel (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (gaussianDel c f) z := by
  rw [contDiffAt_piLp]
  intro i
  simp only [gaussianDel_apply]
  have hconj : ContDiffAt ℝ n (fun y : EuclideanSpace ℂ σ ↦ conj (y i)) z :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      (contDiff_piLp_apply (p := 2) (i := i))).contDiffAt
  exact (hf.wirtingerDeriv_apply le_rfl _).sub
    ((contDiffAt_const.mul hconj).mul (hf.of_le (le_add_of_nonneg_right zero_le_one)))

/-- **The real derivative of `gaussianDel`.** For `f` of class `C²` at `z`, the `i`-th
component of the real derivative of `gaussianDel c f` at `z` in the direction `v` is
`D(∂f/∂z_i)(z) v - c (v̄_i f(z) + z̄_i Df(z) v)`. -/
theorem fderiv_gaussianDel_apply (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    (hf : ContDiffAt ℝ 2 f z) (v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c f) z v i =
      fderiv ℝ (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z v -
        c * (conj (v i) * f z + conj (z i) * fderiv ℝ f z v) := by
  have hG : DifferentiableAt ℝ (gaussianDel c f) z :=
    (contDiffAt_gaussianDel c (n := 1) hf).differentiableAt one_ne_zero
  have hW : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z :=
    (hf.wirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  set L : EuclideanSpace ℂ σ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    ((EuclideanSpace.proj i : EuclideanSpace ℂ σ →L[ℂ] ℂ).restrictScalars ℝ)
  have hL (y : EuclideanSpace ℂ σ) : L y = conj (y i) := by simp [L]
  have hfun : (fun y ↦ gaussianDel c f y i) =
      fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1) - (c : ℂ) * L y * f y := by
    funext y
    rw [gaussianDel_apply, hL]
  have hcL : DifferentiableAt ℝ (fun y ↦ (c : ℂ) * L y) z :=
    (differentiableAt_const _).mul L.differentiableAt
  rw [← hG.fderiv_piLp_apply, hfun, fderiv_fun_sub hW (hcL.fun_mul hf1), fderiv_fun_mul hcL hf1,
    fderiv_const_mul L.differentiableAt, L.fderiv]
  simp only [sub_apply, add_apply, smul_apply, hL, smul_eq_mul]
  ring

/-! ### The Gaussian of the frame -/

variable {ι : Type*} [Fintype ι]

/-- Read through the isometry `e = complexToRealEuclideanIsometry ι`, the connection form of the
Gaussian is minus half the Hermitian product: `μ (e u) (e v) = -⟪u, v⟫ / 2`, for
`μ = gaussianConnectionForm`. -/
theorem gaussianConnectionForm_complexToRealEuclideanIsometry (u v : EuclideanSpace ℂ ι) :
    gaussianConnectionForm (complexToRealEuclideanIsometry ι u)
        (complexToRealEuclideanIsometry ι v) = -2⁻¹ * inner ℂ u v := by
  rw [gaussianConnectionForm_apply, stdForm_apply_eq_inner,
    stdComplexStructure_complexToRealEuclideanIsometry, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, EuclideanSpace.real_inner_eq_re_inner,
    EuclideanSpace.real_inner_eq_re_inner,
    inner_smul_left]
  conv_rhs => rw [← Complex.re_add_im (inner ℂ u v)]
  simp only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg]
  ring

/-- **The model `∂` of a product with the Gaussian, in complex coordinates.** For
`e = complexToRealEuclideanIsometry ι`, `G = exp (-‖·‖ ^ 2 / 4)` and `q` differentiable at
`e u`, the model `∂` of `q G` at `e u` on the vector `e (EuclideanSpace.single i 1)` is `G (e u)`
times the `i`-th component of `gaussianDel (1 / 2) (q ∘ e)` at `u`. -/
theorem modelDel_mul_gaussian_complexToRealEuclideanIsometry_single [DecidableEq ι]
    {q : StdSpace ι → ℂ} {u : EuclideanSpace ℂ ι}
    (hq : DifferentiableAt ℝ q (complexToRealEuclideanIsometry ι u)) (i : ι) :
    modelDel (fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)) (complexToRealEuclideanIsometry ι u)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) =
      Real.exp (-‖u‖ ^ 2 / 4) * gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι) u i := by
  rw [modelDel_mul_gaussian hq, gaussianDel_apply,
    wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply,
    LinearIsometryEquiv.norm_map, smul_apply, add_apply,
    smul_apply, gaussianConnectionForm_complexToRealEuclideanIsometry,
    EuclideanSpace.inner_single_right, Complex.real_smul, smul_eq_mul, Function.comp_apply]
  push_cast
  ring

end SymplecticGeometry

end
