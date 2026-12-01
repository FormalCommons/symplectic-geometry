/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp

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
* `Filter.EventuallyEq.gaussianDel`: `gaussianDel c` is a local operator; functions with the
  same germ at `z` have the same `gaussianDel c` near `z`.
* `SymplecticGeometry.fderiv_gaussianDel_apply`: for `f` of class `C²` at `z`, the `i`-th
  component of the real derivative of `gaussianDel c f` at `z`, in the direction `v`, is
  `D(∂f/∂z_i)(z) v - c (v̄_i f(z) + z̄_i Df(z) v)`.
* `SymplecticGeometry.fderiv_gaussianDel_sub`: the real derivative of `gaussianDel c` commutes
  with subtraction at points where both functions are `C²`.
* `SymplecticGeometry.norm_fderiv_gaussianDel_le`,
  `SymplecticGeometry.norm_fderiv_gaussianDel_le_jetNormAt`: the operator norm of the real
  derivative of `gaussianDel c f` at `z` is bounded by the first two derivatives of `f` and its
  value at `z`, and so by `card σ * (1 + |c|) * (1 + ‖z‖)` times its `2`-jet norm there.
* `SymplecticGeometry.norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_zero_le`,
  `SymplecticGeometry.norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_le_jetNormAt`: hence the
  real derivatives of `gaussianDel c f` and `gaussianDel c g` are compared through the `2`-jet of
  `f - g`; at the origin only the value and the second derivative of `f - g` enter.
* `SymplecticGeometry.gaussianDel_eq_wirtingerCoordsCLM_fderiv_sub`: `gaussianDel c f z` is
  `TauCeti.wirtingerCoordsCLM σ` applied to `Df(z)`, minus `c f(z)` times the vector of the
  conjugate coordinates of `z`.
* `SymplecticGeometry.jetNormAt_gaussianDel_le`,
  `SymplecticGeometry.exists_jetNormAt_gaussianDel_le`:
  the `r`-jet norm of `gaussianDel c f` at `z` is at most `card σ + 2 ^ r * |c| * (1 + ‖z‖)` times
  the `(r + 1)`-jet norm of `f` there, and so at most a constant times it on a ball.
* `SymplecticGeometry.modelDel_mul_gaussian_complexToRealEuclideanIsometry_single`: for the
  Gaussian `G` and `e = TauCeti.complexToRealEuclideanIsometry ι`, the model `∂` of `q G` at
  `e u` on the vector `e (EuclideanSpace.single i 1)` is
  `G (e u)` times the `i`-th component of `gaussianDel (1 / 2) (q ∘ e) u`. It combines
  `SymplecticGeometry.modelDel_mul_gaussian` with
  `SymplecticGeometry.wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`.
* `SymplecticGeometry.contDiffAt_gaussianDel_comp_symm` and
  `SymplecticGeometry.contDiffAt_gaussian_smul_gaussianDel`: where `q` is `C^(n+1)`,
  `gaussianDel c (q ∘ e) ∘ e.symm` and `y ↦ G y • gaussianDel (1 / 2) (q ∘ e) (e.symm y)` are
  `C^n`.
* `SymplecticGeometry.fderiv_gaussian_smul_gaussianDel_zero`: where `q` is `C²` at `0`, the
  Gaussian factor does not change the derivative at `0`, which is that of
  `gaussianDel (1 / 2) (q ∘ e)` composed with `e.symm`.
* `SymplecticGeometry.exists_jetNormAt_gaussian_smul_gaussianDel_le`: on a ball, the `r`-jet of
  `y ↦ G y • gaussianDel (1 / 2) (q ∘ e) (e.symm y)` is at most a constant times the
  `(r + 1)`-jet of `q`.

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

/-- `gaussianDel c` is a local operator: functions that agree near `z` have `gaussianDel c`
agreeing near `z`. -/
theorem _root_.Filter.EventuallyEq.gaussianDel (c : ℝ)
    {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ} (h : f =ᶠ[nhds z] g) :
    gaussianDel c f =ᶠ[nhds z] gaussianDel c g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [gaussianDel_def, gaussianDel_def, hy.wirtingerDeriv_eq, hy.eq_of_nhds]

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
    by fun_prop
  rw [← hG.fderiv_piLp_apply, hfun, fderiv_fun_sub hW (hcL.fun_mul hf1), fderiv_fun_mul hcL hf1,
    fderiv_const_mul L.differentiableAt, L.fderiv]
  simp only [sub_apply, add_apply, smul_apply, hL, smul_eq_mul]
  ring

/-- The real derivative of `gaussianDel c` commutes with subtraction at points where both
functions are `C²`. -/
theorem fderiv_gaussianDel_sub (c : ℝ) {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (gaussianDel c (f - g)) z =
      fderiv ℝ (gaussianDel c f) z - fderiv ℝ (gaussianDel c g) z := by
  have heq : gaussianDel c (f - g) =ᶠ[nhds z] gaussianDel c f - gaussianDel c g := by
    filter_upwards [hf.eventually_differentiableAt (by simp),
      hg.eventually_differentiableAt (by simp)] with y hfy hgy
    exact gaussianDel_sub c hfy hgy
  rw [heq.fderiv_eq, fderiv_sub ((contDiffAt_gaussianDel c (n := 1) hf).differentiableAt
    one_ne_zero) ((contDiffAt_gaussianDel c (n := 1) hg).differentiableAt one_ne_zero)]

/-- **A bound on the real derivative of `gaussianDel`.** For `f` of class `C²` at `z`, the
operator norm of the real derivative of `gaussianDel c f` at `z` is at most
`n (‖D²f(z)‖ + |c| (‖f z‖ + ‖z‖ ‖Df(z)‖))`, with `n = card σ`. -/
theorem norm_fderiv_gaussianDel_le (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ 2 f z) :
    ‖fderiv ℝ (gaussianDel c f) z‖ ≤ Fintype.card σ *
      (‖iteratedFDeriv ℝ 2 f z‖ + |c| * (‖f z‖ + ‖z‖ * ‖fderiv ℝ f z‖)) := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [mul_assoc]
  refine PiLp.norm_le_card_mul_of_norm_apply_le fun i ↦ ?_
  rw [fderiv_gaussianDel_apply c hf]
  have hW := hf.norm_fderiv_wirtingerDeriv_apply_single_le i
  have hvi : ‖conj (v i)‖ ≤ ‖v‖ := by rw [RCLike.norm_conj]; exact PiLp.norm_apply_le v i
  have hzi : ‖conj (z i)‖ ≤ ‖z‖ := by rw [RCLike.norm_conj]; exact PiLp.norm_apply_le z i
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := (fderiv ℝ (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z).le_opNorm v
  have h2 : ‖conj (v i) * f z + conj (z i) * fderiv ℝ f z v‖ ≤
      (‖f z‖ + ‖z‖ * ‖fderiv ℝ f z‖) * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := (fderiv ℝ f z).le_opNorm v
    have := mul_le_mul hzi this (norm_nonneg _) (norm_nonneg z)
    have := mul_le_mul_of_nonneg_right hvi (norm_nonneg (f z))
    nlinarith [norm_nonneg v, norm_nonneg (f z)]
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have := mul_le_mul_of_nonneg_right hW (norm_nonneg v)
  nlinarith

/-- **A bound on the real derivative of `gaussianDel` by the `2`-jet.** For `f` of class `C²` at
`z`, the operator norm of the real derivative of `gaussianDel c f` at `z` is at most
`n (1 + |c|) (1 + ‖z‖)` times the `2`-jet norm of `f` at `z`, with `n = card σ`. -/
theorem norm_fderiv_gaussianDel_le_jetNormAt (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ 2 f z) :
    ‖fderiv ℝ (gaussianDel c f) z‖ ≤
      Fintype.card σ * (1 + |c|) * (1 + ‖z‖) * jetNormAt ℝ 2 f z := by
  refine (norm_fderiv_gaussianDel_le c hf).trans ?_
  have h0 := norm_le_jetNormAt (𝕜 := ℝ) 2 f z
  have h1 := norm_fderiv_le_jetNormAt (𝕜 := ℝ) (by norm_num : 1 ≤ 2) f z
  have h2 := norm_iteratedFDeriv_le_jetNormAt (𝕜 := ℝ) (j := 2) (r := 2) le_rfl f z
  have hJ := jetNormAt_nonneg (𝕜 := ℝ) 2 f z
  have hz := norm_nonneg z
  have hc := abs_nonneg c
  rw [mul_assoc, mul_assoc]
  gcongr
  have : ‖z‖ * ‖fderiv ℝ f z‖ ≤ ‖z‖ * jetNormAt ℝ 2 f z := by gcongr
  nlinarith

/-- **The real derivatives of `gaussianDel` at the origin, compared through the `2`-jet.** For
`f` and `g` of class `C²` at `0`, the real derivatives at `0` of `gaussianDel c f` and
`gaussianDel c g` differ in operator norm by at most `n (‖D²(f - g)(0)‖ + |c| ‖f 0 - g 0‖)`, with
`n = card σ`; the first derivative of `f - g` does not enter. -/
theorem norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_zero_le (c : ℝ)
    {f g : EuclideanSpace ℂ σ → ℂ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    ‖fderiv ℝ (gaussianDel c f) 0 - fderiv ℝ (gaussianDel c g) 0‖ ≤
      Fintype.card σ * (‖iteratedFDeriv ℝ 2 (f - g) 0‖ + |c| * ‖f 0 - g 0‖) := by
  have h := norm_fderiv_gaussianDel_le c (show ContDiffAt ℝ 2 (f - g) _ from hf.sub hg)
  rwa [fderiv_gaussianDel_sub c hf hg, norm_zero, zero_mul, add_zero, Pi.sub_apply] at h

/-- **The real derivatives of `gaussianDel`, compared through the `2`-jet.** For `f` and `g` of
class `C²` at `z`, the real derivatives at `z` of `gaussianDel c f` and `gaussianDel c g` differ
in operator norm by at most `n (1 + |c|) (1 + ‖z‖)` times the `2`-jet norm of `f - g` at `z`,
with `n = card σ`. -/
theorem norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_le_jetNormAt (c : ℝ)
    {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    ‖fderiv ℝ (gaussianDel c f) z - fderiv ℝ (gaussianDel c g) z‖ ≤
      Fintype.card σ * (1 + |c|) * (1 + ‖z‖) * jetNormAt ℝ 2 (f - g) z := by
  rw [← fderiv_gaussianDel_sub c hf hg]
  exact norm_fderiv_gaussianDel_le_jetNormAt c (show ContDiffAt ℝ 2 (f - g) _ from hf.sub hg)

/-- `gaussianDel c f z` is the vector of Wirtinger derivatives of `f` at `z`, the image of the
real derivative `Df(z)` under `wirtingerCoordsCLM σ`, minus `c f(z)` times the vector of the
conjugate coordinates of `z`. -/
theorem gaussianDel_eq_wirtingerCoordsCLM_fderiv_sub (c : ℝ) (f : EuclideanSpace ℂ σ → ℂ)
    (z : EuclideanSpace ℂ σ) :
    gaussianDel c f z = wirtingerCoordsCLM σ (fderiv ℝ f z) -
      ((c : ℂ) * f z) • WithLp.toLp 2 fun i ↦ conj (z i) := by
  ext i
  simp only [gaussianDel_apply, PiLp.sub_apply, wirtingerCoordsCLM_fderiv_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- **The jets of `gaussianDel` bounded by the jets of the function.** For `f` of class
`C^(r+1)` at `z`, the `r`-jet norm of `gaussianDel c f` at `z` is at most
`n + 2 ^ r |c| (1 + ‖z‖)` times the `(r + 1)`-jet norm of `f` at `z`, with `n = card σ`. -/
theorem jetNormAt_gaussianDel_le (c : ℝ) {r : ℕ} {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ (r + 1) f z) :
    jetNormAt ℝ r (gaussianDel c f) z ≤
      (Fintype.card σ + 2 ^ r * |c| * (1 + ‖z‖)) * jetNormAt ℝ (r + 1) f z := by
  set Φ := wirtingerCoordsCLM σ
  -- The conjugation of the coordinates, of norm `≤ 1`.
  set M : EuclideanSpace ℂ σ →L[ℝ] EuclideanSpace ℂ σ :=
    ((EuclideanSpace.equiv σ ℂ).symm.toContinuousLinearMap.restrictScalars ℝ) ∘L
      ContinuousLinearMap.pi fun i ↦ Complex.conjCLE.toContinuousLinearMap ∘L
        ((EuclideanSpace.proj i : EuclideanSpace ℂ σ →L[ℂ] ℂ).restrictScalars ℝ)
  have hM : ‖M‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    simp [M]
  have heq : gaussianDel c f =
      (fun y ↦ Φ (fderiv ℝ f y)) - (c : ℂ) • fun y ↦ f y • M y := by
    funext y
    rw [gaussianDel_eq_wirtingerCoordsCLM_fderiv_sub]
    ext i
    simp [Φ, M, mul_smul]
  have hd : ContDiffAt ℝ r (fderiv ℝ f) z := hf.fderiv_right le_rfl
  have hfr : ContDiffAt ℝ r f z := hf.of_le (by simp)
  have hMr : ContDiffAt ℝ r M z := M.contDiff.contDiffAt
  have hg : ContDiffAt ℝ r (fun y ↦ f y • M y) z := hfr.smul hMr
  set J := jetNormAt ℝ (r + 1) f z
  have hJ : 0 ≤ J := jetNormAt_nonneg _ _ _
  have hdJ : jetNormAt ℝ r (fderiv ℝ f) z ≤ J := jetNormAt_fderiv_le r f z
  have h₁ : jetNormAt ℝ r (fun y ↦ Φ (fderiv ℝ f y)) z ≤ Fintype.card σ * J :=
    (jetNormAt_comp_left_le Φ hd).trans (mul_le_mul norm_wirtingerCoordsCLM_le hdJ
      (jetNormAt_nonneg _ _ _) (by positivity))
  have h₂ : jetNormAt ℝ r (fun y ↦ f y • M y) z ≤ 2 ^ r * J * (1 + ‖z‖) := by
    refine (jetNormAt_fun_smul_le hfr hMr).trans ?_
    have := jetNormAt_mono (𝕜 := ℝ) f z (Nat.le_succ r)
    exact mul_le_mul (by gcongr) (jetNormAt_continuousLinearMap_le_one_add_norm hM r z)
      (jetNormAt_nonneg _ _ _) (by positivity)
  rw [heq]
  refine (jetNormAt_sub_le (f := fun y ↦ Φ (fderiv ℝ f y)) (g := (c : ℂ) • fun y ↦ f y • M y)
    (Φ.contDiff.contDiffAt.comp z hd) (hg.const_smul (c : ℂ))).trans ?_
  rw [jetNormAt_smul, Complex.norm_real, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left h₂ (abs_nonneg c)
  linarith

/-- **The jets of `gaussianDel` on a ball.** For `c` and `ρ` real and `r : ℕ`, there is `K` such
that for every `f` and every `z` with `‖z‖ ≤ ρ` at which `f` is `C^(r+1)`, the `r`-jet norm of
`gaussianDel c f` at `z` is at most `K` times the `(r + 1)`-jet norm of `f` at `z`. -/
theorem exists_jetNormAt_gaussianDel_le (c ρ : ℝ) (r : ℕ) :
    ∃ K : ℝ, ∀ {f : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}, ‖z‖ ≤ ρ →
      ContDiffAt ℝ (r + 1) f z →
        jetNormAt ℝ r (gaussianDel c f) z ≤ K * jetNormAt ℝ (r + 1) f z :=
  ⟨Fintype.card σ + 2 ^ r * |c| * (1 + ρ), fun {f z} hz hf ↦
    (jetNormAt_gaussianDel_le c hf).trans <| by
      have := jetNormAt_nonneg (𝕜 := ℝ) (r + 1) f z
      gcongr⟩

/-! ### The Gaussian of the frame -/

variable {ι : Type*} [Fintype ι]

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

/-- **`gaussianDel` read on `StdSpace ι` is smooth where `q` is.** For
`e = complexToRealEuclideanIsometry ι`, if `q : StdSpace ι → ℂ` is `C^(n+1)` at `w`, then
`gaussianDel c (q ∘ e) ∘ e.symm` is `C^n` at `w`. -/
theorem contDiffAt_gaussianDel_comp_symm [DecidableEq ι] (c : ℝ) {q : StdSpace ι → ℂ}
    {w : StdSpace ι} {n : WithTop ℕ∞} (hq : ContDiffAt ℝ (n + 1) q w) :
    ContDiffAt ℝ n (gaussianDel c (q ∘ complexToRealEuclideanIsometry ι) ∘
      (complexToRealEuclideanIsometry ι).symm) w := by
  set e := complexToRealEuclideanIsometry ι
  have hqe : ContDiffAt ℝ (n + 1) (q ∘ e) (e.symm w) :=
    ContDiffAt.comp _ (by simpa using hq) e.toContinuousLinearEquiv.contDiff.contDiffAt
  exact (contDiffAt_gaussianDel c hqe).comp w e.symm.toContinuousLinearEquiv.contDiff.contDiffAt

/-- **The Gaussian times `gaussianDel` is smooth where `q` is.** For
`e = complexToRealEuclideanIsometry ι` and the Gaussian `G = exp (-‖·‖ ^ 2 / 4)`, if
`q : StdSpace ι → ℂ` is `C^(n+1)` at `w`, then `y ↦ G y • gaussianDel (1 / 2) (q ∘ e) (e.symm y)`
is `C^n` at `w`. -/
theorem contDiffAt_gaussian_smul_gaussianDel [DecidableEq ι] {q : StdSpace ι → ℂ} {w : StdSpace ι}
    {n : WithTop ℕ∞} (hq : ContDiffAt ℝ (n + 1) q w) :
    ContDiffAt ℝ n (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
        ((complexToRealEuclideanIsometry ι).symm y)) w :=
  contDiff_ofReal_gaussian.contDiffAt.smul (contDiffAt_gaussianDel_comp_symm (1 / 2) hq)

/-- **The derivative at the origin of the Gaussian times `gaussianDel`.** For
`e = complexToRealEuclideanIsometry ι`, the Gaussian `G = exp (-‖·‖ ^ 2 / 4)` and
`q : StdSpace ι → ℂ` of class `C²` at `0`, the real derivative at `0` of
`y ↦ G y • gaussianDel (1 / 2) (q ∘ e) (e.symm y)` is that of `gaussianDel (1 / 2) (q ∘ e)` at
`0` composed with `e.symm`: the Gaussian is `1` at `0` and flat there. -/
theorem fderiv_gaussian_smul_gaussianDel_zero [DecidableEq ι] {q : StdSpace ι → ℂ}
    (hq : ContDiffAt ℝ 2 q 0) :
    fderiv ℝ (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) •
        gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
          ((complexToRealEuclideanIsometry ι).symm y)) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)) 0).comp
        ((complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv :
          StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
  set e := complexToRealEuclideanIsometry ι
  have hΨ : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    (contDiffAt_gaussianDel_comp_symm (n := 1) (1 / 2) hq).differentiableAt one_ne_zero
  have h := e.symm.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
    (f := gaussianDel (1 / 2) (q ∘ e)) (x := (0 : StdSpace ι))
  rw [map_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  exact (fderiv_ofReal_gaussian_smul_zero hΨ).trans h

/-- **The jets of the Gaussian times `gaussianDel` on a ball.** For `ρ` real and `r : ℕ`, there is
`K` such that, for `e = complexToRealEuclideanIsometry ι` and the Gaussian
`G = exp (-‖·‖ ^ 2 / 4)`, for every `q : StdSpace ι → ℂ` and every `w` with `‖w‖ ≤ ρ` at which
`q` is `C^(r+1)`, the `r`-jet norm at `w` of `y ↦ G y • gaussianDel (1 / 2) (q ∘ e) (e.symm y)`
is at most `K` times the `(r + 1)`-jet norm of `q` at `w`. -/
theorem exists_jetNormAt_gaussian_smul_gaussianDel_le [DecidableEq ι] (ρ : ℝ) (r : ℕ) :
    ∃ K : ℝ, ∀ {q : StdSpace ι → ℂ} {w : StdSpace ι}, ‖w‖ ≤ ρ → ContDiffAt ℝ (r + 1) q w →
      jetNormAt ℝ r (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) •
          gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
            ((complexToRealEuclideanIsometry ι).symm y)) w ≤
        K * jetNormAt ℝ (r + 1) q w := by
  obtain ⟨Kg, hKg⟩ := exists_jetNormAt_gaussianDel_le (σ := ι) (1 / 2 : ℝ) ρ r
  obtain ⟨BG, hBG0, hBG⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ)
    (contDiff_ofReal_gaussian (E := StdSpace ι) (n := r)) (isCompact_closedBall 0 ρ)
  set e := complexToRealEuclideanIsometry ι
  refine ⟨2 ^ r * BG * max Kg 0, fun {q w} hw hq ↦ ?_⟩
  have hqe : ContDiffAt ℝ (r + 1) (q ∘ e) (e.symm w) :=
    ContDiffAt.comp _ (by simpa using hq) e.toContinuousLinearEquiv.contDiff.contDiffAt
  have hg : ContDiffAt ℝ r (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) w :=
    contDiffAt_gaussianDel_comp_symm (n := r) (1 / 2) (by exact_mod_cast hq)
  have h₁ := jetNormAt_fun_smul_le (contDiff_ofReal_gaussian (n := r)).contDiffAt hg
  have h₂ : jetNormAt ℝ r (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) w ≤
      max Kg 0 * jetNormAt ℝ (r + 1) q w := by
    rw [jetNormAt_comp_linearIsometryEquiv]
    refine (hKg (by simpa using hw) (by exact_mod_cast hqe)).trans ?_
    rw [← jetNormAt_comp_linearIsometryEquiv, show (q ∘ e) ∘ e.symm = q by ext; simp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormAt_nonneg _ _ _)
  have h₃ := hBG w (mem_closedBall_zero_iff.2 hw)
  calc _ ≤ 2 ^ r * jetNormAt ℝ r (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) w *
        jetNormAt ℝ r (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) w := h₁
    _ ≤ 2 ^ r * BG * (max Kg 0 * jetNormAt ℝ (r + 1) q w) := by
        gcongr
        · exact jetNormAt_nonneg _ _ _
    _ = 2 ^ r * BG * max Kg 0 * jetNormAt ℝ (r + 1) q w := by ring

end SymplecticGeometry

end
