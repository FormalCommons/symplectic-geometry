/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.Geometry.Manifold.DeRham.LogDeriv
public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import SymplecticGeometry.Analysis.Complex.RadialProjection
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.TensorUnit
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Geometry.Manifold.DeRham.AddCircle
import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods

/-!
# The angular forms of the circle and of the plane, and the integral angular class

The angular form `dθ` on the unit circle (`TauCeti.circleAngularForm`), the restriction of
`x dy - y dx`, is invariant under the rotations of the circle (Tau Ceti's
`TauCeti.mpullback_mul_left_circleAngularForm`). In the plane, `x dy - y dx = Im (conj z dz)`
is invariant under multiplication by a complex number of modulus one. The form also takes the
value `1` on the velocity of `Circle.exp` at `0`, the generator of the Lie algebra of the circle.

The plane form also transforms simply under the maps that read the angle off a point of the
plane: at a point of the unit circle its pull-back along `z ↦ z ^ k` is `k (x dy - y dx)`, and
away from `0` its pull-back along the radial projection `z ↦ z / ‖z‖` is the angular form
`‖z‖⁻² (x dy - y dx)` of the punctured plane. Read in `ℂ`, a map `u` into the circle has
derivative `du = u · i u^* dθ`, so that `u^* dθ = a db - b da` for its real and imaginary parts
`a` and `b`; for a smooth `u`, the pull-back `u^* dθ` is Tau Ceti's real
logarithmic derivative `circleLogDeriv u`.

## The integral angular class

The integral angular class `θ ∈ H¹(S¹; ℤ)` of `Circle` (`Circle.angularClass`) is Tau Ceti's
angular class `AddCircle.angularClass 1` of `ℝ / ℤ`, carried to `Circle` along the
diffeomorphism `[t] ↦ exp (2π i t)`. It is the integral class of `dθ / 2π`: the periods of `dθ`
are `2π` times the values of `θ`. This follows from Tau Ceti's statement for the time form `dt`
of `ℝ / ℤ`, `AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul`, since
`dt` corresponds to `dθ / 2π` (`AddCircle.mpullback_homeomorphCircle_symm_timeForm`), the pairing
is natural (`TopCat.singularKronecker_naturality`) and so are periods of forms
(`TauCeti.homologyPeriodHom_singularHomologyMap`).

For a smooth map `u : M → Circle`, the pulled-back class `u^* θ ∈ H¹(M; ℤ)` then evaluates each
class of `H₁(M; ℤ)` to the period of `u` on it, the integer `(2πi)⁻¹ ∫_c dlog u` of
`TauCeti.circlePeriodHom`: the periods of `u^* dθ = circleLogDeriv u` are `2π` times those of `u`
(`ContMDiffMap.homologyPeriodHom_circleLogDeriv`). With Tau Ceti's
`TauCeti.circlePeriodHom_surjective`, every integral class of degree one on a path-connected
σ-compact manifold is `u^* θ` for some smooth `u`. The argument follows Tau Ceti's
`TauCeti.SmoothMappingTorus.singularCohomologyMap_proj_angularClass`, which identifies a
pulled-back angular class with the integral class of a form in the same way.

The homology `((singularChains ℤ).obj (.of M)).homology 1` on which `TauCeti.circlePeriodHom` and
`TauCeti.homologyPeriodHom` are defined is the singular homology `H₁(M; 𝟙_ (ModuleCat ℤ))` that
the Kronecker pairing uses (`TauCeti.singularHomologyFunctor_obj_tensorUnit_obj`), and the maps
induced by continuous maps agree
(`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map`); so classes of the
one are paired directly with classes of the other.

## Main results

* `TauCeti.mpullback_mul_planeAngularForm`: multiplication by a complex number of modulus one
  preserves `x dy - y dx`.
* `SymplecticGeometry.circleAngularForm_one_circleLieGenerator`: `dθ` takes the value `1` on the
  generator `SymplecticGeometry.circleLieGenerator` of the Lie algebra of the circle.
* `SymplecticGeometry.leftMaurerCartanForm_circle_apply`,
  `SymplecticGeometry.mapCoeff_toSpanSingleton_circleAngularForm`: the left Maurer–Cartan form of
  `Circle` is `dθ ξ₀`, for the generator `ξ₀ = circleLieGenerator`.
* `TauCeti.mpullback_zpow_planeAngularForm_apply`,
  `TauCeti.mpullback_div_norm_planeAngularForm_apply`,
  `TauCeti.mpullback_div_norm_zpow_planeAngularForm_apply`: the pull-backs of `x dy - y dx` along
  `z ↦ z ^ k` on the unit circle, along `z ↦ z / ‖z‖`, and along `z ↦ (z / ‖z‖) ^ k`.
* `TauCeti.mlogDeriv_coe_circle_apply`, `TauCeti.mvfderiv_coe_circle_apply`: `dlog u = i u^* dθ`
  and `du = u · i u^* dθ` for a map `u` into the circle.
* `TauCeti.mpullback_circleAngularForm_apply_eq_re_mul_sub`: `u^* dθ = a db - b da` for the real
  and imaginary parts `a`, `b` of a map `u` into the circle.
* `TauCeti.mpullback_circleExp_comp_circleAngularForm_apply`: `y ↦ exp (f y i)` pulls `dθ` back
  to `df`.
* `ContMDiffMap.mpullback_circleAngularForm`: `u^* dθ` is the real logarithmic derivative of a
  smooth `u : M → Circle`.
* `Circle.angularClass`: the integral angular class `θ ∈ H¹(S¹; ℤ)`.
* `Circle.homologyPeriodHom_circleAngularForm_eq_singularKronecker_angularClass_mul`: the periods
  of `dθ` are `2π` times the values of `θ`.
* `ContMDiffMap.singularKronecker_singularCohomologyMap_angularClass`: `⟨u^* θ, c⟩` is the period
  of `u` on `c`.
* `ContMDiffMap.exists_singularCohomologyMap_angularClass_eq`: every class of `H¹(M; ℤ)` is `u^* θ`
  for a smooth `u : M → Circle`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11 (the angle form on the
  circle).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- The plane angular form `x dy - y dx` at `z` is `Im (conj z · v)`. -/
theorem planeAngularForm_apply_eq_im (z : ℂ) (v : Fin 1 → ℂ) :
    planeAngularForm z v = ((starRingEnd ℂ) z * v 0).im := by
  rw [planeAngularForm_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Let `f` be a map of the plane with real derivative `f'` at `z`. If
`Im (conj (f z) · f' v) = c · Im (conj z · v)` for every `v`, then at `z` the pull-back of
`x dy - y dx` along `f` is `c (x dy - y dx)`. -/
theorem mpullback_planeAngularForm_eq_smul_of_hasFDerivAt {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f f' z) {c : ℝ}
    (h : ∀ v : ℂ, ((starRingEnd ℂ) (f z) * f' v).im = c * ((starRingEnd ℂ) z * v).im) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f planeAngularForm z = c • planeAngularForm z := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  -- The tangent vectors of `ℂ` are elements of `ℂ` only up to unfolding `TangentSpace`.
  erw [mpullback_apply, mfderiv_eq_fderiv, hf.fderiv, planeAngularForm_apply_eq_im,
    ContinuousAlternatingMap.smul_apply, planeAngularForm_apply_eq_im]
  exact h (v 0)

/-- Multiplication by a complex number `a` of modulus one preserves the `1`-form `x dy - y dx` on
the plane. -/
theorem mpullback_mul_planeAngularForm {a : ℂ} (ha : ‖a‖ = 1) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ a * z) planeAngularForm = planeAngularForm := by
  funext z
  rw [← one_smul ℝ (planeAngularForm z)]
  refine mpullback_planeAngularForm_eq_smul_of_hasFDerivAt
    ((hasFDerivAt_id z).const_mul a) fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, id, smul_eq_mul, one_mul]
  rw [Circle.conj_coe_mul_mul_coe_mul ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ z v]

/-! ### The plane angular form under powers and radial projection -/

/-- At a point `u` of the unit circle, the pull-back of `x dy - y dx` along `z ↦ z ^ k` is
`k (x dy - y dx)`. -/
theorem mpullback_zpow_planeAngularForm_apply {u : ℂ} (hu : ‖u‖ = 1) (k : ℤ) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ k) planeAngularForm u =
      (k : ℝ) • planeAngularForm u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hconj : (starRingEnd ℂ) u = u⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu]
    simp
  refine mpullback_planeAngularForm_eq_smul_of_hasFDerivAt
    ((hasStrictDerivAt_zpow k u (Or.inl hu0)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    fun v ↦ ?_
  have h1 : u ^ (-k) * u ^ k = 1 := by
    rw [← zpow_add₀ hu0]
    simp
  have h : (starRingEnd ℂ) (u ^ k) * (v * ((k : ℂ) * u ^ (k - 1))) =
      (k : ℝ) * ((starRingEnd ℂ) u * v) := by
    rw [map_zpow₀, hconj, zpow_sub₀ hu0, zpow_one, inv_zpow', Complex.ofReal_intCast]
    field_simp
    linear_combination (v * k) * h1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  rw [h, Complex.im_ofReal_mul]

/-- Away from `0`, the pull-back of `x dy - y dx` along the radial projection `z ↦ z / ‖z‖` onto
the unit circle is the angular form `‖z‖⁻² (x dy - y dx)`. -/
theorem mpullback_div_norm_planeAngularForm_apply {w : ℂ} (hw : w ≠ 0) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z / ‖z‖) planeAngularForm w =
      (‖w‖ ^ 2)⁻¹ • planeAngularForm w := by
  have hn : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖⁻¹) w :=
    ((contDiffAt_norm ℝ hw (n := 1)).differentiableAt one_ne_zero).inv (norm_ne_zero_iff.2 hw)
  have hd := hn.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) w)
  have heq : ((fun z : ℂ ↦ ‖z‖⁻¹) • id) = fun z : ℂ ↦ z / ‖z‖ := by
    funext z
    simp [div_eq_inv_mul, Complex.real_smul]
  rw [heq] at hd
  refine mpullback_planeAngularForm_eq_smul_of_hasFDerivAt hd fun v ↦ ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, id, Complex.real_smul, map_div₀, Complex.conj_ofReal]
  have h1 : ((starRingEnd ℂ) w * w).im = 0 := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  -- The derivative of `z / ‖z‖` is `v / ‖w‖` plus a real multiple of `w`.
  set t := fderiv ℝ (fun z : ℂ ↦ ‖z‖⁻¹) w v
  rw [show (starRingEnd ℂ) w / ‖w‖ * (((‖w‖⁻¹ : ℝ) : ℂ) * v + (t : ℂ) * w) =
      (((‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) w * v) +
        ((t / ‖w‖ : ℝ) : ℂ) * ((starRingEnd ℂ) w * w) by
    push_cast
    field_simp,
    Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h1, mul_zero, add_zero]

/-- Away from `0`, the pull-back of `x dy - y dx` along `z ↦ (z / ‖z‖) ^ k` is
`k ‖z‖⁻² (x dy - y dx)`, `k` times the angular form. -/
theorem mpullback_div_norm_zpow_planeAngularForm_apply {w : ℂ} (hw : w ≠ 0) (k : ℤ) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ (z / ‖z‖) ^ k) planeAngularForm w =
      ((k : ℝ) * (‖w‖ ^ 2)⁻¹) • planeAngularForm w := by
  have hn := Complex.norm_div_norm hw
  have hdiv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z / ‖z‖) w :=
    (Complex.differentiableAt_div_norm hw).mdifferentiableAt
  have hpow : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ k) (w / ‖w‖) :=
    ((differentiableAt_zpow.2 (Or.inl (by rintro h; simp [h] at hn))).restrictScalars
      ℝ).mdifferentiableAt
  have hcomp : (fun z : ℂ ↦ (z / ‖z‖) ^ k) = (fun z : ℂ ↦ z ^ k) ∘ fun z : ℂ ↦ z / ‖z‖ := rfl
  have h : mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z / ‖z‖)
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ k) planeAngularForm) w =
      mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z / ‖z‖) ((k : ℝ) • planeAngularForm) w :=
    mpullback_apply_congr (mpullback_zpow_planeAngularForm_apply hn k)
  rw [hcomp, mpullback_comp_at hdiv hpow, h, mpullback_smul, Pi.smul_apply,
    mpullback_div_norm_planeAngularForm_apply hw, mul_smul]

/-! ### The derivative of a circle-valued map -/

section CircleValued

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- For a map `u : M → Circle` differentiable at `x`, the logarithmic derivative of `u` read in
`ℂ` is `i u^* dθ` at `x`. This is the pointwise form of Tau Ceti's
`ContMDiffMap.mlogDeriv_coe_apply_eq_circleLogDeriv_mul_I`, which asks `u` to be smooth. -/
theorem mlogDeriv_coe_circle_apply {u : M → Circle} {x : M}
    (hu : MDifferentiableAt I (𝓡 1) u x) (v : Fin 1 → TangentSpace I x) :
    mlogDeriv I (fun y ↦ (u y : ℂ)) x v =
      Complex.I * (mpullback I (𝓡 1) u circleAngularForm x v : ℝ) := by
  have huc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (u y : ℂ)) x :=
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero).comp x hu
  -- The logarithmic derivative of a map of modulus one is imaginary, with imaginary part `u^* dθ`.
  have hre := re_mlogDeriv_apply_eq_zero huc (.of_forall fun y ↦ Circle.norm_coe (u y)) v
  apply Complex.ext
  · rw [hre]; simp
  · rw [mpullback_circleAngularForm_apply_eq_im_mlogDeriv hu]; simp

/-- For a map `u : M → Circle` differentiable at `x`, the derivative of `u` read in `ℂ` is
`du = u · i u^* dθ` at `x`. -/
theorem mvfderiv_coe_circle_apply {u : M → Circle} {x : M}
    (hu : MDifferentiableAt I (𝓡 1) u x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (u y : ℂ)) x v =
      (u x : ℂ) * (Complex.I * (mpullback I (𝓡 1) u circleAngularForm x ![v] : ℝ)) := by
  rw [← mlogDeriv_coe_circle_apply hu, mlogDeriv_apply, Matrix.cons_val_zero, ← mul_assoc,
    mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- For a real function `f` differentiable at `x`, the map `y ↦ exp (f y i)` into the circle pulls
the angular form `dθ` back to `df` at `x`. This is the pointwise form of Tau Ceti's
`ContMDiffMap.circleLogDeriv_circleExp`, which asks `f` to be smooth, and follows from
`TauCeti.mpullback_circleExp_circleAngularForm` by the chain rule. -/
theorem mpullback_circleExp_comp_circleAngularForm_apply {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mpullback I (𝓡 1) (fun y ↦ Circle.exp (f y)) circleAngularForm x =
      mextDeriv (RoughForm.ofFunction I f) x := by
  have h := mpullback_comp_at hf (contMDiff_circleExp.mdifferentiableAt (x := f x) one_ne_zero)
    circleAngularForm
  rw [Function.comp_def, mpullback_circleExp_circleAngularForm] at h
  exact h.trans (mpullback_mextDeriv_ofFunction_apply hf mdifferentiableAt_id)

/-- For a map `u : M → Circle` differentiable at `x`, with real and imaginary parts `a` and `b`
read in `ℂ`, the pull-back `u^* dθ` is `a db - b da` at `x`. -/
theorem mpullback_circleAngularForm_apply_eq_re_mul_sub {u : M → Circle} {x : M}
    (hu : MDifferentiableAt I (𝓡 1) u x) (v : TangentSpace I x) :
    mpullback I (𝓡 1) u circleAngularForm x ![v] =
      (u x : ℂ).re * mvfderiv I (fun y ↦ (u y : ℂ).im) x v -
        (u x : ℂ).im * mvfderiv I (fun y ↦ (u y : ℂ).re) x v := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) (u x) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have huc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (u y : ℂ)) x := hcoe.comp x hu
  have hre := Complex.reCLM.mvfderiv_comp_apply huc v
  have him := Complex.imCLM.mvfderiv_comp_apply huc v
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [mpullback_apply_one, circleAngularForm_apply, Matrix.cons_val_zero,
    ← mvfderiv_comp_apply x hcoe hu, Function.comp_def, hre, him]

end CircleValued

end TauCeti

open CategoryTheory MonoidalCategory TauCeti
open scoped Real

/-! ### The pulled-back angular form -/

namespace ContMDiffMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The pulled-back angular form is the real logarithmic derivative.** For a smooth map
`u : M → Circle`, the pull-back `u^* dθ` of the angular form of the circle is
`circleLogDeriv u = Im (dlog u)`. -/
theorem mpullback_circleAngularForm [IsManifold I 2 M] (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    mpullback I (𝓡 1) u circleAngularForm = (u.circleLogDeriv : RoughForm I M ℝ 1) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_circleAngularForm_apply_eq_im_mlogDeriv
    ((u.contMDiff x).mdifferentiableAt (by simp)), u.circleLogDeriv_apply]

end ContMDiffMap

/-! ### The integral angular class of the circle -/

-- Cohomology with coefficients `ℤ` below has the structure `ModuleCat.instLinear`, as Tau Ceti's
-- angular class `AddCircle.angularClass` and the Kronecker pairing have. See the implementation
-- notes of `SymplecticGeometry/AlgebraicTopology/Cohomology/LinearCongr.lean`.
attribute [local instance 1100] ModuleCat.instLinear

namespace Circle

/-- **The integral angular class of the unit circle**, `θ ∈ H¹(S¹; ℤ)`: the angular class
`AddCircle.angularClass 1` of `ℝ / ℤ`, pulled back to `Circle` along the inverse of the
diffeomorphism `[t] ↦ exp (2π i t)`. It is the integral class of `dθ / 2π`
(`Circle.homologyPeriodHom_circleAngularForm_eq_singularKronecker_angularClass_mul`). -/
def angularClass : (TopCat.of Circle).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  TopCat.singularCohomologyMap
    (TopCat.ofHom ⟨(AddCircle.diffeomorphCircle 1 ∞).symm,
      (AddCircle.diffeomorphCircle 1 ∞).symm.continuous⟩) 1 (AddCircle.angularClass 1)

theorem angularClass_def :
    angularClass = TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨(AddCircle.diffeomorphCircle 1 ∞).symm,
        (AddCircle.diffeomorphCircle 1 ∞).symm.continuous⟩) 1 (AddCircle.angularClass 1) :=
  (rfl)

/-- **The angular class is the class of `dθ / 2π`.** The angular form `dθ` of the circle
integrates to `2π` times the value of the angular class `θ ∈ H¹(S¹; ℤ)` over every class of
`H₁(S¹; ℤ)`. -/
theorem homologyPeriodHom_circleAngularForm_eq_singularKronecker_angularClass_mul
    (c : ((singularChains ℤ).obj (TopCat.of Circle)).homology 1) :
    homologyPeriodHom (I := 𝓡 1) circleAngularForm c =
      ((TopCat.of Circle).singularKronecker ℤ 1 angularClass c : ℤ) * (2 * π) := by
  set e := (AddCircle.diffeomorphCircle 1 ∞).symm with he_def
  have he : ContMDiff (𝓡 1) 𝓘(ℝ) 2 e := e.contMDiff.of_le (by simp)
  have hθ : IsSmoothForm 𝓘(ℝ) 1 (AddCircle.timeForm 1).val :=
    (AddCircle.timeForm 1).isSmoothForm.of_le (by simp)
  have hdθ := (SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1)
  have hform : mpullback (𝓡 1) 𝓘(ℝ) e (AddCircle.timeForm 1).val =
      ((1 : ℝ) / (2 * π)) • circleAngularForm := by
    rw [he_def, AddCircle.coe_diffeomorphCircle_symm,
      AddCircle.mpullback_homeomorphCircle_symm_timeForm]
  have h := AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨e, he.continuous⟩ c)
  rw [mul_one, homologyPeriodHom_singularHomologyMap he hθ hdθ, hform, homologyPeriodHom_smul,
    AddMonoidHom.smul_apply,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map] at h
  rw [angularClass_def, TopCat.singularKronecker_naturality]
  simp only [ModuleCat.hom_comp]
  refine (div_eq_iff Real.two_pi_pos.ne').1 ?_
  rw [← one_div_mul_eq_div, ← smul_eq_mul]
  exact h

end Circle

namespace ContMDiffMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **The pulled-back angular class is the period homomorphism.** For a smooth map
`u : M → Circle`, the class `u^* θ ∈ H¹(M; ℤ)` pulled back from the integral angular class of the
circle evaluates each class `c ∈ H₁(M; ℤ)` to the period `(2πi)⁻¹ ∫_c dlog u` of `u` on `c`. -/
theorem singularKronecker_singularCohomologyMap_angularClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    (TopCat.of M).singularKronecker ℤ 1
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
          Circle.angularClass) c =
      Multiplicative.toAdd (circlePeriodHom I M u) c := by
  have hu : ContMDiff I (𝓡 1) 2 u := u.contMDiff.of_le (by simp)
  have hclosed : mextDeriv circleAngularForm = 0 := by
    simpa only [coe_circleAngularClosedForm] using
      (mem_closedForms (𝓡 1) _).mp circleAngularClosedForm.property
  have h := Circle.homologyPeriodHom_circleAngularForm_eq_singularKronecker_angularClass_mul
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨u, hu.continuous⟩ c)
  rw [homologyPeriodHom_singularHomologyMap hu (isSmoothForm_circleAngularForm.of_le (by simp))
    hclosed, mpullback_circleAngularForm, homologyPeriodHom_circleLogDeriv,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map] at h
  refine Int.cast_injective (α := ℝ) ?_
  rw [TopCat.singularKronecker_naturality]
  simp only [ModuleCat.hom_comp]
  exact (mul_left_injective₀ Real.two_pi_pos.ne' h).symm

/-- **Every integral class of degree one is a pulled-back angular class.** On a path-connected
σ-compact manifold `M`, every class `a ∈ H¹(M; ℤ)` is the pull-back `u^* θ` of the integral
angular class of the circle along a smooth map `u : M → Circle`. -/
theorem exists_singularCohomologyMap_angularClass_eq [SigmaCompactSpace M] [PathConnectedSpace M]
    (a : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯,
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
        Circle.angularClass = a := by
  -- The pairing with `a`, read on the homology `((singularChains ℤ).obj (.of M)).homology 1` of
  -- `circlePeriodHom`, which is `H₁(M; 𝟙_ (ModuleCat ℤ))`
  -- (`TauCeti.singularHomologyFunctor_obj_tensorUnit_obj`).
  let g : ((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ :=
    ((TopCat.of M).singularKronecker ℤ 1 a).hom.toAddMonoidHom
  obtain ⟨u, hu⟩ := circlePeriodHom_surjective (I := I) (M := M) (Multiplicative.ofAdd g)
  refine ⟨u, TopCat.singularCohomology_one_ext _ fun c ↦ ?_⟩
  refine (singularKronecker_singularCohomologyMap_angularClass u c).trans ?_
  rw [hu, toAdd_ofAdd]
  exact congrFun (LinearMap.toAddMonoidHom_coe _) c

end ContMDiffMap

namespace SymplecticGeometry

open TauCeti

/-- The angular form of the circle takes the value `1` on the generator of its Lie algebra. -/
theorem circleAngularForm_one_circleLieGenerator :
    circleAngularForm 1 ![circleLieGenerator] = 1 := by
  have h := circleAngularForm_apply_curveVelocity_circleExp 0
  rw [Manifold.curveVelocity_apply, Circle.exp_zero] at h
  convert h using 2
  funext i
  fin_cases i
  exact circleLieGenerator_def

/-- The left Maurer–Cartan form of `Circle` is the angular form `dθ` times the generator
`ξ₀ = circleLieGenerator` of its Lie algebra: `θ_z v = (dθ)_z(v) ξ₀`. -/
theorem leftMaurerCartanForm_circle_apply (z : Circle) (v : TangentSpace (𝓡 1) z) :
    (leftMaurerCartanForm (𝓡 1) Circle).val z ![v] =
      ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator
        (circleAngularForm z ![v]) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := 𝓡 1) (G := Circle) v
  obtain ⟨c, rfl⟩ :=
    exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle circleLieGenerator_ne_zero ξ
  have hL := DFunLike.congr_fun (congrFun (mpullback_mul_left_circleAngularForm z) 1)
    ![c • circleLieGenerator]
  rw [mpullback_apply_one, ← GroupLieAlgebra.mulInvariantVectorField_apply, mul_one] at hL
  rw [leftMaurerCartanForm_apply_mulInvariantVectorField, hL,
    ContinuousAlternatingMap.vecCons_smul, circleAngularForm_one_circleLieGenerator, smul_eq_mul,
    mul_one]
  -- The goal reads the Lie algebra as the fibre of the trivial tangent bundle, so `rw` cannot
  -- match `toSpanSingleton_apply` there; `exact` sees through that type synonym.
  exact (ContinuousLinearMap.toSpanSingleton_apply _ _ _).symm

/-- The left Maurer–Cartan form of `Circle` is the angular form `dθ` with coefficients mapped
into the Lie algebra by `r ↦ r ξ₀`, with `ξ₀ = circleLieGenerator`. -/
theorem mapCoeff_toSpanSingleton_circleAngularForm :
    RoughForm.mapCoeff
        (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator)
        circleAngularForm =
      (leftMaurerCartanForm (𝓡 1) Circle).val := by
  ext z v
  rw [RoughForm.mapCoeff_apply, leftMaurerCartanForm_circle_apply]

end SymplecticGeometry
