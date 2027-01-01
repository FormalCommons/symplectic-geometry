/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Attachment
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.BoundaryRescaling
import Mathlib.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sublevel
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Basic
import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
import SymplecticGeometry.Geometry.Symplectic.Liouville.BoundaryRescale
import SymplecticGeometry.Geometry.Symplectic.Moser.Family
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm

/-!
# A domain transverse to the Liouville field of `φ` as a sublevel of `φ`

Let `M` be a complex manifold modelled on `E` and `φ` a smooth function on `M` whose Liouville
data `(ω_φ, X_φ, φ)` form a Weinstein structure, where `λ_φ = -dφ ∘ J`, `ω_φ = dλ_φ` and
`X_φ = dCLiouvilleField φ`. Let `ρ` be a smooth function whose zero level is crossed upwards by
`X_φ` (`0 < dρ(X_φ)` there), with every critical point of `φ` in `{ρ < 0}`, and let `v` be a
value above `φ` on `{ρ ≤ 0}`. This file moves the domain `{ρ ≤ 0}` onto the sublevel `{φ ≤ v}` by
a time change `Ψ x = Φ (τ x) x` along the flow `Φ` of `X_φ`, carrying `ρ ⁻¹' {0}` onto the level
`φ ⁻¹' {v}`, and computes `Ψ^* λ_φ = e^τ λ_φ`. For a second smooth function `ψ`, it also defines
the family `s ↦ Ψ^* ((1 - s) λ_φ + s λ_ψ)` over `[0, 1]`, which joins `Ψ^* λ_φ` to `Ψ^* λ_ψ`: the
second half of the path of primitives. Preceded by the first half `t ↦ e^{t τ} λ_φ`, it gives a
smooth path of Liouville forms from `λ_φ` to `Ψ^* λ_ψ` that has every property that the boundary
rescaling `SymplecticGeometry.exists_funSMulₗ_eq_along_of_isSmoothFamily`
(`Liouville/BoundaryRescale.lean`) asks of its input. When `φ` is a Stein function and `{ρ ≤ 0}` is
compact, rescaling that path and applying Moser's argument to it give a function `ψ` and a
diffeomorphism `Θ` of `M` carrying `{ρ ≤ 0}` onto `{ψ ≤ 0}` with `Θ^* ω_ψ = ω_φ` there.

The move is
`SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_image_level_eq`
(`Weinstein/Handle/Attachment.lean`), for `g = ρ` and `b = v`. The pullback is the time-change
formula `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_timeChange_apply`
(`Weinstein/Flow.lean`), since `ι_{X_φ} ω_φ = λ_φ`
(`SymplecticGeometry.interior_dCLiouvilleField`).

This is the first step of Giroux's proof of Corollary 18 [Giroux2017], which makes the boundary of
a Weinstein domain inside a Stein manifold a regular level of a strictly plurisubharmonic
function. The last step, the diffeomorphism `Θ`, follows that proof: it composes the time change
with the time-one map of the diffeotopy of
`TauCeti.SmoothTwoForm.exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily`
(`Moser/Family.lean`), applied to the path after the boundary rescaling.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_mpullback_eq`:
  the time change `Ψ`, with `0 < 1 + dτ(X_φ)`, `Ψ '' {ρ ≤ 0} = {φ ≤ v}`,
  `Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v}` and `Ψ^* λ_φ = e^τ λ_φ` at every point.
* `SymplecticGeometry.mpullbackDCSegment`: for a smooth map `Ψ`, the family
  `s ↦ Ψ^* ((1 - s) λ_φ + s λ_ψ)` over `s ∈ [0, 1]`, with
  `SymplecticGeometry.isSmoothFamily_mpullbackDCSegment` (it is a smooth family) and its endpoints
  `SymplecticGeometry.mpullbackDCSegment_zero` (`Ψ^* λ_φ`) and
  `SymplecticGeometry.mpullbackDCSegment_one` (`Ψ^* λ_ψ`).
* `SymplecticGeometry.mpullbackDCSegment_val_eq_smul_of_eq_zero`: on `ρ ⁻¹' {0}`, when `Ψ` maps
  it into `φ ⁻¹' {v}` and `dψ = e^{-τ ∘ Ψ⁻¹} dφ` there, the family at `s` is
  `((1 - s) e^τ + s) λ_φ`. It uses that `λ_ψ` at a point depends only on `dψ` there
  (`covectorComplexStructure_mextDerivₗ_ofFunction_val_eq_smul`, `Dolbeault/Potential.lean`)
  and that a pullback at `x` depends only on the form at `Ψ x` (`TauCeti.mpullback_apply_congr`).
* `SymplecticGeometry.isInvertible_flat_mextDerivₗ_mpullbackDCSegment` and
  `SymplecticGeometry.nondegenerate_bilinFormAt_mextDerivₗ_mpullbackDCSegment`: at a point `x`
  where `Ψ` has invertible differential and `φ`, `ψ` are strictly plurisubharmonic at `Ψ x`, every
  form of the family has nondegenerate differential at `x`, since `(1 - s) φ + s ψ` is strictly
  plurisubharmonic at `Ψ x` and the pullback along a local diffeomorphism keeps nondegeneracy.
* `SymplecticGeometry.mvfderiv_liouvilleField_mpullbackDCSegment_pos`: if moreover `Ψ` maps
  `{ρ ≤ 0}` into `{φ ≤ v}`, and `x` has `ρ x = 0`, `dρ ≠ 0` at `x`, `φ (Ψ x) = v`, and at `Ψ x`
  `dφ ≠ 0` and `dψ = w dφ` with `w > 0`, then at `x` the Liouville field of every form of the
  family is positive for `dρ`. `Ψ` sends it to the Liouville field `X_g` of
  `g = (1 - s) (φ - v) + s ψ` (`TauCeti.SmoothForm.mfderiv_liouvilleField_mpullback`),
  `dg(X_g) > 0` (`SymplecticGeometry.mvfderiv_dCLiouvilleField_pos`) and `dg` is a positive
  multiple of `dφ` there, so `d(φ ∘ Ψ)` is positive on it, and
  `MDifferentiableAt.mvfderiv_pos_of_pos_of_eventually_le_imp_le` compares `ρ` with `φ ∘ Ψ`.
* `SymplecticGeometry.liouvilleField_mpullbackDCSegment_apply`: at such a point `x`, the
  Liouville field of the family at `s` is the pull-back along `Ψ` of the Liouville field of
  `(1 - s) φ + s ψ` (`TauCeti.SmoothForm.liouvilleField_mpullback_apply`).
* `SymplecticGeometry.isWeinsteinHomotopy_mpullbackDCSegment`: when `Ψ` has invertible
  differential everywhere and `φ`, `ψ` are strictly plurisubharmonic everywhere, the forms
  `d (Ψ^* ((1 - s) λ_φ + s λ_ψ))`, their Liouville fields and the functions
  `((1 - s) φ + s ψ) ∘ Ψ` form a Weinstein homotopy, given its conditions at infinity
  (properness, the lower bound, the generalized Morse condition, completeness of the fields and
  a regular barrier), which are hypotheses. The fields are jointly smooth by
  `SymplecticGeometry.IsSmoothFamily.contMDiffAt_liouvilleField`, and gradient-like as the
  pull-backs (`SymplecticGeometry.IsGradientLike.mpullback`) of the Liouville fields of
  `(1 - s) φ + s ψ` (`SymplecticGeometry.isGradientLike_dCLiouvilleField`).
* `SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_mpullbackDCSegment`: when moreover
  `{ρ ≤ 0}` is compact and `φ` is strictly plurisubharmonic near `{φ ≤ v}`, the time change `Ψ`
  together with the function `ψ` of
  `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul` for the weight
  `e^{-τ ∘ Ψ⁻¹}`, such that the family has nondegenerate differentials on `{ρ ≤ 0}` and, along
  `ρ ⁻¹' {0}`, Liouville fields positive for `dρ` and the value `((1 - s) e^τ + s) λ_φ`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_isSmoothFamily_mpullback`: in the
  same setting, a smooth family `Λ` over `[0, 1]` from `λ_φ` to `Ψ^* λ_ψ` and a smooth positive
  `μ` on `[0, 1] × M`, equal to `1` at both ends, such that every `d (Λ r)` is nondegenerate on
  `{ρ ≤ 0}` and, along `ρ ⁻¹' {0}`, the Liouville field of `Λ r` is positive for `dρ` and
  `Λ r = μ r • λ_φ`. It concatenates, by `SymplecticGeometry.collaredConcat`
  (`IsSmoothFamily.glue_collaredHalves`, `ContMDiff.glue_collaredHalves_left`), the path
  `e^{t τ} λ_φ`, a smooth family by `SymplecticGeometry.isSmoothFamily_funSMulₗ_expMul` of
  `DifferentialForm/SmoothFamily/Basic.lean`, whose differentials and Liouville fields
  `Liouville/Rescale.lean` controls
  (`SymplecticGeometry.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expMul_of_one_add_pos`,
  `SymplecticGeometry.liouvilleField_funSMulₗ_expMul_of_one_add_pos`), with the family
  `mpullbackDCSegment`, and the factors `e^{t τ}` and `(1 - s) e^τ + s` in the same way.
* `SymplecticGeometry.IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq`: for a Stein
  function `φ` as above and `{ρ ≤ 0}` compact, a smooth `ψ`, strictly plurisubharmonic on
  `{ψ ≤ 0}`, regular on `ψ ⁻¹' {0}`, with its critical points in `{ψ ≤ 0}` among those of `φ`
  and affine in `φ` near them (`SymplecticGeometry.AffineNearCriticalPoints`),
  and a diffeomorphism `Θ = Ψ ∘ Φ₁` of `M` with `Θ '' {ρ ≤ 0} = {ψ ≤ 0}`,
  `Θ '' (ρ ⁻¹' {0}) = ψ ⁻¹' {0}` and `Θ^* ω_ψ = ω_φ` on `{ρ ≤ 0}`. `Φ` is the diffeotopy of
  Moser's argument for the path of the previous item after
  `SymplecticGeometry.exists_funSMulₗ_eq_along_of_isSmoothFamily` has rescaled it so that it is
  `λ_φ` along `ρ ⁻¹' {0}`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Corollary 18.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1.
-/

public section

open Set TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The family `s ↦ Ψ^* ((1 - s) λ_φ + s λ_ψ)` of one-forms over `s ∈ [0, 1]`, for a smooth map
`Ψ` of `M` and smooth functions `φ` and `ψ`, where `λ_f = -df ∘ J`: the pullback along `Ψ` of the
segment from `λ_φ` to `λ_ψ`. -/
noncomputable def mpullbackDCSegment (Ψ : M → M) (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ)
    (φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s : unitInterval) : SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
  SmoothForm.mpullback Ψ hΨ
    ((1 - (s : ℝ)) • (ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) +
      (s : ℝ) • (ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))

variable {Ψ : M → M} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ) (φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)

/-- The family at `s` is `Ψ^* ((1 - s) λ_φ + s λ_ψ)`. -/
theorem mpullbackDCSegment_def (s : unitInterval) :
    mpullbackDCSegment Ψ hΨ φ ψ s = SmoothForm.mpullback Ψ hΨ
      ((1 - (s : ℝ)) • (ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) +
        (s : ℝ) • (ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) :=
  (rfl)

/-- At `s`, the family is the pullback along `Ψ` of the one-form `λ` of
`(1 - s) (φ - v) + s ψ`, for every constant `v`. -/
theorem mpullbackDCSegment_eq (v : ℝ) (s : unitInterval) :
    mpullbackDCSegment Ψ hΨ φ ψ s = SmoothForm.mpullback Ψ hΨ
      ((ofComplexManifold E M).covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0
        (SmoothForm.ofFunction ((1 - (s : ℝ)) • (φ - ContMDiffMap.const v) + (s : ℝ) • ψ)))) := by
  rw [covectorComplexStructure_mextDerivₗ_ofFunction_smul_sub_const_add_smul,
    mpullbackDCSegment_def]

/-- The family `s ↦ Ψ^* ((1 - s) λ_φ + s λ_ψ)` is a smooth family over `[0, 1]`. -/
theorem isSmoothFamily_mpullbackDCSegment :
    IsSmoothFamily (𝓡∂ 1) (mpullbackDCSegment Ψ hΨ φ ψ) := by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun s : unitInterval ↦ (s : ℝ)) := contMDiff_subtypeVal_Icc
  rw [show mpullbackDCSegment Ψ hΨ φ ψ = _ from funext (mpullbackDCSegment_def hΨ φ ψ)]
  exact (((isSmoothFamily_const _).fun_smul (contMDiff_const.sub hs)).add
    ((isSmoothFamily_const _).fun_smul hs)).mpullback Ψ hΨ

/-- At `s = 0` the family is `Ψ^* λ_φ`. -/
@[simp]
theorem mpullbackDCSegment_zero :
    mpullbackDCSegment Ψ hΨ φ ψ 0 = SmoothForm.mpullback Ψ hΨ
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) := by
  simp [mpullbackDCSegment_def]

/-- At `s = 1` the family is `Ψ^* λ_ψ`. -/
@[simp]
theorem mpullbackDCSegment_one :
    mpullbackDCSegment Ψ hΨ φ ψ 1 = SmoothForm.mpullback Ψ hΨ
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) := by
  simp [mpullbackDCSegment_def]

/-- **The family along the zero level of `ρ`.** Suppose that `Ψ^* λ_φ = e^τ λ_φ` at every point,
that `Ψ` maps `ρ ⁻¹' {0}` into the level `φ ⁻¹' {v}`, and that `dψ = w dφ` along that level, with
`w (Ψ x) = e^{-τ x}`. Then at every `x` with `ρ x = 0` the family at `s` is
`((1 - s) e^{τ x} + s) λ_φ`, since there `Ψ^* λ_ψ = λ_φ`. -/
theorem mpullbackDCSegment_val_eq_smul_of_eq_zero {τ ρ w : M → ℝ} {v : ℝ}
    (hΨφ : ∀ x, (SmoothForm.mpullback Ψ hΨ ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x =
      Real.exp (τ x) • ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x)
    (hΨρ : Ψ '' (ρ ⁻¹' {0}) ⊆ φ ⁻¹' {v})
    (hψ : ∀ y, φ y = v → mvfderiv 𝓘(ℝ, E) ψ y = w y • mvfderiv 𝓘(ℝ, E) φ y)
    (hw : ∀ x, w (Ψ x) = Real.exp (-τ x)) (s : unitInterval) {x : M} (hx : ρ x = 0) :
    (mpullbackDCSegment Ψ hΨ φ ψ s).val x =
      ((1 - (s : ℝ)) * Real.exp (τ x) + s) • ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x := by
  set lφ := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))
  set lψ := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))
  -- At `Ψ x`, on the level of `φ`, `λ_ψ = e^{-τ x} λ_φ`, so `Ψ^* λ_ψ = λ_φ` at `x`.
  have hlψ : lψ.val (Ψ x) = (Real.exp (-τ x) • lφ.val) (Ψ x) := by
    rw [Pi.smul_apply, ← hw]
    exact covectorComplexStructure_mextDerivₗ_ofFunction_val_eq_smul
      (hψ _ (hΨρ (mem_image_of_mem Ψ hx)))
  have hΨψ : (SmoothForm.mpullback Ψ hΨ lψ).val x = lφ.val x := by
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_congr hlψ, TauCeti.mpullback_smul,
      Pi.smul_apply, ← SmoothForm.coe_mpullback Ψ hΨ, hΨφ, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul]
  rw [mpullbackDCSegment_def, map_add, map_smul, map_smul, Submodule.coe_add, Pi.add_apply,
    Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hΨφ, hΨψ, smul_smul,
    add_smul]

section Nondegenerate

variable [FiniteDimensional ℂ E] {φ ψ} {x : M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The function `(1 - s) (φ - v) + s ψ`, whose `λ` gives the family at `s`, is strictly
plurisubharmonic wherever `φ` and `ψ` are. -/
private theorem isManifoldStrictlyPlurisubharmonicAt_segment {y : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ y)
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ y) (v : ℝ) (s : unitInterval) :
    IsManifoldStrictlyPlurisubharmonicAt E
      ⇑((1 - (s : ℝ)) • (φ - ContMDiffMap.const v) + (s : ℝ) • ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) y := by
  convert hφ.mul_add_mul_add hψ (φ.contMDiff.contMDiffAt.of_le (by simp))
    (ψ.contMDiff.contMDiffAt.of_le (by simp)) (sub_nonneg.2 (unitInterval.le_one s))
    (unitInterval.nonneg s) (by simp) (-((1 - s) * v)) using 1
  ext z
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, ContMDiffMap.const_apply, smul_eq_mul]
  ring

/-- **The family has nondegenerate differentials where `φ` and `ψ` are strictly plurisubharmonic.**
If the differential of `Ψ` at `x` is invertible and `φ` and `ψ` are strictly plurisubharmonic at
`Ψ x`, then for every `s ∈ [0, 1]` the flat map of `d (Ψ^* ((1 - s) λ_φ + s λ_ψ))` at `x` is
invertible. -/
theorem isInvertible_flat_mextDerivₗ_mpullbackDCSegment
    (hdΨ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ (Ψ x))
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Ψ x)) (s : unitInterval) :
    (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1 (mpullbackDCSegment Ψ hΨ φ ψ s)) x).IsInvertible := by
  rw [mpullbackDCSegment_eq hΨ φ ψ 0, SmoothForm.isInvertible_flat_mextDerivₗ_mpullback_iff hΨ hdΨ]
  exact isInvertible_flat_mextDerivₗ_covectorComplexStructure
    (isManifoldStrictlyPlurisubharmonicAt_segment hφ hψ 0 s)

/-- If the differential of `Ψ` at `x` is invertible and `φ` and `ψ` are strictly
plurisubharmonic at `Ψ x`, then for every `s ∈ [0, 1]` the two-form
`d (Ψ^* ((1 - s) λ_φ + s λ_ψ))` is nondegenerate at `x`. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_mpullbackDCSegment
    (hdΨ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ (Ψ x))
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Ψ x)) (s : unitInterval) :
    ((mextDerivₗ 𝓘(ℝ, E) 1 (mpullbackDCSegment Ψ hΨ φ ψ s)).bilinFormAt x).Nondegenerate :=
  SmoothTwoForm.isInvertible_flat_iff.1
    (isInvertible_flat_mextDerivₗ_mpullbackDCSegment hΨ hdΨ hφ hψ s)

end Nondegenerate

section Transverse

variable [FiniteDimensional ℂ E] {φ ψ}

/-- **The Liouville fields of the family leave the domain through its boundary.** Let `Ψ` carry
`{ρ ≤ 0}` into `{φ ≤ v}`, and let `x` be a point with `ρ x = 0` and `dρ ≠ 0` at `x`, where `Ψ`
has invertible differential and `φ (Ψ x) = v`. If at `Ψ x` we have `dφ ≠ 0`, `dψ = w dφ` for
some `w > 0`, and `φ`, `ψ` strictly plurisubharmonic, then the Liouville field of every form
`Ψ^* ((1 - s) λ_φ + s λ_ψ)` of the family is positive for `dρ` at `x`. -/
theorem mvfderiv_liouvilleField_mpullbackDCSegment_pos {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {v : ℝ}
    (hΨK : Ψ '' (ρ ⁻¹' Iic 0) ⊆ φ ⁻¹' Iic v) {x : M} (hx : ρ x = 0) (hΨx : φ (Ψ x) = v)
    (hc : mvfderiv 𝓘(ℝ, E) φ (Ψ x) ≠ 0) {w : ℝ} (hw : 0 < w)
    (hψw : mvfderiv 𝓘(ℝ, E) ψ (Ψ x) = w • mvfderiv 𝓘(ℝ, E) φ (Ψ x))
    (hρ : mvfderiv 𝓘(ℝ, E) ρ x ≠ 0)
    (hdΨ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ (Ψ x))
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Ψ x)) (s : unitInterval) :
    0 < mvfderiv 𝓘(ℝ, E) ρ x ((mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField x) := by
  set g := (1 - (s : ℝ)) • (φ - ContMDiffMap.const v) + (s : ℝ) • ψ
  have hg : IsManifoldStrictlyPlurisubharmonicAt E g (Ψ x) :=
    isManifoldStrictlyPlurisubharmonicAt_segment hφ hψ v s
  have hα := isInvertible_flat_mextDerivₗ_covectorComplexStructure hg
  -- `Ψ` sends the field of the family at `x` to the field `X_g` of `g` at `Ψ x`.
  have hX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x ((mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField x) =
      dCLiouvilleField g (Ψ x) := by
    rw [mpullbackDCSegment_eq hΨ φ ψ v s, SmoothForm.mfderiv_liouvilleField_mpullback hΨ hdΨ hα,
      dCLiouvilleField_def]
  -- At `Ψ x`, `dg = c dφ` with `c = (1 - s) + s w > 0`.
  set c := 1 - (s : ℝ) + s * w
  have hdg : mvfderiv 𝓘(ℝ, E) g (Ψ x) = c • mvfderiv 𝓘(ℝ, E) φ (Ψ x) := by
    have hv : ⇑(ContMDiffMap.const v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) = fun _ ↦ v :=
      funext (ContMDiffMap.const_apply v)
    rw [← ContMDiffMap.mvfderivCLM_apply (I := 𝓘(ℝ, E)) (n := ∞) (by simp)]
    simp only [g, c, map_add, map_smul, map_sub, ContMDiffMap.mvfderivCLM_apply,
      hv, mvfderiv_const, sub_zero, hψw, smul_smul, ← add_smul]
  have hc0 : 0 < c := by
    obtain hs | hs := (unitInterval.le_one s).lt_or_eq
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 hs)
        (mul_nonneg (unitInterval.nonneg s) hw.le)
    · simp [c, hs, hw]
  -- So `X_g ≠ 0` at `Ψ x`, and `dφ (X_g) > 0` there.
  have hX0 : dCLiouvilleField g (Ψ x) ≠ 0 := fun h ↦ by
    have h' := mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero hα h
    rw [hdg, smul_eq_zero] at h'
    exact h'.elim hc0.ne' hc
  have hpos := mvfderiv_dCLiouvilleField_pos hg hX0
  rw [hdg, smul_apply, smul_eq_mul] at hpos
  have hφX := pos_of_mul_pos_right hpos hc0.le
  -- Compare `ρ` with `φ ∘ Ψ`, which is at most `v` where `ρ ≤ 0`.
  have hΨd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x := hΨ.mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (Ψ x) := φ.contMDiff.mdifferentiableAt (by simp)
  have hρd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) ρ x := ρ.contMDiff.mdifferentiableAt (by simp)
  refine hρd.mvfderiv_pos_of_pos_of_eventually_le_imp_le (hφd.comp x hΨd) hρ
    (Filter.Eventually.of_forall fun y hy ↦ ?_) ?_
  · rw [hx] at hy
    rw [Function.comp_apply, Function.comp_apply, hΨx]
    exact hΨK (mem_image_of_mem Ψ hy)
  · rw [mvfderiv_comp_apply x hφd hΨd, hX]
    exact hφX

end Transverse

section Homotopy

variable [FiniteDimensional ℂ E] {φ ψ}

/-- At a point `x` where the differential of `Ψ` is invertible and `φ`, `ψ` are strictly
plurisubharmonic at `Ψ x`, the Liouville field of `Ψ^* ((1 - s) λ_φ + s λ_ψ)` at `x` is the
pull-back along `Ψ` of the Liouville field of `(1 - s) φ + s ψ`. -/
theorem liouvilleField_mpullbackDCSegment_apply {x : M}
    (hdΨ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ (Ψ x))
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Ψ x)) (s : unitInterval) :
    (mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField x =
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ
        (dCLiouvilleField ((1 - (s : ℝ)) • φ + (s : ℝ) • ψ)) x := by
  have hφ0 : φ - ContMDiffMap.const 0 = φ := by ext; simp
  have hpsh := isManifoldStrictlyPlurisubharmonicAt_segment hφ hψ 0 s
  rw [hφ0] at hpsh
  rw [mpullbackDCSegment_eq hΨ φ ψ 0 s, hφ0, dCLiouvilleField_def]
  exact SmoothForm.liouvilleField_mpullback_apply hΨ hdΨ
    (isInvertible_flat_mextDerivₗ_covectorComplexStructure hpsh)

/-- **The path of primitives is a Weinstein homotopy.** Let `Ψ` have invertible differential at
every point and let `φ`, `ψ` be strictly plurisubharmonic at every point. Then the family
`s ↦ (ω_s, X_s, f_s)` over `s ∈ [0, 1]`, where `ω_s = d (Ψ^* ((1 - s) λ_φ + s λ_ψ))`, `X_s` is
the Liouville field of `Ψ^* ((1 - s) λ_φ + s λ_ψ)` and `f_s = ((1 - s) φ + s ψ) ∘ Ψ`, is a
Weinstein homotopy, provided that the conditions at infinity hold: each `f_s` is proper, bounded
below and generalized Morse, each `X_s` is complete, and the `f_s` have a regular barrier. These
are assumed, not proved.

For a diffeomorphism `Ψ`, the range of `Ψ` is `M`, so the hypothesis on `φ` and `ψ` is that they
are strictly plurisubharmonic on the range of `Ψ`. The form is symplectic since it is exact and
nondegenerate (`SymplecticGeometry.nondegenerate_bilinFormAt_mextDerivₗ_mpullbackDCSegment`),
and `X_s` is the pull-back along `Ψ` of the Liouville field of `(1 - s) φ + s ψ`
(`SymplecticGeometry.liouvilleField_mpullbackDCSegment_apply`), which is gradient-like for that
function (`SymplecticGeometry.isGradientLike_dCLiouvilleField`), so `X_s` is gradient-like for
`f_s` by `SymplecticGeometry.IsGradientLike.mpullback`. -/
theorem isWeinsteinHomotopy_mpullbackDCSegment
    (hdΨ : ∀ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : ∀ y, IsManifoldStrictlyPlurisubharmonicAt E φ y)
    (hψ : ∀ y, IsManifoldStrictlyPlurisubharmonicAt E ψ y)
    (hproper : ∀ s : unitInterval,
      IsProperMap fun x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x))
    (hbdd : ∀ s : unitInterval,
      BddBelow (range fun x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x)))
    (hmorse : ∀ s : unitInterval,
      IsGeneralizedMorse E fun x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x))
    (hcomplete : ∀ s, IsCompleteVectorField (mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField)
    (hbarrier : ∃ c, IsRegularBarrier E
      (fun (s : unitInterval) x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x)) c) :
    IsWeinsteinHomotopy (fun s ↦ mextDerivₗ 𝓘(ℝ, E) 1 (mpullbackDCSegment Ψ hΨ φ ψ s))
      (fun s ↦ (mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField)
      (fun s x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x)) := by
  have hfam := isSmoothFamily_mpullbackDCSegment hΨ φ ψ
  refine ⟨hfam.mextDeriv, fun p ↦ (hfam.contMDiffAt_liouvilleField
      (isInvertible_flat_mextDerivₗ_mpullbackDCSegment hΨ (hdΨ p.2) (hφ _) (hψ _) p.1)), ?_,
    fun s ↦ ?_, hbarrier⟩
  · exact contMDiff_one_sub_mul_add_mul (φ.contMDiff.comp hΨ) (ψ.contMDiff.comp hΨ)
  have hφ0 : φ - ContMDiffMap.const 0 = φ := by ext; simp
  set g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := (1 - (s : ℝ)) • φ + (s : ℝ) • ψ
  have hnd : SmoothTwoForm.IsNondegenerate
      (mextDerivₗ 𝓘(ℝ, E) 1 (mpullbackDCSegment Ψ hΨ φ ψ s)) :=
    SmoothTwoForm.isNondegenerate_def.2 fun x ↦
      nondegenerate_bilinFormAt_mextDerivₗ_mpullbackDCSegment hΨ (hdΨ x) (hφ _) (hψ _) s
  have hX : (mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField =
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (dCLiouvilleField g) :=
    funext fun x ↦ liouvilleField_mpullbackDCSegment_apply hΨ (hdΨ x) (hφ _) (hψ _) s
  have hf : (fun x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x)) = g ∘ Ψ := by
    ext x
    simp [g]
  have hgrad : IsGradientLike (fun x ↦ (1 - (s : ℝ)) * φ (Ψ x) + s * ψ (Ψ x))
      (mpullbackDCSegment Ψ hΨ φ ψ s).liouvilleField := by
    rw [hf, hX]
    refine (isGradientLike_dCLiouvilleField fun y ↦ ?_).mpullback hΨ hdΨ
    simpa only [g, hφ0] using isManifoldStrictlyPlurisubharmonicAt_segment (hφ y) (hψ y) 0 s
  exact ⟨⟨SmoothForm.isClosed_mextDerivₗ _, hnd⟩,
    TauCeti.SmoothForm.contMDiff_liouvilleField (hα := hnd),
    TauCeti.SmoothForm.isLiouvilleVectorField_liouvilleField (hα := hnd), hcomplete s, hproper s,
    hbdd s, hmorse s, hgrad⟩

end Homotopy

variable [FiniteDimensional ℂ E] [T2Space M]

namespace IsWeinsteinStructure

/-- **A domain transverse to the Liouville field of `φ` is moved onto a sublevel of `φ`.** Let
`(ω_φ, X_φ, φ)` be a Weinstein structure, with `λ_φ = -dφ ∘ J`, `ω_φ = dλ_φ` and flow `Φ`, and
let `ρ` be smooth with `0 < dρ(X_φ)` on `ρ ⁻¹' {0}`, every critical point of `φ` in `{ρ < 0}`, and
`φ < v` on `{ρ ≤ 0}`. Then there are a smooth, nonnegative, compactly supported `τ` with
`0 < 1 + dτ(X_φ)` everywhere and a diffeomorphism `Ψ x = Φ (τ x) x` of `M` that carries
`{ρ ≤ 0}` onto `{φ ≤ v}` and `ρ ⁻¹' {0}` onto `φ ⁻¹' {v}`, and pulls `λ_φ` back to `e^τ λ_φ`. -/
theorem exists_diffeomorph_image_sublevel_eq_mpullback_eq {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hW : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (dCLiouvilleField φ) φ)
    {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hρ : ∀ x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x (dCLiouvilleField φ x))
    (hc : criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0) {v : ℝ} (hv : ∀ x, ρ x ≤ 0 → φ x < v) :
    ∃ τ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) τ ∧ (∀ x, 0 ≤ τ x) ∧ HasCompactSupport τ ∧
      (∀ x, 0 < 1 + mvfderiv 𝓘(ℝ, E) τ x (dCLiouvilleField φ x)) ∧
      ∃ Ψ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        (∀ x, Ψ x = hW.flow (τ x) x) ∧
        Ψ '' (ρ ⁻¹' Iic 0) = φ ⁻¹' Iic v ∧ Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v} ∧
        ∀ x, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ
            ((ofComplexManifold E M).covectorComplexStructure
              (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x =
          Real.exp (τ x) • ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x := by
  obtain ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL⟩ :=
    hW.exists_diffeomorph_image_sublevel_eq_image_level_eq (g := ρ) ρ.contMDiff hρ hc hv
  refine ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL, fun x ↦ ?_⟩
  set lφ := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))
  -- `λ_φ = ι_{X_φ} ω_φ`, so the time-change formula applies to it.
  have hl : RoughForm.interior (dCLiouvilleField φ) (mextDerivₗ 𝓘(ℝ, E) 1 lφ).val = lφ.val :=
    interior_dCLiouvilleField φ hW.isSymplectic.isNondegenerate
  have hΨf : ⇑Ψ = fun z ↦ hW.flow (τ z) z := funext hΨ
  rw [hΨf, ← hl]
  exact hW.mpullback_flow_timeChange_apply (hτ.mdifferentiableAt (by simp))

/-- **The pulled-back segment from `λ_φ` to `λ_ψ` along the time change.** In the setting of
`IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_mpullback_eq`, let `{ρ ≤ 0}` be compact
and `φ` strictly plurisubharmonic on an open set `U` containing `{φ ≤ v}`. Then there are `τ` and
`Ψ` as in that theorem, and a smooth `ψ`, strictly plurisubharmonic on `{φ ≤ v}`, with
`{ψ ≤ 0} = {φ ≤ v}`, `{ψ = 0} = {φ = v}`, `dψ = e^{-τ ∘ Ψ⁻¹} dφ` along `φ ⁻¹' {v}`, and each of
its critical points in `{φ ≤ v}` a critical point of `φ`, and affine in `φ` near those
critical points (`AffineNearCriticalPoints φ ψ {φ ≤ v}`), such that for every `s ∈ [0, 1]` the
form `Ψ^* ((1 - s) λ_φ + s λ_ψ)` of `mpullbackDCSegment` has nondegenerate differential at every
point of `{ρ ≤ 0}`, and at every point `x` of `ρ ⁻¹' {0}` has Liouville field positive for `dρ`
and equals `((1 - s) e^{τ x} + s) λ_φ`. -/
theorem exists_diffeomorph_mpullbackDCSegment {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hW : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (dCLiouvilleField φ) φ)
    {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hK : IsCompact (ρ ⁻¹' Iic 0))
    (hρ : ∀ x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x (dCLiouvilleField φ x))
    (hc : criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0) {v : ℝ} (hv : ∀ x, ρ x ≤ 0 → φ x < v)
    {U : Set M} (hU : IsOpen U) (hKU : φ ⁻¹' Iic v ⊆ U)
    (hφ : ∀ x ∈ U, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    ∃ τ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) τ ∧ (∀ x, 0 ≤ τ x) ∧ HasCompactSupport τ ∧
      (∀ x, 0 < 1 + mvfderiv 𝓘(ℝ, E) τ x (dCLiouvilleField φ x)) ∧
      ∃ Ψ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        (∀ x, Ψ x = hW.flow (τ x) x) ∧
        Ψ '' (ρ ⁻¹' Iic 0) = φ ⁻¹' Iic v ∧ Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v} ∧
        (∀ x, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ
            ((ofComplexManifold E M).covectorComplexStructure
              (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x =
          Real.exp (τ x) • ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x) ∧
        ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
          (∀ x, φ x ≤ v → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
          (∀ x, ψ x ≤ 0 ↔ φ x ≤ v) ∧ (∀ x, ψ x = 0 ↔ φ x = v) ∧
          (∀ x, φ x = v → mvfderiv 𝓘(ℝ, E) ψ x =
            Real.exp (-τ (Ψ.symm x)) • mvfderiv 𝓘(ℝ, E) φ x) ∧
          criticalPoints 𝓘(ℝ, E) ψ ∩ φ ⁻¹' Iic v ⊆ criticalPoints 𝓘(ℝ, E) φ ∧
          Nonempty (AffineNearCriticalPoints φ ψ (φ ⁻¹' Iic v)) ∧
          (∀ s x, ρ x ≤ 0 → ((mextDerivₗ 𝓘(ℝ, E) 1
            (mpullbackDCSegment Ψ Ψ.contMDiff φ ψ s)).bilinFormAt x).Nondegenerate) ∧
          (∀ s x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x
            ((mpullbackDCSegment Ψ Ψ.contMDiff φ ψ s).liouvilleField x)) ∧
          ∀ s x, ρ x = 0 → (mpullbackDCSegment Ψ Ψ.contMDiff φ ψ s).val x =
            ((1 - (s : ℝ)) * Real.exp (τ x) + s) •
              ((ofComplexManifold E M).covectorComplexStructure
                (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x := by
  obtain ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL, hΨφ⟩ :=
    hW.exists_diffeomorph_image_sublevel_eq_mpullback_eq hρ hc hv
  refine ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL, hΨφ, ?_⟩
  -- The weight `w = e^{-τ ∘ Ψ⁻¹}`, smooth and positive.
  let w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨fun x ↦ Real.exp (-τ (Ψ.symm x)),
      Real.contDiff_exp.comp_contMDiff (hτ.comp Ψ.symm.contMDiff).neg⟩
  have hwΨ (x : M) : w (Ψ x) = Real.exp (-τ x) := by
    simp [w]
  have hKv : IsCompact (φ ⁻¹' Iic v) := hΨK ▸ hK.image Ψ.continuous
  have hvc (x : M) (hx : φ x = v) : x ∉ criticalPoints 𝓘(ℝ, E) φ := fun hcx ↦
    (hv x (hc hcx).le).ne hx
  obtain ⟨ψ, U', -, hKU', hψ, hψK, hψL, hψw, hψc, hψA⟩ :=
    exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul hKv hU hKU hφ hvc
      (w := w) fun x ↦ Real.exp_pos _
  refine ⟨ψ, fun x hx ↦ hψ x (hKU' hx), hψK, hψL, hψw, hψc, hψA, fun s x hx ↦ ?_,
    fun s x hx ↦ ?_, fun s x hx ↦ ?_⟩
  · have hx' : Ψ x ∈ φ ⁻¹' Iic v := hΨK ▸ mem_image_of_mem Ψ hx
    exact nondegenerate_bilinFormAt_mextDerivₗ_mpullbackDCSegment Ψ.contMDiff
      (Ψ.isInvertible_mfderiv (by simp)) (hφ _ (hKU hx')) (hψ _ (hKU' hx')) s
  · have hx' : φ (Ψ x) = v := (hΨL ▸ mem_image_of_mem Ψ hx : Ψ x ∈ φ ⁻¹' {v})
    have hxK : Ψ x ∈ φ ⁻¹' Iic v := le_of_eq hx'
    exact mvfderiv_liouvilleField_mpullbackDCSegment_pos Ψ.contMDiff hΨK.subset hx hx'
      (fun h ↦ hvc _ hx' (mem_criticalPoints.2 h)) (Real.exp_pos (-τ x))
      (by rw [hψw _ hx', hwΨ]) (fun h ↦ (hρ x hx).ne' (by simp [h]))
      (Ψ.isInvertible_mfderiv (by simp)) (hφ _ (hKU hxK)) (hψ _ (hKU' hxK)) s
  · exact mpullbackDCSegment_val_eq_smul_of_eq_zero Ψ.contMDiff φ ψ
      (fun y ↦ by rw [SmoothForm.coe_mpullback]; exact hΨφ y) hΨL.subset hψw hwΨ s hx

/-- **The path of primitives from `λ_φ` to the pulled-back `λ_ψ`.** In the setting of
`IsWeinsteinStructure.exists_diffeomorph_mpullbackDCSegment`, there are `τ`, `Ψ` and `ψ` with the
properties stated there other than the formula for `Ψ^* λ_φ` and the clauses on the segment, a
smooth family `Λ` of one-forms over `[0, 1]` from `λ_φ` to `Ψ^* λ_ψ`, and a smooth positive
function `μ` on `[0, 1] × M` with `μ 0 = μ 1 = 1`, such that every `d (Λ r)` is nondegenerate on
`{ρ ≤ 0}` and, at every point `x` of `ρ ⁻¹' {0}`, the Liouville field of `Λ r` is positive for
`dρ` and `Λ r = μ r x • λ_φ`. The family runs through `e^{t τ} λ_φ`, `t ∈ [0, 1]`, and then
through `Ψ^* ((1 - s) λ_φ + s λ_ψ)`, `s ∈ [0, 1]`, concatenated by `collaredConcat`. -/
theorem exists_diffeomorph_isSmoothFamily_mpullback {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hW : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (dCLiouvilleField φ) φ)
    {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hK : IsCompact (ρ ⁻¹' Iic 0))
    (hρ : ∀ x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x (dCLiouvilleField φ x))
    (hc : criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0) {v : ℝ} (hv : ∀ x, ρ x ≤ 0 → φ x < v)
    {U : Set M} (hU : IsOpen U) (hKU : φ ⁻¹' Iic v ⊆ U)
    (hφ : ∀ x ∈ U, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    ∃ τ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) τ ∧ (∀ x, 0 ≤ τ x) ∧ HasCompactSupport τ ∧
      (∀ x, 0 < 1 + mvfderiv 𝓘(ℝ, E) τ x (dCLiouvilleField φ x)) ∧
      ∃ Ψ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        (∀ x, Ψ x = hW.flow (τ x) x) ∧
        Ψ '' (ρ ⁻¹' Iic 0) = φ ⁻¹' Iic v ∧ Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v} ∧
        ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
          (∀ x, φ x ≤ v → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
          (∀ x, ψ x ≤ 0 ↔ φ x ≤ v) ∧ (∀ x, ψ x = 0 ↔ φ x = v) ∧
          (∀ x, φ x = v → mvfderiv 𝓘(ℝ, E) ψ x =
            Real.exp (-τ (Ψ.symm x)) • mvfderiv 𝓘(ℝ, E) φ x) ∧
          criticalPoints 𝓘(ℝ, E) ψ ∩ φ ⁻¹' Iic v ⊆ criticalPoints 𝓘(ℝ, E) φ ∧
          Nonempty (AffineNearCriticalPoints φ ψ (φ ⁻¹' Iic v)) ∧
          ∃ (Λ : unitInterval → SmoothForm 𝓘(ℝ, E) M ℝ 1) (μ : unitInterval → M → ℝ),
            IsSmoothFamily (𝓡∂ 1) Λ ∧
            Λ 0 = (ofComplexManifold E M).covectorComplexStructure
              (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) ∧
            Λ 1 = SmoothForm.mpullback Ψ Ψ.contMDiff
              ((ofComplexManifold E M).covectorComplexStructure
                (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) ∧
            (∀ r x, ρ x ≤ 0 → ((mextDerivₗ 𝓘(ℝ, E) 1 (Λ r)).bilinFormAt x).Nondegenerate) ∧
            (∀ r x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x ((Λ r).liouvilleField x)) ∧
            ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry μ) ∧
            (∀ r x, 0 < μ r x) ∧ μ 0 = 1 ∧ μ 1 = 1 ∧
            ∀ r x, ρ x = 0 → (Λ r).val x = μ r x •
              ((ofComplexManifold E M).covectorComplexStructure
                (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x := by
  obtain ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL, hΨφ, ψ, hψ, hψK, hψL, hψw, hψc, hψA, hnd,
    hout, hval⟩ := hW.exists_diffeomorph_mpullbackDCSegment hK hρ hc hv hU hKU hφ
  refine ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL, ψ, hψ, hψK, hψL, hψw, hψc, hψA, ?_⟩
  set lφ := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))
  obtain ⟨τ', hτ'⟩ : ∃ τ' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑τ' = τ := ⟨⟨τ, hτ⟩, rfl⟩
  have hX : lφ.liouvilleField = dCLiouvilleField φ := (dCLiouvilleField_def φ).symm
  -- The first half `e^{t τ} λ_φ`, the second half `Ψ^* ((1 - s) λ_φ + s λ_ψ)`, and their factors
  -- along `ρ ⁻¹' {0}`.
  set A : unitInterval → SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
    fun t ↦ SmoothForm.funSMulₗ (ContMDiffMap.expMul τ' t) lφ with hA
  set B := mpullbackDCSegment Ψ Ψ.contMDiff φ ψ with hB
  set f : unitInterval × M → ℝ := fun q ↦ ContMDiffMap.expMul τ' q.1 q.2
  set g : unitInterval × M → ℝ := fun q ↦ (1 - (q.1 : ℝ)) * Real.exp (τ q.2) + q.1 * 1
  have hAval (t : unitInterval) (x : M) : (A t).val x = f (t, x) • lφ.val x := by
    rw [hA, SmoothForm.coe_funSMulₗ]
  have hAB : A 1 = B 0 := by
    refine SmoothBundleForm.ext fun x w ↦ ?_
    rw [hAval, hB, mpullbackDCSegment_zero, SmoothForm.coe_mpullback, hΨφ x]
    simp [f, hτ']
  have hfg (x : M) : f (1, x) = g (0, x) := by
    simp [f, g, hτ']
  -- `dλ_φ` is nondegenerate, and `0 < 1 + dτ(X_φ)` everywhere.
  have hnd₀ (x : M) : ((mextDerivₗ 𝓘(ℝ, E) 1 lφ).bilinFormAt x).Nondegenerate :=
    hW.isSymplectic.isNondegenerate.nondegenerate_bilinFormAt x
  have hpos' (x : M) : 0 < 1 + mvfderiv 𝓘(ℝ, E) τ' x (lφ.liouvilleField x) := by
    rw [hτ', hX]
    exact hpos x
  refine ⟨collaredConcat A B, fun r x ↦ collaredConcat (fun t ↦ f (t, x)) (fun t ↦ g (t, x)) r,
    IsSmoothFamily.glue_collaredHalves (isSmoothFamily_funSMulₗ_expMul τ' lφ)
      (hB ▸ isSmoothFamily_mpullbackDCSegment Ψ.contMDiff φ ψ) hAB, ?_, ?_,
    fun r x hx ↦ collaredConcat_mem (s := {β : SmoothForm 𝓘(ℝ, E) M ℝ 1 |
        ((mextDerivₗ 𝓘(ℝ, E) 1 β).bilinFormAt x).Nondegenerate})
      (fun t ↦ nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expMul_of_one_add_pos t (hnd₀ x)
        (hpos' x)) (fun s ↦ hnd s x hx) r,
    fun r x hx ↦ collaredConcat_mem (s := {β : SmoothForm 𝓘(ℝ, E) M ℝ 1 |
        0 < mvfderiv 𝓘(ℝ, E) ρ x (β.liouvilleField x)}) (fun t ↦ ?_) (fun s ↦ hout s x hx) r,
    ?_, fun r x ↦ ?_, ?_, ?_, fun r x hx ↦ ?_⟩
  · simp [A]
  · simp [hB]
  · -- The Liouville field of `e^{t τ} λ_φ` is a positive multiple of `X_φ`.
    rw [mem_ofPred_eq, liouvilleField_funSMulₗ_expMul_of_one_add_pos t (hnd₀ x) (hpos' x),
      map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 (one_add_mul_mvfderiv_liouvilleField_pos t (hpos' x)))
      (by rw [hX]; exact hρ x hx)
  · rw [Function.uncurry_def]
    exact ContMDiff.glue_collaredHalves_left
      (ContMDiffMap.contMDiff_expMul_apply contMDiff_subtypeVal_Icc τ')
      (contMDiff_one_sub_mul_add_mul (Real.contDiff_exp.comp_contMDiff hτ) contMDiff_const)
      hfg le_rfl
  · rw [← mem_Ioi]
    refine collaredConcat_mem (fun t ↦ ?_) (fun s ↦ ?_) r
    · simp only [f, ContMDiffMap.expMul_apply, mem_Ioi]
      exact Real.exp_pos _
    · -- `(1 - s) e^τ + s ≥ (1 - s) + s = 1`, since `τ ≥ 0`.
      have h1 := Real.one_le_exp (hτ0 x)
      have hs1 := unitInterval.le_one s
      simp only [g, mul_one, mem_Ioi]
      nlinarith
  · funext x
    simp [f, hτ']
  · funext x
    simp [g]
  · dsimp only
    rw [collaredConcat_def, collaredConcat_def]
    split_ifs
    · exact hAval _ x
    · simp only [g, mul_one]
      exact hval _ x hx

end IsWeinsteinStructure

/-- **A compact domain transverse to the Liouville field of a Stein function is a sublevel, with
its form.** Let `φ` be a Stein function whose data `(ω_φ, X_φ, φ)`, with `λ_φ = -dφ ∘ J`,
`ω_φ = dλ_φ` and `X_φ = dCLiouvilleField φ`, form a Weinstein structure, and let `ρ` be smooth with
`{ρ ≤ 0}` compact, `0 < dρ(X_φ)` on `ρ ⁻¹' {0}` and every critical point of `φ` in `{ρ < 0}`. Then
there are a smooth `ψ`, strictly plurisubharmonic on `{ψ ≤ 0}`, with no critical point on
`ψ ⁻¹' {0}` and each critical point in `{ψ ≤ 0}` a critical point of `φ`, and a diffeomorphism
`Θ` of `M` that carries `{ρ ≤ 0}` onto `{ψ ≤ 0}` and `ρ ⁻¹' {0}` onto `ψ ⁻¹' {0}`, such that
`Θ^* ω_ψ = ω_φ` at every point of `{ρ ≤ 0}`. Moreover `ψ = a φ + b` with `a > 0` on an open set
containing the critical points of `φ` in `{ψ ≤ 0}`, and at the other points of `{ψ ≤ 0}` both `φ`
and `ψ` increase along `X_φ` (`AffineNearCriticalPoints φ ψ {ψ ≤ 0}`). -/
theorem IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : IsSteinFunction E φ)
    (hW : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (dCLiouvilleField φ) φ)
    {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hK : IsCompact (ρ ⁻¹' Iic 0))
    (hρ : ∀ x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x (dCLiouvilleField φ x))
    (hc : criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0) :
    ∃ (ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (Θ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      Θ '' (ρ ⁻¹' Iic 0) = ψ ⁻¹' Iic 0 ∧ Θ '' (ρ ⁻¹' {0}) = ψ ⁻¹' {0} ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      (∀ x, ψ x = 0 → x ∉ criticalPoints 𝓘(ℝ, E) ψ) ∧
      criticalPoints 𝓘(ℝ, E) ψ ∩ ψ ⁻¹' Iic 0 ⊆ criticalPoints 𝓘(ℝ, E) φ ∧
      Nonempty (AffineNearCriticalPoints φ ψ (ψ ⁻¹' Iic 0)) ∧
      ∀ x, ρ x ≤ 0 →
        (SmoothForm.mpullback Θ Θ.contMDiff (mextDerivₗ 𝓘(ℝ, E) 1
          ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))))).val x =
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x := by
  -- `Θ = Ψ ∘ Φ₁`, for the time change `Ψ` and the path of primitives of
  -- `IsWeinsteinStructure.exists_diffeomorph_isSmoothFamily_mpullback`, rescaled along
  -- `ρ ⁻¹' {0}` by `exists_funSMulₗ_eq_along_of_isSmoothFamily`, and `Φ` the diffeotopy that
  -- Moser's argument `SmoothTwoForm.exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily`
  -- gives for the rescaled path.
  -- A value `v` above `φ` on the compact set `{ρ ≤ 0}`.
  obtain ⟨b, hb⟩ := (hK.image φ.contMDiff.continuous).bddAbove
  have hv (x : M) (hx : ρ x ≤ 0) : φ x < b + 1 :=
    (hb (mem_image_of_mem φ hx)).trans_lt (lt_add_one b)
  obtain ⟨τ, -, -, -, -, Ψ, -, hΨK, hΨL, ψ, hψ, hψK, hψL, hψw, hψc, hψA, Λ, μ, hΛ, hΛ0, hΛ1,
    hnd, hout, hμ, hμpos, hμ0, hμ1, hΛμ⟩ :=
    hW.exists_diffeomorph_isSmoothFamily_mpullback hK hρ hc hv isOpen_univ (subset_univ _)
      fun x _ ↦ hφ.isStrictlyPlurisubharmonic x
  -- Rescale the path so that it is `λ_φ` along `ρ ⁻¹' {0}`.
  obtain ⟨w, hw, -, hw0, hw1, -, hwK, hwnd⟩ :=
    exists_funSMulₗ_eq_along_of_isSmoothFamily hΛ hK hnd hout hμ hμpos hμ0 hμ1
      fun r x hx ↦ by rw [hΛ0]; exact hΛμ r x hx
  have he0 : SmoothForm.funSMulₗ (w 0) (Λ 0) = Λ 0 := by rw [hw0, SmoothForm.funSMulₗ_one]
  have he1 : SmoothForm.funSMulₗ (w 1) (Λ 1) = Λ 1 := by rw [hw1, SmoothForm.funSMulₗ_one]
  have hfr : frontier (ρ ⁻¹' Iic 0) = ρ ⁻¹' {0} :=
    frontier_setOf_le_eq_of_mvfderiv_pos (I := 𝓘(ℝ, E)) ρ.contMDiff.continuous hρ
  -- Moser's argument for the path `d (w_r Λ_r)`: it fixes `ρ ⁻¹' {0}` and maps `{ρ ≤ 0}` onto
  -- itself.
  obtain ⟨Φ, hΦfix, hΦK, hΦ⟩ :=
    SmoothTwoForm.exists_diffeotopy_image_eq_mpullback_eq_of_isSmoothFamily
    (τ := fun r ↦ mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.funSMulₗ (w r) (Λ r)))
    (β := fun r ↦ SmoothForm.funSMulₗ (w r) (Λ r) - SmoothForm.funSMulₗ (w 0) (Λ 0))
    (SmoothForm.isClosed_mextDerivₗ _)
    ((hΛ.funSMul_family w hw).sub (isSmoothFamily_const _))
    (fun t ↦ by rw [← mextDerivₗ_apply, map_sub]) hK (fun t x hx ↦ hwnd t x hx)
    (fun t x hx ↦ by
      rw [hfr] at hx
      rw [Submodule.coe_sub, Pi.sub_apply, he0, hwK t x hx, sub_self])
  set Θ := (Φ.timeSlice 1).trans Ψ
  have hΘc : ⇑Θ = Ψ ∘ Φ.timeSlice 1 := Diffeomorph.coe_trans _ _
  refine ⟨ψ, Θ, ?_, ?_, fun x hx ↦ hψ x ((hψK x).1 hx), fun x hx hcx ↦ ?_,
    fun x hx ↦ hψc ⟨hx.1, (hψK x).1 hx.2⟩,
    (show ψ ⁻¹' Iic 0 = φ ⁻¹' Iic (b + 1) from Set.ext hψK) ▸ hψA, fun x hx ↦ ?_⟩
  · rw [hΘc, image_comp, hΦK, hΨK]
    exact Set.ext fun x ↦ (hψK x).symm
  · rw [hΘc, image_comp, ← hfr,
      image_congr fun x hx ↦ (Φ.timeSlice_apply 1 x).trans (hΦfix 1 x hx), image_id', hfr, hΨL]
    exact Set.ext fun x ↦ (hψL x).symm
  · -- Along `ψ ⁻¹' {0} = φ ⁻¹' {v}`, `dψ` is a positive multiple of `dφ`, which does not vanish.
    have hφx : φ x = b + 1 := (hψL x).1 hx
    refine (hv x (hc ?_).le).ne hφx
    rw [mem_criticalPoints] at hcx ⊢
    rw [hψw x hφx] at hcx
    exact (smul_eq_zero.1 hcx).resolve_left (Real.exp_pos _).ne'
  · -- `Θ^* ω_ψ = Φ₁^* (d (Ψ^* λ_ψ)) = Φ₁^* (d (w_1 Λ_1))`, which is `d (w_0 Λ_0) = ω_φ` on `K`.
    have h := hΦ 1 x hx
    rw [he1, hΛ1, he0, hΛ0] at h
    rw [SmoothForm.mpullback_trans, ← SmoothForm.mextDerivₗ_mpullback _ Ψ.contMDiff]
    exact h

end SymplecticGeometry

end
