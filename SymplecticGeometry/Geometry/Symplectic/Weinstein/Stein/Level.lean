/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Attachment
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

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
second half of the path of primitives, on which the later steps of the same argument rely.

The move is
`SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_image_level_eq`
(`Weinstein/Handle/Attachment.lean`), for `g = ρ` and `b = v`. The pullback is the time-change
formula `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_timeChange_apply`
(`Weinstein/Flow.lean`), since `ι_{X_φ} ω_φ = λ_φ`
(`SymplecticGeometry.interior_dCLiouvilleField`).

This is the first step of Giroux's proof of Corollary 18 [Giroux2017], which makes the boundary of
a Weinstein domain inside a Stein manifold a regular level of a strictly plurisubharmonic
function.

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

/-- **The family has nondegenerate differentials where `φ` and `ψ` are strictly plurisubharmonic.**
If the differential of `Ψ` at `x` is invertible and `φ` and `ψ` are strictly plurisubharmonic at
`Ψ x`, then for every `s ∈ [0, 1]` the flat map of `d (Ψ^* ((1 - s) λ_φ + s λ_ψ))` at `x` is
invertible. -/
theorem isInvertible_flat_mextDerivₗ_mpullbackDCSegment
    (hdΨ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x).IsInvertible)
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ (Ψ x))
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Ψ x)) (s : unitInterval) :
    (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1 (mpullbackDCSegment Ψ hΨ φ ψ s)) x).IsInvertible := by
  -- At the endpoints a coefficient vanishes, and `0 • ψ` is not strictly plurisubharmonic.
  obtain rfl | hs0 := eq_or_ne s 0
  · rw [mpullbackDCSegment_zero, SmoothForm.isInvertible_flat_mextDerivₗ_mpullback_iff hΨ hdΨ]
    exact isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ
  obtain rfl | hs1 := eq_or_ne s 1
  · rw [mpullbackDCSegment_one, SmoothForm.isInvertible_flat_mextDerivₗ_mpullback_iff hΨ hdΨ]
    exact isInvertible_flat_mextDerivₗ_covectorComplexStructure hψ
  rw [mpullbackDCSegment_eq hΨ φ ψ 0, SmoothForm.isInvertible_flat_mextDerivₗ_mpullback_iff hΨ hdΨ]
  refine isInvertible_flat_mextDerivₗ_covectorComplexStructure ?_
  -- For `0 < s < 1`, both terms of `(1 - s) φ + s ψ` are strictly plurisubharmonic at `Ψ x`.
  have hs : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 hs0
  have hs' : 0 < 1 - (s : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hs1)
  have h := (hφ.const_mul_add 0 hs').add (hψ.const_mul_add 0 hs)
    ((contMDiffAt_const.mul φ.contMDiff.contMDiffAt).add contMDiffAt_const |>.of_le (by simp))
    ((contMDiffAt_const.mul ψ.contMDiff.contMDiffAt).add contMDiffAt_const |>.of_le (by simp))
  convert h using 1
  ext y
  simp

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

end IsWeinsteinStructure

end SymplecticGeometry

end
