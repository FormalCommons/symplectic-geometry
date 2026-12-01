/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curvature of scalar one-forms and the structure equation

Tau Ceti's `TauCeti.gaugeCurvature β A = d A + ½ [A ∧ A]` is the curvature of a `𝔨`-valued
one-form `A`, for a bracket on `𝔨` given as a continuous bilinear map
`β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨`. Tau Ceti's `TauCeti.mapCoeff_gaugeCurvature` and
`TauCeti.mpullback_gaugeCurvature` give its behaviour under linear maps of `𝔨` that carry one
bracket to another and under pull-back. This file proves two consequences: the curvature of a
real one-form times a fixed `ξ ∈ 𝔨`, and its values on horizontal vector fields. As in Tau Ceti's
file, each statement assumes only the identities of `β` that it uses.

## Main results

* `TauCeti.gaugeCurvature_mapCoeff_toSpanSingleton`: for a real one-form `α` and `ξ ∈ 𝔨` with
  `β ξ ξ = 0`, the curvature of `α ξ` is `(d α) ξ`, by `TauCeti.mapCoeff_gaugeCurvature` for the
  map `x ↦ x • ξ` from `ℝ` with the zero bracket.
* `TauCeti.gaugeCurvature_apply_horizontal`: the structure equation `F_A(X, Y) = -A([X, Y])` at a
  point near which `A` vanishes on the vector fields `X` and `Y`.
  The bracket `[X, Y]` is Mathlib's `VectorField.mlieBracket`, as in Guillemin–Lerman–Sternberg.
  McDuff–Salamon's bracket of vector fields is its negative, so their structure equation has no
  minus sign; the formula `F_A = d A + ½ [A ∧ A]` is the same in both conventions.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3
  (connection forms on principal bundles and their curvature).
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.3 (the sign of the bracket of vector fields).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the curvature form and the structure equation).
-/

public section

noncomputable section

open VectorField Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- The curvature of the `𝔨`-valued form `α ξ`, for a real one-form `α` and `ξ ∈ 𝔨` with
`β ξ ξ = 0`, is `(d α) ξ`: the bracket term vanishes, since `β (a • ξ) (b • ξ) = 0`. -/
theorem gaugeCurvature_mapCoeff_toSpanSingleton {ξ : 𝔨} (hξ : β ξ ξ = 0)
    (α : SmoothForm I M ℝ 1) :
    gaugeCurvature β (SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ ξ) α) =
      SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ ξ) (mextDerivₗ I 1 α) := by
  -- `x ↦ x • ξ` carries the zero bracket of `ℝ` to `β`, since `β ξ ξ = 0`.
  rw [← mapCoeff_gaugeCurvature 0 β _ (fun a b ↦ by simp [hξ]), gaugeCurvature_zero_bracket]

/-- **The structure equation.** For any bracket `β`, if the vector fields `X` and `Y` are
differentiable at `x` and `A` vanishes on them near `x`, then the curvature of `A` on
them at `x` is `-A([X, Y](x))`. Here `[X, Y]` is the usual bracket, Mathlib's `mlieBracket`, as
in Guillemin–Lerman–Sternberg; McDuff–Salamon's bracket is its negative, so their structure
equation has no minus sign. -/
theorem gaugeCurvature_apply_horizontal (A : SmoothForm I M 𝔨 1)
    {X Y : (y : M) → TangentSpace I y} {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (hXh : ∀ᶠ y in 𝓝 x, A.val y ![X y] = 0) (hYh : ∀ᶠ y in 𝓝 x, A.val y ![Y y] = 0) :
    (gaugeCurvature β A).val x ![X x, Y x] = -A.val x ![mlieBracket I X Y x] := by
  simp only [gaugeCurvature_def, SmoothBundleForm.add_apply, SmoothBundleForm.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one]
  rw [SmoothForm.mextDeriv_apply_one hX hY, hXh.self_of_nhds, hYh.self_of_nhds, map_zero,
    sub_zero, smul_zero, add_zero,
    Filter.EventuallyEq.mvfderiv_eq (f := fun _ ↦ (0 : 𝔨)) hYh,
    Filter.EventuallyEq.mvfderiv_eq (f := fun _ ↦ (0 : 𝔨)) hXh, mvfderiv_const]
  simp

end TauCeti

end
