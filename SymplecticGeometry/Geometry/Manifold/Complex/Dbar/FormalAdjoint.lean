/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic

/-!
# The weighted formal adjoint of `∂̄` on `(0,1)`-forms

On a complex manifold `M` modelled on `E`, with a Riemannian metric `g` and its almost complex
structure `J = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`, the formal adjoint of
`∂̄` on smooth `(0,1)`-forms comes from writing the Hermitian pairing `⟪∂̄u, f⟫` as a derivative
of `u` along a complex vector field, and then using the formal adjoints of vector fields for the
Riemannian volume.

This file proves the pointwise identity behind that step. For a `1`-form `f` at `x`, let `X` and
`Y` be the tangent vectors metrically dual to the real and imaginary parts of `f`. Since
`∂̄u(v) = (du(v) + i du(J v)) / 2`, the degree-one formula
`TauCeti.complexAlternatingFormInner_one_eq_conj` gives

`⟪∂̄u x, f⟫ = conj (du(A) + i du(B))`, with `A = (X + J Y) / 2` and `B = (J X - Y) / 2`.

The metric need not be `J`-invariant, so `(1,0)`- and `(0,1)`-forms need not be orthogonal; the
identity does not use it.

## Main results

* `SymplecticGeometry.complexAlternatingFormInner_dbarFunction`: the identity for the `1`-form of
  Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction` of any function `u : M → ℂ`.
* `SymplecticGeometry.complexAlternatingFormInner_delBar`: the same for `∂̄` of a smooth
  `0`-form, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`, which is the `∂̄` of
  `Geometry/Manifold/Complex/Dbar/Weak.lean`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a complex manifold with a Riemannian metric, the Hermitian pairing of `∂̄u` at `x` with a
`1`-form `f` at `x` is `conj (du(A) + i du(B))`, for the tangent vectors `A = (X + J Y) / 2` and
`B = (J X - Y) / 2`, where `X` and `Y` are metrically dual to the real and imaginary parts of
`f`. -/
theorem complexAlternatingFormInner_dbarFunction (u : M → ℂ) (x : M)
    (f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let X := (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          (J.dbarFunction u x)) f =
      conj (mvfderiv 𝓘(ℝ, E) u x ((2⁻¹ : ℝ) • (X + J x Y)) +
        I * mvfderiv 𝓘(ℝ, E) u x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro J X Y
  rw [complexAlternatingFormInner_one_eq_conj]
  congr 1
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
    SmoothAlmostComplexStructure.dbarFunction_apply, map_smul, map_add, map_sub, real_smul,
    ofReal_inv, ofReal_ofNat]
  linear_combination (-2⁻¹ * mvfderiv 𝓘(ℝ, E) u x (J x Y)) * I_sq

/-- On a complex manifold with a Riemannian metric, the Hermitian pairing of `∂̄α` at `x`, for a
smooth `0`-form `α` with function `u`, with a `1`-form `f` at `x` is `conj (du(A) + i du(B))`, for
the tangent vectors `A = (X + J Y) / 2` and `B = (J X - Y) / 2`, where `X` and `Y` are
metrically dual to the real and imaginary parts of `f`. -/
theorem complexAlternatingFormInner_delBar (α : SmoothForm 𝓘(ℝ, E) M ℂ 0) (x : M)
    (f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let X := (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 ((J.delBar α).val x) f =
      conj (mvfderiv 𝓘(ℝ, E) (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (X + J x Y)) +
        I * mvfderiv 𝓘(ℝ, E) (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro J X Y
  rw [← complexAlternatingFormInner_dbarFunction]
  congr 2
  refine ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_
  rw [SmoothAlmostComplexStructure.delBar_apply_apply_eq_dbarFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one]

end SymplecticGeometry

end
