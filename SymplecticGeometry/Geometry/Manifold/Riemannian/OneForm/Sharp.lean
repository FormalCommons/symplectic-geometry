/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Analysis.Normed.Module.Alternating.Curry

/-!
# The smooth vector field metrically dual to a smooth one-form

On a finite-dimensional manifold `M` whose tangent bundle carries a smooth Riemannian metric
`g`, a smooth real one-form `a` defines the smooth vector field `a♯` characterised by
`g(a♯, v) = a(v)`, the musical "sharp" of `a` (`TauCeti.SmoothForm.sharp`). Its value at each
point is Tau Ceti's pointwise metric dual `TauCeti.RoughForm.metricDual`, and its smoothness is
Tau Ceti's `TauCeti.IsSmoothForm.contMDiff_metricDual`; this file bundles the two into a smooth
section of the tangent bundle, the type that Tau Ceti's `TauCeti.vectorFieldDerivation` takes.

The file `OneForm/Flat.lean` goes the other way, from vector fields to one-forms.

## Main results

* `TauCeti.SmoothForm.sharp`: the smooth vector field metrically dual to a smooth one-form.
* `TauCeti.SmoothForm.sharp_apply`: its value at `x` is `a.val.metricDual x`.
* `TauCeti.SmoothForm.inner_sharp_apply`: `g_x(a♯ x, v) = a_x(v)`.
* `TauCeti.SmoothForm.sharp_add`, `TauCeti.SmoothForm.sharp_smul`: the sharp is `ℝ`-linear.
* `TauCeti.SmoothForm.sharp_mapCoeff_apply`: the sharp of `L ∘ f`, for a real-linear map `L`,
  is the Riesz representative of `L ∘ f` at each point.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 2 (the musical isomorphisms).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The smooth vector field `a♯` metrically dual to a smooth real one-form `a`: at each point
`x` it is the tangent vector `w` with `g_x(w, v) = a_x(v)` for every tangent vector `v`. -/
def sharp (a : SmoothForm I M ℝ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨RoughForm.metricDual a.val, by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    exact a.isSmoothForm.contMDiff_metricDual⟩

/-- The value of the sharp of `a` at `x` is the metric dual of `a` at `x`. -/
@[simp]
theorem sharp_apply (a : SmoothForm I M ℝ 1) (x : M) : a.sharp x = RoughForm.metricDual a.val x :=
  (rfl)

/-- Pairing the sharp of `a` with a tangent vector `v` evaluates `a` on `v`. -/
theorem inner_sharp_apply (a : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    inner ℝ (a.sharp x) v = a.val x ![v] := by
  rw [sharp_apply, RoughForm.inner_metricDual]

/-- The sharp of a sum of one-forms is the sum of their sharps. -/
@[simp]
theorem sharp_add (a b : SmoothForm I M ℝ 1) : (a + b).sharp = a.sharp + b.sharp := by
  ext x
  simp

/-- The sharp of `c • a` is `c` times the sharp of `a`. -/
@[simp]
theorem sharp_smul (c : ℝ) (a : SmoothForm I M ℝ 1) : (c • a).sharp = c • a.sharp := by
  ext x
  simp

/-- The sharp of the zero one-form is the zero vector field. -/
@[simp]
theorem sharp_zero : (0 : SmoothForm I M ℝ 1).sharp = 0 := by
  ext x
  simp

/-- The sharp of `-a` is minus the sharp of `a`. -/
@[simp]
theorem sharp_neg (a : SmoothForm I M ℝ 1) : (-a).sharp = -a.sharp := by
  ext x
  simp

/-- The sharp of the real `1`-form `L ∘ f`, for a `1`-form `f` with values in `F` and a
continuous real-linear map `L : F → ℝ`, such as the real or imaginary part of a complex `1`-form,
is the Riesz representative of `L ∘ f x` at each point `x`. -/
theorem sharp_mapCoeff_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ) (f : SmoothForm I M F 1) (x : M) :
    (mapCoeff L f).sharp x = (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (L.compContinuousAlternatingMap (f.val x))) :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_sharp_apply, InnerProductSpace.toDual_symm_apply]
    simp [RoughForm.mapCoeff_apply]

end TauCeti.SmoothForm

end
