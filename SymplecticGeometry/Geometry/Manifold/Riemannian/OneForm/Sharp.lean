/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.Flat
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

The file `OneForm/Flat.lean` goes the other way, from vector fields to one-forms, and the two
maps are inverse to each other: `TauCeti.SmoothForm.sharpEquiv` bundles them into an `ℝ`-linear
equivalence between smooth one-forms and smooth vector fields.

## Main results

* `TauCeti.SmoothForm.sharp`: the smooth vector field metrically dual to a smooth one-form.
* `TauCeti.SmoothForm.sharp_apply`: its value at `x` is `a.val.metricDual x`.
* `TauCeti.SmoothForm.inner_sharp_apply`: `g_x(a♯ x, v) = a_x(v)`.
* `TauCeti.SmoothForm.sharp_add`, `TauCeti.SmoothForm.sharp_smul`: the sharp is `ℝ`-linear.
* `TauCeti.SmoothForm.sharp_mapCoeff_apply`: the sharp of `L ∘ f`, for a real-linear map `L`,
  is the Riesz representative of `L ∘ f` at each point.
* `TauCeti.SmoothForm.flat_sharp`, `TauCeti.SmoothForm.sharp_flat`: the flat of `a♯` is `a`, and
  the sharp of `X♭` is `X`; `TauCeti.SmoothForm.sharp_flat_apply` and
  `TauCeti.SmoothForm.metricDual_flat` state the latter pointwise, for a field given as a
  function with a proof of its smoothness.
* `TauCeti.SmoothForm.sharpEquiv`: the sharp as an `ℝ`-linear equivalence, with the flat as its
  inverse; in particular the sharp is injective (`TauCeti.SmoothForm.sharp_injective`).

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

/-- The sharp of `a - b` is the difference of the sharps of `a` and `b`. -/
@[simp]
theorem sharp_sub (a b : SmoothForm I M ℝ 1) : (a - b).sharp = a.sharp - b.sharp := by
  rw [sub_eq_add_neg, sharp_add, sharp_neg, ← sub_eq_add_neg]

/-- The flat of the sharp of a one-form `a` is `a`. -/
@[simp]
theorem flat_sharp (a : SmoothForm I M ℝ 1) : flat a.sharp a.sharp.contMDiff = a :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [degreeOneEquiv_flat_apply, inner_sharp_apply, degreeOneEquiv_apply_apply_vec]

/-- The metric dual of the flat of a smooth vector field `X`, given as a function with a proof
`hX` of its smoothness, takes the value `X x` at each point `x`. Since `sharp_apply` unfolds the
sharp to the metric dual, this is the form in which `simp` proves `(flat X hX).sharp x = X x`. -/
@[simp]
theorem metricDual_flat (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x : M) :
    RoughForm.metricDual (flat X hX).val x = X x := by
  rw [eq_comm, RoughForm.eq_metricDual_iff]
  exact fun v ↦ (flat_apply x v).symm

/-- At each point `x`, the sharp of the flat of a smooth vector field `X`, given as a function
with a proof `hX` of its smoothness, takes the value `X x`. -/
theorem sharp_flat_apply (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x : M) :
    (flat X hX).sharp x = X x := by
  rw [sharp_apply, metricDual_flat]

/-- The sharp of the flat of a smooth vector field `X` is `X`. -/
@[simp]
theorem sharp_flat (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (flat X X.contMDiff).sharp = X :=
  ContMDiffSection.ext (sharp_flat_apply X X.contMDiff)

/-- The sharp as an `ℝ`-linear equivalence from smooth real one-forms to smooth vector fields,
whose inverse sends `X` to its flat. -/
def sharpEquiv : SmoothForm I M ℝ 1 ≃ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun := sharp
  invFun X := flat X X.contMDiff
  map_add' := sharp_add
  map_smul' := sharp_smul
  left_inv := flat_sharp
  right_inv := sharp_flat

/-- The linear equivalence `sharpEquiv` sends a one-form to its sharp. -/
@[simp]
theorem sharpEquiv_apply (a : SmoothForm I M ℝ 1) : sharpEquiv a = a.sharp :=
  (rfl)

/-- The inverse of `sharpEquiv` sends a smooth vector field to its flat. -/
@[simp]
theorem sharpEquiv_symm_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    sharpEquiv.symm X = flat X X.contMDiff :=
  (rfl)

/-- The sharp is injective: distinct one-forms have distinct sharps. -/
theorem sharp_injective :
    Function.Injective (sharp : SmoothForm I M ℝ 1 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
  sharpEquiv.injective

/-- Two one-forms have the same sharp exactly when they are equal. -/
@[simp]
theorem sharp_inj {a b : SmoothForm I M ℝ 1} : a.sharp = b.sharp ↔ a = b :=
  sharp_injective.eq_iff

/-- The sharp of a finite sum of one-forms is the sum of their sharps. -/
@[simp]
theorem sharp_sum {ι : Type*} (s : Finset ι) (a : ι → SmoothForm I M ℝ 1) :
    (∑ i ∈ s, a i).sharp = ∑ i ∈ s, (a i).sharp := by
  simp only [← sharpEquiv_apply, map_sum]

end TauCeti.SmoothForm

end
