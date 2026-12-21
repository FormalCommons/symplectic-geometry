/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange

/-!
# Tangent coordinates on a complex manifold

Regard a complex manifold `M`, with model space `E`, also as a real one. Its changes of tangent
coordinates are differentials of holomorphic chart transitions: the real ones agree with the
complex ones (Tau Ceti's `TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply`),
so they are complex linear. This file records this and a consequence for reading a map into `M`
in a chart. It also reads the derivative of a real function along the complex structure of `M`
in a holomorphic chart, where that structure is multiplication by `i`.

## Main results

* `SymplecticGeometry.tangentCoordChange_complex_smul`: the real tangent coordinate changes of `M`
  are complex linear, and so is the inverse of the real trivialization of `TM` at a point, on
  the fibres over the chart source there (`SymplecticGeometry.symmL_trivializationAt_complex_smul`).
* `SymplecticGeometry.fderiv_extChartAt_comp_I_smul`: if the real differential of a map
  `f : V → M` from a complex normed space commutes with multiplication by `i` at a point, so does
  the derivative there of `f` read in a chart of `M`.
* `SymplecticGeometry.fderiv_extChartAt_comp_comp_I_smul`: the same for `f` after a
  complex-linear map.
* `SymplecticGeometry.mfderiv_chart_toEndomorphism_ofComplexManifold`: the real derivative of a
  holomorphic chart carries the complex structure of `M` to multiplication by `i`, and
  `SymplecticGeometry.mfderiv_chart_comp_toEndomorphism_ofComplexManifold` is the same identity
  as an equality of maps.
* `SymplecticGeometry.mvfderiv_ofComplexManifold_eq_fderiv_comp_symm`: in a holomorphic chart
  `e`, the derivative of a real function along `J w` is the derivative of the function read in
  the chart along `i • de w`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Manifold

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- The changes of real tangent coordinates of the complex manifold `M` are complex linear: on the
overlap of the charts at `x` and `y`, the coordinate change from `x` to `y` commutes with
multiplication by every complex number. -/
theorem tangentCoordChange_complex_smul {x y z : M}
    (h : z ∈ (chartAt E x).source ∩ (chartAt E y).source) (c : ℂ) (w : E) :
    tangentCoordChange 𝓘(ℝ, E) x y z (c • w) = c • tangentCoordChange 𝓘(ℝ, E) x y z w := by
  rw [tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ) h,
    tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ) h, map_smul]

/-- The inverse of the real trivialization of the tangent bundle of the complex manifold `M` at
`x₀` is complex linear on each fibre over the chart source at `x₀`: it commutes with
multiplication by every complex number. -/
theorem symmL_trivializationAt_complex_smul {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) (c : ℂ)
    (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x (c • v) =
      c • (show E from (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x v) := by
  -- Over the chart source, the inverse trivialization is the coordinate change from `x₀` to `x`.
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  exact tangentCoordChange_complex_smul ⟨hx, mem_chart_source E x⟩ c v

/-- Let `f : V → M` be a map from a complex normed space into the complex manifold `M`, continuous
at `q`, whose real differential at `q` commutes with multiplication by `i`. Then the derivative at
`q` of `f` read in the chart of `M` at `x₀`, whose source contains `f q`, also commutes with
multiplication by `i`. -/
theorem fderiv_extChartAt_comp_I_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → M} {q : V} (hf : ContinuousAt f q)
    (hfI : ∀ v : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f q (Complex.I • v) =
      Complex.I • (show E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f q v))
    {x₀ : M} (hx : f q ∈ (chartAt E x₀).source) (v : V) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ f) q (Complex.I • v) =
      Complex.I • fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ f) q v := by
  have hx' : f q ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  -- The chart reading is `mfderiv f q` followed by the coordinate change from `f q` to `x₀`,
  -- which agrees with the complex one, so it is complex linear.
  rw [hf.fderiv_extChartAt_comp_apply hx', hf.fderiv_extChartAt_comp_apply hx', hfI,
    extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
    mfderiv_chartAt_eq_tangentCoordChange hx]
  exact tangentCoordChange_complex_smul ⟨mem_chart_source E (f q), hx⟩ _ _

/-- Let `f : V → M` be a map from a complex normed space into the complex manifold `M`,
differentiable at `L q` for a complex-linear map `L : W →L[ℂ] V`, whose real differential at
`L q` commutes with multiplication by `i`. Then the derivative at `q` of `f ∘ L` read in the chart
of `M` at `x₀`, whose source contains `f (L q)`, also commutes with multiplication by `i`. -/
theorem fderiv_extChartAt_comp_comp_I_smul {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {f : V → M} (L : W →L[ℂ] V)
    {q : W} (hf : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) f (L q))
    (hfI : ∀ v : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f (L q) (Complex.I • v) =
      Complex.I • (show E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f (L q) v))
    {x₀ : M} (hx : f (L q) ∈ (chartAt E x₀).source) (v : W) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ f ∘ L) q (Complex.I • v) =
      Complex.I • fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ f ∘ L) q v := by
  have hd (w : W) : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) (f ∘ L) q w =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f (L q) (L w) :=
    mfderiv_comp_continuousLinearMap_apply (L.restrictScalars ℝ) hf w
  exact fderiv_extChartAt_comp_I_smul (hf.continuousAt.comp L.continuous.continuousAt)
    (fun w ↦ by rw [hd, hd, map_smul, hfI]) hx v

open scoped ContDiff TauCeti.ComplexManifold in
open SmoothAlmostComplexStructure in
omit [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The real derivative at a point `y` of its source of a holomorphic chart `e` of the complex
manifold `M` carries the complex structure `J` of `M` to multiplication by `i` on `E`:
`de (J w) = i • de w`. -/
theorem mfderiv_chart_toEndomorphism_ofComplexManifold [IsManifold 𝓘(ℂ, E) ∞ M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M) {y : M}
    (hy : y ∈ e.source) (w : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y ((ofComplexManifold E M).toEndomorphism y w) =
      (Complex.I • ContinuousLinearMap.id ℝ E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y w) := by
  have hJ := (mdifferentiableAt_of_mem_maximalAtlas he hy).mfderiv_ofComplexManifold_apply w
  simp only [toEndomorphism_ofComplexManifold] at hJ ⊢
  -- `hJ` multiplies by `i` in the tangent space of `E` at `e y`, the goal in `E`: the two differ
  -- only in that the tangent space is `E` by definition.
  exact hJ

open scoped ContDiff TauCeti.ComplexManifold in
open SmoothAlmostComplexStructure in
omit [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The real derivative at a point `y` of its source of a holomorphic chart `e` of the complex
manifold `M` intertwines the complex structure `J` of `M` at `y` with multiplication by `i` on
`E`: `de ∘ J = i • de`. -/
theorem mfderiv_chart_comp_toEndomorphism_ofComplexManifold [IsManifold 𝓘(ℂ, E) ∞ M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M) {y : M}
    (hy : y ∈ e.source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).comp ((ofComplexManifold E M).toEndomorphism y) =
      (Complex.I • ContinuousLinearMap.id ℝ E).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y) :=
  ContinuousLinearMap.ext fun w ↦ mfderiv_chart_toEndomorphism_ofComplexManifold he hy w

open scoped ContDiff TauCeti.ComplexManifold in
open SmoothAlmostComplexStructure in
omit [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- In a holomorphic chart `e` of the complex manifold `M`, the derivative of a real function `k`
at a point `y` of the source, along the complex structure `J w` of a tangent vector `w`, is the
derivative of `k` read in the chart along `i` times the image of `w`:
`dk (J w) = D(k ∘ e⁻¹) (e y) (i • de w)`. -/
theorem mvfderiv_ofComplexManifold_eq_fderiv_comp_symm [IsManifold 𝓘(ℂ, E) ∞ M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : M} (hy : y ∈ e.source)
    (k : M → ℝ) (w : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) k y ((ofComplexManifold E M).toEndomorphism y w) =
      fderiv ℝ (k ∘ e.symm) (e y)
        ((Complex.I • ContinuousLinearMap.id ℝ E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y w)) := by
  rw [mvfderiv_apply_eq_fderiv_comp_symm (IsManifold.subset_maximalAtlas (n := 1) he) hy,
    mfderiv_chart_toEndomorphism_ofComplexManifold (IsManifold.subset_maximalAtlas he) hy]

end SymplecticGeometry
