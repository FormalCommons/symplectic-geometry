/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Immersions, smooth embeddings and tangent images for a pulled-back atlas

Let `e : M' ≃ₜ M` be a homeomorphism onto a charted space `M`, and give `M'` the atlas
`e.pullbackChartedSpace` carried over from `M`. Then `e` is a diffeomorphism
(`Homeomorph.pullbackDiffeomorph`), so precomposing a map `f : M → N` with `e` changes neither
whether it is an immersion (at a point or everywhere) or a smooth embedding, nor the range of its
differential.

These lemmas state this directly for `e` and the pulled-back atlas, without naming the
diffeomorphism, in the way Tau Ceti's `Homeomorph.contMDiffAt_comp_pullbackChartedSpace_iff`
does for smoothness. They are Tau Ceti's `TauCeti.isImmersionAt_comp_diffeomorph_iff`,
`TauCeti.isImmersion_comp_diffeomorph_iff` and `TauCeti.isSmoothEmbedding_comp_diffeomorph_iff`
applied to `e.pullbackDiffeomorph`. The range of the differential follows the proof of
`Diffeomorph.range_mfderiv_comp_diffeomorph`, which Tau Ceti had at commit `1ecb9b509a56`, with a
case split on the differentiability of `f` in place of its chain rule. Tau Ceti repeats
the same steps inline, for instance in the private diffeomorphisms of its
`Geometry/Symplectic/Hamiltonian/Reduction/ReducedSpace.lean`.

## Main results

* `Homeomorph.isImmersionAt_comp_pullbackChartedSpace_iff`: `f ∘ e` is an immersion at `x` if
  and only if `f` is one at `e x`.
* `Homeomorph.isImmersion_comp_pullbackChartedSpace_iff`: `f ∘ e` is an immersion if and only if
  `f` is.
* `Homeomorph.isSmoothEmbedding_comp_pullbackChartedSpace_iff`: `f ∘ e` is a smooth embedding if
  and only if `f` is.
* `Homeomorph.range_mfderiv_comp_pullbackChartedSpace`: the differential of `f ∘ e` at `x` has
  the same range as that of `f` at `e x`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, for immersions and
  embeddings and their behaviour under composition.
-/

public section

open Manifold
open scoped Manifold ContDiff

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {M' : Type*} [TopologicalSpace M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N}

/-- For the atlas on `M'` pulled back along a homeomorphism `e : M' ≃ₜ M` from a `C^n` manifold
`M`, the map `f ∘ e` is a `C^n` immersion at `x` if and only if `f : M → N` is one at `e x`. -/
@[simp]
theorem isImmersionAt_comp_pullbackChartedSpace_iff (e : M' ≃ₜ M) [IsManifold I n M] {x : M'} :
    letI := e.pullbackChartedSpace (H := H)
    IsImmersionAt I J n (f ∘ e) x ↔ IsImmersionAt I J n f (e x) := by
  let := e.pullbackChartedSpace (H := H)
  have := e.pullback_isManifold I n
  simpa only [coe_pullbackDiffeomorph] using
    TauCeti.isImmersionAt_comp_diffeomorph_iff (e.pullbackDiffeomorph I n) (f := f) (x := x)

/-- For the atlas on `M'` pulled back along a homeomorphism `e : M' ≃ₜ M` from a `C^n` manifold
`M`, the map `f ∘ e` is a `C^n` immersion if and only if `f : M → N` is one. -/
@[simp]
theorem isImmersion_comp_pullbackChartedSpace_iff (e : M' ≃ₜ M) [IsManifold I n M] :
    letI := e.pullbackChartedSpace (H := H)
    IsImmersion I J n (f ∘ e) ↔ IsImmersion I J n f := by
  let := e.pullbackChartedSpace (H := H)
  have := e.pullback_isManifold I n
  simpa only [coe_pullbackDiffeomorph] using
    TauCeti.isImmersion_comp_diffeomorph_iff (e.pullbackDiffeomorph I n) (f := f)

/-- For the atlas on `M'` pulled back along a homeomorphism `e : M' ≃ₜ M` from a `C^n` manifold
`M`, the map `f ∘ e` is a `C^n` smooth embedding if and only if `f : M → N` is one. -/
@[simp]
theorem isSmoothEmbedding_comp_pullbackChartedSpace_iff (e : M' ≃ₜ M) [IsManifold I n M] :
    letI := e.pullbackChartedSpace (H := H)
    IsSmoothEmbedding I J n (f ∘ e) ↔ IsSmoothEmbedding I J n f := by
  let := e.pullbackChartedSpace (H := H)
  have := e.pullback_isManifold I n
  simpa only [coe_pullbackDiffeomorph] using
    TauCeti.isSmoothEmbedding_comp_diffeomorph_iff (e.pullbackDiffeomorph I n) (f := f)

/-- For the atlas on `M'` pulled back along a homeomorphism `e : M' ≃ₜ M`, the differential of
`f ∘ e` at `x` has the same range as the differential of `f` at `e x`, for any map `f : M → N`. -/
theorem range_mfderiv_comp_pullbackChartedSpace (e : M' ≃ₜ M) (f : M → N) (x : M') :
    letI := e.pullbackChartedSpace (H := H)
    LinearMap.range (mfderiv I J (f ∘ e) x).toLinearMap =
      LinearMap.range (mfderiv I J f (e x)).toLinearMap := by
  let := e.pullbackChartedSpace (H := H)
  set Φ := e.pullbackDiffeomorph I 1
  have hΦ : ⇑Φ = e := coe_pullbackDiffeomorph I 1 e
  rw [← hΦ]
  by_cases hf : MDifferentiableAt I J f (Φ x)
  · rw [mfderiv_comp x hf (Φ.mdifferentiable one_ne_zero x), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top]
    rw [← Φ.mfderivToContinuousLinearEquiv_toLinearMap one_ne_zero, LinearEquiv.range]
  · have hfΦ : ¬MDifferentiableAt I J (f ∘ Φ) x := fun h ↦ hf <| by
      have := MDifferentiableAt.comp_of_eq (hg := h)
        (hf := Φ.symm.mdifferentiable one_ne_zero (Φ x)) (hy := Φ.symm_apply_apply x)
      have hid : f ∘ Φ ∘ Φ.symm = f := funext fun y ↦ congrArg f (Φ.apply_symm_apply y)
      rwa [Function.comp_assoc, hid] at this
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hfΦ,
      ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.range_zero,
      LinearMap.range_zero]

end Homeomorph

end
