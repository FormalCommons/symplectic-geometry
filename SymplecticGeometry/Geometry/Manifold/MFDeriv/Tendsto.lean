/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Limits of tangent vectors read in a chart

Let `M` be a manifold modelled on a normed space `E` over a complete field `𝕜`, `e` a chart of
its `C^1` maximal atlas, and `yᵢ → y₀` points of `e.source`. Tangent vectors at different points
are compared through their images under the differential of `e`. This file shows that the value
of a vector field at `yᵢ`, pulled back by linear isomorphisms `τᵢ : V ≃ P_i` from a fixed
finite-dimensional space `V` onto subspaces `P_i` of the tangent spaces, tends to its pullback at
`y₀`, when the field is continuous at `y₀` in the chart and the readings `de ∘ τᵢ` converge to
`de ∘ τ₀`. The reading at `y₀` is injective, since the differential of a chart is invertible
(Tau Ceti's `TauCeti.isInvertible_mfderiv_chart`), so the convergence follows from
`Filter.Tendsto.tendsto_of_clm_apply_of_injective`.

## Main results

* `Filter.Tendsto.tendsto_symm_apply_of_continuousAt_mvfderiv_chart`: the pullbacks `τᵢ⁻¹ X(yᵢ)`
  of a vector field `X` that is continuous at `y₀` in a chart tend to `τ₀⁻¹ X(y₀)`.
-/

public section

open Filter TauCeti
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Pullbacks of a vector field converge.** Let `yᵢ → y₀` along `l`, with `y₀` in the source
of a chart `e` of the `C^1` maximal atlas, and let `τ₀ : V ≃ P₀` and `τᵢ : V ≃ P i` be linear
isomorphisms from a finite-dimensional space onto subspaces of the tangent spaces at `y₀` and at
`yᵢ`, read in `e` through a map `F` continuous at `y₀`: `de_{y₀} ∘ τ₀ = F y₀`, and eventually
`de_{yᵢ} ∘ τᵢ = F yᵢ`. If a vector field `X`, read in `e`, is continuous at `y₀`, and is tangent
to `P₀` at `y₀` and to `P i` at `yᵢ`, then `τᵢ⁻¹ X(yᵢ)` tends to `τ₀⁻¹ X(y₀)`. -/
theorem Filter.Tendsto.tendsto_symm_apply_of_continuousAt_mvfderiv_chart {ι : Type*}
    {l : Filter ι} {y : ι → M} {y₀ : M} (hy : Tendsto y l (𝓝 y₀))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hy₀ : y₀ ∈ e.source) {P₀ : Submodule 𝕜 E} {P : ι → Submodule 𝕜 E} (τ₀ : V ≃ₗ[𝕜] P₀)
    (τ : ∀ i, V ≃ₗ[𝕜] P i) {F : M → (V →L[𝕜] E)} (hF : ContinuousAt F y₀)
    (hFτ₀ : ∀ v, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y₀ (τ₀ v : E) = F y₀ v)
    (hFτ : ∀ᶠ i in l, ∀ v, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (y i) (τ i v : E) = F (y i) v)
    {X : (x : M) → TangentSpace 𝓘(𝕜, E) x}
    (hX : ContinuousAt (fun x ↦ mvfderiv 𝓘(𝕜, E) e x (X x)) y₀) (hX₀ : X y₀ ∈ P₀)
    (hXi : ∀ i, X (y i) ∈ P i) :
    Tendsto (fun i ↦ (τ i).symm ⟨X (y i), hXi i⟩) l (𝓝 (τ₀.symm ⟨X y₀, hX₀⟩)) := by
  have hinj : Function.Injective (F y₀) := by
    intro a b hab
    rw [← hFτ₀, ← hFτ₀] at hab
    exact τ₀.injective (Subtype.ext ((isInvertible_mfderiv_chart he hy₀).injective hab))
  refine (hF.tendsto.comp hy).tendsto_of_clm_apply_of_injective hinj ?_
  rw [← hFτ₀, LinearEquiv.apply_symm_apply, ← mvfderiv_eq_mfderiv_apply]
  refine (hX.tendsto.comp hy).congr' (hFτ.mono fun i hi ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← hi, LinearEquiv.apply_symm_apply, mvfderiv_eq_mfderiv_apply]

end
