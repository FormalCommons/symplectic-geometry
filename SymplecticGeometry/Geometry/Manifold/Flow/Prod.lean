/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Prod
public import TauCeti.Geometry.Manifold.IsManifold.Prod

/-!
# Completeness of product fields over the model `𝓘(ℝ, E × F)`

For manifolds `M` and `N` modelled on normed spaces `E` and `F`, Tau Ceti's
`TauCeti.IsCompleteVectorField.prodVectorField` says that a product of complete vector fields is
complete over the product model `𝓘(ℝ, E).prod 𝓘(ℝ, F)`. In the product charts
`TauCeti.chartedSpaceProd`, `M × N` is also modelled on `𝓘(ℝ, E × F)`, a model equal to the
product model (`modelWithCornersSelf_prod`) but not definitionally.
`TauCeti.IsCompleteVectorField.prodVectorField_chartedSpaceProd` states completeness over
`𝓘(ℝ, E × F)`. The proof passes through a model `I₀` equal to the product model, which is then
substituted, as in Tau Ceti's `TauCeti.Manifold.contMDiff_prodVectorField_chartedSpaceProd`.

## Main declarations

* `TauCeti.IsCompleteVectorField.prodVectorField_chartedSpaceProd`: a product of complete vector
  fields is complete over the model `𝓘(ℝ, E × F)`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace F N] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}

attribute [local instance low] chartedSpaceProd

/-- **A product of complete vector fields is complete**, over the model `𝓘(ℝ, E × F)` in the
product charts with values in `E × F` (`TauCeti.chartedSpaceProd`). -/
theorem IsCompleteVectorField.prodVectorField_chartedSpaceProd (hX : IsCompleteVectorField X)
    (hY : IsCompleteVectorField Y) :
    IsCompleteVectorField (I := 𝓘(ℝ, E × F)) (Manifold.prodVectorField X Y) := by
  -- `𝓘(ℝ, E × F)` equals the product model but not definitionally, so the equality is used
  -- through a model `I₀`, which is then substituted.
  suffices ∀ I₀ : ModelWithCorners ℝ (E × F) (E × F), I₀ = 𝓘(ℝ, E).prod 𝓘(ℝ, F) →
      IsCompleteVectorField (I := I₀) (Manifold.prodVectorField X Y) from
    this _ modelWithCornersSelf_prod
  rintro I₀ rfl
  exact hX.prodVectorField hY

end TauCeti

end
