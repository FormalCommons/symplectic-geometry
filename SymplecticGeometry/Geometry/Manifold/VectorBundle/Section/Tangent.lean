/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth vector fields as maps into the tangent bundle

A `C^n` section `X` of the tangent bundle of `M`, bundled as a term of
`Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯`, gives a `C^n` map `x ↦ ⟨x, X x⟩` from `M` to
`TangentBundle I M`. Lemmas about unbundled vector fields usually take this smoothness, for the
model `I.tangent`, as a hypothesis. `ContMDiffSection.contMDiff_tangentBundle` states it in that
form and is tagged `@[simp]`, so that `simp` discharges such hypotheses for bundled fields.

## Main results

* `ContMDiffSection.contMDiff_tangentBundle`: a bundled `C^n` vector field is `C^n` as a map into
  the tangent bundle.
-/

public section

open Bundle
open scoped Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : WithTop ℕ∞}

/-- A `C^n` vector field, bundled as a section of the tangent bundle, is `C^n` as the map
`x ↦ ⟨x, X x⟩` from `M` to `TangentBundle I M`. -/
@[simp]
theorem contMDiff_tangentBundle (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
  X.contMDiff

end ContMDiffSection

end
