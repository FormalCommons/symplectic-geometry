/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Families of vector fields on a vector space

Let `X : F → E → E` be a family of vector fields on a normed space `E`, seen as a manifold
modelled on itself, indexed by a normed space `F` (for a time-dependent field, `F = 𝕜`). Tau
Ceti's flow lemmas state the regularity of such a family as that of the lift
`(p, x) ↦ (x, X p x)` from `F × E`, in the model `𝓘(𝕜, F).prod 𝓘(𝕜, E)`, into the tangent bundle
of `E`. This file shows that this lift is `C^n` exactly when `Function.uncurry X : F × E → E` is
`C^n` (`contMDiff_tangentBundle_mk_prod_iff_contDiff_uncurry`). It is the parametric form of
Mathlib's `contMDiff_vectorSpace_iff_contDiff`.

## Main results

* `contMDiff_tangentBundle_mk_prod_iff_contDiff_uncurry`: the lift of a family of vector fields
  on `E` into the tangent bundle is `C^n` if and only if the family is jointly `C^n`.
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A family `X : F → E → E` of vector fields on a normed space `E`, indexed by a normed space
`F`, is `C^n` as the map `(p, x) ↦ (x, X p x)` from `F × E` into the tangent bundle of `E` if and
only if `Function.uncurry X : F × E → E` is `C^n`. -/
theorem contMDiff_tangentBundle_mk_prod_iff_contDiff_uncurry {X : F → E → E}
    {n : WithTop ℕ∞} :
    ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, E)) 𝓘(𝕜, E).tangent n
        (fun p : F × E ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(𝕜, E) E)) ↔
      ContDiff 𝕜 n (Function.uncurry X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(𝕜, E)).comp h
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'.contDiff
  · have h' : ContMDiff 𝓘(𝕜, F × E) 𝓘(𝕜, E) n (Function.uncurry X) := h.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact contMDiff_tangentBundle_mk_modelSpace contMDiff_snd h'

end
