/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Basic facts about diffeomorphisms

Facts about Mathlib's diffeomorphisms `M ≃ₘ^n⟮I, I'⟯ M'` that Mathlib does not state:
`Diffeomorph.symm` is a bijection, a diffeomorphism composed with its inverse in either order is
the identity, a diffeomorphism of models that reads as a linear equivalence `e` in coordinates
lets `e.symm` map the range of one model into that of the other, and two empty manifolds are
diffeomorphic even when their models differ.

Two empty manifolds are diffeomorphic, whatever their models: the empty map is smooth in both
directions. Mathlib's `Diffeomorph.empty` gives this only when both manifolds have the same model
with corners; this file allows two models. The empty open set `⊥ : Opens M` of a manifold is
such an empty manifold, by Tau Ceti's instance `TopologicalSpace.Opens.isEmpty_bot`.

## Main results

* `Diffeomorph.symm_bijective`: `Diffeomorph.symm` is a bijection, by Tau Ceti's
  `Diffeomorph.symm_symm`.
* `Diffeomorph.self_comp_symm`, `Diffeomorph.symm_comp_self`: `⇑Φ ∘ ⇑Φ.symm = id` and
  `⇑Φ.symm ∘ ⇑Φ = id`.
* `Diffeomorph.mapsTo_range_continuousLinearEquiv_symm`: when a diffeomorphism of models
  `H ≃ₘ^n⟮I, I'⟯ H'` reads as `e : E ≃L[𝕜] E'` in coordinates, `e.symm` maps `range I'` into
  `range I`.

## Main definitions

* `Diffeomorph.ofIsEmpty`: the diffeomorphism `M ≃ₘ^n⟮I, I'⟯ M'` between empty manifolds, modelled
  on `I` and `I'`.

## Implementation notes

`Diffeomorph.symm_bijective`, `Diffeomorph.self_comp_symm` and `Diffeomorph.symm_comp_self` are
Mathlib's `Equiv.symm_bijective`, `Equiv.self_comp_symm` and `Equiv.symm_comp_self`, for
diffeomorphisms.

The definition `Diffeomorph.ofIsEmpty` is Mathlib's `Diffeomorph.empty`, with the model of the
target freed from that of the source. All of this file belongs upstream, `Diffeomorph.ofIsEmpty`
as a generalization of `Diffeomorph.empty`.
-/

public section

open scoped Manifold

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  {n : WithTop ℕ∞}

/-- Inversion is a bijection from the diffeomorphisms `M → M'` to the diffeomorphisms
`M' → M`. -/
theorem symm_bijective :
    Function.Bijective (Diffeomorph.symm : (M ≃ₘ^n⟮I, I'⟯ M') → M' ≃ₘ^n⟮I', I⟯ M) :=
  Function.bijective_iff_has_inverse.2 ⟨_, symm_symm, symm_symm⟩

/-- A diffeomorphism composed with its inverse is the identity of its target. -/
@[simp]
theorem self_comp_symm (Φ : M ≃ₘ^n⟮I, I'⟯ M') : ⇑Φ ∘ ⇑Φ.symm = id :=
  funext Φ.apply_symm_apply

/-- The inverse of a diffeomorphism composed with it is the identity of its source. -/
@[simp]
theorem symm_comp_self (Φ : M ≃ₘ^n⟮I, I'⟯ M') : ⇑Φ.symm ∘ ⇑Φ = id :=
  funext Φ.symm_apply_apply

/-- When a diffeomorphism of models `Φ` reads as `e` in coordinates, `e.symm` maps the range of
`I'` into that of `I`: a point `I' z` of the former is `e (I (Φ.symm z))`. -/
theorem mapsTo_range_continuousLinearEquiv_symm {Φ : H ≃ₘ^n⟮I, I'⟯ H'} {e : E ≃L[𝕜] E'}
    (hΦ : ∀ y, I' (Φ y) = e (I y)) : Set.MapsTo e.symm (Set.range I') (Set.range I) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨Φ.symm z, ?_⟩
  rw [← e.symm_apply_apply (I (Φ.symm z)), ← hΦ, Φ.apply_symm_apply]

variable [IsEmpty M] [IsEmpty M']

/-- The diffeomorphism between two empty manifolds, modelled on possibly different models with
corners `I` and `I'`. -/
def ofIsEmpty : M ≃ₘ^n⟮I, I'⟯ M' where
  __ := Equiv.equivOfIsEmpty M M'
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

@[simp]
theorem ofIsEmpty_toEquiv :
    (ofIsEmpty : M ≃ₘ^n⟮I, I'⟯ M').toEquiv = Equiv.equivOfIsEmpty M M' :=
  (rfl)

/-- There is exactly one diffeomorphism between two empty manifolds. -/
instance : Unique (M ≃ₘ^n⟮I, I'⟯ M') where
  default := ofIsEmpty
  uniq _ := ext fun x ↦ isEmptyElim x

end Diffeomorph

end
