/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import SymplecticGeometry.LinearAlgebra.Prod

/-!
# Products of continuous linear maps: one column added, and projections of `single`

## Injectivity of a continuous linear map with one column added

Over a topological division ring `K`, a continuous linear map `A : V →L[K] W` and a vector
`z : W` give the continuous linear map `A.coprod (toSpanSingleton K z) : V × K →L[K] W`,
`(v, t) ↦ A v + t • z`. It is injective exactly when `A` is injective and `z` is not in the
range of `A` (`ContinuousLinearMap.injective_coprod_toSpanSingleton_iff`); this is
`LinearMap.injective_coprod_toSpanSingleton_iff` for the underlying linear maps.

## Projections of `single`

For a family `φ` of topological modules, the projection `proj i` onto the factor `i`, composed
with the inclusion `single R φ j` of the factor `j`, is the identity of `φ i` when `j = i`
(`ContinuousLinearMap.proj_comp_single_same`) and `0` otherwise
(`ContinuousLinearMap.proj_comp_single_ne`). These are `LinearMap.proj_comp_single_same` and
`LinearMap.proj_comp_single_ne` for continuous linear maps, with the same proofs.

## Composition with the second projection

A continuous linear map `g : M₂ →L[R] M₃`, composed with the second projection
`snd R M₁ M₂ : M₁ × M₂ →L[R] M₂`, is `0` exactly when `g` is `0`
(`ContinuousLinearMap.comp_snd_eq_zero_iff`), so it is nonzero when `g` is
(`ContinuousLinearMap.comp_snd_ne_zero`).
-/

public section

open Function

/-- Over a topological division ring, the continuous linear map `(v, t) ↦ A v + t • z` is
injective exactly when `A` is injective and `z` is not in the range of `A`. -/
theorem ContinuousLinearMap.injective_coprod_toSpanSingleton_iff {K V W : Type*}
    [DivisionRing K] [TopologicalSpace K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul K W]
    (A : V →L[K] W) (z : W) :
    Injective (A.coprod (ContinuousLinearMap.toSpanSingleton K z)) ↔
      Injective A ∧ z ∉ A.range :=
  LinearMap.injective_coprod_toSpanSingleton_iff (A : V →ₗ[K] W) z

namespace ContinuousLinearMap

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (φ : ι → Type*)
  [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]

/-- The projection onto a factor of a product, composed with the inclusion of that same factor,
is the identity of the factor. -/
@[simp]
theorem proj_comp_single_same (i : ι) : (proj i).comp (single R φ i) = .id R (φ i) :=
  ext <| Pi.single_eq_same i

/-- The projection onto a factor `i` of a product, composed with the inclusion of a factor
`j ≠ i`, is `0`. -/
@[simp]
theorem proj_comp_single_ne (i j : ι) (h : i ≠ j) : (proj i).comp (single R φ j) = 0 :=
  ext <| Pi.single_eq_of_ne h

/-- A continuous linear map composed with the second projection of a product is `0` exactly when
the map is `0`. -/
@[simp]
theorem comp_snd_eq_zero_iff {R M₁ M₂ M₃ : Type*} [Semiring R] [TopologicalSpace M₁]
    [AddCommMonoid M₁] [Module R M₁] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
    [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃] {g : M₂ →L[R] M₃} :
    g ∘L snd R M₁ M₂ = 0 ↔ g = 0 :=
  ⟨fun h ↦ ext fun x ↦ by simpa using congr($h (0, x)), fun h ↦ by rw [h, zero_comp]⟩

/-- A nonzero continuous linear map, composed with the second projection of a product
`M₁ × M₂`, is nonzero. The first factor `M₁` is explicit, since nothing else determines it. -/
theorem comp_snd_ne_zero {R M₂ M₃ : Type*} (M₁ : Type*) [Semiring R] [TopologicalSpace M₁]
    [AddCommMonoid M₁] [Module R M₁] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
    [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃] {g : M₂ →L[R] M₃} (hg : g ≠ 0) :
    g ∘L snd R M₁ M₂ ≠ 0 :=
  comp_snd_eq_zero_iff.not.2 hg

end ContinuousLinearMap

end
