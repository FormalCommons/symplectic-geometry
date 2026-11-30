/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic

/-!
# Covariant derivatives along maps that agree in the total space

Tau Ceti's `CovariantDerivative.alongMap` differentiates a section `V` of a bundle `B` along a
map `h : R → M`, that is, a family `V p : B (h p)`. Two such sections along maps `h` and `h'`
can describe the same map `R → TotalSpace F₀ B` although `h` and `h'` are not definitionally
equal, so that `V` and `V'` do not have the same type. This file shows that their derivatives
then agree too, as points of the total space.

## Main results

* `CovariantDerivative.totalSpaceMk_alongMap_congr`: if `p ↦ (h p, V p)` and `p ↦ (h' p, V' p)`
  are the same map into the total space, then so are `x ↦ (h x, D_v V)` and `x ↦ (h' x, D_v V')`
  for the derivatives along `h` and `h'` in each direction `v`.
-/

public section

open Bundle

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  (cov : CovariantDerivative I F₀ B)
  {ER HR R : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER] [TopologicalSpace HR]
  {K : ModelWithCorners 𝕜 ER HR} [TopologicalSpace R] [ChartedSpace HR R]

/-- **Covariant derivatives along maps that agree in the total space.** Let `V` be a section of
`B` along `h : R → M` and `V'` one along `h' : R → M` such that `(h p, V p) = (h' p, V' p)` in
the total space for every `p`. Then for every tangent vector `v` at `x`, the derivatives of `V`
along `h` and of `V'` along `h'` in the direction `v` are the same point of the total space. -/
theorem totalSpaceMk_alongMap_congr {h h' : R → M} {V : Π p, B (h p)} {V' : Π p, B (h' p)}
    (hV : ∀ p, TotalSpace.mk' F₀ (h p) (V p) = TotalSpace.mk' F₀ (h' p) (V' p)) (x : R)
    (v : TangentSpace K x) :
    TotalSpace.mk' F₀ (h x) (cov.alongMap K h V x v) =
      TotalSpace.mk' F₀ (h' x) (cov.alongMap K h' V' x v) := by
  obtain rfl : h = h' := funext fun p ↦ congrArg TotalSpace.proj (hV p)
  obtain rfl : V = V' := funext fun p ↦ eq_of_heq (TotalSpace.mk.inj (hV p)).2
  rfl

end CovariantDerivative

end
