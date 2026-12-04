/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Total reality read in trivializations

Reading a fibre map `A` and an endomorphism `K` of its target fibre in trivializations of vector
bundles does not change whether the image of `A` is totally real for `K`:
`TauCeti.isTotallyReal_inCoordinates_iff`. The proof is that of Tau Ceti's
`TauCeti.isMaximalTotallyReal_inCoordinates_iff`, with `LinearEquiv.isTotallyReal_map_iff` in
place of `LinearEquiv.isMaximalTotallyReal_map_iff`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 5.
-/

public section

open Bundle
open ContinuousLinearMap (inCoordinates)

namespace TauCeti

variable {B₁ B₂ F₁ F₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ : B₁ → Type*} [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [∀ b, TopologicalSpace (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁]
  {E₂ : B₂ → Type*} [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

/-- Reading a fibre map `A` and an endomorphism `K` of its target fibre in trivializations whose
base sets contain the fibres does not change total reality of the image of `A` for `K`. -/
theorem isTotallyReal_inCoordinates_iff {x₀ x : B₁} {y₀ y : B₂}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (A : E₁ x →L[ℝ] E₂ y) (K : E₂ y →L[ℝ] E₂ y) :
    IsTotallyReal (inCoordinates F₂ E₂ F₂ E₂ y₀ y y₀ y K).toLinearMap
        (LinearMap.range (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y A).toLinearMap) ↔
      IsTotallyReal K.toLinearMap (LinearMap.range A.toLinearMap) := by
  set e := (trivializationAt F₂ E₂ y₀).continuousLinearEquivAt ℝ y hy
  have hK : inCoordinates F₂ E₂ F₂ E₂ y₀ y y₀ y K =
      (e : E₂ y →L[ℝ] F₂).comp (K.comp (e.symm : F₂ →L[ℝ] E₂ y)) :=
    ContinuousLinearMap.inCoordinates_eq hy hy
  rw [ContinuousLinearMap.range_inCoordinates hx hy]
  refine e.toLinearEquiv.isTotallyReal_map_iff ?_
  ext v
  rw [hK]
  simp

end TauCeti

end
