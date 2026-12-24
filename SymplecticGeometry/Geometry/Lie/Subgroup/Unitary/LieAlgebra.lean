/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# The derivative of a unitary representation

For a finite-dimensional real normed star algebra `R`, Tau Ceti identifies the Lie algebra of the
unitary group `unitary R` with the skew-adjoint elements of `R`, by the derivative at `1` of the
inclusion `unitary R → R` (`Unitary.lieAlgebraEquiv`, `Unitary.coe_lieAlgebraEquiv_apply`). This
file reads the derivative of a homomorphism `φ : G →* unitary R` through it: the derivative at `1`
of `g ↦ (φ g : R)` at `ξ` is the skew-adjoint element `Unitary.lieAlgebraEquiv R (dφ ξ)`, by the
chain rule. For `R = Matrix n n ℂ` with the `ℓ²` operator norm, Tau Ceti's
`TauCeti.coe_unitaryLieAlgebraEquiv_apply` turns this into a skew-Hermitian matrix.

## Main results

* `Unitary.mfderiv_coe_eq_lieAlgebraEquiv`: for a homomorphism `φ` into the unitary group,
  differentiable at `1`, the derivative at `1` of `g ↦ (φ g : R)` is `Unitary.lieAlgebraEquiv R`
  of the Lie algebra map of `φ`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Chapter 8.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace Unitary

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [StarRing R] [ContinuousStar R] [StarModule ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The derivative of a unitary representation.** For a homomorphism `φ : G →* unitary R` that
is differentiable at `1`, and `ξ` in the Lie algebra of `G`, the derivative at `1` of
`g ↦ (φ g : R)` at `ξ` is the skew-adjoint element `Unitary.lieAlgebraEquiv R (dφ ξ)`. -/
theorem mfderiv_coe_eq_lieAlgebraEquiv (φ : G →* unitary R)
    (hφ : MDifferentiableAt I (model R) φ 1) (ξ : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, R) (fun g ↦ (φ g : R)) 1 ξ =
      (lieAlgebraEquiv R (φ.groupLieAlgebraMap I (model R) ξ) : R) := by
  rw [coe_lieAlgebraEquiv_apply, MonoidHom.groupLieAlgebraMap_apply, tangentSpaceCastModel_apply]
  exact mfderiv_comp_apply_of_eq 1 ((contMDiff_val 1).mdifferentiableAt (by simp)) hφ
    (map_one φ) ξ

end Unitary
