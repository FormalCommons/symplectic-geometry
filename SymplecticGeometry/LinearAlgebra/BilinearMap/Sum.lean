/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Semilinear maps of two arguments on finite linear combinations

A map `B : M →ₛₗ[ρ] N →ₛₗ[σ] P`, semilinear in each argument, evaluated on two finite linear
combinations `∑ k ∈ s, c k • φ k` and `∑ l ∈ t, d l • ψ l` is the double sum
`∑ k ∈ s, ∑ l ∈ t, ρ (c k) • σ (d l) • B (φ k) (ψ l)` (`LinearMap.apply_sum_smul_sum_smulₛₗ`).

This is the semilinear version of Tau Ceti's `LinearMap.apply_sum_smul_sum_smul`, whose proof it
adapts, and the expansion along arbitrary families of vectors that Mathlib's
`LinearMap.sum_repr_mul_repr_mulₛₗ` gives along a basis. It covers sesquilinear forms, such as
the Levi form, which are conjugate-linear in the first argument.
-/

public section

namespace LinearMap

variable {R R₂ S S₂ M N P ι κ : Type*} [Semiring R] [Semiring R₂] [Semiring S] [Semiring S₂]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module S N]
  [Module R₂ P] [Module S₂ P] [SMulCommClass S₂ R₂ P] {ρ : R →+* R₂} {σ : S →+* S₂}

/-- A map that is semilinear in each of its two arguments, evaluated on two finite linear
combinations, is the double sum of its values on the summands, with the coefficients
transported by the two ring homomorphisms. -/
theorem apply_sum_smul_sum_smulₛₗ (B : M →ₛₗ[ρ] N →ₛₗ[σ] P) (s : Finset ι) (t : Finset κ)
    (c : ι → R) (φ : ι → M) (d : κ → S) (ψ : κ → N) :
    B (∑ k ∈ s, c k • φ k) (∑ l ∈ t, d l • ψ l) =
      ∑ k ∈ s, ∑ l ∈ t, ρ (c k) • σ (d l) • B (φ k) (ψ l) := by
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end LinearMap
