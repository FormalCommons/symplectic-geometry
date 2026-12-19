/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Pushing functions on finite types forward

Mathlib's `FunOnFinite.linearMap R M f : (X → M) →ₗ[R] (Y → M)`, for `f : X → Y`, sums the values
of a function over the fibres of `f`. This file adds that it keeps the sum of all values
(`FunOnFinite.sum_linearMap_apply`), and that on finitely supported functions it is
`Finsupp.mapDomain f` (`FunOnFinite.linearMap_coe`).
-/

public section

open Finset

/-- The linear map `(X → M) →ₗ[R] (Y → M)` induced by a map `X → Y` preserves the sum of all
values. -/
@[simp]
theorem FunOnFinite.sum_linearMap_apply {R M X Y : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype X] [Fintype Y] (f : X → Y) (s : X → M) :
    ∑ y, FunOnFinite.linearMap R M f s y = ∑ x, s x := by
  classical
  simp only [FunOnFinite.linearMap_apply_apply]
  exact sum_fiberwise univ f s

/-- On finitely supported functions, `FunOnFinite.linearMap R M f` is `Finsupp.mapDomain f`. -/
theorem FunOnFinite.linearMap_coe (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (x : X →₀ M) :
    FunOnFinite.linearMap R M f ⇑x = ⇑(Finsupp.mapDomain f x) := by
  ext y
  simp [FunOnFinite.linearMap]

end
