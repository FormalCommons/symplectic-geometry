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
(`FunOnFinite.sum_linearMap_apply`), that on finitely supported functions it is
`Finsupp.mapDomain f` (`FunOnFinite.linearMap_coe`), and computes some of its values.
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

namespace FunOnFinite

variable {R M X Y : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite X] [Finite Y]

/-- The value of `FunOnFinite.linearMap R M f s` at `y` vanishes if `s` vanishes on the fibre of
`f` over `y`. -/
theorem linearMap_apply_eq_zero {f : X → Y} {s : X → M} {y : Y} (h : ∀ x, f x = y → s x = 0) :
    linearMap R M f s y = 0 := by
  classical
  have := Fintype.ofFinite X
  rw [linearMap_apply_apply]
  exact sum_eq_zero fun x hx ↦ h x (mem_filter.1 hx).2

/-- For an injective `f`, the value of `FunOnFinite.linearMap R M f s` at `f x` is `s x`. -/
theorem linearMap_apply_of_injective {f : X → Y} (hf : Function.Injective f) (s : X → M)
    (x : X) : linearMap R M f s (f x) = s x := by
  classical
  have := Fintype.ofFinite X
  rw [linearMap_apply_apply, sum_eq_single_of_mem x (by simp) fun x' hx' hne ↦
    absurd (hf (mem_filter.1 hx').2) hne]

/-- `FunOnFinite.linearMap R M f s` depends only on the values of `f` where `s` does not vanish. -/
theorem linearMap_congr_of_ne_zero {f f' : X → Y} {s : X → M}
    (h : ∀ x, s x ≠ 0 → f x = f' x) : linearMap R M f s = linearMap R M f' s := by
  classical
  have := Fintype.ofFinite X
  ext y
  simp only [linearMap_apply_apply, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : s x = 0
  · simp [hx]
  · rw [h x hx]

end FunOnFinite

end
