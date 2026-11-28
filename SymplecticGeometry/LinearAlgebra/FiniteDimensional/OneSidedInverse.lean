/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# One-sided inverses between modules of the same finite rank

Let `M` be a finite free module over a stably finite semiring, and `N` a module linearly
equivalent to `M`. For linear maps `f : M → N` and `g : N → M`, `f ∘ g` is the identity if and
only if `g ∘ f` is (`LinearMap.comp_eq_id_comm_of_equiv`). In particular this holds when `M` and
`N` are finite free modules of the same rank, for instance finite-dimensional vector spaces of
the same dimension (`LinearMap.comp_eq_id_comm_of_finrank_eq`).

This extends Mathlib's `LinearMap.comp_eq_id_comm`, the case `N = M`, to which the proof reduces
by conjugating along the equivalence, in the way Mathlib derives
`Matrix.mul_eq_one_comm_of_equiv` from `Matrix.mul_eq_one_comm`. For modules of the same rank the
equivalence is `LinearEquiv.ofFinrankEq`.
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [Semiring R] [IsStablyFiniteRing R]
  [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N]

/-- If a finite free module `M` over a stably finite semiring is linearly equivalent to `N`, then
linear maps `f : M → N` and `g : N → M` satisfy `f ∘ g = id` if and only if `g ∘ f = id`. -/
theorem comp_eq_id_comm_of_equiv (e : M ≃ₗ[R] N) {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f ∘ₗ g = id ↔ g ∘ₗ f = id := by
  calc f ∘ₗ g = id ↔ (e.symm.toLinearMap ∘ₗ f) ∘ₗ (g ∘ₗ e.toLinearMap) = id := by
        constructor
        · intro h
          ext x
          simpa using congr(e.symm ($h (e x)))
        · intro h
          ext y
          simpa using congr(e ($h (e.symm y)))
    _ ↔ (g ∘ₗ e.toLinearMap) ∘ₗ (e.symm.toLinearMap ∘ₗ f) = id := comp_eq_id_comm R M
    _ ↔ g ∘ₗ f = id := by
        rw [comp_assoc, ← comp_assoc _ _ e.toLinearMap, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, id_comp]

/-- Between finite free modules `M`, `N` of the same rank over a stably finite semiring, linear
maps `f : M → N` and `g : N → M` satisfy `f ∘ g = id` if and only if `g ∘ f = id`. -/
theorem comp_eq_id_comm_of_finrank_eq [StrongRankCondition R] [Module.Free R N]
    [Module.Finite R N] (h : finrank R M = finrank R N) {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f ∘ₗ g = id ↔ g ∘ₗ f = id :=
  comp_eq_id_comm_of_equiv (LinearEquiv.ofFinrankEq M N h)

end LinearMap

end
