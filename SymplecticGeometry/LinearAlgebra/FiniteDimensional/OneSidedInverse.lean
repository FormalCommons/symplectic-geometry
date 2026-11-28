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

Let `M` and `N` be finite free modules of the same rank over a stably finite semiring, for
instance finite-dimensional vector spaces of the same dimension. For linear maps `f : M → N` and
`g : N → M`, `f ∘ g` is the identity if and only if `g ∘ f` is
(`LinearMap.comp_eq_id_comm_of_finrank_eq`).

This extends Mathlib's `LinearMap.comp_eq_id_comm`, the case `N = M`, to which the proof reduces
along a linear equivalence `M ≃ N` given by the equality of ranks (`LinearEquiv.ofFinrankEq`).
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [Semiring R] [StrongRankCondition R] [IsStablyFiniteRing R]
  [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- One direction of `comp_eq_id_comm_of_finrank_eq`: conjugate `g ∘ f = id` by a linear
equivalence `M ≃ N` and apply `LinearMap.comp_eq_id_comm` on `N`. -/
private theorem comp_eq_id_of_comp_eq_id_of_finrank_eq (h : finrank R M = finrank R N)
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} (hgf : g ∘ₗ f = id) : f ∘ₗ g = id := by
  let e := LinearEquiv.ofFinrankEq M N h
  have : (e.toLinearMap ∘ₗ g) ∘ₗ (f ∘ₗ e.symm.toLinearMap) = id := by
    ext x
    simpa using congr(e ($hgf (e.symm x)))
  ext x
  simpa using congr($((comp_eq_id_comm R N).1 this) x)

/-- Between finite free modules `M`, `N` of the same rank over a stably finite semiring, linear
maps `f : M → N` and `g : N → M` satisfy `f ∘ g = id` if and only if `g ∘ f = id`. -/
theorem comp_eq_id_comm_of_finrank_eq (h : finrank R M = finrank R N) {f : M →ₗ[R] N}
    {g : N →ₗ[R] M} : f ∘ₗ g = id ↔ g ∘ₗ f = id :=
  ⟨comp_eq_id_of_comp_eq_id_of_finrank_eq h.symm, comp_eq_id_of_comp_eq_id_of_finrank_eq h⟩

end LinearMap

end
