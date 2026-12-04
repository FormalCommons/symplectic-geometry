/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.LinearAlgebra.TotallyReal.Basic

/-!
# Injectivity of `J` on a half-dimensional maximal totally real subspace

Tau Ceti's `TauCeti.IsMaximalTotallyReal.two_mul_finrank_eq` shows that a maximal totally real
subspace `L` for `J`, with `J` injective on `L`, has half the dimension of the ambient space.
This file proves the converse direction: if `L` is maximal totally real and has half the
dimension, then `J` is injective on `L`. Indeed `L` and `J(L)` are complements, so `J(L)` has
the dimension of `L` too, and the kernel of `J` on `L` is trivial.

## Main results

* `TauCeti.IsMaximalTotallyReal.injective_domRestrict_of_two_mul_finrank_eq`: `J` is injective
  on a maximal totally real subspace of half the ambient dimension.
* `TauCeti.IsMaximalTotallyReal.injective_comp_of_two_mul_finrank_eq`: the same for the range
  of an injective map `A` from a space of half the ambient dimension: `J ∘ₗ A` is injective.

These give the injectivity hypotheses that Tau Ceti's dimension lemmas and its stability theorem
`TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn` ask for.
-/

public section

namespace TauCeti

open Module

namespace IsMaximalTotallyReal

variable {R E F : Type*} [DivisionRing R] [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] {J : E →ₗ[R] E}

/-- If `L` is maximal totally real for `J` and has half the dimension of the ambient space, then
`J` is injective on `L`. -/
theorem injective_domRestrict_of_two_mul_finrank_eq {L : Submodule R E}
    (hL : IsMaximalTotallyReal J L) (hdim : 2 * finrank R L = finrank R E) :
    Function.Injective (J.domRestrict L) := by
  have h := Submodule.finrank_add_eq_of_isCompl hL.isCompl
  rw [← LinearMap.range_domRestrict] at h
  have hr := (J.domRestrict L).finrank_range_add_finrank_ker
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- If the range of an injective map `A : F →ₗ[R] E` is maximal totally real for `J`, and `F` has
half the dimension of `E`, then `J ∘ₗ A` is injective. -/
theorem injective_comp_of_two_mul_finrank_eq {A : F →ₗ[R] E}
    (hL : IsMaximalTotallyReal J (LinearMap.range A)) (hA : Function.Injective A)
    (hdim : 2 * finrank R F = finrank R E) : Function.Injective (J ∘ₗ A) := by
  have hJ := hL.injective_domRestrict_of_two_mul_finrank_eq
    (by rwa [LinearMap.finrank_range_of_inj hA])
  intro x y h
  exact hA (Subtype.ext_iff.mp
    (hJ (a₁ := ⟨A x, A.mem_range_self x⟩) (a₂ := ⟨A y, A.mem_range_self y⟩) h))

end IsMaximalTotallyReal

end TauCeti

end
