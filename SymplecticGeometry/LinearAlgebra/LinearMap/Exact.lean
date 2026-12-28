/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.LinearMap.DomRestrict

/-!
# The restriction of a linear map to a submodule, as the second map of an exact pair

For submodules `C ≤ A` of `M` and a semilinear map `g : M → N` with `A ⊓ ker g = C`, the
inclusion `C → A` followed by `g ∘ A.subtype` is exact
(`LinearMap.exact_inclusion_comp_subtype`). This is Tau Ceti's
`LinearMap.exact_inclusion_inf_ker_domRestrict`, stated for any submodule `C` equal to
`A ⊓ ker g` rather than for `A ⊓ ker g` itself, which saves rewriting along the inclusion at each
use.

If the first map of an exact pair has a trivial source, the second map is injective
(`LinearMap.injective_of_exact_of_subsingleton`), since its kernel is the range of the first map.
-/

public section

namespace LinearMap

variable {R R₂ M N : Type*} [Semiring R] [Semiring R₂] {τ : R →+* R₂}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R₂ N]

/-- If `A ⊓ ker g = C`, then a vector of `A` is killed by `g` exactly when it lies in `C`: the
inclusion `C → A` and the restriction of `g` to `A` form an exact pair. -/
theorem exact_inclusion_comp_subtype {A C : Submodule R M} (g : M →ₛₗ[τ] N) (hCA : C ≤ A)
    (hC : A ⊓ ker g = C) :
    Function.Exact (Submodule.inclusion hCA) (g ∘ₛₗ A.subtype) := by
  subst hC
  exact exact_inclusion_inf_ker_domRestrict A g

/-- If `f : M → N` and `g : N → P` form an exact pair and `M` is trivial, then `g` is
injective. -/
theorem injective_of_exact_of_subsingleton {R M N P : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] [Subsingleton M]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g) : Function.Injective g :=
  (injective_iff_eq_zero_of_exact h).2 (Subsingleton.elim _ _)

end LinearMap

end
