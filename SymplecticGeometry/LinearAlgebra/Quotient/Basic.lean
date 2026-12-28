/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.LinearMap.DomRestrict

/-!
# Maps of quotient modules induced by linear maps, and an exact pair of submodules

A linear map `f : M → M₂` and submodules `p` of `M` and `q` of `M₂` induce a map
`M ⧸ p → M₂ ⧸ q` with `[v] ↦ [f v]` only when `f` sends `p` into `q`. This file shows that the
existence of any function `c : M ⧸ p → M₂ ⧸ q` with `c [v] = [f v]`, linear or not, already
forces `p ≤ q.comap f`. For a linear `c` this is Tau Ceti's `Submodule.le_comap_of_mkQ_apply_eq`.

It also gives, for submodules `C ≤ A` of `V` and a linear map `g : V → N` with
`A ⊓ ker g = C`, the exact pair `C → A → N` of the inclusion and the restriction of `g`: Tau
Ceti's `LinearMap.exact_inclusion_inf_ker_domRestrict`, with `C` in place of `A ⊓ ker g`. For the
quotient map by a submodule `B`, whose kernel is `B`, this is the exact pair `C → A → V ⧸ B` for
`A ⊓ B = C`: the linear model of a transverse intersection of two submanifolds, with `A` and `B`
their tangent spaces.

## Main results

* `Submodule.le_comap_of_forall_mk_eq`: a function of quotients that lifts `f` forces
  `p ≤ q.comap f`;
* `Submodule.exact_inclusion_comp_subtype`: if `A ⊓ ker g = C`, the inclusion of `C` in `A` and
  the restriction of `g` to `A` form an exact pair;
* `Submodule.exact_inclusion_mkQ_comp_subtype`: if `A ⊓ B = C`, the inclusion of `C` in `A` and
  the quotient map `A → V ⧸ B` form an exact pair.
-/

public section

namespace Submodule

variable {R R₂ M M₂ : Type*} [Ring R] [Ring R₂] [AddCommGroup M] [Module R M] [AddCommGroup M₂]
  [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  {p : Submodule R M} {q : Submodule R₂ M₂}

/-- If some function `c : M ⧸ p → M₂ ⧸ q`, not necessarily linear, satisfies `c [v] = [f v]` for
all `v`, then the (semi)linear map `f` sends `p` into `q`. -/
theorem le_comap_of_forall_mk_eq {f : M →ₛₗ[τ₁₂] M₂} {c : M ⧸ p → M₂ ⧸ q}
    (h : ∀ v, c (Quotient.mk v) = Quotient.mk (f v)) : p ≤ q.comap f := by
  intro v hv
  have := h v
  rw [(Quotient.mk_eq_zero p).2 hv, ← Quotient.mk_zero, h, map_zero] at this
  exact (Quotient.mk_eq_zero q).1 this.symm

section Exact

variable {V N : Type*} [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  {A B C : Submodule R V}

/-- If `A ⊓ ker g = C`, then a vector of `A` is killed by `g` exactly when it lies in `C`: the
inclusion `C → A` and the restriction of `g` to `A` form an exact pair. -/
theorem exact_inclusion_comp_subtype (g : V →ₗ[R] N) (hCA : C ≤ A)
    (hC : A ⊓ LinearMap.ker g = C) :
    Function.Exact (inclusion hCA) (g ∘ₗ A.subtype) := by
  subst hC
  have hd : g.domRestrict A = g ∘ₗ A.subtype := LinearMap.ext fun x ↦ by
    rw [LinearMap.domRestrict_apply, LinearMap.comp_apply, subtype_apply]
  rw [← hd]
  exact LinearMap.exact_inclusion_inf_ker_domRestrict A g

/-- If `A ⊓ B = C`, then a vector of `A` maps to zero in `V ⧸ B` exactly when it lies in `C`: the
inclusion `C → A` and the quotient map `A → V ⧸ B` form an exact pair. -/
theorem exact_inclusion_mkQ_comp_subtype (hCA : C ≤ A) (hC : A ⊓ B = C) :
    Function.Exact (inclusion hCA) (B.mkQ ∘ₗ A.subtype) :=
  exact_inclusion_comp_subtype B.mkQ hCA (by rwa [ker_mkQ])

end Exact

end Submodule

end
