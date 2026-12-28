/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Maps of quotient modules induced by linear maps, and an exact pair of submodules

A linear map `f : M → M₂` and submodules `p` of `M` and `q` of `M₂` induce a map
`M ⧸ p → M₂ ⧸ q` with `[v] ↦ [f v]` only when `f` sends `p` into `q`. This file shows that the
existence of any function `c : M ⧸ p → M₂ ⧸ q` with `c [v] = [f v]`, linear or not, already
forces `p ≤ q.comap f`. For a linear `c` this is Tau Ceti's `Submodule.le_comap_of_mkQ_apply_eq`.

It also gives the exact pair `C → A → V ⧸ B` of submodules `A`, `B`, `C` of `V` with
`A ⊓ B = C`, the second map onto when `A ⊔ B = ⊤`: the linear model of a transverse intersection
of two submanifolds, with `A` and `B` their tangent spaces.

## Main results

* `Submodule.le_comap_of_forall_mk_eq`: a function of quotients that lifts `f` forces
  `p ≤ q.comap f`;
* `Submodule.exact_inclusion_mkQ_comp_subtype`: if `A ⊓ B = C`, the inclusion of `C` in `A` and
  the quotient map `A → V ⧸ B` form an exact pair;
* `Submodule.surjective_mkQ_comp_subtype_of_sup_eq_top`: if `A ⊔ B = ⊤`, the quotient map
  `A → V ⧸ B` is onto.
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

variable {V : Type*} [AddCommGroup V] [Module R V] {A B C : Submodule R V}

/-- If `A ⊓ B = C`, then a vector of `A` maps to zero in `V ⧸ B` exactly when it lies in `C`: the
inclusion `C → A` and the quotient map `A → V ⧸ B` form an exact pair. -/
theorem exact_inclusion_mkQ_comp_subtype (hCA : C ≤ A) (hC : A ⊓ B = C) :
    Function.Exact (inclusion hCA) (B.mkQ ∘ₗ A.subtype) := by
  intro y
  rw [LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, subtype_apply]
  constructor
  · exact fun hy ↦ ⟨⟨y, hC ▸ mem_inf.2 ⟨y.property, hy⟩⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact (mem_inf.1 (hC.symm ▸ x.property : (x : V) ∈ A ⊓ B)).2

/-- If `A ⊔ B = ⊤`, every class of `V ⧸ B` has a representative in `A`: the quotient map
`A → V ⧸ B` is onto. -/
theorem surjective_mkQ_comp_subtype_of_sup_eq_top (hAB : A ⊔ B = ⊤) :
    Function.Surjective (B.mkQ ∘ₗ A.subtype) := by
  intro w
  induction w using Quotient.induction_on with
  | H v =>
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (hAB ▸ mem_top : v ∈ A ⊔ B)
    refine ⟨⟨a, ha⟩, (Quotient.eq B).2 ?_⟩
    simpa using B.neg_mem hb

end Exact

end Submodule

end
