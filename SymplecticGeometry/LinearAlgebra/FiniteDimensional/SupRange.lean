/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two linear maps whose ranges span, in complementary dimensions

Let `f : A →ₗ[K] V` and `g : B →ₗ[K] V` be linear maps out of finite-dimensional spaces whose
ranges together span `V`, with `dim A + dim B = dim V`. Then each range has the dimension of its
source (`LinearMap.finrank_range_of_sup_range_eq_top`), both maps are injective
(`LinearMap.injective_of_sup_range_eq_top`), and the ranges meet only in `0`
(`LinearMap.disjoint_range_of_sup_range_eq_top`). By the dimension formula for a sum of subspaces,
the dimensions of the two ranges add up to at least `dim V`, while they are at most `dim A` and
`dim B`, so all these inequalities are equalities. No finiteness of `V` is assumed.
-/

public section

open Module

namespace LinearMap

variable {K A B V : Type*} [DivisionRing K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [AddCommGroup V] [Module K V] [FiniteDimensional K A] [FiniteDimensional K B]
  {f : A →ₗ[K] V} {g : B →ₗ[K] V}

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B = dim V`, then the
range of `f` has the dimension of `A`. -/
theorem finrank_range_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B = finrank K V) : finrank K (range f) = finrank K A := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  rw [h, finrank_top] at hs
  have := finrank_range_add_finrank_ker f
  have := finrank_range_add_finrank_ker g
  omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B = dim V`, then `f` is
injective; so is `g`, by symmetry. -/
theorem injective_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B = finrank K V) : Function.Injective f := by
  rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := finrank_range_add_finrank_ker f
  have := finrank_range_of_sup_range_eq_top h hd
  omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B = dim V`, then the
ranges meet only in `0`. -/
theorem disjoint_range_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B = finrank K V) : Disjoint (range f) (range g) := by
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  rw [h, finrank_top, finrank_range_of_sup_range_eq_top h hd,
    finrank_range_of_sup_range_eq_top (sup_comm (range f) _ ▸ h) (add_comm (finrank K A) _ ▸ hd)]
    at hs
  omega

end LinearMap

end
