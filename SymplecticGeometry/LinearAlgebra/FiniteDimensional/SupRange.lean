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
ranges together span `V`, with `dim A + dim B ≤ dim V`. Then each range has the dimension of its
source (`LinearMap.finrank_range_of_sup_range_eq_top`), both maps are injective
(`LinearMap.injective_of_sup_range_eq_top`), and the ranges meet only in `0`
(`LinearMap.disjoint_range_of_sup_range_eq_top`). By the dimension formula for a sum of subspaces,
the dimensions of the two ranges add up to at least `dim V`, while they are at most `dim A` and
`dim B`, so all these inequalities are equalities; in particular `dim A + dim B = dim V`, and
only the inequality needs to be assumed. No finiteness of `V` is assumed. The two
ranges are therefore complements of each other (`LinearMap.isCompl_range_of_sup_range_eq_top`),
and `f` followed by the quotient map is a linear equivalence of `A` with `V ⧸ range g`
(`LinearMap.equivQuotientRangeOfSupRangeEqTop`); its inverse followed by `f` differs from the
identity of `V` by a vector of the range of `g`
(`LinearMap.apply_equivQuotientRangeOfSupRangeEqTop_symm_mk_sub_mem`).

A subspace `P` with `range f ⊔ P = ⊤`, such as a complement of the range, is the case where `g`
is the inclusion of `P`: if `A` is finite-dimensional and `dim A + dim P ≤ dim V`, then `f` is
injective (`LinearMap.injective_of_codisjoint_range`). Here `P` need not be finite-dimensional:
when `V` is not, its `finrank` is `0`, so `A` is zero.
-/

public section

open Module

namespace LinearMap

variable {K A B V : Type*} [DivisionRing K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [AddCommGroup V] [Module K V] [FiniteDimensional K A] [FiniteDimensional K B]
  {f : A →ₗ[K] V} {g : B →ₗ[K] V}

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B ≤ dim V`, then the
range of `f` has the dimension of `A`. -/
theorem finrank_range_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : finrank K (range f) = finrank K A := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  rw [h, finrank_top] at hs
  have := finrank_range_add_finrank_ker f
  have := finrank_range_add_finrank_ker g
  omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B ≤ dim V`, then `f` is
injective; so is `g`, by symmetry. -/
theorem injective_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : Function.Injective f := by
  rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := finrank_range_add_finrank_ker f
  have := finrank_range_of_sup_range_eq_top h hd
  omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B ≤ dim V`, then the
ranges meet only in `0`. -/
theorem disjoint_range_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : Disjoint (range f) (range g) := by
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  rw [h, finrank_top, finrank_range_of_sup_range_eq_top h hd,
    finrank_range_of_sup_range_eq_top (sup_comm (range f) _ ▸ h)
      ((add_comm (finrank K B) _).trans_le hd)]
    at hs
  omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B ≤ dim V`, then they
are complements of each other. -/
theorem isCompl_range_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : IsCompl (range f) (range g) :=
  ⟨disjoint_range_of_sup_range_eq_top h hd, codisjoint_iff.mpr h⟩

/-- A linear map `f : A → V` out of a finite-dimensional space is injective if there is a
subspace `P` with `range f ⊔ P = ⊤` and `dim A + dim P ≤ dim V`. -/
theorem injective_of_codisjoint_range {P : Submodule K V} (h : Codisjoint (range f) P)
    (hd : finrank K A + finrank K P ≤ finrank K V) : Function.Injective f := by
  by_cases hV : FiniteDimensional K V
  · exact injective_of_sup_range_eq_top (g := P.subtype)
      (by rw [Submodule.range_subtype]; exact h.eq_top) hd
  · rw [finrank_of_not_finite hV] at hd
    rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := finrank_range_add_finrank_ker f
    omega

/-- If the ranges of `f : A → V` and `g : B → V` span `V` and `dim A + dim B ≤ dim V`, then `f`
followed by the quotient map onto `V ⧸ range g` is bijective. -/
theorem bijective_mkQ_comp_of_sup_range_eq_top (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : Function.Bijective ((range g).mkQ ∘ₗ f) := by
  refine ⟨?_, ?_⟩
  · rw [← ker_eq_bot, ker_comp, Submodule.ker_mkQ, eq_bot_iff]
    intro a ha
    have hf := (disjoint_range_of_sup_range_eq_top h hd).le_bot ⟨mem_range_self f a, ha⟩
    exact (injective_of_sup_range_eq_top h hd).eq_iff' (map_zero f) |>.mp hf
  · rw [← range_eq_top, range_comp, Submodule.map_mkQ_eq_top, sup_comm, h]

/-- The linear equivalence `A ≃ V ⧸ range g` induced by `f : A → V`, when the ranges of `f` and
`g : B → V` span `V` and `dim A + dim B ≤ dim V`. -/
noncomputable def equivQuotientRangeOfSupRangeEqTop (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) : A ≃ₗ[K] V ⧸ range g :=
  .ofBijective _ (bijective_mkQ_comp_of_sup_range_eq_top h hd)

@[simp]
theorem equivQuotientRangeOfSupRangeEqTop_apply (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) (a : A) :
    equivQuotientRangeOfSupRangeEqTop h hd a = Submodule.Quotient.mk (f a) :=
  (rfl)

/-- The inverse of `LinearMap.equivQuotientRangeOfSupRangeEqTop`, followed by `f`, differs from
the identity of `V` by a vector of the range of `g`. -/
theorem apply_equivQuotientRangeOfSupRangeEqTop_symm_mk_sub_mem (h : range f ⊔ range g = ⊤)
    (hd : finrank K A + finrank K B ≤ finrank K V) (v : V) :
    f ((equivQuotientRangeOfSupRangeEqTop h hd).symm (Submodule.Quotient.mk v)) - v ∈
      range g := by
  rw [← Submodule.Quotient.eq, ← equivQuotientRangeOfSupRangeEqTop_apply h hd,
    LinearEquiv.apply_symm_apply]

end LinearMap

end
