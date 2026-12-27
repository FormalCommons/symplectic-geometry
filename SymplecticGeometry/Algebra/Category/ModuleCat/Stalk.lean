/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.CategoryTheory.Presentable.Finite
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable

/-!
# Linear maps from a finitely presented module into a stalk

Let `F` be a presheaf of `R`-modules on a space `X` and `x` a point of `X`. The stalk of `F` at
`x` is the filtered colimit of the sections of `F` over the open neighbourhoods of `x`. A
finitely presented module is a finitely presentable object of the category of `R`-modules (Tau
Ceti's `ModuleCat.isFinitelyPresentable_iff_finitePresentation`), so every linear map from it to
that colimit factors through one of its terms. Thus a linear map `L : M ⟶ F_x` from a finitely
presented module `M` is, on some open neighbourhood `U` of `x` inside any given one, a linear map
`t : M ⟶ F(U)` followed by the germ at `x`
(`TopCat.Presheaf.exists_le_comp_germ_eq_of_finitePresentation`). For `M = R` this is Mathlib's
`TopCat.Presheaf.exists_le_germ_eq`: every element of the stalk is a germ. The last step, which
restricts to `U ⊓ V`, is that of `TopCat.Presheaf.exists_le_germ_eq`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

/-- A linear map `L : M ⟶ F_x` from a finitely presented module into the stalk of a presheaf of
modules is, on some open neighbourhood `U ≤ V` of `x`, a linear map `t : M ⟶ F(U)` followed by
the germ at `x`, for every open neighbourhood `V` of `x`. -/
theorem exists_le_comp_germ_eq_of_finitePresentation {X : TopCat.{u}} {R : Type u} [Ring R]
    (F : X.Presheaf (ModuleCat.{u} R)) {x : X} {M : ModuleCat.{u} R}
    [Module.FinitePresentation R M] (L : M ⟶ F.stalk x) {V : Opens X} (hxV : x ∈ V) :
    ∃ U ≤ V, ∃ (hxU : x ∈ U) (t : M ⟶ F.obj (op U)), t ≫ F.germ U x hxU = L := by
  have : IsFinitelyPresentable.{u} M :=
    (ModuleCat.isFinitelyPresentable_iff_finitePresentation M).2 inferInstance
  obtain ⟨⟨W, hxW⟩, t, ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F)) L
  -- `t` lands in the term of the diagram at `W`, which is `F(W)`, and the colimit injection at
  -- `W` is `F.germ W x hxW`, by the definition of `TopCat.Presheaf.germ`
  exact ⟨W ⊓ V, inf_le_right, ⟨hxW, hxV⟩, t ≫ F.map (homOfLE inf_le_left).op,
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (F.germ_res _ x _)).trans ht)⟩

end TopCat.Presheaf

end
