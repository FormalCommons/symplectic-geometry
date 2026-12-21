/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Presentable.Preadditive

/-!
# The internal hom of modules: elements and filtered colimits

For a commutative ring `R` and a finitely presented `R`-module `L`, the internal hom functor
`ihom L = Hom_R(L, -)` of `ModuleCat R` preserves filtered colimits: the canonical map
`colim Hom(L, Mᵢ) → Hom(L, colim Mᵢ)` is bijective. This is the classical fact that finitely
presented modules are the compact objects of the category of modules.

The proof reduces to Tau Ceti: a finitely presented module is a finitely presentable object of
`ModuleCat R` (`ModuleCat.isFinitelyPresentable_iff_finitePresentation`), so its Hom functor into
abelian groups preserves filtered colimits
(`CategoryTheory.isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda`).
That functor is `ihom L` followed by the forgetful functor to abelian groups, which preserves and
reflects filtered colimits.

It also records how `ihom L` acts on elements, in the form that `rw` matches on terms of
`(ihom L).obj N` (`ModuleCat.ihom_map_hom_apply`); Mathlib's `ModuleCat.ihom_map_apply` types the
element as `ModuleCat.of R (L ⟶ N)`, so `rw` finds it there only when the element is given.

## Main declarations

* `ModuleCat.preservesFilteredColimits_ihom`: `ihom L` preserves filtered colimits for a finitely
  presented module `L`.
* `ModuleCat.ihom_map_hom_apply`: `(ihom L).map f` sends `g : L ⟶ N` to `l ↦ f (g l)`.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The internal hom functor `ihom M` maps `f : N ⟶ P` to postcomposition with `f`: the image of
`g : M ⟶ N` sends `x` to `f (g x)`. This is `ModuleCat.ihom_map_apply` applied to `x`, with `g`
an element of `(ihom M).obj N`. -/
theorem ihom_map_hom_apply {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : (ihom M).obj N) (x : M) :
    ((ihom M).map f g).hom x = f (g.hom x) :=
  (rfl)

/-- For a finitely presented module `L` over a commutative ring, the internal hom functor
`ihom L = Hom(L, -)` of `ModuleCat R` preserves filtered colimits. -/
instance preservesFilteredColimits_ihom (L : ModuleCat.{u} R) [Module.FinitePresentation R L] :
    PreservesFilteredColimits (ihom L) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (preadditiveCoyoneda.obj (op L)) :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda.{u}
      (X := L)).mp
        ((isFinitelyPresentable_iff_finitePresentation L).mpr inferInstance)
  -- On objects, `ihom L` followed by the forgetful functor is the abelian group `L ⟶ N`.
  have e : ihom L ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      preadditiveCoyoneda.obj (op L) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
  refine ⟨fun J _ _ ↦ ?_⟩
  have : PreservesColimitsOfShape J (ihom L ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    preservesColimitsOfShape_of_natIso e.symm
  have : ReflectsColimitsOfShape J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (ihom L) (forget₂ _ AddCommGrpCat)

end ModuleCat

end
