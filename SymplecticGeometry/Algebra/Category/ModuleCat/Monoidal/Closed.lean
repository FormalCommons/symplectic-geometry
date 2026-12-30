/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Presentable.Preadditive

/-!
# The internal hom of modules: filtered colimits and invertible modules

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

For an invertible module `L` (`Module.Invertible R L`), currying turns an isomorphism
`L ⊗ M ≅ N` into one `M ≅ Hom_R(L, N)`: a bijective morphism `f : L ⊗ M ⟶ N` has an invertible
curried morphism `MonoidalClosed.curry f : M ⟶ (ihom L).obj N`. On elements, `curry f` is the
inverse of `Module.Invertible.linearMapEquivOfEquivTensor` for the linear equivalence that `f`
gives.

How `ihom L` acts on elements is in `SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom`,
which needs none of this.

## Main declarations

* `ModuleCat.preservesFilteredColimits_ihom`: `ihom L` preserves filtered colimits for a finitely
  presented module `L`.
* `ModuleCat.isIso_curry_of_bijective`: for an invertible module `L`, a bijective morphism
  `L ⊗ M ⟶ N` has an invertible curried morphism `M ⟶ (ihom L).obj N`.
-/

public section

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace ModuleCat

variable {R : Type u} [CommRing R]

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

/-- For an invertible module `L`, currying a bijective morphism `f : L ⊗ M ⟶ N` gives an
isomorphism `curry f : M ⟶ (ihom L).obj N`, which sends `m` to the linear map `l ↦ f (l ⊗ m)`. -/
theorem isIso_curry_of_bijective {L M N : ModuleCat.{u} R} [Module.Invertible R L]
    (f : L ⊗ M ⟶ N) (hf : Function.Bijective f.hom) : IsIso (MonoidalClosed.curry f) := by
  let g := LinearEquiv.ofBijective _ hf
  have hv (m : M) (l : L) : ((MonoidalClosed.curry f).hom m).hom l =
      (Module.Invertible.linearMapEquivOfEquivTensor g.symm).symm m l := by
    rw [monoidalClosed_curry, Module.Invertible.linearMapEquivOfEquivTensor_symm_apply,
      LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
  have he : ⇑(MonoidalClosed.curry f).hom = (homLinearEquiv (S := R)).symm ∘
      (Module.Invertible.linearMapEquivOfEquivTensor g.symm).symm := by
    funext m
    -- The value of `ModuleCat.homLinearEquiv.symm` at a linear map is that map.
    exact hom_ext (LinearMap.ext (hv m))
  rw [ConcreteCategory.isIso_iff_bijective, he]
  exact (homLinearEquiv (S := R)).symm.bijective.comp (LinearEquiv.bijective _)

end ModuleCat

end
