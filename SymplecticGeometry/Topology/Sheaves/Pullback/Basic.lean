/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import SymplecticGeometry.Topology.Sheaves.Pushforward
import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# Instances for the pullback of sheaves on topological spaces

Mathlib's sheaf pullback `TopCat.Sheaf.pullback A f` along a continuous map `f : X ⟶ Y` is left
adjoint to the pushforward `TopCat.Sheaf.pushforward A f`
(`TopCat.Sheaf.pullbackPushforwardAdjunction`), and Mathlib registers this as an instance for
`X Y : TopCat`. The key of that instance records the carrier of a space as the projection `↑X`.
For a space written `TopCat.of Z`, such as the domain and codomain of
`TopCat.ofHom (ContinuousMap.subtypeVal s)`, the carrier reduces to `Z`, so instance search does
not try it, and then does not see, for instance, that the pullback preserves zero morphisms.

This file states the instance again with the spaces written `TopCat.of X` and `TopCat.of Y`,
which unify with every space, as is done for `TopCat.Sheaf.isEquivalence_pushforward_of_isIso`
and `TopCat.Sheaf.isRightAdjoint_pushforward`: `TopCat.Sheaf.isLeftAdjoint_pullback`. It also
shows that the pullback is additive when the category of values is preadditive
(`TopCat.Sheaf.additive_pullback`), by Mathlib's `CategoryTheory.Adjunction.left_adjoint_additive`
applied to the additive pushforward `TopCat.Sheaf.additive_pushforward`.

Finally, Tau Ceti's `TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom` writes the unit
`F ⟶ f_* f^* F` as the presheaf unit followed by sheafification and the inverse of Mathlib's
`TopCat.Sheaf.pullbackIso`. Following the unit by the pushforward of `pullbackIso` cancels that
inverse
(`TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_comp_map_pullbackIso_hom_app_hom`).
-/

public section

open CategoryTheory Limits TopologicalSpace

universe w

namespace TopCat.Sheaf

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pullback of sheaves along a continuous map is a left adjoint. This is Mathlib's instance
for `TopCat.Sheaf.pullback`, stated for spaces written `TopCat.of X` and `TopCat.of Y` so that
instance search finds it for every space. -/
instance isLeftAdjoint_pullback (f : TopCat.of X ⟶ TopCat.of Y) : (pullback A f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction A f).isLeftAdjoint

/-- The pullback of sheaves along a continuous map is additive when the category of values is
preadditive, since it is left adjoint to the pushforward, which is additive. -/
instance additive_pullback [Preadditive A] (f : TopCat.of X ⟶ TopCat.of Y) :
    (pullback A f).Additive :=
  (pullbackPushforwardAdjunction A f).left_adjoint_additive


/-- The unit `F ⟶ f_* f^* F` of the adjunction between the sheaf pullback and the pushforward,
followed by the pushforward of Mathlib's identification `TopCat.Sheaf.pullbackIso` of `f^* F` with
the sheafified presheaf pullback, is, as a morphism of presheaves, the unit of the presheaf
pullback followed by the pushforward of the sheafification map. -/
theorem pullbackPushforwardAdjunction_unit_app_comp_map_pullbackIso_hom_app_hom
    {X Y : TopCat.{w}} (f : X ⟶ Y) (F : Y.Sheaf A) :
    ((pullbackPushforwardAdjunction A f).unit.app F ≫
        (pushforward A f).map ((pullbackIso A f).hom.app F)).hom =
      (Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf ≫
        (Presheaf.pushforward A f).map (toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback A f).obj F.presheaf)) := by
  have hc : (Presheaf.pushforward A f).map ((pullbackIso A f).inv.app F).hom ≫
      (Presheaf.pushforward A f).map ((pullbackIso A f).hom.app F).hom = 𝟙 _ := by
    rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  rw [ObjectProperty.FullSubcategory.comp_hom, pullbackPushforwardAdjunction_unit_app_hom,
    pushforward_map]
  -- `rw [Category.assoc]` does not apply: the middle objects of the composites in
  -- `pullbackPushforwardAdjunction_unit_app_hom` agree only after unfolding
  refine ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans ?_
  exact congrArg _ ((congrArg _ hc).trans (Category.comp_id _))
end TopCat.Sheaf

end
