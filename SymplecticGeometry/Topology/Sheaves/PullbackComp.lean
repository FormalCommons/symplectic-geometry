/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The unit of the sheaf pullback along a composite map

For continuous maps `f : X ⟶ Y` and `g : Y ⟶ Z`, the sheaf pullbacks `TopCat.Sheaf.pullback`
compose: `g^* ⋙ f^* ≅ (f ≫ g)^*`. This is Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'` for the isomorphism
`(TopologicalSpace.Opens.mapComp f g).symm : Opens.map g ⋙ Opens.map f ≅ Opens.map (f ≫ g)`
of preimage functors, and this file uses it as it is.

The file says how the unit of the adjunction `(f ≫ g)^* ⊣ (f ≫ g)_*` factors through this
isomorphism: at a sheaf `F` on `Z`, it is the unit for `g`, followed by `g_*` of the unit for `f`
at `g^* F` and of that isomorphism at `F`, read through `TopCat.Sheaf.pushforwardComp`. The proof
adapts Tau Ceti's `CategoryTheory.Functor.sheafAdjunctionContinuous_comp_unit_app`, which proves
the same for `sheafPullbackComp` and the composite functor `Opens.map g ⋙ Opens.map f`, from
Mathlib's `CategoryTheory.unit_conjugateEquiv`. On sections over an open set `U` of `Z`, written
with `TopCat.Sheaf.pullbackPushforwardUnit`, the unit for `f ≫ g` followed by the restriction
along `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` is the unit for `g` over `U`, then the unit for `f` over
`g⁻¹ U`, then the isomorphism over `f⁻¹ (g⁻¹ U)`.

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardAdjunction_comp_unit_app`: the unit of the adjunction for
  `f ≫ g` through the units for `g` and `f`, the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` and
  `TopCat.Sheaf.pushforwardComp`.
* `TopCat.Sheaf.pullbackPushforwardUnit_comp_app`: the same on sections over an open set `U`
  of `Z`, and `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_apply`: what it does to a section.
* `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_sheafPullbackComp'_inv`: on sections, the
  unit for `f ≫ g` followed by the inverse isomorphism `(f ≫ g)^* F ≅ f^* g^* F` is the unit for
  `g` followed by the unit for `f`.
-/

public section

universe v u

open CategoryTheory TopologicalSpace Opposite Limits

namespace TopCat.Sheaf

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y Z : TopCat.{v}}

/-- The unit of the adjunction `(f ≫ g)^* ⊣ (f ≫ g)_*` at a sheaf `F` on `Z` is the unit for `g`
at `F`, followed by `g_*` of the unit for `f` at `g^* F` and of `f_*` of the isomorphism
`f^* g^* F ≅ (f ≫ g)^* F` of `CategoryTheory.Functor.sheafPullbackComp'`, and by the
identification `g_* f_* ≅ (f ≫ g)_*` of `TopCat.Sheaf.pushforwardComp`. -/
theorem pullbackPushforwardAdjunction_comp_unit_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf A) :
    (pullbackPushforwardAdjunction A (f ≫ g)).unit.app F =
      (pullbackPushforwardAdjunction A g).unit.app F ≫
        (pushforward A g).map ((pullbackPushforwardAdjunction A f).unit.app _ ≫
          (pushforward A f).map ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A
            (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)
            (Opens.grothendieckTopology X)).hom.app F)) ≫
        (pushforwardComp A f g).inv.app _ := by
  -- Tau Ceti's lemmas on `sheafPullbackComp'` are stated for the adjunctions
  -- `sheafAdjunctionContinuous`, of which `pullbackPushforwardAdjunction` is the instance
  unfold pullbackPushforwardAdjunction
  rw [pushforwardComp_def, Iso.symm_inv]
  have h := unit_conjugateEquiv (((Opens.map g).sheafAdjunctionContinuous A _ _).comp
    ((Opens.map f).sheafAdjunctionContinuous A _ _))
    ((Opens.map (f ≫ g)).sheafAdjunctionContinuous A _ _)
    (Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).inv F
  rw [Functor.conjugateEquiv_sheafPullbackComp'_inv, Adjunction.comp_unit_app] at h
  have h2 := congrArg (· ≫ ((Opens.map (f ≫ g)).sheafPushforwardContinuous A _ _).map
    ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).hom.app F)) h
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id] at h2
  -- `h2` ends in the identity of `(f ≫ g)_* (f ≫ g)^* F`, written through `sheafPullback`
  refine (Category.comp_id _).symm.trans (h2.symm.trans ?_)
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·)
    ((Functor.sheafPushforwardContinuousComp' _ A _ _ _).hom.naturality _).symm

/-- On sections over an open set `U` of `Z`, the unit `F ⟶ (f ≫ g)_* (f ≫ g)^* F`, followed by the
restriction along `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)`, is the unit for `g` over `U`, followed by the unit
for `f` at `g^* F` over `g⁻¹ U` and by the isomorphism `f^* g^* F ≅ (f ≫ g)^* F` of
`CategoryTheory.Functor.sheafPullbackComp'` over `f⁻¹ (g⁻¹ U)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf A) (U : Opens Z) :
    (pullbackPushforwardUnit (f ≫ g) F).app (op U) ≫
        ((pullback A (f ≫ g)).obj F).obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U))) =
      (pullbackPushforwardUnit g F).app (op U) ≫
        (pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U)) ≫
          ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
            (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).hom.app F).hom.app
            (op ((Opens.map f).obj ((Opens.map g).obj U))) := by
  have hu := congrArg (fun α ↦ α.hom.app (op U)) (pullbackPushforwardAdjunction_comp_unit_app f g F)
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hu
  have h := pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom f g
    ((pullbackPushforwardAdjunction A f).unit.app ((pullback A g).obj F) ≫
      (pushforward A f).map ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A
        (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)).hom.app F)) U
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def, pullbackPushforwardUnit_def, hu]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def] at h
  -- `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` holds by definition, so the restriction is an identity, and so are
  -- the identifications `pushforwardObjObjIso` in `h`
  refine (congrArg (_ ≫ ·) (((pullback A (f ≫ g)).obj F).obj.map_id _)).trans ?_
  exact (Category.comp_id _).trans ((Category.comp_id _).symm.trans
    (h.trans ((Category.id_comp _).trans (Category.comp_id _))))

/-- On sections over an open set `U` of `Z`, the unit `F ⟶ (f ≫ g)_* (f ≫ g)^* F` followed by the
inverse `(f ≫ g)^* F ≅ f^* g^* F` of the isomorphism of
`CategoryTheory.Functor.sheafPullbackComp'` is the unit for `g` over `U`, followed by the unit for
`f` at `g^* F` over `g⁻¹ U`. -/
theorem pullbackPushforwardUnit_comp_app_comp_sheafPullbackComp'_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Sheaf A) (U : Opens Z) :
    (pullbackPushforwardUnit (f ≫ g) F).app (op U) ≫
        ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).inv.app F).hom.app
          (op ((Opens.map (f ≫ g)).obj U)) =
      (pullbackPushforwardUnit g F).app (op U) ≫
        (pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U)) := by
  set Φ := Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have hi : (Φ.hom.app F).hom.app (op ((Opens.map (f ≫ g)).obj U)) ≫
      (Φ.inv.app F).hom.app (op ((Opens.map (f ≫ g)).obj U)) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` holds by definition, so the restriction is an identity
  have h := (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    (((pullback A (f ≫ g)).obj F).obj.map_id _).symm).trans
      (pullbackPushforwardUnit_comp_app f g F U))
  refine (congrArg (· ≫ _) h).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) hi).trans (Category.comp_id _)

/-- The image of a section `t` of `F` over an open set `U` of `Z` under the unit for `f ≫ g`,
restricted along `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)`, is the image under the isomorphism
`f^* g^* F ≅ (f ≫ g)^* F` of `CategoryTheory.Functor.sheafPullbackComp'` of the image of `t` under
the unit for `g` and then under the unit for `f`. -/
theorem pullbackPushforwardUnit_comp_app_apply (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf A) (U : Opens Z)
    (t : ToType (F.obj.obj (op U))) :
    ((pullback A (f ≫ g)).obj F).obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U)))
        ((pullbackPushforwardUnit (f ≫ g) F).app (op U) t) =
      ((Functor.sheafPullbackComp' (Opens.mapComp f g).symm A (Opens.grothendieckTopology Z)
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).hom.app F).hom.app
          (op ((Opens.map f).obj ((Opens.map g).obj U)))
        ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
          ((pullbackPushforwardUnit g F).app (op U) t)) := by
  have h := ConcreteCategory.congr_hom (pullbackPushforwardUnit_comp_app f g F U) t
  rw [ConcreteCategory.comp_apply] at h
  -- the intermediate objects of the composite agree with those of the section only by unfolding
  -- the pushforward, so the composite is taken apart with explicit arguments
  exact h.trans ((ConcreteCategory.comp_apply _ _ t).trans
    (ConcreteCategory.comp_apply _ _ _))

end TopCat.Sheaf

end
