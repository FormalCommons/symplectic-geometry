/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pullback

/-!
# The action on a pullback through the base change morphism

Let a monoid `G` act on spaces `X` and `Y` through `σ` and `ρ`, let `f : X ⟶ Y` satisfy
`f ∘ σ(g) = ρ(g) ∘ f`, and let `e` be a `G`-equivariant structure on a sheaf `F` on `Y`. The
action `SymplecticGeometry.EquivariantStructure.pullbackAction` of `g` on `f^* F` was built by
adjunction from the inverse of the isomorphism `ρ(g)_* F ≅ F` of `g`. This file shows that it is
the pullback along `f` of that inverse, followed by the base change morphism
`f^* ρ(g)_* F ⟶ σ(g)_* f^* F` (`TopCat.Sheaf.pullbackPushforwardBaseChange`) of the commutative
square `f ≫ ρ(g) = σ(g) ≫ f`.

The two morphisms out of `f^* F` agree once composed with the unit `F ⟶ f_* f^* F`
(`TopCat.Sheaf.pullback_hom_ext`), and on sections both are the inverse of the isomorphism of `g`
followed by the unit over `ρ(g)⁻¹ U` and a restriction: for the action this is
`SymplecticGeometry.EquivariantStructure.pullbackPushforwardUnit_app_comp_pullbackAction_app`,
for the base change morphism
`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app`.

For a group and the restriction `EquivariantStructure.restrict` to a subset `Z` that the action
maps into itself, the base change morphism of the square of the inclusion with `ρ g` is an
isomorphism, and the isomorphism of `g` of the restriction is its inverse followed by the pullback
of the isomorphism of `g` of `e`.

## Main results

* `EquivariantStructure.pullbackAction_eq_pullback_map_comp_pullbackPushforwardBaseChange_app`:
  the action of `g` on the pullback through the base change morphism.
* `SymplecticGeometry.EquivariantStructure.restrict_iso_hom`: the isomorphism of `g` of a
  restriction through the base change isomorphism.

## References

* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {X Y : TopCat.{u}} {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- **The action on a pullback through the base change morphism.** For a map `f` with
`f ∘ σ(g) = ρ(g) ∘ f`, the action `pullbackAction` of `g` on `f^* F` is the pullback along `f` of
the inverse `F ⟶ ρ(g)_* F` of the isomorphism of `g`, followed by the base change morphism
`f^* ρ(g)_* F ⟶ σ(g)_* f^* F` of the square `f ≫ ρ(g) = σ(g) ≫ f`. -/
theorem pullbackAction_eq_pullback_map_comp_pullbackPushforwardBaseChange_app
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    e.pullbackAction f hf g =
      (Sheaf.pullback A f).map (ObjectProperty.homMk (e.iso g).inv) ≫
        (Sheaf.pullbackPushforwardBaseChange A (f' := f) (i := actionHom ρ g)
          (i' := actionHom σ g) (f := f) (actionHom_comp_eq_comp_actionHom f hf g).symm).app F := by
  refine Sheaf.pullback_hom_ext f (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  have h₁ := e.pullbackPushforwardUnit_app_comp_pullbackAction_app f hf g U
  rw [Sheaf.pushforwardObjObjIso_hom_def] at h₁
  have h₂ := Sheaf.pullbackPushforwardUnit_naturality_app f
    (ObjectProperty.homMk (P := Presheaf.IsSheaf _) (X := F)
      (Y := (Sheaf.pushforward A (actionHom ρ g)).obj F) (e.iso g).inv) U
  have h₃ := Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app A
    (f' := f) (i := actionHom ρ g) (i' := actionHom σ g) (f := f)
    (actionHom_comp_eq_comp_actionHom f hf g).symm F U
  rw [Sheaf.pushforwardObjObjIso_hom_def, Sheaf.pushforwardObjObjIso_hom_def] at h₃
  -- the identities in `h₃` are those of sections that agree only after unfolding the pushforwards
  replace h₃ := (whisker_eq _ (Category.comp_id _)).symm.trans (h₃.trans (Category.id_comp _))
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  refine (whisker_eq _ (Category.comp_id _).symm).trans (h₁.trans ?_)
  simp only [Opposite.unop_op]
  rw [← reassoc_of% h₂]
  -- `homMk` of a morphism of presheaves has that morphism as its underlying morphism, and the
  -- presheaf of a sheaf is its `obj`; both hold by definition
  exact (whisker_eq _ h₃).symm

section Group

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F)

/-- **The isomorphism of `g` of a restriction through the base change isomorphism.** For a subset
`Z` of `Y` that each `ρ g` maps into itself, with inclusion `i : Z → Y`, the isomorphism
`ρ_Z(g)_* i^* F ≅ i^* F` of `g` of `EquivariantStructure.restrict` is the inverse of the base
change isomorphism `i^* ρ(g)_* F ≅ ρ_Z(g)_* i^* F` of the square `i ≫ ρ(g) = ρ_Z(g) ≫ i`,
followed by the pullback along `i` of the isomorphism `ρ(g)_* F ≅ F` of `g`. -/
theorem restrict_iso_hom (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G)
    (h : ofHom (ContinuousMap.subtypeVal Z) ≫ actionHom ρ g =
      actionHom (restrictAction ρ Z hZ) g ≫ ofHom (ContinuousMap.subtypeVal Z)) :
    ((e.restrict Z hZ).iso g).hom =
      ((Sheaf.pullbackPushforwardBaseChangeIso A h (ρ g).isInducing
          ((restrictAction ρ Z hZ) g).isInducing ((restrictAction ρ Z hZ) g).surjective).inv.app F ≫
        (Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).map
          (ObjectProperty.homMk (P := Presheaf.IsSheaf _)
            (X := (Sheaf.pushforward A (actionHom ρ g)).obj F) (Y := F) (e.iso g).hom)).hom := by
  refine Iso.inv_ext (f := ((e.restrict Z hZ).iso g).symm) ?_
  rw [Iso.symm_hom, restrict_iso_inv,
    pullbackAction_eq_pullback_map_comp_pullbackPushforwardBaseChange_app,
    Sheaf.pushforwardObjIso_hom_def, ← Sheaf.pullbackPushforwardBaseChangeIso_hom A _
      (ρ g).isInducing ((restrictAction ρ Z hZ) g).isInducing
      ((restrictAction ρ Z hZ) g).surjective]
  refine (eq_whisker (Category.comp_id _) _).trans ?_
  refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm.trans ?_
  refine Eq.trans (congrArg _ ?_) (ObjectProperty.FullSubcategory.id_hom _ _)
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  -- `homMk` of the isomorphism of `g` and of its inverse are inverse morphisms of sheaves
  have hinv : ObjectProperty.homMk (P := Presheaf.IsSheaf _) (X := F)
      (Y := (Sheaf.pushforward A (actionHom ρ g)).obj F) (e.iso g).inv ≫
        ObjectProperty.homMk (P := Presheaf.IsSheaf _)
          (X := (Sheaf.pushforward A (actionHom ρ g)).obj F) (Y := F) (e.iso g).hom = 𝟙 F :=
    InducedCategory.hom_ext (e.iso g).inv_hom_id
  rw [hinv, CategoryTheory.Functor.map_id]

end Group

end EquivariantStructure

end SymplecticGeometry

end
