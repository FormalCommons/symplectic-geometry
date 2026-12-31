/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# The unit of the sheaf pullback along a composite map and along the identity

For continuous maps `f : X ⟶ Y` and `g : Y ⟶ Z`, the sheaf pullbacks `TopCat.Sheaf.pullback`
compose: `g^* ⋙ f^* ≅ (f ≫ g)^*`, by Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq` for the
equality `f ≫ g = f ≫ g`. By Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq_eq`, Mathlib's
`TopologicalSpace.Opens.mapIso_refl` and `CategoryTheory.Iso.trans_refl`, this is Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'` for the isomorphism
`(TopologicalSpace.Opens.mapComp f g).symm : Opens.map g ⋙ Opens.map f ≅ Opens.map (f ≫ g)`
of preimage functors. Likewise, the pullback along the identity of `Y` is the identity functor,
`(𝟙 Y)^* ≅ 𝟭`, by Tau Ceti's `TopCat.Sheaf.pullbackIdIso`, which is
`CategoryTheory.Functor.sheafPullbackId'` for `TopologicalSpace.Opens.mapId Y`
(`TopCat.Sheaf.pullbackIdIso_eq`).

The file says how the unit of the adjunction `(f ≫ g)^* ⊣ (f ≫ g)_*` factors through this
isomorphism: at a sheaf `F` on `Z`, it is the unit for `g`, followed by `g_*` of the unit for `f`
at `g^* F` and of that isomorphism at `F`, read through `TopCat.Sheaf.pushforwardComp`. The proof
adapts Tau Ceti's `CategoryTheory.Functor.sheafAdjunctionContinuous_comp_unit_app`, which proves
the same for `sheafPullbackComp` and the composite functor `Opens.map g ⋙ Opens.map f`, from
Mathlib's `CategoryTheory.unit_conjugateEquiv`. On sections over an open set `U` of `Z`, written
with `TopCat.Sheaf.pullbackPushforwardUnit`, the unit for `f ≫ g` followed by the restriction
along `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` is the unit for `g` over `U`, then the unit for `f` over
`g⁻¹ U`, then the isomorphism over `f⁻¹ (g⁻¹ U)`. In the same way, from Tau Ceti's
`CategoryTheory.Functor.conjugateEquiv_sheafPullbackId'_hom`, the unit for `𝟙 Y` followed by
`(𝟙 Y)_*` of the isomorphism `(𝟙 Y)^* ≅ 𝟭` is the inverse of `TopCat.Sheaf.pushforwardId`; so
the unit for `𝟙 Y` is that inverse followed by `(𝟙 Y)_*` of the inverse of `(𝟙 Y)^* ≅ 𝟭`.
On sections over `U`, the unit for `𝟙 Y` followed by the isomorphism `(𝟙 Y)^* F ≅ F` is thus the
restriction along `(𝟙 Y)⁻¹ U = U`. On stalks, read through `TopCat.Sheaf.stalkPullbackIso`, the
isomorphism `(𝟙 Y)^* F ≅ F` is therefore the identity.

On stalks the isomorphism `(f ≫ g)^* F ≅ f^* g^* F` is the identity: read through
`TopCat.Sheaf.stalkPullbackIso`, the stalks at a point `x` of `X` of both sheaves are the stalk
of `F` at `g (f x)`, and the isomorphism induces the identity between them. This follows from
`TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app` on germs. For
continuous maps `f : C(X, Y)` and `g : C(Y, Z)` of topological spaces, the file also computes on
stalks an isomorphism `(g ∘ f)^* F ≅ H` built from this one, `f^*` of an isomorphism
`g^* F ≅ G` and an isomorphism `f^* G ≅ H`, with the pullback along `TopCat.ofHom (g.comp f)`
written as it is rather than as one along `TopCat.ofHom f ≫ TopCat.ofHom g`.

Finally, the isomorphisms `TopCat.Sheaf.pullbackCompIsoOfEq` are associative: for three composable
maps, the two ways of identifying the triple pullback with the pullback along the composite agree.
This is Tau Ceti's `CategoryTheory.Functor.sheafPullbackComp'_assoc` for the preimage functors
`Opens.map`, whose hypothesis holds since `Opens` is a preorder; it is the analogue for sheaves on
topological spaces of Tau Ceti's
`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackCompIsoOfEq_comp`
for line bundles. They are also unital: for `𝟙 X ≫ g = g` the isomorphism `(𝟙 X)^* g^* ≅ g^*` is
`TopCat.Sheaf.pullbackIdIso` at `g^* F`, and for `f ≫ 𝟙 Y = f` the isomorphism `f^* (𝟙 Y)^* ≅ f^*`
is `f^*` of `TopCat.Sheaf.pullbackIdIso`. These are Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'` and
`CategoryTheory.Functor.sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId'` for the preimage
functors, whose hypotheses hold for the same reason.

From associativity follows coherence for triple pullbacks. For `f ≫ g ≫ h = l`, the file names
one identification `h^* ⋙ g^* ⋙ f^* ≅ l^*`, `TopCat.Sheaf.pullbackCompCompIsoOfEq`. Four `simp`
lemmas fold a step of a chain of identifications, a component of
`TopCat.Sheaf.pullbackCompIsoOfEq` or of its inverse, possibly under a pullback, into the
identification with `l^* F` that follows it: `pullbackCompCompIsoOfEq` from a triple pullback
and `pullbackCompIsoOfEq` from a double one. So `simp` reduces such a chain, followed by one of
these identifications, to the identification from the chain's source, and two chains between
the same pullbacks of `F`, of depth at most three, agree once both are composed with the same
identification (`cancel_mono`).

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardAdjunction_comp_unit_app`: the unit of the adjunction for
  `f ≫ g` through the units for `g` and `f`, the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` and
  `TopCat.Sheaf.pushforwardComp`.
* `TopCat.Sheaf.pullbackPushforwardUnit_comp_app`: the same on sections over an open set `U`
  of `Z`, and `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_apply`: what it does to a section,
  for a map `h` equal to `f ≫ g`.
* `TopCat.Sheaf.pullbackPushforwardAdjunction_id_unit_app_comp_pushforward_map`: the unit of the
  adjunction for `𝟙 Y` through the isomorphism `(𝟙 Y)^* ≅ 𝟭` and `TopCat.Sheaf.pushforwardId`,
  and `TopCat.Sheaf.pullbackPushforwardAdjunction_id_unit_app`: the unit itself, through the
  inverses of these two isomorphisms.
* `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app`: the statement
  on sections, with the inverse of the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` on the left side, and
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply`: what it
  does to a section.
* `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq`:
  the isomorphism `h^* F ≅ f^* g^* F`, for a map `h` equal to `f ≫ g`, on stalks, read through
  `TopCat.Sheaf.stalkPullbackIso`, where the stalks at `h x` and `g (f x)` are identified.
* `TopCat.Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq`:
  the isomorphism `f^* g^* F ≅ h^* F`, for a map `h` equal to `f ≫ g`, on stalks, read through
  the inverses of `TopCat.Sheaf.stalkPullbackIso`.
* `TopCat.Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv`
  (with its `_assoc` form): for two factorizations `f₁ ≫ g₁ = h = f₂ ≫ g₂`, the isomorphism
  `f₁^* g₁^* F ≅ f₂^* g₂^* F` through `h^* F` on stalks.
* `TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans`:
  the isomorphism `(g ∘ f)^* F ≅ f^* g^* F ≅ f^* G ≅ H` on stalks.
* `TopCat.Sheaf.pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app`: the unit for
  `𝟙 Y` followed by the isomorphism `(𝟙 Y)^* F ≅ F` on sections over `U`, a restriction of `F`.
* `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app`: the
  isomorphism `(𝟙 Y)^* F ≅ F` on stalks, read through `TopCat.Sheaf.stalkPullbackIso`; its form
  for a map equal to `𝟙 Y` is
  `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app_of_eq`.
* `TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward`: likewise, the
  inverse of `TopCat.Sheaf.pushforwardId` at `F` on stalks, read through
  `TopCat.Presheaf.stalkPushforward` for `𝟙 Y`, is the identity.
* `TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward`: the
  identification `(f ≫ g)_* F ≅ g_* f_* F` of `TopCat.Sheaf.pushforwardComp` on stalks, followed
  by the comparison maps of `g` and of `f`, is the comparison map of `f ≫ g`; with it,
  `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom` gives
  `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` for a pushforward along a
  composite `f ≫ g` with `f` inducing, with its form
  `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom_of_homeomorph` for a
  homeomorphism through `TopCat.Sheaf.stalkIsoOfHomeomorph`.
* `TopCat.Sheaf.pullbackCompIsoOfEq_comp`: associativity of `TopCat.Sheaf.pullbackCompIsoOfEq`, as
  an isomorphism of functors, with its component `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp`.
* `TopCat.Sheaf.pullbackCompIsoOfEq_id_comp` and `TopCat.Sheaf.pullbackCompIsoOfEq_comp_id`: its
  left and right units, as isomorphisms of functors through `TopCat.Sheaf.pullbackIdIso`, with
  their components `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_id_comp`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_id_comp`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_id` and
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_id`.
* `TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality` and
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality`: its naturality in the sheaf, with the
  composite functors unfolded, and `TopCat.Sheaf.map_pullbackCompIsoOfEq_hom_naturality` and
  `TopCat.Sheaf.map_pullbackCompIsoOfEq_inv_naturality`: the same mapped through a functor out of
  the sheaves on `X`, such as `CategoryTheory.sheafCompose`.
* `TopCat.Sheaf.pullback_map_pullback_map_eq_hom_app_comp` and
  `TopCat.Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map`: the same, solved for
  `f^* g^* φ` and for `h^* φ`.
* `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_eqToHom`: it respects a change of
  the second map along an equality, and
  `TopCat.Sheaf.eqToHom_comp_pullbackCompIsoOfEq_hom_app` the same for the first map.
* `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq`: for maps `h₁` and `h₂` that are
  equal, the inverse of the identification `f^* g^* F ≅ h₁^* F` followed by the identification
  `f^* g^* F ≅ h₂^* F` is the same for every factorization `f ≫ g` of them.
* `TopCat.Sheaf.pullbackCompCompIsoOfEq`: the identification of a triple pullback with the
  pullback along the composite, with the `simp` lemmas
  `TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app`,
  `TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app` and
  `TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app`
  that fold chains of identifications into it. With them,
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_inv_app_of_comm` compares two such chains over
  a commutative square of maps between two factorizations.
* `TopCat.Sheaf.pullbackCompIsoOfComm`: for a commutative square `f ≫ g = f' ≫ g'`, the
  identification `g^* ⋙ f^* ≅ g'^* ⋙ f'^*` through the pullback along the composite. Its
  inverse is the identification for the square read the other way
  (`TopCat.Sheaf.pullbackCompIsoOfComm_symm_app`). On
  sections, it sends the image of a section under the units for `g` and `f` to its image under
  the units for `g'` and `f'`
  (`TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply`).
  On stalks, read through `TopCat.Sheaf.stalkPullbackIso`, it identifies the stalks at equal
  points (`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app`).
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
`f^* g^* F ≅ (f ≫ g)^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq`, and by the identification
`g_* f_* ≅ (f ≫ g)_*` of `TopCat.Sheaf.pushforwardComp`. -/
theorem pullbackPushforwardAdjunction_comp_unit_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf A) :
    (pullbackPushforwardAdjunction A (f ≫ g)).unit.app F =
      (pullbackPushforwardAdjunction A g).unit.app F ≫
        (pushforward A g).map ((pullbackPushforwardAdjunction A f).unit.app _ ≫
          (pushforward A f).map ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app F)) ≫
        (pushforwardComp A f g).inv.app _ := by
  -- Tau Ceti's lemmas on `sheafPullbackComp'` are stated for the adjunctions
  -- `sheafAdjunctionContinuous`, of which `pullbackPushforwardAdjunction` is the instance
  unfold pullbackPushforwardAdjunction
  rw [pushforwardComp_def, Iso.symm_inv, pullbackCompIsoOfEq_eq, Opens.mapIso_refl, Iso.trans_refl]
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
`TopCat.Sheaf.pullbackCompIsoOfEq` over `f⁻¹ (g⁻¹ U)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf A) (U : Opens Z) :
    (pullbackPushforwardUnit (f ≫ g) F).app (op U) ≫
        ((pullback A (f ≫ g)).obj F).obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U))) =
      (pullbackPushforwardUnit g F).app (op U) ≫
        (pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U)) ≫
          ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app F).hom.app
            (op ((Opens.map f).obj ((Opens.map g).obj U))) := by
  have hu := congrArg (fun α ↦ α.hom.app (op U)) (pullbackPushforwardAdjunction_comp_unit_app f g F)
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hu
  have h := pushforward_map_comp_pushforwardComp_inv_app_hom_app_comp_pushforwardObjObjIso_hom f g
    ((pullbackPushforwardAdjunction A f).unit.app ((pullback A g).obj F) ≫
      (pushforward A f).map ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app F)) U
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def, pullbackPushforwardUnit_def, hu]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def] at h
  -- `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` holds by definition, so the restriction is an identity, and so are
  -- the identifications `pushforwardObjObjIso` in `h`
  refine (congrArg (_ ≫ ·) (((pullback A (f ≫ g)).obj F).obj.map_id _)).trans ?_
  exact (Category.comp_id _).trans ((Category.comp_id _).symm.trans
    (h.trans ((Category.id_comp _).trans (Category.comp_id _))))

/-- On sections over an open set `U` of `Z`, the unit `F ⟶ (f ≫ g)_* (f ≫ g)^* F`, followed by the
inverse of the isomorphism `f^* g^* F ≅ (f ≫ g)^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` over
`(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)`, is the unit for `g` over `U`, followed by the unit for `f` at
`g^* F` over `g⁻¹ U`. -/
theorem pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Sheaf A) (U : Opens Z) :
    (pullbackPushforwardUnit (f ≫ g) F).app (op U) ≫
        ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app F).hom.app
          (op ((Opens.map f).obj ((Opens.map g).obj U))) =
      (pullbackPushforwardUnit g F).app (op U) ≫
        (pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U)) := by
  have e := pullbackPushforwardUnit_comp_app f g F U
  -- `(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)` holds by definition, so the restriction in `e` is an identity
  have e' := ((congrArg (_ ≫ ·) (((pullback A (f ≫ g)).obj F).obj.map_id _)).trans
    (Category.comp_id _)).symm.trans e
  rw [e']
  -- the components of `pullbackCompIsoOfEq` are morphisms of the pushforward presheaves, whose
  -- objects agree with those of the units only by unfolding, so the composite is reassociated
  -- by terms
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    ((whisker_eq _ ?_).trans (Category.comp_id _))))
  exact congrArg (fun φ ↦ φ.hom.app (op ((Opens.map f).obj ((Opens.map g).obj U))))
    ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom_inv_id_app F)

/-- `TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_assoc (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : Z.Sheaf A) (U : Opens Z) {W : A} (h : _ ⟶ W) :
    (pullbackPushforwardUnit (f ≫ g) F).app (op U) ≫
        ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app F).hom.app
          (op ((Opens.map f).obj ((Opens.map g).obj U))) ≫ h =
      (pullbackPushforwardUnit g F).app (op U) ≫
        (pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U)) ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app f g F U) h).trans
      (Category.assoc _ _ _)

/-- The image of a section `t` of `F` over an open set `U` of `Z` under the unit for a map `h`
equal to `f ≫ g`, followed by the inverse of the isomorphism `f^* g^* F ≅ h^* F` of
`TopCat.Sheaf.pullbackCompIsoOfEq` over `h⁻¹ U`, is the image of `t` under the unit for `g` and
then under the unit for `f`, restricted along `h⁻¹ U = f⁻¹ (g⁻¹ U)`. -/
theorem pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply (f : X ⟶ Y)
    (g : Y ⟶ Z) {h : X ⟶ Z} (hfg : f ≫ g = h) (F : Z.Sheaf A) (U : Opens Z)
    (t : ToType (F.obj.obj (op U))) :
    ((pullbackCompIsoOfEq A hfg).inv.app F).hom.app (op ((Opens.map h).obj U))
        ((pullbackPushforwardUnit h F).app (op U) t) =
      ((pullback A f).obj ((pullback A g).obj F)).obj.map
          (eqToHom (congrArg (fun φ : X ⟶ Z ↦ op ((Opens.map φ).obj U)) hfg))
        ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
          ((pullbackPushforwardUnit g F).app (op U) t)) := by
  subst hfg
  have e := ConcreteCategory.congr_hom
    (pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app f g F U) t
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  -- the intermediate objects of the composites agree with those of the section only by unfolding
  -- the pushforward, so the composites are taken apart with explicit arguments
  exact (ConcreteCategory.comp_apply _ _ t).symm.trans
    ((e.trans (ConcreteCategory.comp_apply _ _ t)).trans (ConcreteCategory.id_apply _).symm)

/-- The image of a section `t` of `F` over an open set `U` of `Z` under the unit for a map `h`
equal to `f ≫ g`, restricted along `h⁻¹ U = f⁻¹ (g⁻¹ U)`, is the image under the isomorphism
`f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` of the image of `t` under the unit for
`g` and then under the unit for `f`. -/
theorem pullbackPushforwardUnit_comp_app_apply (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (hfg : f ≫ g = h) (F : Z.Sheaf A) (U : Opens Z) (t : ToType (F.obj.obj (op U))) :
    ((pullback A h).obj F).obj.map
          (eqToHom (congrArg (fun φ : X ⟶ Z ↦ op ((Opens.map φ).obj U)) hfg.symm))
        ((pullbackPushforwardUnit h F).app (op U) t) =
      ((pullbackCompIsoOfEq A hfg).hom.app F).hom.app
          (op ((Opens.map f).obj ((Opens.map g).obj U)))
        ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
          ((pullbackPushforwardUnit g F).app (op U) t)) := by
  subst hfg
  have h := ConcreteCategory.congr_hom (pullbackPushforwardUnit_comp_app f g F U) t
  rw [ConcreteCategory.comp_apply] at h
  -- the intermediate objects of the composite agree with those of the section only by unfolding
  -- the pushforward, so the composite is taken apart with explicit arguments
  exact h.trans ((ConcreteCategory.comp_apply _ _ t).trans
    (ConcreteCategory.comp_apply _ _ _))

/-- The unit of the adjunction `(𝟙 Y)^* ⊣ (𝟙 Y)_*` at a sheaf `F` on `Y`, followed by the
pushforward of the isomorphism `(𝟙 Y)^* ≅ 𝟭` of `TopCat.Sheaf.pullbackIdIso` at `F`, is the inverse
of the identification `TopCat.Sheaf.pushforwardId : (𝟙 Y)_* ≅ 𝟭` at `F`. -/
@[reassoc]
theorem pullbackPushforwardAdjunction_id_unit_app_comp_pushforward_map (F : Y.Sheaf A) :
    (pullbackPushforwardAdjunction A (𝟙 Y)).unit.app F ≫
        (pushforward A (𝟙 Y)).map ((pullbackIdIso A Y).hom.app F) =
      (pushforwardId A).inv.app F := by
  -- Tau Ceti's lemma is stated for the adjunction `sheafAdjunctionContinuous`, of which
  -- `pullbackPushforwardAdjunction` is the instance, and for Mathlib's isomorphism that
  -- `pushforwardId_def` names
  have hc : conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction A (𝟙 Y))
      (pullbackIdIso A Y).hom = (pushforwardId A).inv := by
    rw [pushforwardId_def, pullbackIdIso_eq]
    exact Functor.conjugateEquiv_sheafPullbackId'_hom (Opens.mapId Y) A _
  have h := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction A (𝟙 Y))
    (pullbackIdIso A Y).hom F
  rw [hc] at h
  exact h.symm.trans (Category.id_comp _)

/-- The unit of the adjunction `(𝟙 Y)^* ⊣ (𝟙 Y)_*` at a sheaf `F` on `Y` is the inverse of the
identification `TopCat.Sheaf.pushforwardId : (𝟙 Y)_* ≅ 𝟭` at `F`, followed by the pushforward of
the inverse of the isomorphism `(𝟙 Y)^* ≅ 𝟭` of `TopCat.Sheaf.pullbackIdIso` at `F`. -/
theorem pullbackPushforwardAdjunction_id_unit_app (F : Y.Sheaf A) :
    (pullbackPushforwardAdjunction A (𝟙 Y)).unit.app F =
      (pushforwardId A).inv.app F ≫ (pushforward A (𝟙 Y)).map ((pullbackIdIso A Y).inv.app F) := by
  rw [← pullbackPushforwardAdjunction_id_unit_app_comp_pushforward_map, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  -- the unit's target is `((𝟙 Y)^* ⋙ (𝟙 Y)_*).obj F`, which `rw [Category.comp_id]` does not match
  exact (Category.comp_id _).symm

/-- On sections over an open set `U` of `Y`, the unit `F ⟶ (𝟙 Y)_* (𝟙 Y)^* F`, followed by the
isomorphism `(𝟙 Y)^* F ≅ F` of `TopCat.Sheaf.pullbackIdIso` over `(𝟙 Y)⁻¹ U`, is the restriction
of `F` along `(𝟙 Y)⁻¹ U = U`. -/
@[reassoc]
theorem pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app (F : Y.Sheaf A)
    (U : Opens Y) :
    (pullbackPushforwardUnit (𝟙 Y) F).app (op U) ≫
        ((pullbackIdIso A Y).hom.app F).hom.app (op ((Opens.map (𝟙 Y)).obj U)) =
      F.obj.map (eqToHom (congrArg op (Opens.map_id_obj U).symm)) := by
  rw [← pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom,
    Category.assoc, ← pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    ← Category.assoc, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
    pullbackPushforwardAdjunction_id_unit_app_comp_pushforward_map]
  -- the identification is now written for `(𝟭 _).obj F`, which `rw` does not see as `F`
  exact pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom F U

/-- Left unit coherence of `TopCat.Sheaf.pullbackCompIsoOfEq`: for a continuous map `g : X ⟶ Y`,
the isomorphism `g^* ⋙ (𝟙 X)^* ≅ g^*` for the factorization `𝟙 X ≫ g = g` is `g^*` whiskered with
the isomorphism `(𝟙 X)^* ≅ 𝟭` of `TopCat.Sheaf.pullbackIdIso`. This is Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'` for the preimage
functors, whose condition holds because there is at most one morphism between two open sets. -/
theorem pullbackCompIsoOfEq_id_comp {g : X ⟶ Y} (e : 𝟙 X ≫ g = g) :
    pullbackCompIsoOfEq A e =
      Functor.isoWhiskerLeft (pullback A g) (pullbackIdIso A X) ≪≫ Functor.rightUnitor _ := by
  rw [pullbackCompIsoOfEq_eq, pullbackIdIso_eq]
  -- Mathlib's `TopCat.Sheaf.pullback` is by definition the `sheafPullback` of the preimage
  -- functor, for which Tau Ceti's lemma is stated, and no lemma says so
  exact Functor.sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'
    ((Opens.mapComp (𝟙 X) g).symm ≪≫ Opens.mapIso _ _ e) (Opens.mapId X) A
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) (fun _ ↦ Subsingleton.elim _ _)

/-- Right unit coherence of `TopCat.Sheaf.pullbackCompIsoOfEq`: for a continuous map `f : X ⟶ Y`,
the isomorphism `(𝟙 Y)^* ⋙ f^* ≅ f^*` for the factorization `f ≫ 𝟙 Y = f` is the isomorphism
`(𝟙 Y)^* ≅ 𝟭` of `TopCat.Sheaf.pullbackIdIso` whiskered with `f^*`. This is Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId'` for the preimage
functors, whose condition holds because there is at most one morphism between two open sets. -/
theorem pullbackCompIsoOfEq_comp_id {f : X ⟶ Y} (e : f ≫ 𝟙 Y = f) :
    pullbackCompIsoOfEq A e =
      Functor.isoWhiskerRight (pullbackIdIso A Y) (pullback A f) ≪≫ Functor.leftUnitor _ := by
  rw [pullbackCompIsoOfEq_eq, pullbackIdIso_eq]
  -- Mathlib's `TopCat.Sheaf.pullback` is by definition the `sheafPullback` of the preimage
  -- functor, for which Tau Ceti's lemma is stated, and no lemma says so
  exact Functor.sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId'
    ((Opens.mapComp f (𝟙 Y)).symm ≪≫ Opens.mapIso _ _ e) (Opens.mapId Y) A
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) (fun _ ↦ Subsingleton.elim _ _)

/-- The component at a sheaf `F` on `Y` of `pullbackCompIsoOfEq_id_comp`: the isomorphism
`(𝟙 X)^* g^* F ≅ g^* F` for `𝟙 X ≫ g = g` is `TopCat.Sheaf.pullbackIdIso` at `g^* F`. -/
theorem pullbackCompIsoOfEq_hom_app_id_comp {g : X ⟶ Y} (e : 𝟙 X ≫ g = g) (F : Y.Sheaf A) :
    (pullbackCompIsoOfEq A e).hom.app F = (pullbackIdIso A X).hom.app ((pullback A g).obj F) := by
  simp [pullbackCompIsoOfEq_id_comp]

/-- The inverse form of `pullbackCompIsoOfEq_hom_app_id_comp`. -/
theorem pullbackCompIsoOfEq_inv_app_id_comp {g : X ⟶ Y} (e : 𝟙 X ≫ g = g) (F : Y.Sheaf A) :
    (pullbackCompIsoOfEq A e).inv.app F = (pullbackIdIso A X).inv.app ((pullback A g).obj F) := by
  simp [pullbackCompIsoOfEq_id_comp]

/-- The component at a sheaf `F` on `Y` of `pullbackCompIsoOfEq_comp_id`: the isomorphism
`f^* (𝟙 Y)^* F ≅ f^* F` for `f ≫ 𝟙 Y = f` is `f^*` of the isomorphism `(𝟙 Y)^* F ≅ F` of
`TopCat.Sheaf.pullbackIdIso`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_id {f : X ⟶ Y} (e : f ≫ 𝟙 Y = f) (F : Y.Sheaf A) :
    (pullbackCompIsoOfEq A e).hom.app F = (pullback A f).map ((pullbackIdIso A Y).hom.app F) := by
  simp [pullbackCompIsoOfEq_comp_id]

/-- The inverse form of `pullbackCompIsoOfEq_hom_app_comp_id`. -/
theorem pullbackCompIsoOfEq_inv_app_comp_id {f : X ⟶ Y} (e : f ≫ 𝟙 Y = f) (F : Y.Sheaf A) :
    (pullbackCompIsoOfEq A e).inv.app F = (pullback A f).map ((pullbackIdIso A Y).inv.app F) := by
  simp [pullbackCompIsoOfEq_comp_id]

/-- On stalks, the isomorphism `h^* F ≅ f^* g^* F`, the inverse of
`TopCat.Sheaf.pullbackCompIsoOfEq` at `F` for a map `h` equal to `f ≫ g`: read through
`TopCat.Sheaf.stalkPullbackIso`, the stalk of `h^* F` at a point `x` of `X` is the stalk of `F` at
`h x`, that of `f^* g^* F` is the stalk of `F` at `g (f x)`, and the map between them is the
identification of the stalks of `F` at these equal points. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (hfg : f ≫ g = h) (F : Z.Sheaf A) (x : X) :
    (stalkPullbackIso _ h F x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfEq A hfg).inv.app F).hom =
      eqToHom (congrArg F.presheaf.stalk
          ((ConcreteCategory.congr_hom hfg x).symm.trans (TopCat.comp_app f g x))) ≫
        (stalkPullbackIso _ g F (f x)).hom ≫
          (stalkPullbackIso _ f ((pullback A g).obj F) x).hom := by
  subst hfg
  rw [eqToHom_refl, Category.id_comp]
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ]
  -- the point `(f ≫ g) x` is `g (f x)` only up to unfolding
  rw [show F.presheaf.germ U ((f ≫ g) x) hU = F.presheaf.germ U (g (f x)) hU from rfl]
  rw [germ_stalkPullbackIso_hom_assoc, germ_stalkPullbackIso_hom]
  -- the unit for `f ≫ g`, followed by the inverse of the isomorphism, is the unit for `g` and
  -- then for `f`
  exact pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_assoc f g F U _

/-- On stalks, the isomorphism `f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` at `F`,
for a map `h` equal to `f ≫ g`: read through the inverses of `TopCat.Sheaf.stalkPullbackIso`,
the stalk of `f^* g^* F` at a point `x` of `X` is the stalk of `F` at `g (f x)`, that of `h^* F` is
the stalk of `F` at `h x`, and the map between them is the identification of the stalks of `F` at
these equal points. -/
@[reassoc]
theorem stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (hfg : f ≫ g = h) (F : Z.Sheaf A) (x : X) :
    (Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfEq A hfg).hom.app F).hom ≫
        (stalkPullbackIso _ h F x).inv =
      (stalkPullbackIso _ f ((pullback A g).obj F) x).inv ≫
        (stalkPullbackIso _ g F (f x)).inv ≫
          eqToHom (congrArg F.presheaf.stalk
            ((TopCat.comp_app f g x).symm.trans (ConcreteCategory.congr_hom hfg x))) := by
  rw [← cancel_epi ((Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfEq A hfg).inv.app F).hom),
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app,
    ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    ← cancel_epi (stalkPullbackIso _ h F x).hom,
    reassoc_of% (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
      f g hfg F x)]
  simp

/-- On stalks, the isomorphism `f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` at `F`,
for a map `h` equal to `f ≫ g`, read through `TopCat.Sheaf.stalkPullbackIso` on both sides: the
stalk of `f^* g^* F` at a point `x` of `X` is the stalk of `F` at `g (f x)`, that of `h^* F` is the
stalk of `F` at `h x`, and the map between them is the identification of the stalks of `F` at
these equal points. This is
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq` for the
inverse isomorphism, with the identifications of stalks on the source side. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (hfg : f ≫ g = h) (F : Z.Sheaf A) (x : X) :
    (stalkPullbackIso _ g F (f x)).hom ≫ (stalkPullbackIso _ f ((pullback A g).obj F) x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfEq A hfg).hom.app F).hom =
      eqToHom (congrArg F.presheaf.stalk
          ((TopCat.comp_app f g x).symm.trans (ConcreteCategory.congr_hom hfg x))) ≫
        (stalkPullbackIso _ h F x).hom := by
  rw [← cancel_mono ((Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfEq A hfg).inv.app F).hom)]
  simp only [Category.assoc,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.cancel_iso_hom_left]
  rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
  -- the identity is that of `(pullback A g ⋙ pullback A f).obj F`, which `Functor.map_id` matches
  -- only up to unfolding `Functor.comp_obj`
  exact (whisker_eq _ ((Presheaf.stalkFunctor A x).map_id _)).trans (Category.comp_id _)

/-- On stalks, two factorizations of one map. For `f₁ ≫ g₁ = h` and `f₂ ≫ g₂ = h`, the
isomorphism `f₁^* g₁^* F ≅ h^* F ≅ f₂^* g₂^* F` made of `TopCat.Sheaf.pullbackCompIsoOfEq` for the
first equality and the inverse of that for the second, read through
`TopCat.Sheaf.stalkPullbackIso` on both sides, is the identification of the stalks of `F` at the
equal points `g₁ (f₁ x)` and `g₂ (f₂ x)`. -/
@[reassoc]
theorem stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    {Y' : TopCat.{v}} (f₁ : X ⟶ Y) (g₁ : Y ⟶ Z) (f₂ : X ⟶ Y') (g₂ : Y' ⟶ Z) {h : X ⟶ Z}
    (e₁ : f₁ ≫ g₁ = h) (e₂ : f₂ ≫ g₂ = h) (F : Z.Sheaf A) (x : X) :
    (Presheaf.stalkFunctor A x).map
        ((pullbackCompIsoOfEq A e₁).hom.app F ≫ (pullbackCompIsoOfEq A e₂).inv.app F).hom ≫
      (stalkPullbackIso _ f₂ ((pullback A g₂).obj F) x).inv ≫
        (stalkPullbackIso _ g₂ F (f₂ x)).inv =
      (stalkPullbackIso _ f₁ ((pullback A g₁).obj F) x).inv ≫
        (stalkPullbackIso _ g₁ F (f₁ x)).inv ≫
          eqToHom (congrArg F.presheaf.stalk
            (ConcreteCategory.congr_hom (e₁.trans e₂.symm) x)) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    (Iso.eq_inv_comp _).2
      (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
        f₂ g₂ e₂ F x)]
  simp only [Category.assoc]
  rw [reassoc_of% (stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq
    f₁ g₁ e₁ F x)]
  simp

/-- For continuous maps `f : C(X, Y)` and `g : C(Y, Z)` of topological spaces, a sheaf `F` on `Z`
and isomorphisms `α : g^* F ≅ G` and `β : f^* G ≅ H`, the isomorphism `(g ∘ f)^* F ≅ H` made of
the inverse of `TopCat.Sheaf.pullbackCompIsoOfEq` at `F`, `f^* α` and `β` acts on stalks at `x` as
follows: after `TopCat.Sheaf.stalkPullbackIso` for `g ∘ f` and `F`, its map is
`stalkPullbackIso` for `g` and `F` at `f x`, then the map of `α` on stalks at `f x`, then
`stalkPullbackIso` for `f` and `G` at `x`, then the map of `β` on stalks at `x`. -/
@[reassoc]
theorem stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans
    {X Y Z : Type v} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (F : (TopCat.of Z).Sheaf A) {G : (TopCat.of Y).Sheaf A}
    {H : (TopCat.of X).Sheaf A} (α : (pullback A (TopCat.ofHom g)).obj F ≅ G)
    (β : (pullback A (TopCat.ofHom f)).obj G ≅ H) (x : X) :
    (stalkPullbackIso _ (TopCat.ofHom (g.comp f)) F x).hom ≫
        (Presheaf.stalkFunctor A x).map
          ((pullbackCompIsoOfEq A (f := TopCat.ofHom f) (g := TopCat.ofHom g) rfl).symm.app F ≪≫
            (pullback A (TopCat.ofHom f)).mapIso α ≪≫ β).hom.hom =
      (stalkPullbackIso _ (TopCat.ofHom g) F (f x)).hom ≫
        (Presheaf.stalkFunctor A (f x)).map α.hom.hom ≫
          (stalkPullbackIso _ (TopCat.ofHom f) G x).hom ≫
            (Presheaf.stalkFunctor A x).map β.hom.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  -- `TopCat.ofHom (g.comp f)` is `TopCat.ofHom f ≫ TopCat.ofHom g` (`TopCat.ofHom_comp`) only by
  -- definition, and it occurs in the types of the stalks, so the lemma is applied by `trans`
  refine (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc
    (TopCat.ofHom f) (TopCat.ofHom g) rfl F x _).trans ?_
  rw [eqToHom_refl, Category.id_comp]
  -- this closes the goal up to `TopCat.ofHom f x = f x` (`TopCat.ofHom_apply`), which holds by
  -- definition
  exact whisker_eq _ (stalkPullbackIso_hom_naturality_assoc (TopCat.ofHom f) α.hom x _).symm

/-- On stalks, the isomorphism `(𝟙 Y)^* F ≅ F` of `TopCat.Sheaf.pullbackIdIso` is the identity: read
through `TopCat.Sheaf.stalkPullbackIso`, the stalk at `y` of `(𝟙 Y)^* F` is the stalk of `F` at
`y`, and the map that the isomorphism induces on it is the identity. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app (F : Y.Sheaf A) (y : Y) :
    (stalkPullbackIso _ (𝟙 Y) F y).hom ≫
        (Presheaf.stalkFunctor A y).map ((pullbackIdIso A Y).hom.app F).hom = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (pullbackPushforwardUnit_id_app_comp_pullbackIdIso_hom_app_hom_app F U)).trans ?_)
  exact (F.presheaf.germ_res (eqToHom (Opens.map_id_obj U).symm) y hU).trans
    (Category.comp_id _).symm

/-- The form of `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app` for a map
`f : Y ⟶ Y` equal to `𝟙 Y`: the identification of the stalks of `F` at `y` and at `f y`, then
`TopCat.Sheaf.stalkPullbackIso` for `f`, then the map on stalks at `y` of the identification of
`f^* F` with `(𝟙 Y)^* F` followed by the isomorphism `(𝟙 Y)^* F ≅ F`, is the identity. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app_of_eq {f : Y ⟶ Y}
    (hf : f = 𝟙 Y) (F : Y.Sheaf A) (y : Y) :
    eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom hf y).symm) ≫
        (stalkPullbackIso _ f F y).hom ≫
        (Presheaf.stalkFunctor A y).map
          ((eqToHom (congrArg (fun g ↦ (pullback A g).obj F) hf)).hom ≫
            ((pullbackIdIso A Y).hom.app F).hom) = 𝟙 _ := by
  subst hf
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, ObjectProperty.FullSubcategory.id_hom,
    Category.id_comp]
  exact stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app F y

omit [HasLimits A] in
/-- On stalks, the inverse `F ≅ (𝟙 Y)_* F` of `TopCat.Sheaf.pushforwardId` at `F` is the identity:
followed by the comparison map `TopCat.Presheaf.stalkPushforward` for `𝟙 Y` from the stalk of
`(𝟙 Y)_* F` at `y` to that of `F`, its map on stalks at `y` is the identity. The proof reads the
comparison map through Mathlib's `TopCat.Presheaf.stalkPushforward.id`. -/
theorem stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward (F : Y.Sheaf A) (y : Y) :
    (Presheaf.stalkFunctor A y).map ((pushforwardId A).inv.app F).hom ≫
        F.presheaf.stalkPushforward A (𝟙 Y) y = 𝟙 _ := by
  rw [Presheaf.stalkPushforward.id]
  refine ((Presheaf.stalkFunctor A y).map_comp _ _).symm.trans
    ((congrArg (Presheaf.stalkFunctor A y).map ?_).trans ((Presheaf.stalkFunctor A y).map_id _))
  ext U
  -- the sheaf `(𝟙 Y)_* F` and the presheaf pushforward of `F` along `𝟙 Y` agree only by
  -- unfolding, so the components are taken by `refine` rather than `rw`
  refine (NatTrans.comp_app _ _ U).trans ?_
  refine (congrArg (_ ≫ ·) (Presheaf.Pushforward.id_hom_app F.presheaf U)).trans ?_
  refine (Category.comp_id _).trans ((Category.comp_id _).symm.trans ?_)
  refine (congrArg (_ ≫ ·) (pushforwardObjObjIso_hom_def (𝟙 Y) F U.unop).symm).trans ?_
  refine (pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom F U.unop).trans ?_
  exact (congrArg F.obj.map (eqToHom_refl _ rfl)).trans (F.obj.map_id _)

omit [HasLimits A] in
/-- `TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward_assoc (F : Y.Sheaf A)
    (y : Y) {W : A} (h : F.presheaf.stalk y ⟶ W) :
    (Presheaf.stalkFunctor A y).map ((pushforwardId A).inv.app F).hom ≫
        F.presheaf.stalkPushforward A (𝟙 Y) y ≫ h = h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward F y) h).trans
      (Category.id_comp h)

omit [HasLimits A] in
/-- The identification `pushforwardComp A f g : (f ≫ g)_* ≅ g_* ∘ f_*` on stalks: its map on the
stalks at `g (f x)`, followed by the comparison maps `TopCat.Presheaf.stalkPushforward` of `g` at
`f x` and of `f` at `x`, is the comparison map of `f ≫ g` at `x`. The proof reads the comparison
map through Mathlib's `TopCat.Presheaf.stalkPushforward.comp`. -/
theorem stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : X.Sheaf A) (x : X) :
    (Presheaf.stalkFunctor A (g (f x))).map ((pushforwardComp A f g).hom.app F).hom ≫
        ((pushforward A f).obj F).presheaf.stalkPushforward A g (f x) ≫
        F.presheaf.stalkPushforward A f x =
      F.presheaf.stalkPushforward A (f ≫ g) x := by
  rw [Presheaf.stalkPushforward.comp, pushforwardComp_hom_app_hom_eq_id]
  -- a term, not `rw`: the identity is of a presheaf equal to its target only by unfolding
  -- `TopCat.Sheaf.pushforward`
  exact eq_whisker ((Presheaf.stalkFunctor A _).map_id _) _ |>.trans (Category.id_comp _)

omit [HasLimits A] in
/-- `TopCat.Sheaf.stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward_assoc (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : X.Sheaf A) (x : X) {W : A} (h : F.presheaf.stalk x ⟶ W) :
    (Presheaf.stalkFunctor A (g (f x))).map ((pushforwardComp A f g).hom.app F).hom ≫
        ((pushforward A f).obj F).presheaf.stalkPushforward A g (f x) ≫
        F.presheaf.stalkPushforward A f x ≫ h =
      F.presheaf.stalkPushforward A (f ≫ g) x ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    eq_whisker (stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward f g F x) h

omit [HasLimits A] in
/-- The form of `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom` for a pushforward
along a composite `f ≫ g`, with `f : X ⟶ Y` inducing. For an isomorphism `α : f_* F ≅ G'` and a
morphism of sheaves `S : G ⟶ F` on `X`, the stalk map at `g (f x)` of `(f ≫ g)_* S`, followed by
the identification `pushforwardComp A f g : (f ≫ g)_* ≅ g_* ∘ f_*` at `F` and by `g_* α`, then by
the comparison map `TopCat.Presheaf.stalkPushforward` of `g` at `f x`, is the comparison map of
`f ≫ g` at `x`, followed by the stalk map of `S` at `x` and the stalk isomorphism
`TopCat.Presheaf.stalkIsoOfPushforwardIso` of `α` at `x`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_iso_hom {f : X ⟶ Y}
    (hf : Topology.IsInducing f) (g : Y ⟶ Z) {F G : X.Sheaf A} {G' : Y.Sheaf A}
    (α : (pushforward A f).obj F ≅ G') (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor A (g (f x))).map ((pushforward A (f ≫ g)).map S ≫
          (pushforwardComp A f g).hom.app F ≫ (pushforward A g).map α.hom).hom ≫
        G'.presheaf.stalkPushforward A g (f x) =
      G.presheaf.stalkPushforward A (f ≫ g) x ≫ (Presheaf.stalkFunctor A x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso hf ((forget A Y).mapIso α) x).hom := by
  rw [pushforwardComp_hom_naturality_assoc, ← Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  refine (Category.assoc _ _ _).trans ?_
  rw [pushforward_map]
  refine (whisker_eq _ (Presheaf.stalkPushforward_naturality g _ (f x))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_pushforward_map_comp_iso_hom hf α S x))).trans ?_
  exact stalkFunctor_map_pushforwardComp_hom_app_hom_comp_stalkPushforward_assoc f g G x _

omit [HasLimits A] in
/-- The form of `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom` for a
homeomorphism `φ : X ≃ₜ Y`, through `TopCat.Sheaf.stalkIsoOfHomeomorph`. Write `ψ` for
`(TopCat.isoOfHomeo φ).hom`. For an isomorphism `α : ψ_* F ≅ G'`, a continuous map `g : Y ⟶ Z` and
a morphism of sheaves `S : G ⟶ F` on `X`, the stalk map at `g (ψ x)` of `(ψ ≫ g)_* S`, followed by
`pushforwardComp A ψ g` at `F` and by `g_* α`, then by the comparison map of `g` at `ψ x`, is the
comparison map of `ψ ≫ g` at `x`, followed by the stalk map of `S` at `x`, `stalkIsoOfHomeomorph`
of `α` at `x`, and the identification of the stalks of `G'` at `φ x` and at `ψ x`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_iso_hom_of_homeomorph (φ : X ≃ₜ Y) (g : Y ⟶ Z)
    {F G : X.Sheaf A} {G' : Y.Sheaf A} (α : (pushforward A (isoOfHomeo φ).hom).obj F ≅ G')
    (S : G ⟶ F) (x : X) :
    (Presheaf.stalkFunctor A (g ((isoOfHomeo φ).hom x))).map
          ((pushforward A ((isoOfHomeo φ).hom ≫ g)).map S ≫
            (pushforwardComp A (isoOfHomeo φ).hom g).hom.app F ≫
            (pushforward A g).map α.hom).hom ≫
        G'.presheaf.stalkPushforward A g ((isoOfHomeo φ).hom x) =
      G.presheaf.stalkPushforward A ((isoOfHomeo φ).hom ≫ g) x ≫
        (Presheaf.stalkFunctor A x).map S.hom ≫ (stalkIsoOfHomeomorph φ α x).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) :=
  (stalkFunctor_map_pushforward_comp_map_comp_iso_hom (isInducing_of_isIso _) g α S x).trans
    (whisker_eq _ (whisker_eq _ (stalkIsoOfHomeomorph_hom_comp_eqToHom φ α x _).symm))

/-- Associativity of `TopCat.Sheaf.pullbackCompIsoOfEq`. For continuous maps `f : W ⟶ X`,
`g : X ⟶ Y` and `h : Y ⟶ Z` and factorizations `g ≫ h = k`, `f ≫ k = l`, `f ≫ g = m` and
`m ≫ h = l`, the two isomorphisms `h^* ⋙ g^* ⋙ f^* ≅ l^*` of functors, one through `h^* ⋙ m^*`
and one through `k^* ⋙ f^*`, agree. This is Tau Ceti's
`CategoryTheory.Functor.sheafPullbackComp'_assoc` for the preimage functors, whose condition holds
because there is at most one morphism between two open sets. -/
theorem pullbackCompIsoOfEq_comp {W : TopCat.{v}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {k : X ⟶ Z} {l : W ⟶ Z} {m : W ⟶ Y} (w : g ≫ h = k) (w' : f ≫ k = l) (e : f ≫ g = m)
    (e' : m ≫ h = l) :
    Functor.isoWhiskerLeft (pullback A h) (pullbackCompIsoOfEq A e) ≪≫ pullbackCompIsoOfEq A e' =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pullbackCompIsoOfEq A w) (pullback A f) ≪≫
          pullbackCompIsoOfEq A w' := by
  simp only [pullbackCompIsoOfEq_eq]
  -- Mathlib's `TopCat.Sheaf.pullback` is by definition the `sheafPullback` of the preimage
  -- functor, for which Tau Ceti's lemma is stated, and no lemma says so
  exact Functor.sheafPullbackComp'_assoc ((Opens.mapComp g h).symm ≪≫ Opens.mapIso _ _ w)
    ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ e)
    ((Opens.mapComp f k).symm ≪≫ Opens.mapIso _ _ w')
    ((Opens.mapComp m h).symm ≪≫ Opens.mapIso _ _ e') A (Opens.grothendieckTopology Z)
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) (Opens.grothendieckTopology W)
    (fun _ ↦ Subsingleton.elim _ _)

/-- The component at a sheaf `F` on `Z` of `pullbackCompIsoOfEq_comp`: the two isomorphisms
`f^* g^* h^* F ≅ l^* F`, one through `f^* k^* F` and one through `m^* h^* F`, agree. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_app_comp {W : TopCat.{v}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {k : X ⟶ Z} {l : W ⟶ Z} {m : W ⟶ Y} (w : g ≫ h = k) (w' : f ≫ k = l) (e : f ≫ g = m)
    (e' : m ≫ h = l) (F : Z.Sheaf A) :
    (pullback A f).map ((pullbackCompIsoOfEq A w).hom.app F) ≫
        (pullbackCompIsoOfEq A w').hom.app F =
      (pullbackCompIsoOfEq A e).hom.app ((pullback A h).obj F) ≫
        (pullbackCompIsoOfEq A e').hom.app F := by
  simpa using (congrArg (fun φ ↦ φ.hom.app F) (pullbackCompIsoOfEq_comp (A := A) w w' e e')).symm

/-- The identification `f^* g^* F ≅ h^* F` of Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`, for
`f ≫ g = h`, is natural in the sheaf `F`, written with the composite functors unfolded, the form
in which `rw` finds it in composites of pullbacks. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_naturality {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A f).map ((pullback A g).map φ) ≫ (pullbackCompIsoOfEq A e).hom.app F' =
      (pullbackCompIsoOfEq A e).hom.app F ≫ (pullback A h).map φ :=
  (pullbackCompIsoOfEq A e).hom.naturality φ

/-- The inverse form of `pullbackCompIsoOfEq_hom_naturality`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_naturality {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A h).map φ ≫ (pullbackCompIsoOfEq A e).inv.app F' =
      (pullbackCompIsoOfEq A e).inv.app F ≫ (pullback A f).map ((pullback A g).map φ) :=
  (pullbackCompIsoOfEq A e).inv.naturality φ

/-- `pullbackCompIsoOfEq_hom_naturality` mapped through a functor `G` out of the sheaves on `X`,
such as `CategoryTheory.sheafCompose` for a functor of the coefficients, with `G` of each
composite split, the form in which `rw` finds it after `G` has been distributed over a
composite. -/
@[reassoc]
theorem map_pullbackCompIsoOfEq_hom_naturality {B : Type*} [Category B] (G : X.Sheaf A ⥤ B)
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    G.map ((pullback A f).map ((pullback A g).map φ)) ≫
        G.map ((pullbackCompIsoOfEq A e).hom.app F') =
      G.map ((pullbackCompIsoOfEq A e).hom.app F) ≫ G.map ((pullback A h).map φ) := by
  simp only [← G.map_comp, pullbackCompIsoOfEq_hom_naturality]

/-- `pullbackCompIsoOfEq_inv_naturality` mapped through a functor `G` out of the sheaves on `X`,
such as `CategoryTheory.sheafCompose` for a functor of the coefficients, with `G` of each
composite split. -/
@[reassoc]
theorem map_pullbackCompIsoOfEq_inv_naturality {B : Type*} [Category B] (G : X.Sheaf A ⥤ B)
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    G.map ((pullback A h).map φ) ≫ G.map ((pullbackCompIsoOfEq A e).inv.app F') =
      G.map ((pullbackCompIsoOfEq A e).inv.app F) ≫
        G.map ((pullback A f).map ((pullback A g).map φ)) := by
  simp only [← G.map_comp, pullbackCompIsoOfEq_inv_naturality]

/-- For `f ≫ g = h`, the inverse image `f^* g^* φ` of a morphism of sheaves `φ` is its inverse
image `h^* φ`, conjugated by the identification `f^* g^* ≅ h^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq`. -/
theorem pullback_map_pullback_map_eq_hom_app_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A f).map ((pullback A g).map φ) = (pullbackCompIsoOfEq A e).hom.app F ≫
      (pullback A h).map φ ≫ (pullbackCompIsoOfEq A e).inv.app F' :=
  (NatIso.naturality_2 (pullbackCompIsoOfEq A e) φ).symm

/-- For `f ≫ g = h`, the inverse image `h^* φ` of a morphism of sheaves `φ` is its inverse image
`f^* g^* φ`, conjugated by the identification `f^* g^* ≅ h^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq`. -/
theorem pullback_map_eq_inv_app_comp_pullback_map_pullback_map {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A h).map φ = (pullbackCompIsoOfEq A e).inv.app F ≫
      (pullback A f).map ((pullback A g).map φ) ≫ (pullbackCompIsoOfEq A e).hom.app F' :=
  (NatIso.naturality_1 (pullbackCompIsoOfEq A e) φ).symm

/-- The identification `f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` respects a change
of the second map along an equality `g = g'`: its inverse followed by `f^*` of the equality
`g^* F = g'^* F` is the inverse of the identification for `f ≫ g' = h`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_app_comp_pullback_map_eqToHom {f : X ⟶ Y} {g g' : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (hg : g = g') (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq A e).inv.app F ≫
        (pullback A f).map (eqToHom (congrArg (fun g ↦ (pullback A g).obj F) hg)) =
      (pullbackCompIsoOfEq A (hg ▸ e)).inv.app F := by
  subst hg
  simp

/-- The identification `f^* g^* F ≅ h^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq` respects a change
of the first map along an equality `f = f'`: the equality `f^* g^* F = f'^* g^* F` followed by the
identification for `f' ≫ g = h` is the identification for `f ≫ g = h`. -/
@[reassoc]
theorem eqToHom_comp_pullbackCompIsoOfEq_hom_app {f f' : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hf : f = f') (e : f' ≫ g = h) (F : Z.Sheaf A) :
    eqToHom (congrArg (fun f ↦ (pullback A f).obj ((pullback A g).obj F)) hf) ≫
        (pullbackCompIsoOfEq A e).hom.app F =
      (pullbackCompIsoOfEq A (hf ▸ e)).hom.app F := by
  subst hf
  simp

/-- For two factorizations `f ≫ g` and `f' ≫ g'` of the same map, written once as `h₁` and once
as `h₂`, the inverse of the identification `f^* g^* F ≅ h₁^* F` followed by the identification
`f^* g^* F ≅ h₂^* F` does not depend on the factorization: it is the same through
`f'^* g'^* F`. -/
theorem pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq {Y' : TopCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {h₁ h₂ : X ⟶ Z} (e₁ : f ≫ g = h₁) (e₂ : f ≫ g = h₂)
    (e₁' : f' ≫ g' = h₁) (e₂' : f' ≫ g' = h₂) (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq A e₁).inv.app F ≫ (pullbackCompIsoOfEq A e₂).hom.app F =
      (pullbackCompIsoOfEq A e₁').inv.app F ≫ (pullbackCompIsoOfEq A e₂').hom.app F := by
  obtain rfl : h₁ = h₂ := e₁.symm.trans e₂
  simp

section Triple

/-! ### Coherence of the identifications of triple pullbacks -/

variable {W : TopCat.{v}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {l : W ⟶ Z}

variable (A) in
/-- For continuous maps with `f ≫ g ≫ h = l`, the identification `h^* ⋙ g^* ⋙ f^* ≅ l^*` of the
triple pullback with the pullback along the composite: Tau Ceti's
`TopCat.Sheaf.pullbackCompIsoOfEq` for `f ≫ g`, whiskered by `h^*`, followed by the same for
`(f ≫ g) ≫ h = l`. By `TopCat.Sheaf.pullbackCompIsoOfEq_comp` it is also the one through
`(g ≫ h)^*`. -/
noncomputable def pullbackCompCompIsoOfEq (e : f ≫ g ≫ h = l) :
    pullback A h ⋙ pullback A g ⋙ pullback A f ≅ pullback A l :=
  Functor.isoWhiskerLeft (pullback A h) (pullbackCompIsoOfEq A (f := f) (g := g) rfl) ≪≫
    pullbackCompIsoOfEq A ((Category.assoc _ _ _).trans e)

theorem pullbackCompCompIsoOfEq_def (e : f ≫ g ≫ h = l) :
    pullbackCompCompIsoOfEq A e =
      Functor.isoWhiskerLeft (pullback A h) (pullbackCompIsoOfEq A (f := f) (g := g) rfl) ≪≫
        pullbackCompIsoOfEq A ((Category.assoc _ _ _).trans e) :=
  (rfl)

/-- The component at a sheaf `F` of `pullbackCompCompIsoOfEq`. -/
theorem pullbackCompCompIsoOfEq_hom_app (e : f ≫ g ≫ h = l) (F : Z.Sheaf A) :
    (pullbackCompCompIsoOfEq A e).hom.app F =
      (pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app ((pullback A h).obj F) ≫
        (pullbackCompIsoOfEq A ((Category.assoc _ _ _).trans e)).hom.app F :=
  (rfl)

/-- The inverse form of `pullbackCompCompIsoOfEq_hom_app`. -/
theorem pullbackCompCompIsoOfEq_inv_app (e : f ≫ g ≫ h = l) (F : Z.Sheaf A) :
    (pullbackCompCompIsoOfEq A e).inv.app F =
      (pullbackCompIsoOfEq A ((Category.assoc _ _ _).trans e)).inv.app F ≫
        (pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app ((pullback A h).obj F) :=
  (rfl)

/-- For `g ≫ h = k` and `f ≫ k = l`, the identification `f^* g^* h^* F ≅ l^* F` through
`f^* k^* F` is `pullbackCompCompIsoOfEq`. -/
@[reassoc (attr := simp)]
theorem pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app {k : X ⟶ Z} (w : g ≫ h = k)
    (w' : f ≫ k = l) (F : Z.Sheaf A) :
    (pullback A f).map ((pullbackCompIsoOfEq A w).hom.app F) ≫
        (pullbackCompIsoOfEq A w').hom.app F =
      (pullbackCompCompIsoOfEq A (w ▸ w')).hom.app F :=
  (pullbackCompIsoOfEq_hom_app_comp w w' rfl _ F).trans (pullbackCompCompIsoOfEq_hom_app _ F).symm

/-- For `f ≫ g = m` and `m ≫ h = l`, the identification `f^* g^* h^* F ≅ l^* F` through
`m^* h^* F` is `pullbackCompCompIsoOfEq`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_hom_app_comp_hom_app {m : W ⟶ Y} (e : f ≫ g = m) (e' : m ≫ h = l)
    (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq A e).hom.app ((pullback A h).obj F) ≫
        (pullbackCompIsoOfEq A e').hom.app F =
      (pullbackCompCompIsoOfEq A ((Category.assoc _ _ _).symm.trans (e ▸ e'))).hom.app F := by
  subst e
  exact (pullbackCompCompIsoOfEq_hom_app _ F).symm

/-- For `f ≫ g = m`, the inverse of the identification `f^* g^* h^* F ≅ m^* h^* F`, followed by
`pullbackCompCompIsoOfEq`, is the identification `m^* h^* F ≅ l^* F`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app {m : W ⟶ Y}
    (e : f ≫ g = m) (e' : f ≫ g ≫ h = l) (F : Z.Sheaf A) :
    (pullbackCompIsoOfEq A e).inv.app ((pullback A h).obj F) ≫
        (pullbackCompCompIsoOfEq A e').hom.app F =
      (pullbackCompIsoOfEq A (e ▸ (Category.assoc _ _ _).trans e')).hom.app F := by
  subst e
  rw [pullbackCompCompIsoOfEq_hom_app, Iso.inv_hom_id_app_assoc]

/-- For `g ≫ h = k`, `f^*` of the inverse of the identification `g^* h^* F ≅ k^* F`, followed by
`pullbackCompCompIsoOfEq`, is the identification `f^* k^* F ≅ l^* F`. -/
@[reassoc (attr := simp)]
theorem pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app
    {k : X ⟶ Z} (w : g ≫ h = k) (e' : f ≫ g ≫ h = l) (F : Z.Sheaf A) :
    (pullback A f).map ((pullbackCompIsoOfEq A w).inv.app F) ≫
        (pullbackCompCompIsoOfEq A e').hom.app F =
      (pullbackCompIsoOfEq A (w ▸ e')).hom.app F := by
  rw [← pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app w (w ▸ e'),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Triple

/-- For a commutative square `c' ≫ j = ι ≫ c` lying over two factorizations `c ≫ d = a ≫ b` and
`c' ≫ d' = a' ≫ b`, with `ι ≫ a = a'` and `j ≫ d = d'`, the identification
`a'^* b^* F ≅ c'^* d'^* F` through `(a' ≫ b)^* F` is the chain of identifications through
`ι^* a^* b^* F`, `ι^* c^* d^* F` and `c'^* j^* d^* F`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_inv_app_of_comm {P Q R U V W : TopCat.{v}}
    {ι : P ⟶ Q} {a : Q ⟶ R} {a' : P ⟶ R} {b : R ⟶ U} {c : Q ⟶ V} {d : V ⟶ U} {c' : P ⟶ W}
    {d' : W ⟶ U} {j : W ⟶ V} (e : ι ≫ a = a') (hs : c ≫ d = a ≫ b) (ht : c' ≫ d' = a' ≫ b)
    (hj : j ≫ d = d') (hc : c' ≫ j = ι ≫ c) (F : U.Sheaf A) :
    (pullbackCompIsoOfEq A (f := a') (g := b) rfl).hom.app F ≫
        (pullbackCompIsoOfEq A ht).inv.app F =
      (pullbackCompIsoOfEq A e).inv.app ((pullback A b).obj F) ≫
        (pullback A ι).map
          ((pullbackCompIsoOfEq A (f := a) (g := b) rfl).hom.app F ≫
            (pullbackCompIsoOfEq A hs).inv.app F) ≫
        (pullbackCompIsoOfEq A (f := ι) (g := c) rfl).hom.app ((pullback A d).obj F) ≫
        (pullbackCompIsoOfEq A hc).inv.app ((pullback A d).obj F) ≫
        (pullback A c').map ((pullbackCompIsoOfEq A hj).hom.app F) := by
  rw [← Iso.app_inv (pullbackCompIsoOfEq A ht) F, Iso.comp_inv_eq]
  simp only [Functor.map_comp, Category.assoc, Iso.app_hom]
  rw [pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullbackCompIsoOfEq_hom_app_comp_hom_app,
    pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app]

section Square

variable {W : TopCat.{v}} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}

variable (A) in
/-- For a commutative square `f ≫ g = f' ≫ g'` of continuous maps, the identification
`g^* ⋙ f^* ≅ g'^* ⋙ f'^*` of the two iterated pullbacks: both are identified with the pullback
along the common composite by Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
noncomputable def pullbackCompIsoOfComm (w : f ≫ g = f' ≫ g') :
    pullback A g ⋙ pullback A f ≅ pullback A g' ⋙ pullback A f' :=
  pullbackCompIsoOfEq A w ≪≫ (pullbackCompIsoOfEq A rfl).symm

theorem pullbackCompIsoOfComm_def (w : f ≫ g = f' ≫ g') :
    pullbackCompIsoOfComm A w = pullbackCompIsoOfEq A w ≪≫ (pullbackCompIsoOfEq A rfl).symm :=
  (rfl)

/-- The component at a sheaf `F` of `pullbackCompIsoOfComm`: the isomorphism
`f^* g^* F ≅ (f' ≫ g')^* F`, followed by the inverse of `f'^* g'^* F ≅ (f' ≫ g')^* F`. -/
@[simp]
theorem pullbackCompIsoOfComm_hom_app (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) :
    (pullbackCompIsoOfComm A w).hom.app F =
      (pullbackCompIsoOfEq A w).hom.app F ≫ (pullbackCompIsoOfEq A rfl).inv.app F :=
  (rfl)

/-- The inverse form of `pullbackCompIsoOfComm_hom_app`. -/
@[simp]
theorem pullbackCompIsoOfComm_inv_app (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) :
    (pullbackCompIsoOfComm A w).inv.app F =
      (pullbackCompIsoOfEq A rfl).hom.app F ≫ (pullbackCompIsoOfEq A w).inv.app F :=
  (rfl)

/-- The inverse of the identification `f^* g^* F ≅ f'^* g'^* F` of
`TopCat.Sheaf.pullbackCompIsoOfComm` for the square `f ≫ g = f' ≫ g'` is the identification
`f'^* g'^* F ≅ f^* g^* F` for the same square read the other way, `f' ≫ g' = f ≫ g`. -/
theorem pullbackCompIsoOfComm_symm_app (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) :
    (pullbackCompIsoOfComm A w).symm.app F = (pullbackCompIsoOfComm A w.symm).app F := by
  ext : 1
  rw [Iso.app_hom, Iso.symm_hom, Iso.app_hom, pullbackCompIsoOfComm_inv_app,
    pullbackCompIsoOfComm_hom_app, ← cancel_epi ((pullbackCompIsoOfEq A w.symm).inv.app F),
    ← cancel_mono ((pullbackCompIsoOfEq A (f := f) (g := g) rfl).hom.app F),
    reassoc_of% pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq w.symm rfl rfl w F]
  simp

/-- On sections over the preimage of an open set `U` of `Z`, the identification
`f^* g^* F ≅ f'^* g'^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm` sends the image of a section
`t` of `F` over `U` under the unit for `g` and then under the unit for `f` to the image of `t`
under the unit for `g'` and then under the unit for `f'`, restricted along
`f'⁻¹ (g'⁻¹ U) = f⁻¹ (g⁻¹ U)`. -/
theorem pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply
    (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) (U : Opens Z) (t : ToType (F.obj.obj (op U))) :
    ((pullbackCompIsoOfComm A w).hom.app F).hom.app (op ((Opens.map f).obj ((Opens.map g).obj U)))
        ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
          ((pullbackPushforwardUnit g F).app (op U) t)) =
      ((pullback A f').obj ((pullback A g').obj F)).obj.map
          (eqToHom (congrArg (fun φ : W ⟶ Z ↦ op ((Opens.map φ).obj U)) w.symm))
        ((pullbackPushforwardUnit f' ((pullback A g').obj F)).app (op ((Opens.map g').obj U))
          ((pullbackPushforwardUnit g' F).app (op U) t)) := by
  have e := pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply f' g' rfl F U t
  rw [eqToHom_refl, CategoryTheory.Functor.map_id] at e
  rw [pullbackCompIsoOfComm_hom_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ← pullbackPushforwardUnit_comp_app_apply f g w,
    ← e.trans (ConcreteCategory.id_apply _)]
  -- the naturality of the inverse in the open set, stated with explicit objects, since the open
  -- sets `(f ≫ g)⁻¹ U` and `f⁻¹ (g⁻¹ U)` agree only by unfolding
  have hn := ConcreteCategory.congr_hom
    (((pullbackCompIsoOfEq A (f := f') (g := g') rfl).inv.app F).hom.naturality
      (eqToHom (congrArg (fun φ : W ⟶ Z ↦ op ((Opens.map φ).obj U)) w.symm)))
    ((pullbackPushforwardUnit (f' ≫ g') F).app (op U) t)
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hn.trans (ConcreteCategory.comp_apply _ _ _))

/-- The inverse form of
`pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply`: on sections over the
preimage of an open set `U` of `Z`, the inverse of the identification `f^* g^* F ≅ f'^* g'^* F` of
`TopCat.Sheaf.pullbackCompIsoOfComm` sends the image of a section `t` of `F` over `U` under the
unit for `g'` and then under the unit for `f'` to the image of `t` under the unit for `g` and then
under the unit for `f`, restricted along `f⁻¹ (g⁻¹ U) = f'⁻¹ (g'⁻¹ U)`. It is not the forward
lemma for `w.symm` by definition: the two identifications agree only through
`TopCat.Sheaf.pullbackCompIsoOfComm_symm_app`. -/
theorem pullbackCompIsoOfComm_inv_app_hom_app_pullbackPushforwardUnit_app_apply
    (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) (U : Opens Z) (t : ToType (F.obj.obj (op U))) :
    ((pullbackCompIsoOfComm A w).inv.app F).hom.app
        (op ((Opens.map f').obj ((Opens.map g').obj U)))
        ((pullbackPushforwardUnit f' ((pullback A g').obj F)).app (op ((Opens.map g').obj U))
          ((pullbackPushforwardUnit g' F).app (op U) t)) =
      ((pullback A f).obj ((pullback A g).obj F)).obj.map
          (eqToHom (congrArg (fun φ : W ⟶ Z ↦ op ((Opens.map φ).obj U)) w))
        ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
          ((pullbackPushforwardUnit g F).app (op U) t)) := by
  -- by the forward lemma, the image under the units for `g'` and `f'` is the restriction along
  -- `w` of the image under the forward identification of the one for `g` and `f`
  have key : (pullbackPushforwardUnit f' ((pullback A g').obj F)).app (op ((Opens.map g').obj U))
        ((pullbackPushforwardUnit g' F).app (op U) t) =
      ((pullback A f').obj ((pullback A g').obj F)).obj.map
          (eqToHom (congrArg (fun φ : W ⟶ Z ↦ op ((Opens.map φ).obj U)) w))
        (((pullbackCompIsoOfComm A w).hom.app F).hom.app
          (op ((Opens.map f).obj ((Opens.map g).obj U)))
          ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
            ((pullbackPushforwardUnit g F).app (op U) t))) := by
    rw [pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply]
    refine ((ConcreteCategory.id_apply _).symm.trans (ConcreteCategory.congr_hom ?_ _)).trans
      (ConcreteCategory.comp_apply _ _ _)
    -- the two restrictions compose to the restriction along an equality of an open with itself
    exact ((((pullback A f').obj ((pullback A g').obj F)).obj.map_id
      (op ((Opens.map f').obj ((Opens.map g').obj U)))).symm.trans (congrArg _
        ((eqToHom_refl _ _).symm.trans (eqToHom_trans _ _).symm))).trans
      (((pullback A f').obj ((pullback A g').obj F)).obj.map_comp _ _)
  rw [key]
  -- the naturality of the inverse in the open set, stated with explicit objects, since the open
  -- sets `(f' ≫ g')⁻¹ U` and `f'⁻¹ (g'⁻¹ U)` agree only by unfolding
  have hn := ConcreteCategory.congr_hom (((pullbackCompIsoOfComm A w).inv.app F).hom.naturality
      (eqToHom (congrArg (fun φ : W ⟶ Z ↦ op ((Opens.map φ).obj U)) w)))
    (((pullbackCompIsoOfComm A w).hom.app F).hom.app
      (op ((Opens.map f).obj ((Opens.map g).obj U)))
      ((pullbackPushforwardUnit f ((pullback A g).obj F)).app (op ((Opens.map g).obj U))
        ((pullbackPushforwardUnit g F).app (op U) t)))
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hn.trans ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)))
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.hom.app (op ((Opens.map f).obj ((Opens.map g).obj U))))
      ((pullbackCompIsoOfComm A w).hom_inv_id_app F)) _).trans (ConcreteCategory.id_apply _))

/-- On stalks, the identification `f^* g^* F ≅ f'^* g'^* F` of
`TopCat.Sheaf.pullbackCompIsoOfComm` at a point `x` of `W`: read through
`TopCat.Sheaf.stalkPullbackIso` twice on both sides, where the stalks become those of `F` at
`g (f x)` and at `g' (f' x)`, it is the identification `eqToHom` of the stalks of `F` at these
equal points. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app
    (w : f ≫ g = f' ≫ g') (F : Z.Sheaf A) (x : W) :
    (stalkPullbackIso _ g F (f x)).hom ≫ (stalkPullbackIso _ f ((pullback A g).obj F) x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullbackCompIsoOfComm A w).hom.app F).hom =
      eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom w x)) ≫
        (stalkPullbackIso _ g' F (f' x)).hom ≫
          (stalkPullbackIso _ f' ((pullback A g').obj F) x).hom := by
  have h := stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    f g f' g' w rfl F x
  rw [← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq] at h
  rw [pullbackCompIsoOfComm_hom_app, h]
  simp

end Square

end TopCat.Sheaf

end
