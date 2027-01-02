/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Stalks of the restriction of a sheaf to an open subset

Let `U` be an open subset of a topological space `X`, with inclusion `ι : U → X`. This file
compares the stalks of sheaves on `X` with those of their restrictions to `U`
(`TopologicalSpace.Opens.sheafRestrict`).

A morphism of sheaves whose restriction to `U` is an isomorphism
is an isomorphism on the stalks at the points of `U`: at a point `x` of `U`, the open sets
`W ∩ U` for open neighbourhoods `W` of `x` are arbitrarily small neighbourhoods of `x` on which
the morphism is an isomorphism, so
`TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app` applies.
At a point `x` that need not lie in `U`, the unit `F ⟶ ι_* ι^* F` of the adjunction between
restriction and pushforward is still an isomorphism on the stalks at `x` when the restriction maps
of `F` from `V` to `V ⊓ U` are isomorphisms for arbitrarily small open neighbourhoods `V` of `x`:
on such a `V` the unit is that restriction map.
At a point `x` of `U`, the stalk at `x` of the restriction of a sheaf `F` to `U` is the stalk of
`F` at `x`, naturally in `F`: the images in `X` of the open neighbourhoods of `x` in `U` are
cofinal among those of `x` in `X`. So two morphisms of sheaves that agree on `U` up to
isomorphisms of their sources and targets have stalk maps at the points of `U` that are
isomorphisms together.

## Main declarations

* `TopologicalSpace.Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map`: a morphism of sheaves
  that restricts to an isomorphism on `U` induces isomorphisms on the stalks at the points of `U`.
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app`: the
  unit of `sheafRestrictPushforwardAdjunction` at `F` is an isomorphism on the stalks at `x` when
  the restriction maps of `F` from `V` to `V ⊓ U` are isomorphisms for arbitrarily small open
  neighbourhoods `V` of `x`.
* `TopologicalSpace.Opens.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map`: for sheaves valued
  in a concrete category with the usual conditions, a morphism that is an isomorphism on the stalks
  at the points of `U` restricts to an isomorphism on `U`.
* `TopologicalSpace.Opens.sheafRestrictStalkIso`: for a point `x` of `U`, the stalk at `x` of the
  restriction of a sheaf to `U` is isomorphic to its stalk at `x`, compatibly with germs
  (`germ_sheafRestrictStalkIso_hom`, `germ_sheafRestrictStalkIso_inv`) and naturally in the sheaf
  (`sheafRestrictStalkIso_hom_naturality`), and along equalities of sheaves
  (`eqToHom_comp_sheafRestrictStalkIso_hom`). Read through `TopCat.Presheaf.stalkPushforward` and
  `sheafRestrictStalkIso`, the stalk map at `x` of the unit of `sheafRestrictPushforwardAdjunction`
  is the identity (`stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom`).
* `TopologicalSpace.Opens.sheafRestrictStalkMap`: the map on stalks at a point of `U` induced by a
  morphism of the restrictions of two sheaves to `U`, read through `sheafRestrictStalkIso`. It
  acts on germs as the morphism acts on sections (`germ_sheafRestrictStalkMap`), and for the
  restriction of a morphism of sheaves on `X` it is the stalk map of that morphism
  (`sheafRestrictStalkMap_sheafRestrict_map`).
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_iff_of_arrowIso`: two morphisms of sheaves whose
  pullbacks to the slice site over `U` are isomorphic arrows have stalk maps that are
  isomorphisms at the same points of `U`.
* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso` on stalks: read through
  `sheafRestrictStalkIso` and `TopCat.Sheaf.stalkPullbackIso`, it is the identification of
  the stalks at the equal points `f x` and `g x`
  (`stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq`), and
  the identity for the composite written as a bundled continuous map
  (`stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map`). For a
  factorization `q ∘ p` of `U → X → Y`, `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the inverse
  of `pullbackCompSheafRestrictIso` is, on stalks, the identification of the stalks of `F` at the
  equal points `q (p x)` and `f x`
  (`stalkPullbackIso_stalkFunctor_map_pullbackCompIsoOfEq_trans_pullbackCompSheafRestrictIso`).

The proof of `isIso_sheafRestrict_map_of_isIso_stalkFunctor_map` follows that of Mathlib's
`TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`, with its steps taken on the opens of `U`.

`sheafRestrictStalkIso` is built as Mathlib's `AlgebraicGeometry.PresheafedSpace.restrictStalkIso`
and `AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso` are, by
`CategoryTheory.Functor.Final.colimitIso` along the left adjoint
`IsOpenMap.functorNhds` of `IsOpenMap.adjunctionNhds`; it is stated for `Opens.sheafRestrict`
rather than for the restriction of a presheafed space.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

namespace TopologicalSpace.Opens

section Stalks

variable {C : Type u} [Category.{v} C] [Limits.HasColimits C] {X : TopCat.{v}} (U : Opens X)

/-- If a morphism of sheaves `φ` restricts to an isomorphism on an open subset `U`, then it induces
an isomorphism on the stalk at every point of `U`. -/
theorem isIso_stalkFunctor_map_of_isIso_sheafRestrict_map {F G : TopCat.Sheaf C X} (φ : F ⟶ G)
    [IsIso (U.sheafRestrict.map φ)] {x : X} (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map φ.hom) := by
  refine TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app _ fun W hxW ↦ ?_
  -- the image in `X` of `W ∩ U`, seen as an open of `U`
  refine ⟨U.isOpenEmbedding_ofHomVal.functor.obj ((Opens.map U.ofHomVal).obj W),
    Set.image_preimage_subset _ _, ⟨⟨x, hx⟩, hxW, rfl⟩, ?_⟩
  have : IsIso ((U.sheafRestrict.map φ).hom.app (op ((Opens.map U.ofHomVal).obj W))) :=
    inferInstance
  rwa [Opens.sheafRestrict_map_hom_app] at this

/-- Let `F` be a sheaf on `X` and `x` a point of `X`, not necessarily in `U`. If every open
neighbourhood of `x` contains an open neighbourhood `V` of `x` on which the restriction map of `F`
from `V` to `V ⊓ U` is an isomorphism, then the unit `F ⟶ ι_* ι^* F` of
`sheafRestrictPushforwardAdjunction` induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app (F : TopCat.Sheaf C X)
    {x : X} (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧
      IsIso (F.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((U.sheafRestrictPushforwardAdjunction C).unit.app F).hom) := by
  refine TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app _ fun W hxW ↦ ?_
  obtain ⟨V, hVW, hxV, hV⟩ := h W hxW
  refine ⟨V, hVW, hxV, ?_⟩
  have e : F.presheaf.map
        (homOfLE (U.isOpenEmbedding_ofHomVal.isOpenMap.functor_obj_map_obj_le V)).op =
        F.presheaf.map (homOfLE inf_le_left).op ≫
          F.presheaf.map (eqToHom (functor_map_eq_inf U V)).op := by
    rw [← Functor.map_comp, ← op_comp]
    congr 2
  have : IsIso (F.presheaf.map (eqToHom (functor_map_eq_inf U V)).op) := inferInstance
  have : IsIso (F.presheaf.map
      (homOfLE (U.isOpenEmbedding_ofHomVal.isOpenMap.functor_obj_map_obj_le V)).op) :=
    e ▸ IsIso.comp_isIso' hV this
  rw [sheafRestrictPushforwardAdjunction_unit_app_hom_app]
  infer_instance

/-- A morphism of sheaves, valued in a concrete category whose forgetful functor reflects
isomorphisms and preserves limits and filtered colimits, that induces isomorphisms on the stalks at
all points of an open subset `U` restricts to an isomorphism on `U`. -/
theorem isIso_sheafRestrict_map_of_isIso_stalkFunctor_map {FC : C → C → Type*} {CC : C → Type v}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [Limits.HasLimits C]
    [Limits.PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]
    [Limits.PreservesFilteredColimits (forget C)] {F G : TopCat.Sheaf C X} (φ : F ⟶ G)
    (h : ∀ x ∈ U, IsIso ((TopCat.Presheaf.stalkFunctor C x).map φ.hom)) :
    IsIso (U.sheafRestrict.map φ) := by
  refine (Sheaf.isIso_iff_isIso_app _).2 fun V ↦ ?_
  rw [Opens.sheafRestrict_map_hom_app]
  -- `@`: the stalk hypotheses are an instance argument, quantified over the points of an open
  -- that instance search cannot produce from `h`, so they are given as a goal
  refine @TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _
    fun x ↦ ?_
  obtain ⟨y, -, hy⟩ := x.property
  exact h _ (hy ▸ y.property)

/-- For a sheaf `F` on `X` and a point `x` of the open subset `U`, the stalk at `x` of the
restriction of `F` to `U` is isomorphic to the stalk of `F` at `x`, seen as a point of `X`. The
images in `X` of the open neighbourhoods of `x` in `U` are cofinal among the open neighbourhoods
of `x` in `X`, so the colimits that define the two stalks agree. -/
noncomputable def sheafRestrictStalkIso (F : X.Sheaf C) (x : U) :
    TopCat.Presheaf.stalk (X := TopCat.of U) (U.sheafRestrict.obj F).obj x ≅
      F.presheaf.stalk (x : X) :=
  -- `functorNhds x` is a left adjoint, hence initial, so its opposite is final
  haveI := Functor.initial_of_adjunction (U.isOpenEmbedding_ofHomVal.adjunctionNhds x)
  Functor.Final.colimitIso (U.isOpenEmbedding_ofHomVal.functorNhds x).op
    ((OpenNhds.inclusion (x : X)).op ⋙ F.presheaf)

/-- `sheafRestrictStalkIso` sends the germ at `x` of a section of the restriction of `F` over an
open `W` of `U` to the germ at `x` of the same section of `F` over the image of `W` in `X`. -/
-- Not `@[simp]`: the two sides have the same type only by unfolding `Opens.sheafRestrict`.
-- `simp` rewrites with this lemma but then cannot close the goal it leaves.
theorem germ_sheafRestrictStalkIso_hom (F : X.Sheaf C) (W : Opens U) (x : U) (hx : x ∈ W) :
    TopCat.Presheaf.germ (X := TopCat.of U) (U.sheafRestrict.obj F).obj W x hx ≫
        (U.sheafRestrictStalkIso F x).hom =
      F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj W) x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).2 hx) :=
  -- the membership on the right is `apply_mem_functor_obj_iff` and not `⟨x, hx, rfl⟩`, whose type
  -- is the existential that the image unfolds to: `rw` matches lemmas about germs of `F` with
  -- this germ only if that proof has the type that `germ` expects
  haveI := Functor.initial_of_adjunction (U.isOpenEmbedding_ofHomVal.adjunctionNhds x)
  Functor.Final.ι_colimitIso_hom (U.isOpenEmbedding_ofHomVal.functorNhds x).op
    ((OpenNhds.inclusion (x : X)).op ⋙ F.presheaf) (op ⟨W, hx⟩)

/-- `germ_sheafRestrictStalkIso_hom` followed by a morphism `h` out of the stalk of `F`. -/
-- Not `@[simp]`, for the reason given at `germ_sheafRestrictStalkIso_hom`.
theorem germ_sheafRestrictStalkIso_hom_assoc (F : X.Sheaf C) (W : Opens U) (x : U) (hx : x ∈ W)
    {Z : C} (h : F.presheaf.stalk (x : X) ⟶ Z) :
    TopCat.Presheaf.germ (X := TopCat.of U) (U.sheafRestrict.obj F).obj W x hx ≫
        (U.sheafRestrictStalkIso F x).hom ≫ h =
      F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj W) x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).2 hx) ≫ h :=
  -- written out, not generated by `@[reassoc]`: the generated form keeps, as the source of the
  -- composite on the right, the sections of the restriction of `F` over `W`, which are those of
  -- `F` over the image of `W` only by unfolding `Opens.sheafRestrict`, so that lemmas about
  -- germs of `F` do not match that composite under `rw`
  (Category.assoc _ _ _).symm.trans (eq_whisker (germ_sheafRestrictStalkIso_hom U F W x hx) h)

/-- The inverse of `sheafRestrictStalkIso` sends the germ at `x` of a section of `F` over the image
in `X` of an open `W` of `U` to the germ at `x` of the same section of the restriction of `F` over
`W`. The hypothesis is the one that the germ on the left uses, so that a rewrite can read it off
that germ. -/
-- Not `@[simp]`, for the reason given at `germ_sheafRestrictStalkIso_hom`.
theorem germ_sheafRestrictStalkIso_inv (F : X.Sheaf C) (W : Opens U) (x : U)
    (hx : (x : X) ∈ U.isOpenEmbedding_ofHomVal.functor.obj W) :
    F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj W) x hx ≫
        (U.sheafRestrictStalkIso F x).inv =
      TopCat.Presheaf.germ (X := TopCat.of U) (U.sheafRestrict.obj F).obj W x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).1 hx) :=
  (Iso.comp_inv_eq _).2 (germ_sheafRestrictStalkIso_hom U F W x _).symm

/-- `germ_sheafRestrictStalkIso_inv` followed by a morphism `h` out of the stalk at `x` of the
restriction of `F` to `U`. -/
-- Not `@[simp]`, for the reason given at `germ_sheafRestrictStalkIso_hom`.
theorem germ_sheafRestrictStalkIso_inv_assoc (F : X.Sheaf C) (W : Opens U) (x : U)
    (hx : (x : X) ∈ U.isOpenEmbedding_ofHomVal.functor.obj W) {Z : C}
    (h : TopCat.Presheaf.stalk (X := TopCat.of U) (U.sheafRestrict.obj F).obj x ⟶ Z) :
    F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj W) x hx ≫
        (U.sheafRestrictStalkIso F x).inv ≫ h =
      TopCat.Presheaf.germ (X := TopCat.of U) (U.sheafRestrict.obj F).obj W x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).1 hx) ≫ h :=
  -- written out, not generated by `@[reassoc]`: the generated form keeps, as the source of the
  -- composite on the right, the sections of `F` over the image of `W`, which are those of the
  -- restriction of `F` over `W` only by unfolding `Opens.sheafRestrict`, so that lemmas about
  -- germs of the restriction do not match that composite under `rw`
  (Category.assoc _ _ _).symm.trans (eq_whisker (germ_sheafRestrictStalkIso_inv U F W x hx) h)

/-- `sheafRestrictStalkIso` is natural in the sheaf: for a morphism `φ : F ⟶ G` of sheaves on `X`
and a point `x` of `U`, the map on stalks at `x` induced by the restriction of `φ` to `U`, followed
by the isomorphism for `G`, is the isomorphism for `F` followed by the map on stalks at `x`
induced by `φ`. -/
@[reassoc]
theorem sheafRestrictStalkIso_hom_naturality {F G : X.Sheaf C} (φ : F ⟶ G) (x : U) :
    (TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) x).map (U.sheafRestrict.map φ).hom ≫
        (U.sheafRestrictStalkIso G x).hom =
      (U.sheafRestrictStalkIso F x).hom ≫ (TopCat.Presheaf.stalkFunctor C (x : X)).map φ.hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hx ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, germ_sheafRestrictStalkIso_hom,
    germ_sheafRestrictStalkIso_hom_assoc, Opens.sheafRestrict_map_hom_app,
    TopCat.Presheaf.stalkFunctor_map_germ]
  -- `rfl`: the composite on the left keeps, as its objects, the sections of the restrictions of
  -- `F` and `G` over `W`, which are those of `F` and `G` over the image of `W` only by unfolding
  -- `Opens.sheafRestrict`
  rfl

/-- `sheafRestrictStalkIso` commutes with transport along an equality of sheaves `F = G`: the
identification of the stalks at `x` of their restrictions to `U`, followed by the isomorphism for
`G`, is the isomorphism for `F` followed by the identification of their stalks at `x`. -/
@[reassoc]
theorem eqToHom_comp_sheafRestrictStalkIso_hom {F G : X.Sheaf C} (h : F = G) (x : U) :
    eqToHom (congrArg (fun S : X.Sheaf C ↦
        TopCat.Presheaf.stalk (X := TopCat.of U) (U.sheafRestrict.obj S).obj x) h) ≫
        (U.sheafRestrictStalkIso G x).hom =
      (U.sheafRestrictStalkIso F x).hom ≫
        eqToHom (congrArg (fun S : X.Sheaf C ↦ S.presheaf.stalk (x : X)) h) := by
  subst h
  simp

/-- At a point `x` of `U`, the map on stalks of the unit `F ⟶ ι_* ι^* F` of
`sheafRestrictPushforwardAdjunction`, followed by `TopCat.Presheaf.stalkPushforward` for `ι` and
the restriction `ι^* F`, and by `sheafRestrictStalkIso`, is the identity of the stalk of `F` at
`x`. -/
theorem stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom (F : X.Sheaf C)
    (x : U) :
    (TopCat.Presheaf.stalkFunctor C (x : X)).map
        ((U.sheafRestrictPushforwardAdjunction C).unit.app F).hom ≫
      TopCat.Presheaf.stalkPushforward C U.ofHomVal (U.sheafRestrict.obj F).obj x ≫
      (U.sheafRestrictStalkIso F x).hom = 𝟙 _ := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  -- `erw`: the point `ι x` of the pushforward is `x` only by unfolding `Opens.ofHomVal`
  erw [TopCat.Presheaf.stalkPushforward_germ_assoc]
  rw [sheafRestrictPushforwardAdjunction_unit_app_hom_app]
  -- `erw`: the sections of `F|_U` over `ι⁻¹ V` are those of `F` over the image of `ι⁻¹ V` only by
  -- unfolding `Opens.sheafRestrict`, and the two `eqToHom`s are identities for the same reason
  erw [germ_sheafRestrictStalkIso_hom, eqToHom_refl, Category.comp_id, Category.comp_id]
  exact TopCat.Presheaf.germ_res F.presheaf _ _ _

/-- `stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom_assoc
    (F : X.Sheaf C) (x : U) {Z : C} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor C (x : X)).map
        ((U.sheafRestrictPushforwardAdjunction C).unit.app F).hom ≫
      TopCat.Presheaf.stalkPushforward C U.ofHomVal (U.sheafRestrict.obj F).obj x ≫
      (U.sheafRestrictStalkIso F x).hom ≫ h = h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom U F x)
      h).trans (Category.id_comp h)

/-- The map on stalks at a point `x` of `U` induced by a morphism `φ` of the restrictions of `F`
and `G` to `U`, read as a map from the stalk of `F` at `x` to the stalk of `G` at `x` through
the isomorphisms `sheafRestrictStalkIso`. -/
noncomputable def sheafRestrictStalkMap {F G : X.Sheaf C}
    (φ : U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj G) (x : U) :
    F.presheaf.stalk (x : X) ⟶ G.presheaf.stalk (x : X) :=
  (U.sheafRestrictStalkIso F x).inv ≫
    (TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) x).map φ.hom ≫
      (U.sheafRestrictStalkIso G x).hom

theorem sheafRestrictStalkMap_def {F G : X.Sheaf C}
    (φ : U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj G) (x : U) :
    U.sheafRestrictStalkMap φ x =
      (U.sheafRestrictStalkIso F x).inv ≫
        (TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) x).map φ.hom ≫
          (U.sheafRestrictStalkIso G x).hom :=
  (rfl)

/-- For a morphism `φ` of the restrictions of `F` and `G` to `U` and an open `V` of `U`, the
germ of `F` at a point `x` of the image of `V` in `X` followed by `sheafRestrictStalkMap φ x` is
the component of `φ` at `V` followed by the germ of `G` at `x`. -/
-- Not `@[simp]`, for the reason given at `germ_sheafRestrictStalkIso_hom`. The `_assoc` form
-- below is, since its right side is typed so that `simp` can go on rewriting after it.
theorem germ_sheafRestrictStalkMap {F G : X.Sheaf C}
    (φ : U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj G) (V : Opens U) (x : U)
    (hx : (x : X) ∈ U.isOpenEmbedding_ofHomVal.functor.obj V) :
    F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx ≫
        U.sheafRestrictStalkMap φ x =
      φ.hom.app (op V) ≫ G.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx := by
  rw [sheafRestrictStalkMap_def, germ_sheafRestrictStalkIso_inv_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc, germ_sheafRestrictStalkIso_hom]

/-- `germ_sheafRestrictStalkMap` followed by a morphism `k` out of the stalk of `G`. -/
-- Written out, not generated by `@[reassoc]`, with the middle object of the right side pinned to
-- the sections of `G` over the image of `V`, the source of the germ of `G`. Left to elaboration,
-- that object is the sections of the restriction of `G` over `V`, which are the germ's source
-- only by unfolding `Opens.sheafRestrict`; then `simp` and `rw`, which match at implicit
-- transparency, cannot rewrite inside the goal that the lemma leaves.
@[simp]
theorem germ_sheafRestrictStalkMap_assoc {F G : X.Sheaf C}
    (φ : U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj G) (V : Opens U) (x : U)
    (hx : (x : X) ∈ U.isOpenEmbedding_ofHomVal.functor.obj V) {Z : C}
    (k : G.presheaf.stalk (x : X) ⟶ Z) :
    F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx ≫
        U.sheafRestrictStalkMap φ x ≫ k =
      CategoryStruct.comp (Y := G.presheaf.obj (op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
        (φ.hom.app (op V))
        (CategoryStruct.comp (X := G.presheaf.obj (op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
          (G.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx) k) :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (germ_sheafRestrictStalkMap U φ V x hx) k).trans (Category.assoc _ _ _))

/-- For a morphism `f : F ⟶ G` of sheaves on `X` and a point `x` of `U`, the stalk map at `x` of
the restriction of `f` to `U`, read through `sheafRestrictStalkIso`, is the stalk map of `f` at
`x`. -/
@[simp]
theorem sheafRestrictStalkMap_sheafRestrict_map {F G : X.Sheaf C} (f : F ⟶ G) (x : U) :
    U.sheafRestrictStalkMap (U.sheafRestrict.map f) x =
      (TopCat.Presheaf.stalkFunctor C (x : X)).map f.hom := by
  rw [sheafRestrictStalkMap_def, sheafRestrictStalkIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- **Stalk maps of locally isomorphic morphisms.** Let `φ : F ⟶ G` and `ψ : F' ⟶ G'` be
morphisms of sheaves on `X` whose pullbacks to the slice site over `U` are isomorphic as arrows.
Then at every point of `U`, the stalk map of `φ` is an isomorphism if and only if the stalk map
of `ψ` is. -/
theorem isIso_stalkFunctor_map_iff_of_arrowIso {F G F' G' : X.Sheaf C} (φ : F ⟶ G)
    (ψ : F' ⟶ G')
    (e : Arrow.mk (((Opens.grothendieckTopology X).overPullback C U).map φ) ≅
      Arrow.mk (((Opens.grothendieckTopology X).overPullback C U).map ψ))
    (x : X) (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map φ.hom) ↔
      IsIso ((TopCat.Presheaf.stalkFunctor C x).map ψ.hom) := by
  let N := U.sheafRestrictSheafEquivOver (A := C)
  -- the restrictions of `φ` and `ψ` to `U`, read on the slice site, are isomorphic arrows
  let e₀ : Arrow.mk ((U.sheafEquivOver (A := C)).inverse.map (U.sheafRestrict.map φ)) ≅
      Arrow.mk ((U.sheafEquivOver (A := C)).inverse.map (U.sheafRestrict.map ψ)) :=
    Arrow.isoOfNatIso N (Arrow.mk φ) ≪≫ e ≪≫ (Arrow.isoOfNatIso N (Arrow.mk ψ)).symm
  -- so the restrictions themselves are, since `mapArrow` of an equivalence is fully faithful
  let e₁ : Arrow.mk (U.sheafRestrict.map φ) ≅ Arrow.mk (U.sheafRestrict.map ψ) :=
    (Functor.FullyFaithful.ofFullyFaithful
      (U.sheafEquivOver (A := C)).inverse.mapArrow).preimageIso e₀
  -- and the stalk map of a morphism at `x` is that of its restriction to `U`
  let s {F G : X.Sheaf C} (φ : F ⟶ G) :
      Arrow.mk ((TopCat.Presheaf.stalkFunctor C x).map φ.hom) ≅
        Arrow.mk ((TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) ⟨x, hx⟩).map
          (U.sheafRestrict.map φ).hom) :=
    Arrow.isoMk (U.sheafRestrictStalkIso F ⟨x, hx⟩).symm (U.sheafRestrictStalkIso G ⟨x, hx⟩).symm
      (by
        dsimp only [Arrow.mk_hom, Iso.symm_hom]
        rw [Iso.inv_comp_eq, ← sheafRestrictStalkIso_hom_naturality_assoc, Iso.hom_inv_id,
          Category.comp_id])
  exact (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (s φ ≪≫ (TopCat.Sheaf.forget C (TopCat.of U) ⋙
      TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) ⟨x, hx⟩).mapArrow.mapIso e₁ ≪≫ (s ψ).symm)

end Stalks

section PullbackStalks

variable {C : Type v} [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `pullbackCompSheafRestrictIso` on stalks, for an open `U ⊆ X`, a continuous map `f : X → Y`
and a continuous map `g : U → Y` equal to the composite `U → X → Y`. At a point `x` of `U`, read
the stalk of the restriction of `f^* F` to `U` as the stalk of `f^* F` at `x`
(`sheafRestrictStalkIso`), the stalk of `f^* F` at `x` as the stalk of `F` at `f x`, and the stalk
of `g^* F` at `x` as the stalk of `F` at `g x` (`TopCat.Sheaf.stalkPullbackIso`): the map on
stalks of the isomorphism is then the identification of the stalks of `F` at the equal points
`f x` and `g x`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq
    (f : C(X, Y)) (U : Opens (TopCat.of X)) {g : C(U, Y)}
    (hg : U.ofHomVal ≫ TopCat.ofHom f = TopCat.ofHom g) (F : (TopCat.of Y).Sheaf C) (x : U) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) F x).hom ≫
        (U.sheafRestrictStalkIso _ x).inv ≫
        (TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) x).map
          ((U.pullbackCompSheafRestrictIso C (TopCat.ofHom f) hg).hom.app F).hom =
      eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom hg x)) ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom g) F x).hom := by
  obtain rfl : g = f.comp (ContinuousMap.subtypeVal (U : Set X)) :=
    ContinuousMap.ext fun y ↦ (ConcreteCategory.congr_hom hg y).symm
  -- `erw`: the two points `f x` and `g x` of the identification agree only up to unfolding
  erw [eqToHom_refl, Category.id_comp]
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  have hxV : x ∈ (Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X))))).obj V :=
    hV
  -- `erw`: the point `TopCat.ofHom (f.comp (ContinuousMap.subtypeVal U)) x` is `f x` only up to
  -- unfolding
  erw [TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc,
    TopCat.Sheaf.germ_stalkPullbackIso_hom
      (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X)))) F x V hV]
  rw [← TopCat.Presheaf.germ_res_assoc _
      (homOfLE (by rintro _ ⟨_, hy, rfl⟩; exact hy) :
        U.isOpenEmbedding_ofHomVal.functor.obj
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X))))).obj V) ⟶
        (Opens.map (TopCat.ofHom f)).obj V) (x : X) ⟨x, hxV, rfl⟩]
  -- `erw`: the opens of `TopCat.of X` in the goal carry the topology of `X`, and those of the germ
  -- lemma the topology `(TopCat.of X).str`, which agree only up to unfolding
  erw [germ_sheafRestrictStalkIso_inv_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  -- the germ lemma reads the sections of `F` over the image of the open as sections of the
  -- restriction of `F` by definition; the unit lemma does so by the `eqToHom` of
  -- `sheafRestrict_obj_obj_obj'`, which `eqToHom_sheafRestrict_obj_obj_obj'_comp` removes
  refine Eq.trans ?_ (pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app_assoc
    (TopCat.ofHom f) U (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X)))) hg F V
    (TopCat.Presheaf.germ (X := TopCat.of U) _ _ x hxV))
  exact whisker_eq _ (whisker_eq _ (U.eqToHom_sheafRestrict_obj_obj_obj'_comp _ _ _).symm)

/-- `pullbackCompSheafRestrictIso` on stalks, for the composite `g : U → X → Y` of the inclusion
of an open `U ⊆ X` with a continuous map `f : X → Y`. At a point `x` of `U`, read the stalk of
the restriction of `f^* F` to `U` as the stalk of `f^* F` at `x` (`sheafRestrictStalkIso`), and
the stalks of `f^* F` and `g^* F` at `x` as the stalk of `F` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`): the map on stalks of the isomorphism is then the identity of
that stalk. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map
    (f : C(X, Y)) (U : Opens (TopCat.of X)) (F : (TopCat.of Y).Sheaf C) (x : U) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) F x).hom ≫
        (U.sheafRestrictStalkIso _ x).inv ≫
        (TopCat.Presheaf.stalkFunctor C (X := TopCat.of U) x).map
          ((U.pullbackCompSheafRestrictIso C (TopCat.ofHom f)
            (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X)))) rfl).hom.app
              F).hom =
      (TopCat.Sheaf.stalkPullbackIso
        _ (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set X)))) F x).hom := by
  have h := stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq
    f U (g := f.comp (ContinuousMap.subtypeVal (U : Set X))) rfl F x
  -- `erw`: the two points `f x` and `g x` of the identification agree only up to unfolding
  erw [eqToHom_refl, Category.id_comp] at h
  exact h

/-- `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the inverse of `pullbackCompSheafRestrictIso`,
on stalks. Let `U ⊆ X` be open, `f : X → Y` and `p : U → W` continuous, and `q : W ⟶ Y` a continuous
map with `q ∘ p` equal to the composite `U → X → Y`. For a sheaf `F` on `Y`, the composite
isomorphism `p^* q^* F ≅ (q ∘ p)^* F ≅ (f^* F)|_U` acts on stalks at a point `x` of `U` as
follows: after `TopCat.Sheaf.stalkPullbackIso` for `p` and `q^* F`, its map, followed by
`sheafRestrictStalkIso` and the inverse of `stalkPullbackIso` for `f` and `F`, is the inverse of
`stalkPullbackIso` for `q` and `F` at `p x`, then the identification of the stalks of `F` at the
equal points `q (p x)` and `f x`. -/
@[reassoc]
theorem stalkPullbackIso_stalkFunctor_map_pullbackCompIsoOfEq_trans_pullbackCompSheafRestrictIso
    {W : TopCat.{u}} (f : C(X, Y)) (U : Opens (TopCat.of X)) (p : C(U, W))
    (q : W ⟶ TopCat.of Y)
    (hpq : TopCat.ofHom p ≫ q = U.ofHomVal ≫ TopCat.ofHom f)
    (F : (TopCat.of Y).Sheaf C) (x : U) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom p) ((TopCat.Sheaf.pullback C q).obj F) x).hom ≫
        (TopCat.Presheaf.stalkFunctor C x).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq C rfl).app F ≪≫
            ((U.pullbackCompSheafRestrictIso C (TopCat.ofHom f) hpq.symm).app F).symm).hom.hom ≫
        (U.sheafRestrictStalkIso ((TopCat.Sheaf.pullback C (TopCat.ofHom f)).obj F) x).hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) F x).inv =
      (TopCat.Sheaf.stalkPullbackIso _ q F (p x)).inv ≫
        eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom hpq x)) := by
  -- the stalk map of the inverse composite, read through the same identifications, is
  -- `stalkPullbackIso` along `q` and then along `p`
  have K :=
    stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
      f U hpq.symm F x ((TopCat.Presheaf.stalkFunctor C x).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq C (f := TopCat.ofHom p) (g := q) rfl).inv.app
          F).hom)
  -- `K` writes the composite as `TopCat.ofHom` of the composite of continuous maps, so the lemma
  -- is the one for any map equal to `TopCat.ofHom p ≫ q`
  rw [
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq,
    eqToHom_trans_assoc] at K
  -- the stalk maps of the composite and of its inverse cancel
  have hΦ := Functor.map_inv_hom' (sheafToPresheaf _ _ ⋙ TopCat.Presheaf.stalkFunctor C x)
    ((TopCat.Sheaf.pullbackCompIsoOfEq C (f := TopCat.ofHom p) (g := q) rfl).app F ≪≫
      ((U.pullbackCompSheafRestrictIso C (TopCat.ofHom f) hpq.symm).app F).symm)
  rw [Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_map,
    Iso.trans_inv, Iso.symm_inv, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    Category.assoc] at hΦ
  -- `K` solved for the two `stalkPullbackIso`s, with its terms written as in `hΦ` and in the
  -- goal: they agree with those of `K` up to unfolding (`Iso.app_hom`)
  have hK : (TopCat.Sheaf.stalkPullbackIso _ q F (p x)).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom p) ((TopCat.Sheaf.pullback C q).obj F)
        x).hom =
      eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom hpq x)) ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) F x).hom ≫
      (U.sheafRestrictStalkIso ((TopCat.Sheaf.pullback C (TopCat.ofHom f)).obj F) x).inv ≫
      (TopCat.Presheaf.stalkFunctor C x).map
        ((U.pullbackCompSheafRestrictIso C (TopCat.ofHom f) hpq.symm).app F).hom.hom ≫
      (TopCat.Presheaf.stalkFunctor C x).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq C (f := TopCat.ofHom p) (g := q) rfl).app F).inv.hom :=
    (eqToHom_comp_iff _ _ _).1 K.symm
  refine (Iso.eq_inv_comp _).2 ?_
  -- The goal is not type correct at reducible transparency, so `hK` and `hΦ` cannot be used by
  -- `rw` or `simp` in it; they are used through this statement about arbitrary morphisms.
  have key : ∀ {A A' B Y Y' Z Z' : C} (hA : A = A') (p₁ : A ⟶ Y') (p₂ : Y' ⟶ Y)
      (P : A' ≅ B) (Q : Z ≅ B) (n₁ : Z ⟶ Z') (n₂ : Z' ⟶ Y) (m : Y ⟶ Z),
      p₁ ≫ p₂ = eqToHom hA ≫ P.hom ≫ Q.inv ≫ n₁ ≫ n₂ → n₁ ≫ n₂ ≫ m = 𝟙 Z →
        p₁ ≫ p₂ ≫ m ≫ Q.hom ≫ P.inv = eqToHom hA := by
    intro _ _ _ _ _ _ _ _ p₁ p₂ _ _ _ _ _ hp hn
    rw [← Category.assoc p₁, hp]
    simp [reassoc_of% hn]
  exact key _ _ _ _ _ _ _ _ hK hΦ

end PullbackStalks

end TopologicalSpace.Opens

end
