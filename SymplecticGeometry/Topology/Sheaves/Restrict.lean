/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sheaves.Over
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.Sheaves.PullbackComp
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Sheaves.Stalks
import SymplecticGeometry.CategoryTheory.Adjunction.Unique
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Restricting sheaves to an open subset

Let `U` be an open subset of a topological space `X`, with inclusion `ι : U → X`. For a sheaf `G`
on `U`, the sections of `ι_* G` on an open `W ⊆ X` are `G(ι⁻¹ W)`, and restricting `ι_* G` back to
`U` evaluates them on the images `ι(V)` of opens `V ⊆ U`. Since `ι` is injective, `ι⁻¹(ι(V)) = V`,
so the restriction of `ι_* G` to `U` is `G` again. This file records this as a natural
isomorphism, first for any open embedding in place of `ι`.

More generally, for a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, restricting the pushforward
`f_* G` to `U` is pushing forward the restriction of `G` to `f⁻¹(U)` along the restriction
`f⁻¹(U) → U` of `f` (`TopologicalSpace.Opens.ofHomRestrictPreimage`), naturally in `G`.

The file also compares stalks: a morphism of sheaves whose restriction to `U` is an isomorphism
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

* `Topology.IsOpenEmbedding.functorCompMapIso`: for an open embedding `f`, taking images under `f`
  and then preimages is isomorphic to the identity functor on opens.
* `Topology.IsOpenEmbedding.pushforwardCompSheafPushforwardIso`: for an open embedding `f`, the
  pushforward of sheaves along `f` followed by the pushforward along the image functor of `f` is
  isomorphic to the identity functor, with its components on opens.
* `Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso`: for an open embedding `f`, Mathlib's
  naive pullback `IsOpenEmbedding.sheafPullback` followed by the pushforward along the
  homeomorphism `X ≅ f(X)` is isomorphic to restriction to `f(X)`, with its components on opens.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIso`: its case of the inclusion
  `Opens.ofHomVal : TopCat.of U ⟶ X`, written as `TopCat.ofHom` of `Subtype.val` as in
  `Opens.sheafRestrict`: the composite of the pushforward of sheaves along it with
  `U.sheafRestrict`.
* `TopologicalSpace.Opens.sheafRestrictPushforwardIso`: its component at a sheaf `G` on `U`, with
  its components on opens (`sheafRestrictPushforwardIso_hom_hom_app`,
  `sheafRestrictPushforwardIso_inv_hom_app`) and its naturality
  (`sheafRestrictPushforwardIso_hom_naturality`).
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`: for a continuous map
  `f : X ⟶ Y` and an open `U ⊆ Y`, the pushforward along `f` followed by restriction to `U` is
  isomorphic to restriction to `f⁻¹(U)` followed by the pushforward along `f⁻¹(U) → U`, with its
  components on opens (`pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app`).
* `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`: restriction of sheaves to `U` is left
  adjoint to the pushforward along the inclusion `TopCat.of U ⟶ X`, so that both functors meet in
  the sheaves on `TopCat.of U`. On an open `W` of `X`, its unit is a restriction map of `F`
  followed by two `eqToHom`s (`sheafRestrictPushforwardAdjunction_unit_app_hom_app`), so that
  composites with it reassociate without unfolding. Its counit is
  `pushforwardCompSheafRestrictIso` (`sheafRestrictPushforwardAdjunction_counit`), so the
  restriction to `U` of the morphism `F ⟶ ι_* G` that it attaches to a morphism of restrictions to
  `U` gives that morphism back
  (`sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom`).
* `TopologicalSpace.Opens.sheafRestrictPushforwardIsoPushforwardInclusion`: for opens `U ≤ V`, the
  restriction to `V` of the pushforward of a sheaf along `U → X` is its pushforward along `U → V`,
  naturally in the sheaf (`sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality`). Read
  through it, the restriction to `V` of the morphism that the adjunction attaches to `g` is the
  restricted unit followed by the pushforward of `g` along `U → V`
  (`sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom`).
* `IsOpen.sheafRestrictPushforwardIso`, `IsOpen.sheafRestrictPushforwardAdjunction` and
  `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`, with the lemmas above about them: the
  same for an open subset `s` given as a set with `hs : IsOpen s`, restricting to the open
  `⟨s, hs⟩` and pushing forward along `TopCat.ofHom (ContinuousMap.subtypeVal s)` in place of
  `TopCat.ofHom` of `Subtype.val` on `⟨s, hs⟩`. The first two are the declarations for `⟨s, hs⟩`,
  as their `_def` lemmas say; the third, like the one for opens, is `sheafRestrictPushforwardIso`
  of `V` at the pushforward along `s → V`, as its `_def` lemma says.
  On an open `W` of `X`, the morphism that `IsOpen.sheafRestrictPushforwardAdjunction` attaches to
  `α : F|_s ⟶ G` is a restriction map of `F` followed by a component of `α`
  (`IsOpen.sheafRestrictPushforwardAdjunction_homEquiv_apply_hom_app`), written with the
  `eqToHom`s of `TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` and
  `TopCat.Sheaf.pushforward_obj_obj_obj` (from `Pushforward.lean`), so that composites with it
  reassociate without unfolding.
  The unit is written the same way, as a restriction map of `F` followed by these two
  `eqToHom`s (`IsOpen.sheafRestrictPushforwardAdjunction_unit_app_hom_app`), as for opens.
* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`: for a continuous map `f : X ⟶ Y`, the
  sheaf pullback along `f` followed by restriction to `U` is the pullback along any map equal to
  `U → X → Y`, by uniqueness of left adjoints, with its action on images of sections under the
  units
  (`pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app`). On stalks, read
  through `sheafRestrictStalkIso` and `TopCat.Sheaf.stalkPullbackIso`, it is the identification of
  the stalks at the equal points `f x` and `g x`
  (`stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq`), and
  the identity for the composite written as a bundled continuous map
  (`stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map`). For a
  factorization `q ∘ p` of `U → X → Y`, `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the inverse
  of `pullbackCompSheafRestrictIso` is, on stalks, the identification of the stalks of `F` at the
  equal points `q (p x)` and `f x`
  (`stalkPullbackIso_stalkFunctor_map_pullbackCompIsoOfEq_trans_pullbackCompSheafRestrictIso`).
* `TopologicalSpace.Opens.pullbackCompSheafRestrictIsoRestrictPreimage`: for a continuous map
  `f : X ⟶ Y` and an open `V ⊆ Y`, the pullback along `f` followed by restriction to `f⁻¹(V)` is
  isomorphic to restriction to `V` followed by the pullback along `f⁻¹(V) → V`.
* `TopologicalSpace.Opens.sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp`: the
  component at `F` of the inverse of Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso`,
  which compares the two left adjoints of `ι_*`, is the restriction to `U` of the unit
  `F ⟶ ι_* ι^* F` of the pullback, followed by `sheafRestrictPushforwardIso`; so that composite is
  natural in `F` (`sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality`).
* `TopologicalSpace.Opens.constantSheafCompSheafRestrictIso`: restricting a constant sheaf on `X`
  to `U` gives the constant sheaf on `U` with the same value, naturally in the value.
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
  (`sheafRestrictStalkIso_hom_naturality`).
* `TopologicalSpace.Opens.sheafRestrictStalkMap`: the map on stalks at a point of `U` induced by a
  morphism of the restrictions of two sheaves to `U`, read through `sheafRestrictStalkIso`. It
  acts on germs as the morphism acts on sections (`germ_sheafRestrictStalkMap`), and for the
  restriction of a morphism of sheaves on `X` it is the stalk map of that morphism
  (`sheafRestrictStalkMap_sheafRestrict_map`).
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_iff_of_arrowIso`: two morphisms of sheaves whose
  pullbacks to the slice site over `U` are isomorphic arrows have stalk maps that are
  isomorphisms at the same points of `U`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff`: a sheaf on `X` is
  locally constant, in the sense of Tau Ceti's `CategoryTheory.Sheaf.IsLocallyConstantIn`, if and
  only if every point has an open neighbourhood `U` on which its restriction is isomorphic to the
  restriction of a constant sheaf; `locallyConstantSieve_opensGrothendieckTopology_iff` says the
  same of a single inclusion `V ⟶ U`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff'` and
  `locallyConstantSieve_opensGrothendieckTopology_iff'`: the same, with the constant sheaf on the
  smaller open in place of the restriction of the constant sheaf on `X`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.pullback`: the pullback of a locally constant sheaf
  along a continuous map is locally constant, with values in the same object property.

The isomorphism is built, like Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`,
from Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousComp'`, applied to
`functorCompMapIso`; Tau Ceti's `Topology.IsOpenEmbedding.overPullbackSheafCongrIso` follows
the same pattern. The components of `functorCompMapIso` are those of the counit of Tau Ceti's
`Topology.IsOpenEmbedding.overEquivalence`, given by Mathlib's
`TopologicalSpace.Opens.map_functor_eq'`.

The two lemmas on local constancy are the counterparts, for the site of opens, of Tau Ceti's
`CategoryTheory.Sheaf.locallyConstantSieve_smallEtaleTopology_iff` and
`CategoryTheory.Sheaf.isLocallyConstantIn_smallEtaleTopology_iff`, and their proofs follow the
same steps: Mathlib's `TopologicalSpace.Opens.sheafRestrictSheafEquivOver` takes the place of the
equivalence between sheaves over an étale `V` and étale sheaves on `V`.
The primed forms pass through `constantSheafCompSheafRestrictIso`, which plays the part of Tau
Ceti's `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackConstantSheafIso` there. Unlike that
isomorphism, which Tau Ceti obtains from `CategoryTheory.Functor.sheafPullbackConstantSheafIso`,
it is built directly by the uniqueness of left adjoints: the constant sheaf functor on `X`
followed by restriction to `U`, and the constant sheaf functor on `U`, are both left adjoint to
taking sections over `U`.

The proof of `IsLocallyConstantIn.pullback` adapts that of Tau Ceti's
`CategoryTheory.Sheaf.IsLocallyConstantIn.smallEtalePullback`, with the preimage `f⁻¹(V)` of an
open `V` of `Y` in place of the fibre product of an étale `V ⟶ Y` with `f`. On `f⁻¹(V)`, the
restriction of `f^* F` is the pullback along `f⁻¹(V) → V` of the restriction of `F` to `V`, by
`pullbackCompSheafRestrictIsoRestrictPreimage`, which is built from `pullbackCompSheafRestrictIso`,
`TopCat.Sheaf.pullbackCompIsoOfEq` and Mathlib's
`Topology.IsOpenEmbedding.sheafPullbackIso`, and
the pullback of a constant sheaf is constant by Tau Ceti's
`CategoryTheory.Functor.sheafPullbackConstantSheafIso`.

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

namespace Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)

/-- For an open embedding `f : X ⟶ Y`, taking the preimage under `f` of the image of an open of `X`
gives back that open. -/
def functorCompMapIso : hf.functor ⋙ Opens.map f ≅ 𝟭 (Opens X) :=
  NatIso.ofComponents (fun V ↦ eqToIso (Opens.map_functor_eq' f hf V))

section Pushforward

variable (A : Type v) [Category.{w} A]

/-- For an open embedding `f : X ⟶ Y`, pushing a sheaf on `X` forward along `f` and then pulling
it back along the image functor `hf.functor` gives back that sheaf, naturally in the sheaf. -/
noncomputable def pushforwardCompSheafPushforwardIso :
    TopCat.Sheaf.pushforward A f ⋙ hf.functor.sheafPushforwardContinuous A
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ≅ 𝟭 (X.Sheaf A) :=
  Functor.sheafPushforwardContinuousComp' hf.functorCompMapIso A _ _ _ ≪≫
    Functor.sheafPushforwardContinuousId _ _

variable {A}

/-- On an open `V` of `X`, the isomorphism `pushforwardCompSheafPushforwardIso` at a sheaf `G` is
the restriction map of `G` along the equality of `V` with the preimage of its image. -/
@[simp]
lemma pushforwardCompSheafPushforwardIso_hom_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    ((hf.pushforwardCompSheafPushforwardIso A).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (Opens.map_functor_eq' f hf V).symm).op := by
  exact (Category.comp_id _).trans
    (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _)

/-- On an open `V` of `X`, the inverse of `pushforwardCompSheafPushforwardIso` at a sheaf `G` is
the restriction map of `G` along the equality of the preimage of the image of `V` with `V`. -/
@[simp]
lemma pushforwardCompSheafPushforwardIso_inv_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    ((hf.pushforwardCompSheafPushforwardIso A).inv.app G).hom.app (op V) =
      G.obj.map (eqToHom (Opens.map_functor_eq' f hf V)).op := by
  exact (Category.id_comp _).trans
    (Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ _ _)

end Pushforward

section SheafPullback

variable (C : Type v) [Category.{u} C]

/-- For an open embedding `f : X ⟶ Y`, the naive pullback `IsOpenEmbedding.sheafPullback` along
`f`, followed by the pushforward along the homeomorphism `X ≅ f(X)`, is the restriction of sheaves
to the open subset `f(X)` of `Y`, naturally in the sheaf. -/
noncomputable def sheafPullbackCompPushforwardIso :
    hf.sheafPullback C ⋙ TopCat.Sheaf.pushforward C hf.isoFunctorObjTop.hom ≅
      (hf.isOpenMap.functor.obj ⊤).sheafRestrict :=
  Functor.sheafPushforwardContinuousComp' (F := Opens.map hf.isoFunctorObjTop.hom)
    (G := hf.functor)
    (FG := (hf.isOpenMap.functor.obj ⊤).isOpenEmbedding_ofHomVal.functor)
    (NatIso.ofComponents fun V ↦ eqToIso (hf.functor_obj_map_isoFunctorObjTop_hom V)) _ _ _ _

variable {C}

/-- On an open `V` of `f(X)`, the isomorphism `sheafPullbackCompPushforwardIso` at a sheaf `G` on
`Y` is the restriction map of `G` along the equality of the image of `V` in `Y` with the image
under `f` of its preimage in `X`. -/
@[simp]
lemma sheafPullbackCompPushforwardIso_hom_app_hom_app (G : Y.Sheaf C)
    (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    ((hf.sheafPullbackCompPushforwardIso C).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (hf.functor_obj_map_isoFunctorObjTop_hom V).symm).op := by
  exact Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _

/-- On an open `V` of `f(X)`, the inverse of `sheafPullbackCompPushforwardIso` at a sheaf `G` on
`Y` is the restriction map of `G` along the equality of the image under `f` of the preimage of `V`
in `X` with the image of `V` in `Y`. -/
@[simp]
lemma sheafPullbackCompPushforwardIso_inv_app_hom_app (G : Y.Sheaf C)
    (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    ((hf.sheafPullbackCompPushforwardIso C).inv.app G).hom.app (op V) =
      G.obj.map (eqToHom (hf.functor_obj_map_isoFunctorObjTop_hom V)).op := by
  exact Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ _ _

end SheafPullback

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

section SheafRestrict

variable {X : TopCat.{u}} (U : Opens X) {A : Type v} [Category.{w} A]

/-- The sections of the restriction of a sheaf `F` to `U` over an open `V` of `U` are the sections
of `F` over the image of `V` in `X`. Unlike Mathlib's `Opens.sheafRestrict_obj_obj_obj`, the image
is taken along `Opens.isOpenEmbedding_ofHomVal`, so that this equation type-checks without
unfolding `Opens.sheafRestrict` and can serve as the proof of an `eqToHom`. -/
lemma sheafRestrict_obj_obj_obj' (F : Sheaf (Opens.grothendieckTopology X) A) (V : Opens U) :
    (U.sheafRestrict.obj F).obj.obj (op V) =
      F.obj.obj (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) :=
  (rfl)

/-- The `eqToHom` of `Opens.sheafRestrict_obj_obj_obj'` is an identity: followed by a morphism `g`
out of the sections of `F` over the image of `V`, it gives `g`, now read as a morphism out of the
sections of the restriction of `F` over `V`. -/
lemma eqToHom_sheafRestrict_obj_obj_obj'_comp (F : Sheaf (Opens.grothendieckTopology X) A)
    (V : Opens U) {Z : A}
    (g : F.obj.obj (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) ⟶ Z) :
    eqToHom (U.sheafRestrict_obj_obj_obj' F V) ≫ g = g :=
  (eq_whisker (eqToHom_refl _ _) g).trans (Category.id_comp g)

/-- The `eqToHom` of `Opens.sheafRestrict_obj_obj_obj'`, read from the sections of `F` over the
image of `V` to those of the restriction of `F` over `V`, is an identity: after a morphism `g` into
the sections of `F` over the image of `V`, it gives `g`, now read as a morphism into the sections
of the restriction of `F` over `V`. -/
lemma comp_eqToHom_sheafRestrict_obj_obj_obj'_symm (F : Sheaf (Opens.grothendieckTopology X) A)
    (V : Opens U) {Z : A}
    (g : Z ⟶ F.obj.obj (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) :
    g ≫ eqToHom (U.sheafRestrict_obj_obj_obj' F V).symm = g :=
  (whisker_eq g (eqToHom_refl _ _)).trans (Category.comp_id g)

/-- In a concrete category, the `eqToHom` of `Opens.sheafRestrict_obj_obj_obj'` acts as the
identity on sections: it sends a section `s` of the restriction of `F` over `V` to `s`, now read
as a section of `F` over the image of `V` in `X`. -/
@[simp]
lemma eqToHom_sheafRestrict_obj_obj_obj'_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    (F : Sheaf (Opens.grothendieckTopology X) A) (V : Opens U)
    (s : ToType ((U.sheafRestrict.obj F).obj.obj (op V))) :
    eqToHom (U.sheafRestrict_obj_obj_obj' F V) s = s :=
  (ConcreteCategory.congr_hom (eqToHom_refl _ _) s).trans (ConcreteCategory.id_apply s)

end SheafRestrict

variable {X : TopCat.{u}} (U : Opens X) (A : Type v) [Category.{w} A]

/-- Restricting to an open subset `U` the pushforward of a sheaf on `U` along the inclusion gives
back that sheaf, naturally in the sheaf. -/
noncomputable def pushforwardCompSheafRestrictIso :
    TopCat.Sheaf.pushforward A U.ofHomVal ⋙
      U.sheafRestrict ≅ 𝟭 ((TopCat.of U).Sheaf A) :=
  U.isOpenEmbedding_ofHomVal.pushforwardCompSheafPushforwardIso A

variable {A}

/-- The restriction to an open subset `U` of the pushforward of a sheaf `G` on `U` along the
inclusion is isomorphic to `G`. -/
noncomputable def sheafRestrictPushforwardIso (G : (TopCat.of U).Sheaf A) :
    U.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A U.ofHomVal).obj G) ≅ G :=
  (U.pushforwardCompSheafRestrictIso A).app G

/-- On an open `V` of `U`, the isomorphism `sheafRestrictPushforwardIso` is the restriction map of
`G` along the equality of `V` with the preimage of its image. The sections of the restriction over
`V` are those of the pushforward over the image of `V` by `sheafRestrict_obj_obj_obj'`, and these
are the sections of `G` over the preimage of that image by `TopCat.Sheaf.pushforward_obj_obj_obj`;
the two `eqToHom`s make both sides have the same type without unfolding `Opens.sheafRestrict` or
the pushforward, so that composites with this map reassociate after a rewrite. -/
@[simp]
lemma sheafRestrictPushforwardIso_hom_hom_app (G : (TopCat.of U).Sheaf A) (V : Opens U) :
    (U.sheafRestrictPushforwardIso G).hom.hom.app (op V) =
      eqToHom (U.sheafRestrict_obj_obj_obj' _ V) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj U.ofHomVal G
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) ≫
        G.obj.map (eqToHom (map_functor_eq' _ U.isOpenEmbedding_ofHomVal V).symm).op := by
  -- both `eqToHom`s are identities: removing them leaves Mathlib's description of the component
  rw [eqToHom_sheafRestrict_obj_obj_obj'_comp, TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp]
  exact U.isOpenEmbedding_ofHomVal.pushforwardCompSheafPushforwardIso_hom_app_hom_app G V

/-- On an open `V` of `U`, the inverse of `sheafRestrictPushforwardIso` is the restriction map of
`G` along the equality of the preimage of the image of `V` with `V`, followed by the `eqToHom`s of
`TopCat.Sheaf.pushforward_obj_obj_obj` and `sheafRestrict_obj_obj_obj'`, as in
`sheafRestrictPushforwardIso_hom_hom_app`. -/
@[simp]
lemma sheafRestrictPushforwardIso_inv_hom_app (G : (TopCat.of U).Sheaf A) (V : Opens U) :
    (U.sheafRestrictPushforwardIso G).inv.hom.app (op V) =
      G.obj.map (eqToHom (map_functor_eq' _ U.isOpenEmbedding_ofHomVal V)).op ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj U.ofHomVal G
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ V).symm := by
  -- both `eqToHom`s are identities: removing them leaves Mathlib's description of the component
  rw [← Category.assoc, comp_eqToHom_sheafRestrict_obj_obj_obj'_symm,
    TopCat.Sheaf.comp_eqToHom_pushforward_obj_obj_obj_symm]
  exact U.isOpenEmbedding_ofHomVal.pushforwardCompSheafPushforwardIso_inv_app_hom_app G V

/-- The isomorphism `sheafRestrictPushforwardIso` is natural in the sheaf on `U`. -/
@[reassoc]
lemma sheafRestrictPushforwardIso_hom_naturality {G G' : (TopCat.of U).Sheaf A} (g : G ⟶ G') :
    U.sheafRestrict.map ((TopCat.Sheaf.pushforward A U.ofHomVal).map g) ≫
        (U.sheafRestrictPushforwardIso G').hom =
      (U.sheafRestrictPushforwardIso G).hom ≫ g :=
  (U.pushforwardCompSheafRestrictIso A).hom.naturality g

section RestrictPreimage

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) (A : Type v) [Category.{w} A]

/-- For a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, pushing a sheaf forward along `f` and
restricting it to `U` is the same as restricting it to `f⁻¹(U)` and pushing it forward along the
restriction `f⁻¹(U) → U` of `f`, naturally in the sheaf: both give the sections over the preimage
in `X` of an open of `U`. -/
noncomputable def pushforwardCompSheafRestrictIsoRestrictPreimage :
    TopCat.Sheaf.pushforward A f ⋙ U.sheafRestrict ≅
      ((Opens.map f).obj U).sheafRestrict ⋙
        TopCat.Sheaf.pushforward A (U.ofHomRestrictPreimage f) :=
  -- both composites of functors on opens send `V ⊆ U` to `f⁻¹(V)`
  Functor.sheafPushforwardContinuousComp' (F := U.isOpenEmbedding_ofHomVal.functor)
    (G := Opens.map f)
    (NatIso.ofComponents (fun V ↦ eqToIso (by
      ext1
      simp only [Functor.comp_obj, IsOpenMap.coe_functor_obj, Opens.map_coe]
      exact (Set.image_val_preimage_restrictPreimage (f := f) (t := (U : Set Y))
        (u := (V : Set U))).symm)) (by intros; rfl)) A _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ A _ _ _).symm

/-- On an open `V` of `U`, the isomorphism `pushforwardCompSheafRestrictIsoRestrictPreimage` at a
sheaf `G` on `X` is the restriction map of `G` along the equality of the two descriptions of the
preimage of `V` in `X`. -/
@[simp]
lemma pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app (G : X.Sheaf A)
    (V : Opens U) :
    ((pushforwardCompSheafRestrictIsoRestrictPreimage f U A).hom.app G).hom.app (op V) =
      G.obj.map (homOfLE (by
        rintro x ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩) :
          (((Opens.map f).obj U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
            ((Opens.map (U.ofHomRestrictPreimage f)).obj V)) ⟶
          (Opens.map f).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)).op := by
  rw [pushforwardCompSheafRestrictIsoRestrictPreimage]
  -- `erw`: the instances of continuity in the statement are those of `Opens.sheafRestrict`, which
  -- agree with those of the definition only up to unfolding
  erw [Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.comp_id, Functor.sheafPushforwardContinuousComp_hom_app_hom_app, Category.id_comp,
    Functor.sheafPushforwardContinuousIso_hom, Functor.sheafPushforwardContinuousNatTrans_app_hom]
  -- `homOfLE` and `eqToHom` of the same inclusion of opens agree by definition
  rfl

/-- The preimage of an open `V` of `U` under the restriction `f⁻¹(U) → U` of `f` lies in the
preimage under the inclusion `f⁻¹(U) → X` of `f⁻¹(V)`. -/
theorem map_restrictPreimage_obj_le (V : Opens U) :
    (Opens.map (U.ofHomRestrictPreimage f)).obj V ≤
      (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal ((Opens.map f).obj U : Set X)))).obj
        ((Opens.map f).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) :=
  fun _ hw ↦ ⟨_, hw, rfl⟩

end RestrictPreimage

section ConstantSheaf

variable {X : TopCat.{u}} (U : Opens X) (A : Type v) [Category.{w} A]

/-- Restriction of sheaves to an open subset `U` is left adjoint to the pushforward along the
inclusion `TopCat.of U ⟶ X`, written as `TopCat.ofHom` of `Subtype.val` as in the definition of
`Opens.sheafRestrict`, so that both functors meet in the category of sheaves on `TopCat.of U`. This
is Mathlib's `Adjunction.sheafPushforwardContinuous` applied to the adjunction
`IsOpenMap.adjunction` between taking images and taking preimages of opens. -/
noncomputable def sheafRestrictPushforwardAdjunction :
    U.sheafRestrict ⊣
      TopCat.Sheaf.pushforward A U.ofHomVal :=
  U.isOpenEmbedding_ofHomVal.isOpenMap.adjunction.sheafPushforwardContinuous (E := A) _ _

variable {A}

/-- On an open `W` of `X`, the unit of `sheafRestrictPushforwardAdjunction` at a sheaf `F` is the
restriction map of `F` from `W` to `W ∩ U`, the image of the preimage `ι⁻¹(W)` in `U`. The sections
of `F` over that image are those of `F|_U` over `ι⁻¹(W)` by `sheafRestrict_obj_obj_obj'`, and these
are the sections of `ι_* (F|_U)` over `W` by `TopCat.Sheaf.pushforward_obj_obj_obj`; the two
`eqToHom`s make both sides have the same type without unfolding `Opens.sheafRestrict` or the
pushforward, so that composites with the unit reassociate after a rewrite. -/
lemma sheafRestrictPushforwardAdjunction_unit_app_hom_app
    (F : Sheaf (Opens.grothendieckTopology X) A) (W : Opens X) :
    ((U.sheafRestrictPushforwardAdjunction A).unit.app F).hom.app (op W) =
      F.obj.map (homOfLE (U.isOpenEmbedding_ofHomVal.isOpenMap.functor_obj_map_obj_le W)).op ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' F
          ((Opens.map U.ofHomVal).obj W)).symm ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj U.ofHomVal
          (U.sheafRestrict.obj F) W).symm := by
  -- both `eqToHom`s are identities: removing them leaves Mathlib's description of the component
  -- (`rw` does not find `?g ≫ eqToHom _`: the composite in the statement agrees with the
  -- left-hand sides of the lemmas only up to unfolding)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (TopCat.Sheaf.comp_eqToHom_pushforward_obj_obj_obj_symm _ _ W _).symm
  refine Eq.trans ?_ (U.comp_eqToHom_sheafRestrict_obj_obj_obj'_symm F _ _).symm
  exact Adjunction.sheafPushforwardContinuous_unit_app_hom_app
    U.isOpenEmbedding_ofHomVal.isOpenMap.adjunction _ _ F (op W)

variable (A) in
/-- The counit of `sheafRestrictPushforwardAdjunction` is the isomorphism
`pushforwardCompSheafRestrictIso`: restricting to `U` the pushforward of a sheaf on `U` gives back
that sheaf. -/
lemma sheafRestrictPushforwardAdjunction_counit :
    (U.sheafRestrictPushforwardAdjunction A).counit =
      (U.pushforwardCompSheafRestrictIso A).hom := by
  ext G V
  rw [sheafRestrictPushforwardAdjunction, Adjunction.sheafPushforwardContinuous_counit_app_hom_app,
    pushforwardCompSheafRestrictIso,
    Topology.IsOpenEmbedding.pushforwardCompSheafPushforwardIso_hom_app_hom_app]
  -- both are restriction maps of `G` between the same opens
  congr 2

/-- At a sheaf `G` on `U`, the counit of `sheafRestrictPushforwardAdjunction` is the isomorphism
`sheafRestrictPushforwardIso G`. -/
@[simp]
lemma sheafRestrictPushforwardAdjunction_counit_app (G : (TopCat.of U).Sheaf A) :
    (U.sheafRestrictPushforwardAdjunction A).counit.app G =
      (U.sheafRestrictPushforwardIso G).hom := by
  rw [sheafRestrictPushforwardAdjunction_counit, sheafRestrictPushforwardIso, Iso.app_hom]

/-- The counit of `sheafRestrictPushforwardAdjunction` is an isomorphism, so the pushforward of
sheaves along the inclusion of `U` is fully faithful. -/
instance : IsIso (U.sheafRestrictPushforwardAdjunction A).counit := by
  rw [sheafRestrictPushforwardAdjunction_counit]
  exact (U.pushforwardCompSheafRestrictIso A).isIso_hom

variable (A) [HasWeakSheafify (Opens.grothendieckTopology X) A]
  [HasWeakSheafify (Opens.grothendieckTopology U) A]

/-- Restricting to an open subset `U` the constant sheaf on `X` with value `M` gives the constant
sheaf on `U` with value `M`, naturally in `M`. Both functors are left adjoint to taking sections
over `U` (`constantSheafAdj` and `sheafRestrictPushforwardAdjunction`), so they agree by the
uniqueness of left adjoints. -/
noncomputable def constantSheafCompSheafRestrictIso :
    constantSheaf (Opens.grothendieckTopology X) A ⋙ U.sheafRestrict ≅
      constantSheaf (Opens.grothendieckTopology U) A :=
  ((constantSheafAdj _ A Limits.isTerminalTop).comp
      (U.sheafRestrictPushforwardAdjunction A)).leftAdjointUniq
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U)))

variable {A}

/-- On global sections, `constantSheafCompSheafRestrictIso` sends the restriction to `U` of the
global section of the constant sheaf on `X` given by `M` to the global section of the constant
sheaf on `U` given by `M`, both being the units of the adjunctions `constantSheafAdj`. The
`eqToHom` of `sheafRestrict_obj_obj_obj'` reads the sections of the constant sheaf on `X` over
the image of `U` as global sections of its restriction to `U`, so that the composite has the same
type without unfolding `Opens.sheafRestrict`. -/
@[reassoc]
lemma constantSheafAdj_unit_app_comp_map_comp_constantSheafCompSheafRestrictIso_hom (M : A) :
    (constantSheafAdj _ A Limits.isTerminalTop).unit.app M ≫
      ((constantSheaf (Opens.grothendieckTopology X) A).obj M).obj.map
        (homOfLE le_top : U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ⊤ ⟶ ⊤).op ≫
      eqToHom (U.sheafRestrict_obj_obj_obj' _ ⊤).symm ≫
      ((U.constantSheafCompSheafRestrictIso A).hom.app M).hom.app (op ⊤) =
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U))).unit.app M := by
  have := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj _ A Limits.isTerminalTop).comp (U.sheafRestrictPushforwardAdjunction A))
    (constantSheafAdj _ A (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens U))) M
  rw [Adjunction.comp_unit_app (constantSheafAdj _ A Limits.isTerminalTop)
    (U.sheafRestrictPushforwardAdjunction A), Category.assoc] at this
  simp only [Functor.flip_obj_map, ObjectProperty.ι_map,
    sheafRestrictPushforwardAdjunction_unit_app_hom_app, Category.assoc,
    eqToHom_trans_assoc] at this
  rw [constantSheafCompSheafRestrictIso]
  -- `this` is the goal with the preimage of `⊤` under the inclusion in place of `⊤`, which it is
  -- by definition
  exact this

end ConstantSheaf

section Adjunction

variable {X : TopCat.{u}} (U : Opens X) {A : Type v} [Category.{w} A]

/-- The restriction to `U` of the morphism `F ⟶ ι_* G` that `sheafRestrictPushforwardAdjunction`
attaches to the composite of a morphism `f : F|_U ⟶ (ι_* G)|_U` with the isomorphism
`(ι_* G)|_U ≅ G` is `f`. -/
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom (F : X.Sheaf A)
    (G : (TopCat.of U).Sheaf A)
    (f : U.sheafRestrict.obj F ⟶
      U.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A U.ofHomVal).obj G)) :
    U.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (U.sheafRestrictPushforwardIso G).hom)) = f := by
  have h := ((U.sheafRestrictPushforwardAdjunction A).homEquiv_counit
    (g := (U.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (U.sheafRestrictPushforwardIso G).hom))).symm
  rw [Equiv.symm_apply_apply, sheafRestrictPushforwardAdjunction_counit_app] at h
  exact (cancel_mono _).1 h

variable {U} {V : Opens X} (h : U ≤ V)

/-- For opens `U ≤ V` of `X`, restricting to `V` the pushforward of a sheaf `G` on `U` along the
inclusion `U → X` gives the pushforward of `G` along the inclusion `U → V`. -/
noncomputable def sheafRestrictPushforwardIsoPushforwardInclusion (G : (TopCat.of U).Sheaf A) :
    V.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A U.ofHomVal).obj G) ≅
      (TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.inclusion h) :
        TopCat.of U ⟶ TopCat.of V)).obj G :=
  -- the pushforward along `U → X` is the pushforward along `U → V` followed by that along
  -- `V → X`, by definition, since preimages under a composite are preimages of preimages
  V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
    (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of U ⟶ TopCat.of V)).obj G)

/-- The isomorphism `sheafRestrictPushforwardIsoPushforwardInclusion` is the isomorphism
`sheafRestrictPushforwardIso` of `V`, at the pushforward of `G` along `U → V`. -/
lemma sheafRestrictPushforwardIsoPushforwardInclusion_def (G : (TopCat.of U).Sheaf A) :
    sheafRestrictPushforwardIsoPushforwardInclusion h G =
      V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
        (TopCat.ofHom (ContinuousMap.inclusion h) :
          TopCat.of U ⟶ TopCat.of V)).obj G) :=
  (rfl)

/-- The isomorphism `sheafRestrictPushforwardIsoPushforwardInclusion` is natural in the sheaf on
`U`. -/
@[reassoc]
lemma sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality
    {G G' : (TopCat.of U).Sheaf A} (g : G ⟶ G') :
    V.sheafRestrict.map
          ((TopCat.Sheaf.pushforward A U.ofHomVal).map g) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h G').hom =
      (sheafRestrictPushforwardIsoPushforwardInclusion h G).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) :
            TopCat.of U ⟶ TopCat.of V)).map g :=
  V.sheafRestrictPushforwardIso_hom_naturality
    ((TopCat.Sheaf.pushforward A
      (TopCat.ofHom (ContinuousMap.inclusion h) :
        TopCat.of U ⟶ TopCat.of V)).map g)

/-- For opens `U ≤ V` of `X`, the restriction to `V` of the morphism `F ⟶ ι_* G` that
`sheafRestrictPushforwardAdjunction` attaches to a morphism `g : F|_U ⟶ G`, read on `V` as a
morphism to the pushforward of `G` along `κ : U → V`, is the restriction to `V` of the unit at `F`,
read in the same way, followed by the pushforward of `g` along `κ`. -/
@[reassoc]
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (F : X.Sheaf A) (G : (TopCat.of U).Sheaf A) (g : U.sheafRestrict.obj F ⟶ G) :
    V.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).homEquiv F G g) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h G).hom =
      V.sheafRestrict.map ((U.sheafRestrictPushforwardAdjunction A).unit.app F) ≫
        (sheafRestrictPushforwardIsoPushforwardInclusion h (U.sheafRestrict.obj F)).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) :
            TopCat.of U ⟶ TopCat.of V)).map g := by
  refine (congrArg (fun f ↦ V.sheafRestrict.map f ≫ _)
    ((U.sheafRestrictPushforwardAdjunction A).homEquiv_unit F G g)).trans ?_
  refine (congrArg (· ≫ _) (V.sheafRestrict.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality h g)

end Adjunction

section Pullback

variable {C : Type v} [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens X)

variable (C) in
/-- For a continuous map `f : X ⟶ Y`, an open `U ⊆ X` and a continuous map `g : U ⟶ Y` equal to
the composite `U → X → Y`, pulling a sheaf back along `f` and then restricting it to `U` is the
same as pulling it back along `g`, naturally in the sheaf. Both functors are left adjoint to the
pushforward along `U → X → Y`, so for `g` the composite the isomorphism is the one that the
uniqueness of left adjoints gives. -/
noncomputable def pullbackCompSheafRestrictIso {g : TopCat.of U ⟶ Y}
    (hg : U.ofHomVal ≫ f = g) :
    TopCat.Sheaf.pullback C f ⋙ U.sheafRestrict ≅ TopCat.Sheaf.pullback C g :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).comp
      (U.sheafRestrictPushforwardAdjunction C)).leftAdjointUniq
    -- the pushforward along the composite is the composite of the pushforwards by definition
    (TopCat.Sheaf.pullbackPushforwardAdjunction C
        (U.ofHomVal ≫ f) :
      _ ⊣ TopCat.Sheaf.pushforward C U.ofHomVal ⋙
        TopCat.Sheaf.pushforward C f) ≪≫
    eqToIso (congrArg (TopCat.Sheaf.pullback C) hg)

variable (C) in
theorem pullbackCompSheafRestrictIso_def {g : TopCat.of U ⟶ Y}
    (hg : U.ofHomVal ≫ f = g) :
    pullbackCompSheafRestrictIso C f U hg =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).comp
          (U.sheafRestrictPushforwardAdjunction C)).leftAdjointUniq
        (TopCat.Sheaf.pullbackPushforwardAdjunction C
            (U.ofHomVal ≫ f) :
          _ ⊣ TopCat.Sheaf.pushforward C U.ofHomVal ⋙
              TopCat.Sheaf.pushforward C f) ≪≫
        eqToIso (congrArg (TopCat.Sheaf.pullback C) hg) :=
  (rfl)

/-- `pullbackCompSheafRestrictIso` on sections. For a section `s` of a sheaf `F` on `Y` over an
open `V`, take its image in `f^* F` over `f⁻¹(V)` under the unit `F ⟶ f_* f^* F` and restrict it
to the image in `X` of the preimage of `f⁻¹(V)` in `U`; the isomorphism sends this section of the
restriction of `f^* F` to `U` to the image of `s` under the unit of the pullback along `g`. The
`eqToHom` of `sheafRestrict_obj_obj_obj'` reads the section of `f^* F` over the image as a section
of the restriction, so that both sides have the same type without unfolding
`Opens.sheafRestrict`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app
    {g : TopCat.of U ⟶ Y} (hg : U.ofHomVal ≫ f = g)
    (F : Y.Sheaf C) (V : Opens Y) :
    (TopCat.Sheaf.pullbackPushforwardUnit f F).app (op V) ≫
        ((TopCat.Sheaf.pullback C f).obj F).presheaf.map
          (homOfLE (by subst hg; rintro _ ⟨_, hy, rfl⟩; exact hy) :
            U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((Opens.map g).obj V) ⟶
              (Opens.map f).obj V).op ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ _).symm ≫
        ((pullbackCompSheafRestrictIso C f U hg).hom.app F).hom.app
          (op ((Opens.map g).obj V)) =
      (TopCat.Sheaf.pullbackPushforwardUnit g F).app (op V) := by
  rw [TopCat.Sheaf.pullbackPushforwardUnit_def, TopCat.Sheaf.pullbackPushforwardUnit_def]
  subst hg
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).comp
      (U.sheafRestrictPushforwardAdjunction C))
    (TopCat.Sheaf.pullbackPushforwardAdjunction C (X := TopCat.of U)
        (U.ofHomVal ≫ f) :
      _ ⊣ TopCat.Sheaf.pushforward C U.ofHomVal ⋙
        TopCat.Sheaf.pushforward C f) F
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.hom.app (op V)) h)
  rw [pullbackCompSheafRestrictIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  -- `erw`: the unit of the composite adjunction is stated after `dsimp`
  erw [Adjunction.comp_unit_app]
  simp only [NatTrans.comp_app, Category.assoc,
    ObjectProperty.FullSubcategory.comp_hom, TopCat.Sheaf.pushforward_map]
  congr 1
  have hu := sheafRestrictPushforwardAdjunction_unit_app_hom_app U
    ((TopCat.Sheaf.pullback C f).obj F) ((Opens.map f).obj V)
  rw [eqToHom_trans] at hu
  -- the right side is the component of a composite of natural transformations, which is the
  -- composite of their components by definition, and its first component is the unit, whose two
  -- `eqToHom`s merge into one with the same source as the `eqToHom` of the left side
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu.symm)

variable (C) in
/-- For a continuous map `f : X ⟶ Y` and an open `V ⊆ Y`, pulling a sheaf back along `f` and
restricting it to `f⁻¹(V)` is the same as restricting it to `V` and pulling it back along the
restriction `f⁻¹(V) → V` of `f`, naturally in the sheaf. This is the counterpart for pullbacks of
`pushforwardCompSheafRestrictIsoRestrictPreimage`. -/
noncomputable def pullbackCompSheafRestrictIsoRestrictPreimage (V : Opens Y) :
    TopCat.Sheaf.pullback C f ⋙ ((Opens.map f).obj V).sheafRestrict ≅
      V.sheafRestrict ⋙ TopCat.Sheaf.pullback C (V.ofHomRestrictPreimage f) :=
  -- both maps send a point `x` of `f⁻¹(V)` to `f x`
  ((Opens.map f).obj V).pullbackCompSheafRestrictIso C f
      (g := V.ofHomRestrictPreimage f ≫ V.ofHomVal) rfl ≪≫
    (TopCat.Sheaf.pullbackCompIsoOfEq C (f := _)
      (g := V.ofHomVal) rfl).symm ≪≫
    Functor.isoWhiskerRight (V.isOpenEmbedding_ofHomVal.sheafPullbackIso C) _

variable (C) in
theorem pullbackCompSheafRestrictIsoRestrictPreimage_def (V : Opens Y) :
    pullbackCompSheafRestrictIsoRestrictPreimage C f V =
      ((Opens.map f).obj V).pullbackCompSheafRestrictIso C f
          (g := V.ofHomRestrictPreimage f ≫ V.ofHomVal) rfl ≪≫
        (TopCat.Sheaf.pullbackCompIsoOfEq C (f := _)
      (g := V.ofHomVal) rfl).symm ≪≫
        Functor.isoWhiskerRight (V.isOpenEmbedding_ofHomVal.sheafPullbackIso C) _ :=
  (rfl)

/-- For the inclusion `ι : U → X` of an open subset, the component at `F` of the inverse of Tau
Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for the adjunction `IsOpenMap.adjunction` of
`ι`, the isomorphism `ι^* F ≅ F|_U` between the two left adjoints of `ι_*`, is the restriction to
`U` of the unit `F ⟶ ι_* ι^* F` of the pullback, followed by the isomorphism
`(ι_* ι^* F)|_U ≅ ι^* F` of `sheafRestrictPushforwardIso`. -/
theorem sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp (F : X.Sheaf C) :
    (U.isOpenEmbedding_ofHomVal.isOpenMap.adjunction.sheafPullbackIso C _ _).inv.app F =
      U.sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).unit.app F) ≫
        (U.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C U.ofHomVal).obj F)).hom := by
  rw [Adjunction.sheafPullbackIso_eq_leftAdjointUniq, Adjunction.leftAdjointUniq_inv_app,
    ← sheafRestrictPushforwardAdjunction_counit_app]
  exact (Adjunction.map_unit_app_comp_counit_app_eq_leftAdjointUniq_hom_app
    (U.sheafRestrictPushforwardAdjunction C)
    (TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal) F).symm

/-- For the inclusion `ι : U → X` of an open subset, the restriction to `U` of the unit
`F ⟶ ι_* ι^* F` of the pullback, followed by the isomorphism `(ι_* ι^* F)|_U ≅ ι^* F` of
`sheafRestrictPushforwardIso`, is natural in the sheaf `F`, being the component at `F` of the
inverse of `CategoryTheory.Adjunction.sheafPullbackIso`. -/
@[reassoc]
theorem sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality
    {F F' : X.Sheaf C} (φ : F ⟶ F') :
    U.sheafRestrict.map φ ≫
        U.sheafRestrict.map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).unit.app F') ≫
        (U.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C U.ofHomVal).obj F')).hom =
      (U.sheafRestrict.map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).unit.app F) ≫
        (U.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C U.ofHomVal).obj F)).hom) ≫
        (TopCat.Sheaf.pullback C U.ofHomVal).map φ := by
  rw [← sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp,
    ← sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp]
  exact (U.isOpenEmbedding_ofHomVal.isOpenMap.adjunction.sheafPullbackIso C _ _).inv.naturality φ

end Pullback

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
@[simp]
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
@[simp]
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
`W`. The hypothesis is the one that the germ on the left uses, so that `simp` can read it off that
germ. -/
@[simp]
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
@[simp]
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
@[reassoc (attr := simp)]
theorem germ_sheafRestrictStalkMap {F G : X.Sheaf C}
    (φ : U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj G) (V : Opens U) (x : U)
    (hx : (x : X) ∈ U.isOpenEmbedding_ofHomVal.functor.obj V) :
    F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx ≫
        U.sheafRestrictStalkMap φ x =
      φ.hom.app (op V) ≫ G.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x hx := by
  rw [sheafRestrictStalkMap_def, germ_sheafRestrictStalkIso_inv_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc, germ_sheafRestrictStalkIso_hom]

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

namespace IsOpen

/-! ### The inclusion of an open subset, as `ContinuousMap.subtypeVal`

The isomorphisms and the adjunction above, for an open subset `s` of `X` given as a set with
`hs : IsOpen s`, with the pushforward along `TopCat.ofHom (ContinuousMap.subtypeVal s)` in place
of the pushforward along `TopCat.ofHom` of `Subtype.val` on the open `⟨s, hs⟩`. The two inclusions
agree by definition, so `IsOpen.sheafRestrictPushforwardIso` and
`IsOpen.sheafRestrictPushforwardAdjunction` are the ones for `⟨s, hs⟩`, as their `_def` lemmas
say, while `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`, like the one for opens, is
`sheafRestrictPushforwardIso` of `V`, as its `_def` lemma says. Each lemma is the one for
`⟨s, hs⟩`, whose statement Lean matches with this one by unfolding `ContinuousMap.subtypeVal`.
Stated for `ContinuousMap.subtypeVal`, they can be rewritten with in goals about a sheaf pushed
forward along it, where `rw` does not unfold it. -/

variable {X : TopCat.{u}} {s : Set X} (hs : IsOpen s) {A : Type v} [Category.{w} A]

/-- For an open subset `s` of `X`, the restriction to `s` of the pushforward of a sheaf `G` on `s`
along the inclusion `ContinuousMap.subtypeVal s` is isomorphic to `G`. -/
noncomputable def sheafRestrictPushforwardIso (G : (TopCat.of s).Sheaf A) :
    -- `@Iso` with the category of sheaves on `TopCat.of s`, that of `G`, rather than the one
    -- on `⟨s, hs⟩` in which the restriction lands, so that it composes with isomorphisms of
    -- sheaves on `TopCat.of s`
    @Iso ((TopCat.of s).Sheaf A) _ ((⟨s, hs⟩ : Opens X).sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) G :=
  Opens.sheafRestrictPushforwardIso ⟨s, hs⟩ G

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIso` is
`TopologicalSpace.Opens.sheafRestrictPushforwardIso` of the open `⟨s, hs⟩`. -/
lemma sheafRestrictPushforwardIso_def (G : (TopCat.of s).Sheaf A) :
    hs.sheafRestrictPushforwardIso G = Opens.sheafRestrictPushforwardIso ⟨s, hs⟩ G :=
  (rfl)

/-- On an open `V` of `s`, the isomorphism `IsOpen.sheafRestrictPushforwardIso` is the
restriction map of `G` along the equality of `V` with the preimage of its image, after the
`eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'` and `TopCat.Sheaf.pushforward_obj_obj_obj`, as in
`Opens.sheafRestrictPushforwardIso_hom_hom_app`. -/
@[simp]
lemma sheafRestrictPushforwardIso_hom_hom_app (G : (TopCat.of s).Sheaf A)
    (V : Opens (TopCat.of s)) :
    (hs.sheafRestrictPushforwardIso G).hom.hom.app (op V) =
      eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ _ V) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          G ((Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor.obj V)) ≫
        G.obj.map (eqToHom (Opens.map_functor_eq' (TopCat.ofHom (ContinuousMap.subtypeVal s))
          hs.isOpenEmbedding_subtypeVal V).symm).op :=
  Opens.sheafRestrictPushforwardIso_hom_hom_app ⟨s, hs⟩ G V

/-- On an open `V` of `s`, the inverse of `IsOpen.sheafRestrictPushforwardIso` is the restriction
map of `G` along the equality of the preimage of the image of `V` with `V`, followed by the
`eqToHom`s of `TopCat.Sheaf.pushforward_obj_obj_obj` and `Opens.sheafRestrict_obj_obj_obj'`, as in
`Opens.sheafRestrictPushforwardIso_inv_hom_app`. -/
@[simp]
lemma sheafRestrictPushforwardIso_inv_hom_app (G : (TopCat.of s).Sheaf A)
    (V : Opens (TopCat.of s)) :
    (hs.sheafRestrictPushforwardIso G).inv.hom.app (op V) =
      G.obj.map (eqToHom (Opens.map_functor_eq' (TopCat.ofHom (ContinuousMap.subtypeVal s))
          hs.isOpenEmbedding_subtypeVal V)).op ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          G ((Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor.obj V)).symm ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ _ V).symm :=
  Opens.sheafRestrictPushforwardIso_inv_hom_app ⟨s, hs⟩ G V

variable (A) in
/-- For an open subset `s` of `X`, restriction of sheaves to `s` is left adjoint to the
pushforward along the inclusion `ContinuousMap.subtypeVal s`. -/
noncomputable def sheafRestrictPushforwardAdjunction :
    (⟨s, hs⟩ : Opens X).sheafRestrict ⊣
      TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s)) :=
  Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A

variable (A) in
/-- The adjunction `IsOpen.sheafRestrictPushforwardAdjunction` is
`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` of the open `⟨s, hs⟩`. -/
lemma sheafRestrictPushforwardAdjunction_def :
    hs.sheafRestrictPushforwardAdjunction A = Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A :=
  (rfl)

/-- For an open subset `s` of `X` and an open `W` of `X`, the image in `X` of the preimage of `W`
in `s` lies in `W`. This is `IsOpenMap.functor_obj_map_obj_le`, with the image taken along
`Opens.isOpenEmbedding_ofHomVal` and the preimage along `ContinuousMap.subtypeVal s`, the two forms
of the inclusion of `s` in which `IsOpen.sheafRestrictPushforwardAdjunction` is stated. -/
lemma functor_obj_map_obj_subtypeVal_le (W : Opens X) :
    (Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor.obj
      ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W) ≤ W :=
  (Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor_obj_map_obj_le W

/-- On an open `W` of `X`, the unit of `IsOpen.sheafRestrictPushforwardAdjunction` at a sheaf `F`
is the restriction map of `F` from `W` to `W ∩ s`, the image of the preimage `ι⁻¹(W)` in `s`. The
sections of `F` over that image are those of `F|_s` over `ι⁻¹(W)` by
`Opens.sheafRestrict_obj_obj_obj'`, and these are the sections of `ι_* (F|_s)` over `W` by
`TopCat.Sheaf.pushforward_obj_obj_obj`; the two `eqToHom`s make both sides have the same type
without unfolding `Opens.sheafRestrict` or the pushforward, so that composites with the unit
reassociate after a rewrite. -/
lemma sheafRestrictPushforwardAdjunction_unit_app_hom_app (F : X.Sheaf A) (W : Opens X) :
    ((hs.sheafRestrictPushforwardAdjunction A).unit.app F).hom.app (op W) =
      F.obj.map (homOfLE (hs.functor_obj_map_obj_subtypeVal_le W)).op ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ F
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W)).symm ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F) W).symm :=
  Opens.sheafRestrictPushforwardAdjunction_unit_app_hom_app ⟨s, hs⟩ F W

/-- At a sheaf `G` on `s`, the counit of `IsOpen.sheafRestrictPushforwardAdjunction` is the
isomorphism `IsOpen.sheafRestrictPushforwardIso G`. -/
@[simp]
lemma sheafRestrictPushforwardAdjunction_counit_app (G : (TopCat.of s).Sheaf A) :
    (hs.sheafRestrictPushforwardAdjunction A).counit.app G =
      (hs.sheafRestrictPushforwardIso G).hom :=
  Opens.sheafRestrictPushforwardAdjunction_counit_app ⟨s, hs⟩ G

/-- On an open `W` of `X`, the morphism `F ⟶ ι_* G` that `IsOpen.sheafRestrictPushforwardAdjunction`
attaches to `α : F|_s ⟶ G` is the restriction map of `F` from `W` to the image of the preimage
`ι⁻¹(W)`, followed by the component of `α` on `ι⁻¹(W)`. The sections of `F|_s` over `ι⁻¹(W)` are
those of `F` over that image by `Opens.sheafRestrict_obj_obj_obj'`, and the sections of `ι_* G`
over `W` are those of `G` over `ι⁻¹(W)` by `TopCat.Sheaf.pushforward_obj_obj_obj`; these give the
two `eqToHom`s, so that each factor meets the next without unfolding `Opens.sheafRestrict` or the
pushforward. -/
lemma sheafRestrictPushforwardAdjunction_homEquiv_apply_hom_app (F : X.Sheaf A)
    (G : (TopCat.of s).Sheaf A) (α : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ G) (W : Opens X) :
    ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G α).hom.app (op W) =
      F.obj.map (homOfLE (hs.functor_obj_map_obj_subtypeVal_le W)).op ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ F _).symm ≫
        α.hom.app (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W)) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj _ G W).symm := by
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    sheafRestrictPushforwardAdjunction_unit_app_hom_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app']
  simp

/-- The counit of `IsOpen.sheafRestrictPushforwardAdjunction` is an isomorphism, so the
pushforward of sheaves along `ContinuousMap.subtypeVal s` is fully faithful. -/
instance : IsIso (hs.sheafRestrictPushforwardAdjunction A).counit :=
  inferInstanceAs (IsIso (Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A).counit)

/-- The restriction to `s` of the morphism `F ⟶ ι_* G` that
`IsOpen.sheafRestrictPushforwardAdjunction` attaches to the composite of a morphism
`f : F|_s ⟶ (ι_* G)|_s` with the isomorphism `(ι_* G)|_s ≅ G` is `f`. -/
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom (F : X.Sheaf A)
    (G : (TopCat.of s).Sheaf A)
    (f : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ (⟨s, hs⟩ : Opens X).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    (⟨s, hs⟩ : Opens X).sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (hs.sheafRestrictPushforwardIso G).hom)) = f :=
  Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom ⟨s, hs⟩ F G f

section Stalks

variable {C : Type*} [Category.{u} C] [Limits.HasColimits C]

/-- Let `F` be a sheaf on `X` and `x` a point of `X`, not necessarily in `s`. If every open
neighbourhood of `x` contains an open neighbourhood `V` of `x` on which the restriction map of `F`
from `V` to `V ⊓ ⟨s, hs⟩` is an isomorphism, then the unit `F ⟶ ι_* ι^* F` of
`IsOpen.sheafRestrictPushforwardAdjunction` induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app (F : TopCat.Sheaf C X)
    {x : X} (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧
      IsIso (F.presheaf.map (homOfLE (inf_le_left : V ⊓ ⟨s, hs⟩ ≤ V)).op)) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((hs.sheafRestrictPushforwardAdjunction C).unit.app F).hom) :=
  Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app ⟨s, hs⟩ F h

end Stalks

section Pullback

variable {C : Type v} [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]

/-- For the inclusion `ι : s → X` of an open subset, the restriction to `s` of the unit
`F ⟶ ι_* ι^* F` of the pullback, followed by `IsOpen.sheafRestrictPushforwardIso`, is natural in
the sheaf `F`. -/
@[reassoc]
theorem sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality
    {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (⟨s, hs⟩ : Opens X).sheafRestrict.map φ ≫
        (⟨s, hs⟩ : Opens X).sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).unit.app F') ≫
        (hs.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj F')).hom =
      ((⟨s, hs⟩ : Opens X).sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).unit.app F) ≫
        (hs.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj F)).hom) ≫
        (TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal s))).map φ :=
  Opens.sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality ⟨s, hs⟩ φ

end Pullback

variable {V : Opens X} (h : s ⊆ V)

/-- For an open subset `s` of `X` and an open `V ⊇ s`, restricting to `V` the pushforward of a
sheaf `G` on `s` along the inclusion `s → X` gives the pushforward of `G` along the inclusion
`s → V`. -/
noncomputable def sheafRestrictPushforwardIsoPushforwardInclusion (G : (TopCat.of s).Sheaf A) :
    V.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) ≅
      (TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.inclusion h) :
        TopCat.of s ⟶ TopCat.of V)).obj G :=
  Opens.sheafRestrictPushforwardIsoPushforwardInclusion (U := ⟨s, hs⟩) h G

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion` is the isomorphism
`TopologicalSpace.Opens.sheafRestrictPushforwardIso` of `V`, at the pushforward of `G` along
`s → V`. -/
lemma sheafRestrictPushforwardIsoPushforwardInclusion_def (G : (TopCat.of s).Sheaf A) :
    hs.sheafRestrictPushforwardIsoPushforwardInclusion h G =
      V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
        (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).obj G) :=
  (rfl)

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion` is natural in the
sheaf on `s`. -/
@[reassoc]
lemma sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality
    {G G' : (TopCat.of s).Sheaf A} (g : G ⟶ G') :
    V.sheafRestrict.map
          ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).map g) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G').hom =
      (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).map g :=
  Opens.sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality (U := ⟨s, hs⟩) h g

/-- For an open subset `s` of `X` and an open `V ⊇ s`, the restriction to `V` of the morphism
`F ⟶ ι_* G` that `IsOpen.sheafRestrictPushforwardAdjunction` attaches to a morphism
`g : F|_s ⟶ G`, read on `V` as a morphism to the pushforward of `G` along `κ : s → V`, is the
restriction to `V` of the unit at `F`, read in the same way, followed by the pushforward of `g`
along `κ`. -/
@[reassoc]
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (F : X.Sheaf A) (G : (TopCat.of s).Sheaf A) (g : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ G) :
    V.sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G g) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G).hom =
      V.sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).unit.app F) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h
          ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F)).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).map g :=
  Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (U := ⟨s, hs⟩) h F G g

end IsOpen

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]
  [HasWeakSheafify (Opens.grothendieckTopology X) A]

/-- On the site of opens of `X`, an inclusion `V ⟶ U` belongs to `F.locallyConstantSieve P U`
if and only if the restriction of `F` to `V` is isomorphic to the restriction to `V` of the
constant sheaf with value some `M` satisfying `P`. -/
lemma locallyConstantSieve_opensGrothendieckTopology_iff
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) {U V : Opens X}
    (g : V ⟶ U) :
    F.locallyConstantSieve P U g ↔ ∃ M, P M ∧ Nonempty (V.sheafRestrict.obj F ≅
      V.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) A).obj M)) := by
  rw [locallyConstantSieve_apply]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  let e := Opens.sheafRestrictSheafEquivOver (A := A) V
  exact ⟨fun ⟨i⟩ ↦ ⟨V.sheafEquivOver.inverse.preimageIso (e.app F ≪≫ i ≪≫ (e.app _).symm)⟩,
    fun ⟨i⟩ ↦ ⟨(e.app F).symm ≪≫ V.sheafEquivOver.inverse.mapIso i ≪≫ e.app _⟩⟩

/-- **Local constancy on the site of opens.** A sheaf `F` on a topological space `X` is locally
constant with values in `P` if and only if every point of `X` has an open neighbourhood `U` on
which `F` is isomorphic to the restriction of the constant sheaf with value some `M` satisfying
`P`. -/
lemma isLocallyConstantIn_opensGrothendieckTopology_iff
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X) P ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ M, P M ∧ Nonempty (U.sheafRestrict.obj F ≅
        U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) A).obj M)) := by
  rw [isLocallyConstantIn_iff_of_isTerminal _ _ Limits.isTerminalTop,
    Opens.mem_grothendieckTopology]
  simp only [locallyConstantSieve_opensGrothendieckTopology_iff]
  exact ⟨fun h x ↦ (h x trivial).elim fun U ⟨_, hU, hx⟩ ↦ ⟨U, hx, hU⟩,
    fun h x _ ↦ (h x).elim fun U ⟨hx, hU⟩ ↦ ⟨U, homOfLE le_top, hU, hx⟩⟩

/-- On the site of opens of `X`, an inclusion `V ⟶ U` belongs to `F.locallyConstantSieve P U`
if and only if the restriction of `F` to `V` is isomorphic to the constant sheaf on `V` with value
some `M` satisfying `P`. This is `locallyConstantSieve_opensGrothendieckTopology_iff` with the
constant sheaf on `V` in place of the restriction of the constant sheaf on `X`. -/
lemma locallyConstantSieve_opensGrothendieckTopology_iff'
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A) {U V : Opens X}
    (g : V ⟶ U) [HasWeakSheafify (Opens.grothendieckTopology V) A] :
    F.locallyConstantSieve P U g ↔ ∃ M, P M ∧ Nonempty (V.sheafRestrict.obj F ≅
      (constantSheaf (Opens.grothendieckTopology V) A).obj M) := by
  rw [locallyConstantSieve_opensGrothendieckTopology_iff]
  exact exists_congr fun M ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ (V.constantSheafCompSheafRestrictIso A).app M⟩,
      fun ⟨i⟩ ↦ ⟨i ≪≫ ((V.constantSheafCompSheafRestrictIso A).app M).symm⟩⟩

/-- A sheaf `F` on a topological space `X` is locally constant with values in `P` if and only if
every point of `X` has an open neighbourhood `U` such that the restriction of `F` to `U` is
isomorphic to the constant sheaf on `U` with value some `M` satisfying `P`. This is
`isLocallyConstantIn_opensGrothendieckTopology_iff` with the constant sheaf on `U` in place of the
restriction of the constant sheaf on `X`. -/
lemma isLocallyConstantIn_opensGrothendieckTopology_iff'
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A)
    [∀ U : Opens X, HasWeakSheafify (Opens.grothendieckTopology U) A] :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X) P ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ M, P M ∧ Nonempty (U.sheafRestrict.obj F ≅
        (constantSheaf (Opens.grothendieckTopology U) A).obj M) := by
  rw [isLocallyConstantIn_opensGrothendieckTopology_iff]
  exact forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    exists_congr fun M ↦ and_congr_right fun _ ↦
      ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ (U.constantSheafCompSheafRestrictIso A).app M⟩,
        fun ⟨i⟩ ↦ ⟨i ≪≫ ((U.constantSheafCompSheafRestrictIso A).app M).symm⟩⟩

section Pullback

variable {C : Type v} [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]
  {X Y : TopCat.{u}}

/-- **Pullbacks of locally constant sheaves.** For a continuous map `f : X ⟶ Y`, the pullback
`f^* F` of a sheaf `F` on `Y` that is locally constant with values in `P` is locally constant with
values in `P`. -/
theorem IsLocallyConstantIn.pullback {P : ObjectProperty C} {F : Y.Sheaf C}
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology Y) P) (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback C f).obj F).IsLocallyConstantIn (Opens.grothendieckTopology X) P := by
  rw [isLocallyConstantIn_opensGrothendieckTopology_iff] at hF ⊢
  intro x
  obtain ⟨V, hx, M, hM, ⟨e⟩⟩ := hF (f x)
  let s := Opens.pullbackCompSheafRestrictIsoRestrictPreimage C f V
  exact ⟨(Opens.map f).obj V, hx, M, hM, ⟨s.app F ≪≫ (TopCat.Sheaf.pullback C _).mapIso e ≪≫
    (s.app _).symm ≪≫ ((Opens.map f).obj V).sheafRestrict.mapIso
      ((Opens.map f).sheafPullbackConstantSheafIso C _ _ M)⟩⟩

end Pullback

end CategoryTheory.Sheaf
