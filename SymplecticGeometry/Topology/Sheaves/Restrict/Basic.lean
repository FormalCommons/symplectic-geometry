/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sheaves.Over
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import SymplecticGeometry.Topology.Sheaves.Restrict.PushforwardOfLE
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Presheaf
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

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
Comparisons of stalks are in `SymplecticGeometry.Topology.Sheaves.Restrict.Stalks`, and the
restatements for an open subset `s` given as a set with `hs : IsOpen s` are in
`SymplecticGeometry.Topology.Sheaves.Restrict.IsOpen`.

## Main declarations

* `TopologicalSpace.Opens.preservesLimitsOfShape_sheafRestrict`: restriction of sheaves to an
  open preserves the limits that the category of values has.
* `Topology.IsOpenEmbedding.functorCompMapIso`: for an open embedding `f`, taking images under `f`
  and then preimages is isomorphic to the identity functor on opens.
* `Topology.IsOpenEmbedding.pushforwardCompSheafPushforwardIso`: for an open embedding `f`, the
  pushforward of sheaves along `f` followed by the pushforward along the image functor of `f` is
  isomorphic to the identity functor, with its components on opens.
* `Topology.IsOpenEmbedding.sheafPullbackCompPushforwardIso`: for an open embedding `f`, Mathlib's
  naive pullback `IsOpenEmbedding.sheafPullback` followed by the pushforward along the
  homeomorphism `X ≅ f(X)` is isomorphic to restriction to `f(X)`, with its components on opens.
* `Topology.IsOpenEmbedding.sheafPullbackPushforwardAdjunction`: for an open embedding `f`, the
  naive pullback is left adjoint to `f_*`.
* `Topology.IsOpenEmbedding.pullbackIsoSheafPullback`: for an open embedding `f`, the sheaf
  pullback `f^*` is isomorphic to the naive pullback, the two being left adjoints of `f_*`. It is
  Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for `IsOpenMap.adjunction`. It carries
  the unit of the first adjunction to that of the second
  (`unit_app_comp_pushforward_map_pullbackIsoSheafPullback_hom_app`), and the counit of the second
  to that of the first (`pullbackIsoSheafPullback_hom_app_comp_counit_app`).
* `Topology.IsOpenEmbedding.sheafPullbackIso_eq_pullbackIsoSheafPullback`: Mathlib's
  `IsOpenEmbedding.sheafPullbackIso`, built through sheafification, is
  `pullbackIsoSheafPullback`, so that what is proved here of the latter applies to the former. The
  proof checks that Mathlib's isomorphism carries the unit of the sheaf pullback to that of the
  naive pullback, using
  `IsOpenMap.pullbackPushforwardAdjunction_unit_app_app_comp_pullbackIso_hom_app_app`: for an
  open map `f`, the presheaf unit followed by Mathlib's `IsOpenMap.pullbackIso` is a restriction
  map.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIso`: the case of
  `pushforwardCompSheafPushforwardIso` for the inclusion
  `Opens.ofHomVal : TopCat.of U ⟶ X`, written as `TopCat.ofHom` of `Subtype.val` as in
  `Opens.sheafRestrict`: the composite of the pushforward of sheaves along it with
  `U.sheafRestrict`.
* `TopologicalSpace.Opens.sheafRestrictPushforwardIso`: its component at a sheaf `G` on `U`, with
  its components on opens (`sheafRestrictPushforwardIso_hom_hom_app`,
  `sheafRestrictPushforwardIso_inv_hom_app`) and its naturality
  (`sheafRestrictPushforwardIso_hom_naturality`).
* `TopologicalSpace.Opens.sheafRestrictionCompositionIso_hom_naturality` and
  `TopologicalSpace.Opens.sheafRestrictionCompositionIso_inv_naturality`: the naturality squares
  of Tau Ceti's `sheafRestrictionCompositionIso`, with its source functor written as the two
  restrictions applied one after the other.
* `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`: for a continuous map
  `f : X ⟶ Y` and an open `U ⊆ Y`, the pushforward along `f` followed by restriction to `U` is
  isomorphic to restriction to `f⁻¹(U)` followed by the pushforward along `f⁻¹(U) → U`, with its
  components on opens (`pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app` and
  `pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app'`, the latter along the
  equality `functor_obj_map_restrictPreimage_obj` of the two descriptions of a preimage).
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
* `TopologicalSpace.Opens.pushforward_map_sheafRestrictPushforwardAdjunction_unit_app`: for a
  continuous map `f : X ⟶ Y`, the pushforward along `f` of the unit of the adjunction for
  `f⁻¹(U)` is the unit for `U` followed by `pushforwardCompSheafRestrictIsoRestrictPreimage`.
* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`: for a continuous map `f : X ⟶ Y`, the
  sheaf pullback along `f` followed by restriction to `U` is the pullback along any map equal to
  `U → X → Y`, by uniqueness of left adjoints, with its action on images of sections under the
  units
  units (`pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app`).
* `TopologicalSpace.Opens.pullbackCompSheafRestrictIsoRestrictPreimage`: for a continuous map
  `f : X ⟶ Y` and an open `V ⊆ Y`, the pullback along `f` followed by restriction to `f⁻¹(V)` is
  isomorphic to restriction to `V` followed by the pullback along `f⁻¹(V) → V`.
* `TopologicalSpace.Opens.pullbackIsoSheafRestrict`: for the inclusion `ι : U → X`, the sheaf
  pullback `ι^*` is isomorphic to restriction to `U`, the two being left adjoints of `ι_*`. It is
  `pullbackIsoSheafPullback` for `ι`, typed through `TopCat.Sheaf.pullback` and
  `Opens.sheafRestrict`. Its component at `ι_* G`, followed by the counit of
  `sheafRestrictPushforwardAdjunction`, is the counit of the pullback
  (`pullbackIsoSheafRestrict_hom_app_comp_counit_app`).
* `TopologicalSpace.Opens.pullbackIsoSheafRestrict_inv_app_eq_sheafRestrict_map_unit_comp`: the
  component at `F` of its inverse is the restriction to `U` of the unit `F ⟶ ι_* ι^* F` of the
  pullback, followed by `sheafRestrictPushforwardIso`; so that composite is natural in `F`
  (`sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality`). Followed by the
  counit `ι^* ι_* G ⟶ G` of the pullback, its component at `ι_* G` is
  `sheafRestrictPushforwardIso` (`pullbackIsoSheafRestrict_inv_app_comp_counit_app`), so the
  morphism `ι^* F ⟶ G` that the pullback adjunction attaches to `φ : F ⟶ ι_* G` is the forward
  map of `pullbackIsoSheafRestrict` followed by the restriction of `φ` to `U` and
  `sheafRestrictPushforwardIso`
  (`pullbackPushforwardAdjunction_homEquiv_symm_eq_pullbackIsoSheafRestrict_hom_app_comp`).
* `TopologicalSpace.Opens.constantSheafCompSheafRestrictIso`: restricting a constant sheaf on `X`
  to `U` gives the constant sheaf on `U` with the same value, naturally in the value.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff`: a sheaf on `X` is
  locally constant, in the sense of Tau Ceti's `CategoryTheory.Sheaf.IsLocallyConstantIn`, if and
  only if every point has an open neighbourhood `U` on which its restriction is isomorphic to the
  restriction of a constant sheaf; `locallyConstantSieve_opensGrothendieckTopology_iff` says the
  same of a single inclusion `V ⟶ U`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff'` and
  `locallyConstantSieve_opensGrothendieckTopology_iff'`: the same, with the constant sheaf on the
  smaller open in place of the restriction of the constant sheaf on `X`.
* `CategoryTheory.Sheaf.isLocallyConstantIn_of_sheafRestrict`: a sheaf whose restrictions to the
  opens of a cover are locally constant is locally constant. An open `W` of `U` is its image `V`
  in `X` seen as an open of `U`, and restricting to `U` and then to `W` is restricting to `V`, up
  to the pushforward along the homeomorphism of `W` onto `V`; this is Tau Ceti's
  `TopologicalSpace.Opens.nestedRestrictionIso`.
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
`TopCat.Sheaf.pullbackCompIsoOfEq` and `pullbackIsoSheafRestrict`, and the pullback of a
constant sheaf is constant by Tau Ceti's `CategoryTheory.Functor.sheafPullbackConstantSheafIso`.

-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

/-- For an open map `f : X ⟶ Y` and a presheaf `ℱ` on `Y`, the unit `ℱ ⟶ f_* f⁻¹ ℱ` of the
presheaf pullback at an open `U` of `Y`, followed by Mathlib's identification
`IsOpenMap.pullbackIso` of `(f⁻¹ ℱ)(f⁻¹ U)` with `ℱ(f(f⁻¹ U))`, is the restriction map of `ℱ`
along `f(f⁻¹ U) ⊆ U`. -/
theorem IsOpenMap.pullbackPushforwardAdjunction_unit_app_app_comp_pullbackIso_hom_app_app
    {C : Type v} [Category.{u} C] [Limits.HasColimits C] {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsOpenMap f) (ℱ : Y.Presheaf C) (U : Opens Y) :
    ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app ℱ).app (op U) ≫
        (hf.pullbackIso.hom.app ℱ).app (op ((Opens.map f).obj U)) =
      ℱ.map (hf.adjunction.counit.app U).op := by
  -- `U` with the identity of `f⁻¹ U`, as an object of the diagram whose colimit is `(f⁻¹ ℱ)(f⁻¹ U)`
  let j : CostructuredArrow (Opens.map f).op (op ((Opens.map f).obj U)) :=
    CostructuredArrow.mk (Y := op U) (𝟙 _)
  have e : ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app ℱ).app (op U) =
      ((Functor.LeftExtension.mk ((Opens.map f).op.leftKanExtension ℱ)
        ((Opens.map f).op.leftKanExtensionUnit ℱ)).coconeAt
        (op ((Opens.map f).obj U))).ι.app j := by
    simpa [j] using TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map f ℱ j
  rw [IsOpenMap.pullbackIso_hom_app_app]
  unfold TopCat.Presheaf.pullbackObjObjOfImageOpen
  dsimp only [unop_op]
  rw [e]
  refine (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j).trans ?_
  rw [Limits.coconeOfDiagramTerminal_ι_app]
  -- both sides are `ℱ.map` of a morphism between the same two opens, and opens form a preorder
  rfl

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
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `x ≫ y = 𝟙 _`, for the left sides `x` of this lemma
-- and `y` of `pushforwardCompSheafPushforwardIso_inv_app_hom_app`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
lemma pushforwardCompSheafPushforwardIso_hom_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    Eq (α := G.obj.obj (op ((Opens.map f).obj (hf.isOpenMap.functor.obj V))) ⟶ G.obj.obj (op V))
      (((hf.pushforwardCompSheafPushforwardIso A).hom.app G).hom.app (op V))
      (G.obj.map (eqToHom (Opens.map_functor_eq' f hf V).symm).op) := by
  exact (Category.comp_id _).trans
    (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _)

/-- On an open `V` of `X`, the inverse of `pushforwardCompSheafPushforwardIso` at a sheaf `G` is
the restriction map of `G` along the equality of the preimage of the image of `V` with `V`. -/
-- Not `@[simp]`, for the reason given at `pushforwardCompSheafPushforwardIso_hom_app_hom_app`.
-- Stated in the type of the right side, as `pushforwardCompSheafPushforwardIso_hom_app_hom_app` is.
lemma pushforwardCompSheafPushforwardIso_inv_app_hom_app (G : X.Sheaf A) (V : Opens X) :
    Eq (α := G.obj.obj (op V) ⟶ G.obj.obj (op ((Opens.map f).obj (hf.isOpenMap.functor.obj V))))
      (((hf.pushforwardCompSheafPushforwardIso A).inv.app G).hom.app (op V))
      (G.obj.map (eqToHom (Opens.map_functor_eq' f hf V)).op) := by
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

/-- For an open embedding `f : X ⟶ Y`, the naive pullback `IsOpenEmbedding.sheafPullback` is left
adjoint to the pushforward of sheaves along `f`: Mathlib's `Adjunction.sheafPushforwardContinuous`
for the adjunction `IsOpenMap.adjunction` between taking images and taking preimages of opens. -/
noncomputable def sheafPullbackPushforwardAdjunction :
    hf.sheafPullback C ⊣ TopCat.Sheaf.pushforward C f :=
  haveI := hf.functor_isContinuous
  hf.isOpenMap.adjunction.sheafPushforwardContinuous (E := C) _ _

theorem sheafPullbackPushforwardAdjunction_def :
    hf.sheafPullbackPushforwardAdjunction C =
      haveI := hf.functor_isContinuous
      hf.isOpenMap.adjunction.sheafPushforwardContinuous (E := C) _ _ :=
  (rfl)

variable {C}

/-- On an open `V` of `f(X)`, the isomorphism `sheafPullbackCompPushforwardIso` at a sheaf `G` on
`Y` is the restriction map of `G` along the equality of the image of `V` in `Y` with the image
under `f` of its preimage in `X`. -/
-- Not `@[simp]`: `functor_obj_map_isoFunctorObjTop_hom V` takes `V` as an open of
-- `(Opens.toTopCat Y).obj _`, which `V` is only by unfolding. As a post lemma it never matches;
-- as a pre-simp lemma it rewrites, but `simp` then cannot close the goal it leaves.
lemma sheafPullbackCompPushforwardIso_hom_app_hom_app (G : Y.Sheaf C)
    (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    ((hf.sheafPullbackCompPushforwardIso C).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (hf.functor_obj_map_isoFunctorObjTop_hom V).symm).op := by
  exact Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _

/-- On an open `V` of `f(X)`, the inverse of `sheafPullbackCompPushforwardIso` at a sheaf `G` on
`Y` is the restriction map of `G` along the equality of the image under `f` of the preimage of `V`
in `X` with the image of `V` in `Y`. -/
-- Not `@[simp]`, for the reason given at `sheafPullbackCompPushforwardIso_hom_app_hom_app`.
lemma sheafPullbackCompPushforwardIso_inv_app_hom_app (G : Y.Sheaf C)
    (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    ((hf.sheafPullbackCompPushforwardIso C).inv.app G).hom.app (op V) =
      G.obj.map (eqToHom (hf.functor_obj_map_isoFunctorObjTop_hom V)).op := by
  exact Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ _ _

end SheafPullback

section Pullback

variable (C : Type v) [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]

/-- For an open embedding `f : X ⟶ Y`, the sheaf pullback `f^*` is isomorphic to the naive pullback
`IsOpenEmbedding.sheafPullback`, the two being left adjoints of `f_*`: Tau Ceti's
`CategoryTheory.Adjunction.sheafPullbackIso` for `IsOpenMap.adjunction`, stated between
`TopCat.Sheaf.pullback` and `IsOpenEmbedding.sheafPullback`. -/
noncomputable def pullbackIsoSheafPullback : TopCat.Sheaf.pullback C f ≅ hf.sheafPullback C :=
  hf.isOpenMap.adjunction.sheafPullbackIso C _ _ (hF := hf.functor_isContinuous)

theorem pullbackIsoSheafPullback_def :
    hf.pullbackIsoSheafPullback C =
      hf.isOpenMap.adjunction.sheafPullbackIso C _ _ (hF := hf.functor_isContinuous) :=
  (rfl)

/-- `pullbackIsoSheafPullback` is the canonical isomorphism between the two left adjoints
`TopCat.Sheaf.pullback C f` and `IsOpenEmbedding.sheafPullback` of the pushforward along `f`. -/
theorem pullbackIsoSheafPullback_eq_leftAdjointUniq :
    hf.pullbackIsoSheafPullback C =
      Adjunction.leftAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction C f)
        (hf.sheafPullbackPushforwardAdjunction C) := by
  rw [pullbackIsoSheafPullback_def, Adjunction.sheafPullbackIso_eq_leftAdjointUniq,
    sheafPullbackPushforwardAdjunction_def]
  -- the two sides differ only in that Mathlib's `TopCat.Sheaf.pullbackPushforwardAdjunction` is
  -- unfolded to `Functor.sheafAdjunctionContinuous` on the left, which is its definition
  rfl

/-- The unit `F ⟶ f_* f^* F` of the sheaf pullback, followed by the pushforward of the component
at `F` of `pullbackIsoSheafPullback`, is the unit of `sheafPullbackPushforwardAdjunction`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforward_map_pullbackIsoSheafPullback_hom_app (F : Y.Sheaf C) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction C f).unit.app F ≫
        (TopCat.Sheaf.pushforward C f).map ((hf.pullbackIsoSheafPullback C).hom.app F) =
      (hf.sheafPullbackPushforwardAdjunction C).unit.app F := by
  rw [pullbackIsoSheafPullback_eq_leftAdjointUniq]
  exact Adjunction.unit_leftAdjointUniq_hom_app _ _ F

/-- For a sheaf `G` on `X`, the component at `f_* G` of `pullbackIsoSheafPullback`, followed by
the counit of `sheafPullbackPushforwardAdjunction`, is the counit `f^* f_* G ⟶ G` of the sheaf
pullback. -/
@[reassoc (attr := simp)]
theorem pullbackIsoSheafPullback_hom_app_comp_counit_app (G : X.Sheaf C) :
    (hf.pullbackIsoSheafPullback C).hom.app ((TopCat.Sheaf.pushforward C f).obj G) ≫
        (hf.sheafPullbackPushforwardAdjunction C).counit.app G =
      (TopCat.Sheaf.pullbackPushforwardAdjunction C f).counit.app G := by
  rw [pullbackIsoSheafPullback_eq_leftAdjointUniq]
  exact Adjunction.leftAdjointUniq_hom_app_counit _ _ G

/-- For an open embedding `f`, Mathlib's isomorphism `IsOpenEmbedding.sheafPullbackIso` between
the sheaf pullback and the naive pullback, built through sheafification, is
`pullbackIsoSheafPullback`, the canonical isomorphism between these two left adjoints of `f_*`. -/
theorem sheafPullbackIso_eq_pullbackIsoSheafPullback :
    hf.sheafPullbackIso C = hf.pullbackIsoSheafPullback C := by
  refine Iso.ext (NatTrans.ext (funext fun F => ?_))
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).homEquiv _ _).injective
  rw [pullbackIsoSheafPullback_eq_leftAdjointUniq, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]
  have hc : (TopCat.Presheaf.pushforward C f).map ((TopCat.Sheaf.pullbackIso C f).inv.app F).hom ≫
      (TopCat.Presheaf.pushforward C f).map ((TopCat.Sheaf.pullbackIso C f).hom.app F).hom =
        𝟙 _ := by
    rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  -- the unit of the sheaf pullback, followed by `TopCat.Sheaf.pullbackIso`, is the presheaf unit
  -- followed by sheafification
  have hA : ((TopCat.Sheaf.pullbackPushforwardAdjunction C f).unit.app F ≫
      (TopCat.Sheaf.pushforward C f).map ((TopCat.Sheaf.pullbackIso C f).hom.app F)).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app F.presheaf ≫
        (TopCat.Presheaf.pushforward C f).map (toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback C f).obj F.presheaf)) := by
    rw [ObjectProperty.FullSubcategory.comp_hom,
      TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom, TopCat.Sheaf.pushforward_map]
    -- `rw [Category.assoc]` does not apply: the middle objects of the composites in
    -- `TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom` agree only after unfolding
    refine ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans ?_
    exact congrArg _ ((congrArg _ hc).trans (Category.comp_id _))
  unfold sheafPullbackIso
  rw [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, ← Category.assoc]
  refine Sheaf.hom_ext ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, hA]
  refine NatTrans.ext (funext fun U => ?_)
  induction U with | op U => ?_
  have e2 : toSheafify _ _ ≫ sheafifyMap _ (hf.isOpenMap.pullbackIso.hom.app F.presheaf) ≫
      (isoSheafify (Opens.grothendieckTopology X)
        (TopCat.Presheaf.isSheaf_of_isOpenEmbedding hf F.property)).inv =
      hf.isOpenMap.pullbackIso.hom.app F.presheaf := by
    rw [isoSheafify_inv, ← toSheafify_naturality_assoc, toSheafify_sheafifyLift]
    exact Category.comp_id _
  have key :
      ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app F.presheaf).app (op U) ≫
        (hf.isOpenMap.pullbackIso.hom.app F.presheaf).app (op ((Opens.map f).obj U)) =
      ((hf.sheafPullbackPushforwardAdjunction C).unit.app F).hom.app (op U) := by
    rw [hf.isOpenMap.pullbackPushforwardAdjunction_unit_app_app_comp_pullbackIso_hom_app_app,
      sheafPullbackPushforwardAdjunction_def,
      Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  rw [← key, ← e2]
  -- the components of the composites are the composites of the components, and the component of
  -- a pushforward is a component of the sheafified map; the objects in between (Mathlib's `lan`
  -- along `Opens.map f` and `Presheaf.pullback C f`, and the sheafification as a sheaf and as a
  -- presheaf) agree only after unfolding, so `erw` splits the composites and `rfl` matches them
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc]
  rfl

end Pullback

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
-- Not `@[simp]`: the right side has the type of the left only by unfolding `Opens.sheafRestrict`.
-- `simp` rewrites with this lemma but then cannot close the goal it leaves.
lemma eqToHom_sheafRestrict_obj_obj_obj'_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    (F : Sheaf (Opens.grothendieckTopology X) A) (V : Opens U)
    (s : ToType ((U.sheafRestrict.obj F).obj.obj (op V))) :
    eqToHom (U.sheafRestrict_obj_obj_obj' F V) s = s :=
  eqToHom_apply_self _ s

/-- In a concrete category, through the `eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'`, the
restriction to `U` of a morphism of sheaves `f : F ⟶ G` acts on the sections over an open `V` of
`U` as `f` acts on the sections over the image of `V` in `X`. -/
lemma eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_map_hom_app_apply {FA : A → A → Type*}
    {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) (V : Opens U)
    (s : ToType ((U.sheafRestrict.obj F).obj.obj (op V))) :
    eqToHom (U.sheafRestrict_obj_obj_obj' G V) ((U.sheafRestrict.map f).hom.app (op V) s) =
      f.hom.app _ (eqToHom (U.sheafRestrict_obj_obj_obj' F V) s) := by
  rw [eqToHom_sheafRestrict_obj_obj_obj'_apply, eqToHom_sheafRestrict_obj_obj_obj'_apply]
  -- the components of `U.sheafRestrict.map f` are those of `f`, by the definition of the functor
  rfl

/-- In a concrete category, through the `eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'`, the
restriction map of the restriction of `F` to `U` along an inclusion `V ⟶ W` of opens of `U` acts
on sections as the restriction map of `F` along the inclusion of their images in `X`. -/
lemma eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_obj_obj_map_apply {FA : A → A → Type*}
    {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    (F : Sheaf (Opens.grothendieckTopology X) A) {V W : Opens U} (i : V ⟶ W)
    (s : ToType ((U.sheafRestrict.obj F).obj.obj (op W))) :
    eqToHom (U.sheafRestrict_obj_obj_obj' F V) ((U.sheafRestrict.obj F).obj.map i.op s) =
      F.obj.map (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.map i).op
        (eqToHom (U.sheafRestrict_obj_obj_obj' F W) s) := by
  rw [eqToHom_sheafRestrict_obj_obj_obj'_apply, eqToHom_sheafRestrict_obj_obj_obj'_apply,
    sheafRestrict_obj_obj_map]
  -- the two sides differ only in the proof that the inclusion of `U` is an open map
  rfl

/-- In a concrete category, the restriction map of the restriction to `U` of a pushforward `f_* F`
along an inclusion `V ⟶ W` of opens of `U` acts on sections as the restriction map of `F` along
the inclusion of the preimages under `f` of the images of `V` and `W` in `X`. -/
-- Not `@[simp]`: the right side has the type of the left only by unfolding `Opens.sheafRestrict`
-- and `TopCat.Sheaf.pushforward`.
lemma sheafRestrict_obj_pushforward_obj_obj_map_apply {FA : A → A → Type*}
    {CA : A → Type*} [∀ Z Z', FunLike (FA Z Z') (CA Z) (CA Z')] [ConcreteCategory A FA]
    {Y : TopCat.{u}} (f : Y ⟶ X) (F : Y.Sheaf A) {V W : Opens U} (i : V ⟶ W)
    (s : ToType ((U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A f).obj F)).obj.obj (op W))) :
    (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A f).obj F)).obj.map i.op s =
      F.obj.map ((Opens.map f).map (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.map i)).op s := by
  have h₁ := U.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_obj_obj_map_apply _ i s
  rw [eqToHom_sheafRestrict_obj_obj_obj'_apply, eqToHom_sheafRestrict_obj_obj_obj'_apply] at h₁
  have h₂ := TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply f F
    (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.map i)
    (eqToHom (U.sheafRestrict_obj_obj_obj' ((TopCat.Sheaf.pushforward A f).obj F) W) s)
  rw [TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_apply,
    TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_apply,
    eqToHom_sheafRestrict_obj_obj_obj'_apply] at h₂
  exact h₁.trans h₂

/-- Restriction of sheaves to an open `U` preserves the limits of each shape that `A` has: it is
the pushforward along a continuous functor, so this is Tau Ceti's
`CategoryTheory.Functor.preservesLimitsOfShape_sheafPushforwardContinuous`, which instance search
finds only once `Opens.sheafRestrict` is unfolded. -/
-- stated for `TopCat.of X`, as Tau Ceti's `Opens.sheafRestrict_additive`: instance search reduces
-- `↑(TopCat.of X)` to `X` in the categories of sheaves, so a statement for a bundled space would
-- not be found for `TopCat.of X`
instance preservesLimitsOfShape_sheafRestrict {X : Type u} [TopologicalSpace X] (U : Opens X)
    {J : Type*} [Category* J] [Limits.HasLimitsOfShape J A] :
    Limits.PreservesLimitsOfShape J (U.sheafRestrict (X := TopCat.of X) (C := A)) := by
  unfold sheafRestrict
  infer_instance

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

section CompositionIso

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A] {V U : Opens X}

/-- Tau Ceti's isomorphism `sheafRestrictionCompositionIso h`, from restricting a sheaf on `X` to
`U` and then to `V ≤ U` to restricting it to `V`, is natural in the sheaf. Its source functor is
written as the two restrictions applied one after the other, so that the lemma rewrites terms of
that form. -/
@[reassoc]
lemma sheafRestrictionCompositionIso_hom_naturality (h : V ≤ U) {F G : X.Sheaf A} (φ : F ⟶ G) :
    (restrictAlongInclusion h).map (U.sheafRestrict.map φ) ≫
        (sheafRestrictionCompositionIso h).hom.app G =
      (sheafRestrictionCompositionIso h).hom.app F ≫ V.sheafRestrict.map φ :=
  (sheafRestrictionCompositionIso h).hom.naturality φ

/-- The inverse of Tau Ceti's isomorphism `sheafRestrictionCompositionIso h`, from restricting a
sheaf on `X` to `V ≤ U` to restricting it to `U` and then to `V`, is natural in the sheaf. -/
@[reassoc]
lemma sheafRestrictionCompositionIso_inv_naturality (h : V ≤ U) {F G : X.Sheaf A} (φ : F ⟶ G) :
    V.sheafRestrict.map φ ≫ (sheafRestrictionCompositionIso h).inv.app G =
      (sheafRestrictionCompositionIso h).inv.app F ≫
        (restrictAlongInclusion h).map (U.sheafRestrict.map φ) :=
  (sheafRestrictionCompositionIso h).inv.naturality φ

end CompositionIso

section RestrictPreimage

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) (A : Type v) [Category.{w} A]

/-- For a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, pushing a sheaf forward along `f` and
restricting it to `U` is the same as restricting it to `f⁻¹(U)` and pushing it forward along the
restriction `f⁻¹(U) → U` of `f`, naturally in the sheaf: both give the sections over the preimage
in `X` of an open of `U`. This is the case `U' = f⁻¹(U)` of `pushforwardCompSheafRestrictIsoOfLE`.
-/
noncomputable def pushforwardCompSheafRestrictIsoRestrictPreimage :
    TopCat.Sheaf.pushforward A f ⋙ U.sheafRestrict ≅
      ((Opens.map f).obj U).sheafRestrict ⋙
        TopCat.Sheaf.pushforward A (U.ofHomRestrictPreimage f) :=
  pushforwardCompSheafRestrictIsoOfLE f U le_rfl (U.ofHomRestrictPreimage f)
    (coe_ofHomRestrictPreimage_apply f U) A

/-- For an open `V` of `U`, the image in `X` of the preimage of `V` under the restriction
`f⁻¹(U) → U` of `f` is the preimage under `f` of the image of `V` in `Y`. -/
theorem functor_obj_map_restrictPreimage_obj (V : Opens U) :
    ((Opens.map f).obj U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((Opens.map (U.ofHomRestrictPreimage f)).obj V) =
      (Opens.map f).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) :=
  functor_obj_map_obj_eq_map_obj_functor_obj f U le_rfl _ (coe_ofHomRestrictPreimage_apply f U) V

/-- On an open `V` of `U`, the isomorphism `pushforwardCompSheafRestrictIsoRestrictPreimage` at a
sheaf `G` on `X` is the restriction map of `G` along the equality
`functor_obj_map_restrictPreimage_obj` of the two descriptions of the preimage of `V` in `X`. The
form with `homOfLE` is `pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app`. -/
-- Not `@[simp]`: the right side has the type of the left only by unfolding `Opens.sheafRestrict`
-- and `Sheaf.pushforward`.
lemma pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app' (G : X.Sheaf A)
    (V : Opens U) :
    ((pushforwardCompSheafRestrictIsoRestrictPreimage f U A).hom.app G).hom.app (op V) =
      G.obj.map (eqToHom (functor_obj_map_restrictPreimage_obj f U V)).op :=
  pushforwardCompSheafRestrictIsoOfLE_hom_app_hom_app f U le_rfl _
    (coe_ofHomRestrictPreimage_apply f U) A G V

/-- On an open `V` of `U`, the isomorphism `pushforwardCompSheafRestrictIsoRestrictPreimage` at a
sheaf `G` on `X` is the restriction map of `G` along the inclusion of the two descriptions of the
preimage of `V` in `X`, as a `homOfLE`. The form with `eqToHom` of
`functor_obj_map_restrictPreimage_obj` is
`pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app'`. -/
-- Not `@[simp]`, for the reason given at the `eqToHom` form above. `simp` rewrites with this
-- lemma but then cannot close the goal it leaves.
lemma pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app (G : X.Sheaf A)
    (V : Opens U) :
    ((pushforwardCompSheafRestrictIsoRestrictPreimage f U A).hom.app G).hom.app (op V) =
      G.obj.map (homOfLE (by
        rintro x ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩) :
          (((Opens.map f).obj U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
            ((Opens.map (U.ofHomRestrictPreimage f)).obj V)) ⟶
          (Opens.map f).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)).op := by
  rw [pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app']
  congr 2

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

section RestrictPreimageAdjunction

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) {A : Type v} [Category.{w} A]

/-- For a continuous map `f : X ⟶ Y` and an open `U ⊆ Y`, the pushforward along `f` of the unit
`G ⟶ ι'_* (G|_(f⁻¹ U))` of `sheafRestrictPushforwardAdjunction` for `f⁻¹(U)` is the unit
`f_* G ⟶ ι_* ((f_* G)|_U)` for `U`, followed by the pushforward along `ι : U → Y` of the
isomorphism `pushforwardCompSheafRestrictIsoRestrictPreimage`. The targets agree by definition:
the pushforward along `f⁻¹(U) → X → Y` is the pushforward along `f⁻¹(U) → U → Y`. -/
theorem pushforward_map_sheafRestrictPushforwardAdjunction_unit_app (G : X.Sheaf A) :
    (TopCat.Sheaf.pushforward A f).map
        ((((Opens.map f).obj U).sheafRestrictPushforwardAdjunction A).unit.app G) =
      (U.sheafRestrictPushforwardAdjunction A).unit.app ((TopCat.Sheaf.pushforward A f).obj G) ≫
        (TopCat.Sheaf.pushforward A U.ofHomVal).map
          ((pushforwardCompSheafRestrictIsoRestrictPreimage f U A).hom.app G) := by
  ext W : 3
  induction W using Opposite.rec with | op W => ?_
  -- the component at `W` of the pushforward along `f` of a morphism is its component at `f⁻¹(W)`
  change ((((Opens.map f).obj U).sheafRestrictPushforwardAdjunction A).unit.app G).hom.app _ = _
  rw [sheafRestrictPushforwardAdjunction_unit_app_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, sheafRestrictPushforwardAdjunction_unit_app_hom_app]
  -- `erw`: the component of the pushforward along `ι` is the component at `ι⁻¹(W)` only up to
  -- unfolding
  erw [pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app]
  simp only [← Category.assoc, comp_eqToHom_sheafRestrict_obj_obj_obj'_symm]
  erw [TopCat.Sheaf.comp_eqToHom_pushforward_obj_obj_obj_symm]
  refine (TopCat.Sheaf.comp_eqToHom_pushforward_obj_obj_obj_symm ((Opens.map f).obj U).ofHomVal
    (((Opens.map f).obj U).sheafRestrict.obj G) ((Opens.map f).obj W) _).trans ?_
  -- both sides are restriction maps of `G` between the same opens
  erw [← G.obj.map_comp]
  rfl

end RestrictPreimageAdjunction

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
/-- For the inclusion `ι : U → X` of an open subset, the sheaf pullback `ι^* F` of a sheaf `F` is
its restriction `F|_U` to `U`, naturally in `F`: `IsOpenEmbedding.pullbackIsoSheafPullback` for
the inclusion, stated between `TopCat.Sheaf.pullback` and `Opens.sheafRestrict`. -/
noncomputable def pullbackIsoSheafRestrict :
    TopCat.Sheaf.pullback C U.ofHomVal ≅ U.sheafRestrict :=
  U.isOpenEmbedding_ofHomVal.pullbackIsoSheafPullback C

variable (C) in
theorem pullbackIsoSheafRestrict_def :
    U.pullbackIsoSheafRestrict C = U.isOpenEmbedding_ofHomVal.pullbackIsoSheafPullback C :=
  (rfl)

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
    Functor.isoWhiskerRight (V.pullbackIsoSheafRestrict C) _

variable (C) in
theorem pullbackCompSheafRestrictIsoRestrictPreimage_def (V : Opens Y) :
    pullbackCompSheafRestrictIsoRestrictPreimage C f V =
      ((Opens.map f).obj V).pullbackCompSheafRestrictIso C f
          (g := V.ofHomRestrictPreimage f ≫ V.ofHomVal) rfl ≪≫
        (TopCat.Sheaf.pullbackCompIsoOfEq C (f := _)
      (g := V.ofHomVal) rfl).symm ≪≫
        Functor.isoWhiskerRight (V.pullbackIsoSheafRestrict C) _ :=
  (rfl)

variable (C) in
/-- For the inclusion `ι : U → X` of an open subset and a sheaf `G` on `U`, the component at
`ι_* G` of `pullbackIsoSheafRestrict`, followed by the counit `(ι_* G)|_U ⟶ G` of
`sheafRestrictPushforwardAdjunction`, is the counit `ι^* ι_* G ⟶ G` of the pullback. This is
`IsOpenEmbedding.pullbackIsoSheafPullback_hom_app_comp_counit_app` for the inclusion of `U`. -/
@[reassoc]
theorem pullbackIsoSheafRestrict_hom_app_comp_counit_app (G : (TopCat.of U).Sheaf C) :
    (U.pullbackIsoSheafRestrict C).hom.app ((TopCat.Sheaf.pushforward C U.ofHomVal).obj G) ≫
        (U.sheafRestrictPushforwardAdjunction C).counit.app G =
      (TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).counit.app G := by
  -- `U.sheafRestrict` is `IsOpenEmbedding.sheafPullback` for the inclusion of `U` only up to
  -- unfolding, so the two sides of `pullbackIsoSheafRestrict_def` have different types and a
  -- rewrite with it leaves a goal that is not type-correct; `exact` checks the unfolding instead
  exact U.isOpenEmbedding_ofHomVal.pullbackIsoSheafPullback_hom_app_comp_counit_app C G

/-- For the inclusion `ι : U → X` of an open subset, the component at `F` of the inverse of
`pullbackIsoSheafRestrict`, the isomorphism `ι^* F ≅ F|_U` between the two left adjoints of
`ι_*`, is the restriction to `U` of the unit `F ⟶ ι_* ι^* F` of the pullback, followed by the
isomorphism `(ι_* ι^* F)|_U ≅ ι^* F` of `sheafRestrictPushforwardIso`. -/
theorem pullbackIsoSheafRestrict_inv_app_eq_sheafRestrict_map_unit_comp (F : X.Sheaf C) :
    (U.pullbackIsoSheafRestrict C).inv.app F =
      U.sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).unit.app F) ≫
        (U.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C U.ofHomVal).obj F)).hom := by
  rw [← cancel_epi ((U.pullbackIsoSheafRestrict C).hom.app F), Iso.hom_inv_id_app,
    ← sheafRestrictPushforwardAdjunction_counit_app,
    ← (TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).left_triangle_components F,
    ← pullbackIsoSheafRestrict_hom_app_comp_counit_app, NatTrans.naturality_assoc]

/-- For the inclusion `ι : U → X` of an open subset and a sheaf `G` on `U`, the component at
`ι_* G` of the inverse of `pullbackIsoSheafRestrict`, followed by the counit `ι^* ι_* G ⟶ G` of
the pullback, is the isomorphism `(ι_* G)|_U ≅ G` of `sheafRestrictPushforwardIso`. -/
theorem pullbackIsoSheafRestrict_inv_app_comp_counit_app (G : (TopCat.of U).Sheaf C) :
    (U.pullbackIsoSheafRestrict C).inv.app
        ((TopCat.Sheaf.pushforward C U.ofHomVal).obj G) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).counit.app G =
      (U.sheafRestrictPushforwardIso G).hom := by
  rw [← sheafRestrictPushforwardAdjunction_counit_app, ← Iso.app_inv, Iso.inv_comp_eq,
    Iso.app_hom, pullbackIsoSheafRestrict_hom_app_comp_counit_app]

/-- For the inclusion `ι : U → X` of an open subset, a sheaf `F` on `X` and a sheaf `G` on `U`,
the morphism `ι^* F ⟶ G` that the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches
to `φ : F ⟶ ι_* G` is the component at `F` of `pullbackIsoSheafRestrict`, followed by the
restriction of `φ` to `U` and by the isomorphism `(ι_* G)|_U ≅ G` of
`sheafRestrictPushforwardIso`. -/
theorem pullbackPushforwardAdjunction_homEquiv_symm_eq_pullbackIsoSheafRestrict_hom_app_comp
    {F : X.Sheaf C} {G : (TopCat.of U).Sheaf C}
    (φ : F ⟶ (TopCat.Sheaf.pushforward C U.ofHomVal).obj G) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction C U.ofHomVal).homEquiv F G).symm φ =
      (U.pullbackIsoSheafRestrict C).hom.app F ≫
        U.sheafRestrict.map φ ≫ (U.sheafRestrictPushforwardIso G).hom := by
  set S := U.pullbackIsoSheafRestrict C
  rw [Adjunction.homEquiv_counit, ← pullbackIsoSheafRestrict_inv_app_comp_counit_app]
  exact (congrArg (_ ≫ ·) (S.hom_inv_id_app_assoc _ _).symm).trans
    (S.hom.naturality_assoc φ _)

/-- For the inclusion `ι : U → X` of an open subset, the restriction to `U` of the unit
`F ⟶ ι_* ι^* F` of the pullback, followed by the isomorphism `(ι_* ι^* F)|_U ≅ ι^* F` of
`sheafRestrictPushforwardIso`, is natural in the sheaf `F`, being the component at `F` of the
inverse of `pullbackIsoSheafRestrict`. -/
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
  rw [← pullbackIsoSheafRestrict_inv_app_eq_sheafRestrict_map_unit_comp,
    ← pullbackIsoSheafRestrict_inv_app_eq_sheafRestrict_map_unit_comp]
  exact (U.pullbackIsoSheafRestrict C).inv.naturality φ

end Pullback

end TopologicalSpace.Opens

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

/-- **Local constancy is a local property.** A sheaf `F` on a topological space `X` is locally
constant with values in `P` if every point of `X` has an open neighbourhood `U` such that the
restriction of `F` to `U` is locally constant with values in `P`. -/
lemma isLocallyConstantIn_of_sheafRestrict
    (F : Sheaf (Opens.grothendieckTopology X) A) (P : ObjectProperty A)
    [∀ U : Opens X, HasWeakSheafify (Opens.grothendieckTopology (TopCat.of U)) A]
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      (U.sheafRestrict.obj F).IsLocallyConstantIn (Opens.grothendieckTopology (TopCat.of U)) P) :
    F.IsLocallyConstantIn (Opens.grothendieckTopology X) P := by
  rw [isLocallyConstantIn_opensGrothendieckTopology_iff]
  intro x
  obtain ⟨U, hxU, hU⟩ := h x
  rw [isLocallyConstantIn_opensGrothendieckTopology_iff] at hU
  obtain ⟨W, hxW, M, hM, ⟨e⟩⟩ := hU ⟨x, hxU⟩
  -- the image `V` of `W` in `X` lies in `U`, and `W` is `V` seen as an open of `U`
  let V : Opens X := U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj W
  have hVU : V ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hW : Opens.relativeOpen hVU = W := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [← hW] at e
  exact ⟨V, ⟨⟨x, hxU⟩, hxW, rfl⟩, M, hM, ⟨((Opens.nestedRestrictionIso hVU).app F).symm ≪≫
    (Opens.relativeSheafEquivalence hVU).functor.mapIso
      (e ≪≫ ((Opens.relativeOpen hVU).sheafRestrict (X := TopCat.of U)).mapIso
        ((U.constantSheafCompSheafRestrictIso A).app M).symm) ≪≫
    (Opens.nestedRestrictionIso hVU).app _⟩⟩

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

end
