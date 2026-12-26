/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import SymplecticGeometry.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.GlueHom
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Pullback
public import TauCeti.CategoryTheory.Sites.Pullback
import SymplecticGeometry.Topology.Sheaves.KSheaf.ToPresheaf
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import SymplecticGeometry.Topology.Sheaves.BaseChange
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Trivialization
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq

/-!
# Pulling orientation sheaves back along a local homeomorphism

Let `M` and `N` be Hausdorff spaces charted on a finite-dimensional real normed space `E`,
manifolds without boundary, and write `O_M`, `O_N` for the sheaves of their orientation K-sheaves
`TauCeti.orientationKSheaf`. Let `f : M → N` be continuous and let `U ⊆ M` be an open set on which
`f` is an open embedding. Then `SymplecticGeometry.orientationSheafPullbackRestrictIso`
identifies the restriction to `U` of the sheaf pullback `f^* O_N` with the restriction of `O_M`
to `U`. It is the composite of

* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`: the restriction to `U` of `f^* O_N` is
  the pullback of `O_N` along `g : U → M → N`, written as Tau Ceti's map
  `TopCat.ofHom (f.comp (ContinuousMap.subtypeVal U))` so that excision applies to it as it is;
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`: since `g` is injective, that pullback is the
  sheaf of the K-sheaf pullback `g^* (orientation K-sheaf of N)`;
* `TauCeti.orientationKSheafPullbackIso`: since `g` is an open embedding, excision identifies that
  K-sheaf with the orientation K-sheaf of `U`;
* the inverse of `SymplecticGeometry.orientationSheafRestrictIso`: the sheaf of the orientation
  K-sheaf of `U` is the restriction of `O_M` to `U`, again by excision.

`SymplecticGeometry.orientationSheafRestrictIso_inv_app_kRestrict_singleton` reads the inverse of
`orientationSheafRestrictIso` on a point `x` of `U`: the component on `{x}` of the image of a
section, in `Hₙ(M, M ∖ {x})`, `n = dim E`, is its component in `Hₙ(U, U ∖ {x})` carried by the
excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion `U → M`.
`SymplecticGeometry.pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict`
reads the first three steps on a compact set, for any open embedding `j : X → N` in place of
`U → N`, and `pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ` reads them on
germs at a point, through `orientationKSheafStalkIso` and the inverse of the excision isomorphism
of `j`. On stalks this is
`SymplecticGeometry.stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso`:
read through `TopCat.Sheaf.stalkPullbackIso` and `orientationKSheafStalkIso`, the excision
pullback along `j` is the inverse of `TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x`. Together
with the side of `U` the germ lemma gives
`SymplecticGeometry.orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton`, the whole
isomorphism on a point. Components on compact sets that are equal but not given in the same form,
such as the image `j({x})` and `{j x}`, are compared by `TopCat.KPresheaf.kRestrict_comp_eqToHom`.

When `f` is a local homeomorphism,
`SymplecticGeometry.sheafRestrictStalkMap_orientationSheafPullbackRestrictIso` computes the map
on stalks: read through `TopCat.Sheaf.stalkPullbackIso`,
`TopologicalSpace.Opens.sheafRestrictStalkIso` and `SymplecticGeometry.orientationKSheafStalkIso`,
it is the inverse of Tau Ceti's local homology isomorphism
`TauCeti.localHomologyIsoOfIsLocalHomeomorph` at `x`, which does not depend on `U`
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans`). So these
isomorphisms, over the open sets on which `f` is an open embedding, agree on stalks. The proof
reads each step on stalks: the first by
`TopologicalSpace.Opens.stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map`,
which makes it the identity of the stalk of `O_N` at `f x`, the next two by the excision stalk
lemma above, and the last by
`stalkFunctor_map_orientationSheafRestrictIso_inv_comp_sheafRestrictStalkIso_hom`:
on stalks, the inverse of `orientationSheafRestrictIso` is the excision isomorphism of `U → M`
at `x`.

These open sets cover `M` (`IsLocalHomeomorph.isOpenCover_isOpenEmbedding_comp_val`), and
the stalk maps of the isomorphisms over them, read on the stalks of `M`, are all the same map
(`SymplecticGeometry.sheafRestrictStalkMap_orientationSheafPullbackRestrictIso`). Gluing them with
`TopCat.Sheaf.glueIsoOfStalkMap` gives `SymplecticGeometry.orientationSheafPullbackIso`, an
isomorphism between `f^* O_N` and `O_M` for a local homeomorphism `f`, which need not be
injective. Its restriction to each of these open sets is the isomorphism over it
(`SymplecticGeometry.sheafRestrict_map_orientationSheafPullbackIso_hom`), and its map on stalks
at `x` is again the inverse of the local homology isomorphism of `f` at `x`
(`SymplecticGeometry.orientationSheafPullbackIso_stalk`).

When `f` is a homeomorphism, `SymplecticGeometry.homEquiv_orientationSheafPullbackIso_hom` says
that `orientationSheafPullbackIso` and the isomorphism `orientationSheafPushforwardIso` of
`f_* O_M` with `O_N` determine each other: the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` sends the morphism `f^* O_N ⟶ O_M` of the first to
the inverse `O_N ⟶ f_* O_M` of the second. Both are compared on stalks at the points `f x`: on a
section over `V ⊆ N`, the component on `{f x}` of the composite with
`orientationSheafPushforwardIso` is, by `orientationSheafPushforwardIso_hom_app_kRestrict`, the
component on `{x}` sent by the map of local homology of `f`. That map is the local homology
isomorphism of `f` at `x`
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap`), which
`orientationSheafPullbackIso_stalk` undoes.

When `f` is itself an open embedding,
`SymplecticGeometry.orientationSheafPullbackIso_eq_of_isOpenEmbedding` shows that no gluing and no
restriction to an open set is needed: `orientationSheafPullbackIso` is then the composite of
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` and the sheaf of the excision isomorphism
`TauCeti.orientationKSheafPullbackIso` of `f`. Both have the same maps on stalks, by
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso` and
`TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding`.

For local homeomorphisms `f : M → N` and `g : N → P`, these isomorphisms compose
(`SymplecticGeometry.orientationSheafPullbackIso_comp`): the isomorphism of `g ∘ f` is the
identification `(g ∘ f)^* O_P ≅ f^* g^* O_P` of
`TopCat.Sheaf.pullbackCompIsoOfEq`, then `f^*` of the isomorphism of `g`, then the
isomorphism of `f`. Two morphisms of sheaves agree when they agree on stalks; on stalks the
identification is the identity, so the right side acts on stalks as the isomorphisms of `g` and
of `f` in turn
(`TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans`),
and the local homology isomorphisms of local homeomorphisms compose
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_comp`).

For the identity of `M`, `SymplecticGeometry.orientationSheafPullbackIso_id` shows that
`orientationSheafPullbackIso` is the identification
`TopCat.Sheaf.pullbackIdIso` of the sheaf pullback along the identity with the
identity functor. Both are the identity on stalks: the first because the local homology
isomorphism of the identity is the identity (`TauCeti.localHomologyIsoOfIsLocalHomeomorph_id`), the
second by `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app`.

For an open embedding `j : M → E` and an orientation `ω` of `E`, the sheaves of orientation
K-sheaves of `E` and of `M` are trivialized by
`SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding`, for the identity of `E` and for `j`.
These trivializations commute with `orientationSheafPullbackIso` and with the pullback
`TopCat.Hom.locallyConstantModuleCatSheafPullbackIso` of the sheaves of locally constant functions
(`pullback_map_orientationSheafIsoOfIsOpenEmbedding_hom_comp_orientationSheafPullbackIso_hom`).
The two sides are compared on stalks. On the side of the locally constant functions the stalk map
is the identity of `k`. Two lemmas of `OrientationSheaf/Trivialization.lean` give the rest: on
stalks, each trivialization sends `1` to the orientation class at the point
(`SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding_stalk`, from
`TopCat.KSheaf.locallyConstantSMulIso_stalk`), and the local homology isomorphism of `j` carries
the class at `x` to the class at `j x`
(`orientationKSheafSectionOfIsOpenEmbedding_app_comp_localHomologyIsoOfIsOpenEmbedding`).

### Manifolds with corners

Now let `M` and `N` be Hausdorff spaces charted with corners on the same `E`, with models `I` and
`I'`, and let `f : M → N` be a local homeomorphism. The orientation sheaf `orientationSheaf` of
each is the pushforward from its interior of the sheaf of the orientation K-sheaf of the interior.
By invariance of the interior, `M°` is the preimage of `N°`
(`IsLocalHomeomorph.preimage_modelWithCorners_interior`), and `f` restricts to a local
homeomorphism `g : M° → N°` (`IsLocalHomeomorph.restrictModelWithCornersInterior`). So base
change along `f` for the inclusion `ContinuousMap.subtypeVal` of `N°`, through the square
`IsLocalHomeomorph.ofHom_restrictModelWithCornersInterior_comp_subtypeVal` and an isomorphism by
`IsOpen.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq`,
turns the pullback along `f` of the orientation sheaf of `N` into the pushforward from `M°` of the
pullback along `g`, and the pushforward of `orientationSheafPullbackIso` for `g` ends the
construction of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`.

On stalks at a point `x` of `M°` it is the inverse of the local homology isomorphism of `g` at
`x`, read through `orientationSheafInteriorStalkIso`
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk`): base change acts on
stalks as the identity (`TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`), and
`orientationSheafPullbackIso_stalk` gives the rest. Read through
`orientationSheafStalkIsoOfMemInterior` instead, the stalk map at a point of `M°` is the inverse of
the local homology isomorphism of `f` itself
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`),
since the local homology isomorphisms of `g` and `f` commute with the maps of the inclusions of
the interiors (`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap`). Without
boundary, for the model `𝓘(ℝ, E)`, every point is interior and the two readings of the stalks
agree (`orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf`), so through
`orientationSheafStalkLocalHomologyIso` the stalk map at any point is the inverse of the local
homology isomorphism of `f`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf`).

The composition and identity laws
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp`,
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_id`) are proved on stalks as
the laws of `orientationSheafPullbackIso` are. Stalks at boundary points are not compared: a
morphism into the orientation sheaf, a pushforward from `M°`, is determined by its maps on the
stalks at points of `M°` (`SymplecticGeometry.orientationSheaf_hom_ext`). There, the stalk lemma
reduces both laws to those of the local homology isomorphisms of the restrictions to the
interiors, since the restriction of `g ∘ f` is that of `g` composed with that of `f`, and that of
the identity is the identity.

If `M` and `N` each carry two charted structures, on models of the same dimension, with the same
interior, their orientation sheaves are equal (`orientationSheaf_eq_of_finrank_eq_of_interior_eq`
of `OrientationSheaf/InteriorEq.lean`), and the isomorphisms built from either pair agree
(`pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq`).
At a point of `M°` both are, by the stalk lemma above, the inverse of the local homology
isomorphism of `f`, and the two identifications of the stalk at `f x` with local homology agree
(`eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq`).

For a homeomorphism `f`, the adjoint transpose of this isomorphism under the adjunction between
pullback and pushforward along `f` is the inverse of the transport
`orientationSheafPushforwardIsoOfIsHomeomorph` of `OrientationSheaf/Homeomorph.lean`
(`SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`). The adjoint
transpose of a composite through base change is the pushforward along `N° → N` of an adjoint
transpose along the restriction `g : M° → N°`
(`TopCat.Sheaf.homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp`); `g` is a
homeomorphism, so `homEquiv_orientationSheafPullbackIso_hom` computes that transpose, and what
remains are identifications of iterated pushforwards
(`TopCat.Sheaf.pushforwardCompPushforwardIso_hom_app`).

The same two facts read on sections, after the unit `F ⟶ f_* f^* F` of the pullback adjunction:
`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app`
for a homeomorphism, and
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app` for a composite,
which follows from the composition law, the naturality of the unit and the units of a composite
(`TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app`).

For a homeomorphism `φ : M ≃ₜ N`, the transport `φ_* 𝔬_M ≅ 𝔬_N`, read on the pullback along `φ⁻¹`
through `TopCat.Sheaf.pullbackInvIsoPushforwardHom`, is the isomorphism of this file for the
local homeomorphism `φ⁻¹`
(`pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`).
Both are compared on the stalks at points of `N°`: there the first is the map of local homology
of `φ`
(`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`),
and the second is the inverse of the local homology isomorphism of `φ⁻¹`, which is the map of
local homology of `φ⁻¹` (`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap`).

## Main definitions

* `SymplecticGeometry.orientationSheafPullbackRestrictIso`: on an open set `U` on which `f` is an
  open embedding, the restriction of `f^* O_N` to `U` is the restriction of `O_M` to `U`.
* `SymplecticGeometry.orientationSheafPullbackIso`: for a local homeomorphism `f`, the sheaf
  pullback `f^* O_N` is isomorphic to `O_M`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`: the same for spaces
  charted with corners and their orientation sheaves `orientationSheaf`.

## Main results

* `SymplecticGeometry.orientationSheafRestrictIso_inv_app_kRestrict_singleton`: the inverse of
  `orientationSheafRestrictIso` on a point, through excision.
* `SymplecticGeometry.orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton`:
  `orientationSheafPullbackRestrictIso` on a point, through excision.
* `SymplecticGeometry.stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso`:
  for an open embedding `j`, the map on stalks of the excision pullback is the inverse of the
  excision isomorphism of local homology.
* `stalkFunctor_map_orientationSheafRestrictIso_inv_comp_sheafRestrictStalkIso_hom`:
  the map on stalks of the inverse of `orientationSheafRestrictIso` is the excision isomorphism of
  local homology.
* `SymplecticGeometry.sheafRestrictStalkMap_orientationSheafPullbackRestrictIso`: for a local
  homeomorphism, the map on stalks, read on the stalks of `M`, is the inverse of the local homology
  isomorphism of `f`.
* `SymplecticGeometry.orientationSheafPullbackIso_stalk`: the map on stalks of
  `orientationSheafPullbackIso` is the inverse of the local homology isomorphism of `f`.
* `SymplecticGeometry.homEquiv_orientationSheafPullbackIso_hom`: for a homeomorphism, the
  adjunction between sheaf pullback and pushforward sends `orientationSheafPullbackIso` to the
  inverse of `orientationSheafPushforwardIso`.
* `SymplecticGeometry.orientationSheafPullbackIso_eq_of_isOpenEmbedding`: for an open embedding,
  `orientationSheafPullbackIso` is the sheaf of the excision isomorphism of orientation K-sheaves.
* `SymplecticGeometry.orientationSheafPullbackIso_comp`: the composition law of
  `orientationSheafPullbackIso`.
* `SymplecticGeometry.orientationSheafPullbackIso_id`: the identity law of
  `orientationSheafPullbackIso`.
* `pullback_map_orientationSheafIsoOfIsOpenEmbedding_hom_comp_orientationSheafPullbackIso_hom`:
  for an open embedding `j : M → E`, the trivializations of the sheaves of orientation K-sheaves
  of `E` and `M` commute with pulling back along `j`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk`: with corners, the
  map on stalks at an interior point is the inverse of the local homology isomorphism of the
  restriction of `f` to the interiors.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf`:
  without boundary, the map on stalks is the inverse of the local homology isomorphism of `f`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` and
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_id`: the composition and
  identity laws of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`: the
  composition law for a map equal to `g ∘ f`, as an equation of morphisms.
* `pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq`:
  the isomorphisms for two charted structures on `M` and on `N` with the same interiors agree
  through the equalities of their orientation sheaves.
* `SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`: with corners,
  for a homeomorphism, the adjunction between sheaf pullback and pushforward sends
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` to the inverse of
  `orientationSheafPushforwardIsoOfIsHomeomorph`.
* `pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`:
  with corners, for a homeomorphism `φ`, the transport along `φ`, read on the pullback along
  `φ⁻¹`, is `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ⁻¹`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm`:
  with corners, for a homeomorphism `φ`, the stalk map of the isomorphism for `φ⁻¹` is the
  stalk isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of the transport along `φ`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app`: the
  composition law on the images of sections under the units.
* `pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_congr`:
  the unit followed by the isomorphism, for two equal local homeomorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Topology Manifold Module

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N]

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E`, a
continuous map `f : M → N`, and an open `U ⊆ M` on which `f` is an open embedding, the restriction
to `U` of the sheaf pullback along `f` of the sheaf of the orientation K-sheaf of `N` is
isomorphic to the restriction to `U` of the sheaf of the orientation K-sheaf of `M`. It goes
through the pullback along `U → N`, the sheaf of the K-sheaf pullback, and excision twice
(`orientationSheafPullbackRestrictIso_def`). -/
def orientationSheafPullbackRestrictIso (f : C(M, N)) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    U.sheafRestrict.obj ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))) ≅
      U.sheafRestrict.obj ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E N
  haveI := ChartedSpace.locallyCompactSpace E U
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
    ChartedSpace.locallyCompactSpace E U
  (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)
      (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) rfl).app _ ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
      (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) hU.injective).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
      (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
        (j := f.comp (ContinuousMap.subtypeVal _)) hU) ≪≫
    (orientationSheafRestrictIso k U (E := E)).symm

theorem orientationSheafPullbackRestrictIso_def (f : C(M, N)) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    orientationSheafPullbackRestrictIso k f U hU (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E N
      haveI := ChartedSpace.locallyCompactSpace E U
      haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
        ChartedSpace.locallyCompactSpace E U
      (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)
          (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) rfl).app _ ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) hU.injective).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
            (j := f.comp (ContinuousMap.subtypeVal _)) hU) ≪≫
        (orientationSheafRestrictIso k U (E := E)).symm :=
  (rfl)

/-- The isomorphisms that `orientationSheafPullbackRestrictIso` composes on the side of `N`, read
on a compact set, for any open embedding `j : X → N`. Let `s` be a section of the sheaf of the
orientation K-sheaf of `N` over an open `V`. Take the image of `s` in the sheaf pullback along `j`
over `j⁻¹(V)`, carry it to the sheaf of the orientation K-sheaf of `X` by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` and excision, and read its component on a
compact `L ⊆ j⁻¹(V)` in `Hₙ(N, N ∖ j(L))`, `n = dim E`, through the map that `j` induces: this is
the component of `s` on `j(L)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict
    {X : Type w} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] (j : C(X, N))
    (hj : IsOpenEmbedding j) (V : Opens (TopCat.of N)) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map (TopCat.ofHom j)).obj V) :
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E X
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom j)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).app (Opposite.op V) ≫
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := TopCat.ofHom j)
          hj.injective).hom.app _ ≫
        (TopCat.sheafEquivKSheaf _ _).inverse.map
          (TauCeti.orientationKSheafPullbackIso (M := X) (N := N) (ModuleCat.of k k) E
            (j := j) hj).hom).hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom j)).obj V)) ≫
      (TauCeti.orientationKSheaf (ModuleCat.of k k) X E).obj.kRestrict _ L hL ≫
      CategoryStruct.comp
        (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) X (finrank ℝ E)).obj
          (Opposite.op L))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) X E)))
        (TauCeti.localHomologyMap (ModuleCat.of k k) j (T := j '' (L : Set X))
          (hj.injective.preimage_image _).subset (finrank ℝ E)) =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) N (finrank ℝ E)).obj
          (Opposite.op (L.map _ j.continuous)))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V
          (L.map _ j.continuous) (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (L.map _ j.continuous)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E))) := by
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E X
  -- the statement has no `eqToHom` of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj` before the
  -- component on `L`, the lemma below has one: it is put in first
  rw [← TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp
      (TauCeti.orientationKSheaf (ModuleCat.of k k) X E) ((Opens.map (TopCat.ofHom j)).obj V)
      ((TauCeti.orientationKSheaf (ModuleCat.of k k) X E).obj.kRestrict _ L hL), Category.assoc,
    TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict_assoc,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    TopCat.KSheaf.eqToHom_pullback_obj_obj_obj_symm_comp]
  refine (whisker_eq _ (TauCeti.orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap
    (M := X) (N := N) (ModuleCat.of k k) E (j := j) hj (Opposite.op L))).trans ?_
  -- both sides are `eqToHom`s between the same objects, up to `TopCat.KSheaf.pullback_obj_obj`
  rfl

/-- The isomorphisms that `orientationSheafPullbackRestrictIso` composes on the side of `N`, read
on germs at a point, for any open embedding `j : X → N`. Let `s` be a section of the sheaf of the
orientation K-sheaf of `N` over an open `V ∋ j x`. Carry its image in the sheaf pullback along `j`
to the sheaf of the orientation K-sheaf of `X` as in
`pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict`: its germ at `x`, read
in `Hₙ(X, X ∖ {x})`, `n = dim E`, by `orientationKSheafStalkIso`, is the germ of `s` at `j x`,
read in `Hₙ(N, N ∖ {j x})`, carried by the inverse of the excision isomorphism
`TauCeti.localHomologyIsoOfIsOpenEmbedding` of `j`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ
    {X : Type w} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] (j : C(X, N))
    (hj : IsOpenEmbedding j) (V : Opens (TopCat.of N)) (x : X) (hx : j x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E X
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom j)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).app (Opposite.op V) ≫
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := TopCat.ofHom j)
          hj.injective).hom.app _ ≫
        (TopCat.sheafEquivKSheaf _ _).inverse.map
          (TauCeti.orientationKSheafPullbackIso (M := X) (N := N) (ModuleCat.of k k) E
            (j := j) hj).hom).hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom j)).obj V)) ≫
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of X)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) X E)).presheaf.germ
        ((Opens.map (TopCat.ofHom j)).obj V) x hx ≫
      (orientationKSheafStalkIso k X x (E := E)).hom =
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)).presheaf.germ V (j x) hx ≫
        (orientationKSheafStalkIso k N (j x) (E := E)).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj x (finrank ℝ E)).inv := by
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E X
  have hmap : ({x} : Compacts X).map _ j.continuous = {j x} := Compacts.map_singleton _ x
  -- read both germs as components on points
  rw [germ_orientationKSheafStalkIso_hom k X x ((Opens.map (TopCat.ofHom j)).obj V)
      (Opens.mem_map.2 hx),
    ← Category.assoc _ (orientationKSheafStalkIso k N (j x) (E := E)).hom,
    germ_orientationKSheafStalkIso_hom k N (j x) V hx, orientationKSheafKRestrictSingleton_def,
    orientationKSheafKRestrictSingleton_def]
  refine (Iso.eq_comp_inv _).2 ?_
  erw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom,
    ← TauCeti.localHomologyMap_comp_eqToHom (ModuleCat.of k k) (f := j) (S := {x})
      (hj.injective.preimage_image _).subset (Set.image_singleton (f := j) (a := x))]
  rw [← TopCat.KPresheaf.kRestrict_comp_eqToHom _ V hmap (by
    rw [Compacts.coe_map]; exact Set.image_subset_iff.2 (Set.singleton_subset_iff.2 hx))]
  refine Eq.trans ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _))))) ?_
  refine (pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict_assoc k j hj V {x}
    (Set.singleton_subset_iff.2 hx) _ (E := E)).trans ?_
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (eqToHom_trans _ _)).trans
    ((whisker_eq _ (eqToHom_trans _ _)).symm.trans (Category.assoc _ _ _).symm))

/-- **Stalks of the excision pullback.** For an open embedding `j : X → N`, the isomorphism
between the sheaf pullback along `j` of the sheaf of the orientation K-sheaf of `N` and the sheaf
of the orientation K-sheaf of `X`, composed of `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`
and the sheaf of the excision isomorphism `TauCeti.orientationKSheafPullbackIso`, on stalks at
`x`. Read the stalk of the pullback at `x` as the stalk at `j x` (`TopCat.Sheaf.stalkPullbackIso`)
and the stalks of the sheaves of orientation K-sheaves as local homology at points
(`orientationKSheafStalkIso`): the map `Hₙ(N, N ∖ {j x}) → Hₙ(X, X ∖ {x})`, `n = dim E`, that it
gives is the inverse of the excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of
`j` at `x`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso
    {X : Type w} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] (j : C(X, N))
    (hj : IsOpenEmbedding j) (x : X) :
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E X
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom j)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of X) x).map
        ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := TopCat.ofHom j)
            hj.injective).app (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) ≪≫
          (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
            (TauCeti.orientationKSheafPullbackIso (M := X) (N := N) (ModuleCat.of k k) E
              (j := j) hj)).hom.hom ≫
      (orientationKSheafStalkIso k X x (E := E)).hom =
      (orientationKSheafStalkIso k N (j x) (E := E)).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj x (finrank ℝ E)).inv := by
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E X
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  rw [TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  exact pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ k j hj V x hV (E := E)

/-- The inverse of `orientationSheafRestrictIso` read on `{x}`, for a point `x` of an open `V ⊆ U`.
The component on `{x}` of the image of a section of the sheaf of `U` under the inverse, read in
`Hₙ(M, M ∖ {x})`, `n = dim E`, is its component on `{x}` in `Hₙ(U, U ∖ {x})` carried to
`Hₙ(M, M ∖ {x})` by the excision isomorphism of the inclusion `U → M`. -/
theorem orientationSheafRestrictIso_inv_app_kRestrict_singleton (U : Opens (TopCat.of M))
    (V : Opens U) (x : U) (hx : x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E U
    (orientationSheafRestrictIso k U (E := E)).inv.hom.app (Opposite.op V) ≫
        CategoryStruct.comp
          (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
            (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
          ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) {(x : M)}
            (Set.singleton_subset_iff.2 ((IsOpenMap.apply_mem_functor_obj_iff
            U.isOpenEmbedding_ofHomVal.isOpenMap U.isOpenEmbedding_ofHomVal.injective).2 hx)))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict V {x}
          (Set.singleton_subset_iff.2 hx) ≫
        CategoryStruct.comp
          (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) U (finrank ℝ E)).obj
            (Opposite.op ({x} : Compacts U)))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts U)))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) U E)))
          (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
            U.isOpenEmbedding' x (finrank ℝ E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E U
  have h := orientationSheafRestrictIso_hom_app_kRestrict k U (E := E) V {x}
    (Set.singleton_subset_iff.2 hx)
  refine (cancel_epi ((orientationSheafRestrictIso k U (E := E)).hom.hom.app (Opposite.op V))).1 ?_
  rw [← Category.assoc, ← NatTrans.comp_app, ObjectProperty.isoHom_inv_id_hom, NatTrans.id_app,
    Category.id_comp]
  rw [← TopCat.KPresheaf.kRestrict_comp_eqToHom _ _
    (Compacts.map_singleton continuous_subtypeVal x)
    (Set.image_mono (Set.singleton_subset_iff.2 hx))]
  refine Eq.trans ?_ ((h.symm =≫ eqToHom (congrArg (fun K ↦
    (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj (Opposite.op K))
      (Compacts.map_singleton continuous_subtypeVal x))).trans ?_)
  · exact (Category.assoc _ _ _).trans
      (whisker_eq _ ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))
  rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, TauCeti.localHomologyMap_comp_eqToHom]
  · rfl
  · exact Set.image_singleton

/-- **Stalks of the inverse of `orientationSheafRestrictIso`.** At a point `x` of an open `U ⊆ M`,
read the stalks of the sheaves of orientation K-sheaves as local homology at points
(`orientationKSheafStalkIso`), and the stalk of the restriction to `U` as the stalk on `M`
(`TopologicalSpace.Opens.sheafRestrictStalkIso`): the map `Hₙ(U, U ∖ {x}) → Hₙ(M, M ∖ {x})`,
`n = dim E`, that the inverse of `orientationSheafRestrictIso` gives is the excision isomorphism
`TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion `U → M` at `x`. -/
@[reassoc]
theorem stalkFunctor_map_orientationSheafRestrictIso_inv_comp_sheafRestrictStalkIso_hom
    (U : Opens (TopCat.of M)) (x : U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E U
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of U) x).map
        (orientationSheafRestrictIso k U (E := E)).inv.hom ≫
      (U.sheafRestrictStalkIso _ x).hom ≫ (orientationKSheafStalkIso k M (x : M) (E := E)).hom =
      (orientationKSheafStalkIso k U x (E := E)).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) U.isOpenEmbedding' x
          (finrank ℝ E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E U
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, Opens.germ_sheafRestrictStalkIso_hom_assoc]
  rw [germ_orientationKSheafStalkIso_hom k M (E := E),
    germ_orientationKSheafStalkIso_hom_assoc k U (E := E),
    orientationKSheafKRestrictSingleton_def, orientationKSheafKRestrictSingleton_def]
  exact orientationSheafRestrictIso_inv_app_kRestrict_singleton k U V x hV

/-- `orientationSheafPullbackRestrictIso` read on a point `x` of `U`. Let `s` be a section of the
sheaf of the orientation K-sheaf of `N` over an open `V ∋ f x`. Take its image in the sheaf
pullback along `f`, restrict it to the image in `M` of the preimage of `V` in `U`, and carry it
by the isomorphism: its component on `{x}`, in `Hₙ(M, M ∖ {x})`, `n = dim E`, is the component of
`s` on `{f x}`, in `Hₙ(N, N ∖ {f x})`, carried to `Hₙ(U, U ∖ {x})` by the inverse of the excision
isomorphism of `U → N` and then to `Hₙ(M, M ∖ {x})` by that of `U → M`; the components on points
are `orientationKSheafKRestrictSingleton`. The `eqToHom` reads the sections of the pullback over
the image as those of its restriction to `U` (`TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'`),
as in
`TopologicalSpace.Opens.pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app`;
it is an identity by definition. -/
@[reassoc]
theorem orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton (f : C(M, N))
    (U : Opens (TopCat.of M)) (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M)))
    (V : Opens (TopCat.of N)) (x : U) (hx : f x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).app (Opposite.op V) ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).presheaf.map
        (homOfLE (by rintro _ ⟨_, hy, rfl⟩; exact hy) :
          U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
            ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) ⟶
          (Opens.map (TopCat.ofHom f)).obj V).op ≫
      eqToHom (U.sheafRestrict_obj_obj_obj'
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)))
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V)).symm ≫
      (orientationSheafPullbackRestrictIso k f U hU (E := E)).hom.hom.app
        (Opposite.op
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V)) ≫
      orientationKSheafKRestrictSingleton k M (x : M)
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
            ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V))
          ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
            U.isOpenEmbedding_ofHomVal.injective).2 (Opens.mem_map.2 hx)) =
      orientationKSheafKRestrictSingleton k N (f x) V hx ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU x (finrank ℝ E)).inv ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          U.isOpenEmbedding' x (finrank ℝ E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  rw [orientationKSheafKRestrictSingleton_def, orientationKSheafKRestrictSingleton_def]
  simp only [orientationSheafPullbackRestrictIso_def, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- the side of `U`: the inverse of `orientationSheafRestrictIso` on `{x}`
  erw [Category.assoc, Category.assoc, Category.assoc,
    orientationSheafRestrictIso_inv_app_kRestrict_singleton k U
      ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) x hx]
  -- the restriction to `U` of the pullback along `f` is the pullback along `U → N`
  rw [Opens.pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app_assoc
    (C := ModuleCat.{w} k) (f := TopCat.ofHom f) (U := U)
    (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M)))) rfl]
  -- the side of `N`: the pullback along `U → N` and excision on `{x}`
  -- the germ lemma, read on components on points
  have hN := pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ k (X := U)
    (f.comp (ContinuousMap.subtypeVal (U : Set M))) hU V x hx (E := E)
  rw [germ_orientationKSheafStalkIso_hom_assoc k N
      (f.comp (ContinuousMap.subtypeVal (U : Set M)) x) V hx (E := E),
    germ_orientationKSheafStalkIso_hom k U x
      ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) hx
      (E := E)] at hN
  -- `erw`: on the side of `N` the point is `(f.comp Subtype.val) x`, not `f x`, so the proofs
  -- of membership have their types only up to unfolding `ContinuousMap.comp`
  erw [orientationKSheafKRestrictSingleton_def, orientationKSheafKRestrictSingleton_def] at hN
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hN
  erw [reassoc_of% hN]
  -- `rfl`: the two sides differ only in the point, `(f.comp Subtype.val) x` and `f x`;
  -- `rw [ContinuousMap.comp_apply]` fails its motive, as the proofs of membership depend on it
  rfl

/-- For a local homeomorphism `f`, the map on stalks at a point `x` of `U` of
`orientationSheafPullbackRestrictIso`, read through
`TopologicalSpace.Opens.sheafRestrictStalkMap`, is the map that does not depend on `U`: the
stalk of `f^* O_N` at `x` read as the stalk of `O_N` at `f x` (`TopCat.Sheaf.stalkPullbackIso`),
then as local homology `Hₙ(N, N ∖ {f x})`, `n = dim E` (`orientationKSheafStalkIso`), sent to
`Hₙ(M, M ∖ {x})` by the inverse of the local homology isomorphism
`TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`, and read as the stalk of `O_M` at
`x`. -/
theorem sheafRestrictStalkMap_orientationSheafPullbackRestrictIso (f : C(M, N))
    (hf : IsLocalHomeomorph f) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) (x : U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    U.sheafRestrictStalkMap (orientationSheafPullbackRestrictIso k f U hU (E := E)).hom x =
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) x).inv ≫
        (orientationKSheafStalkIso k N (f x) (E := E)).hom ≫
        (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x
          (finrank ℝ E)).inv ≫
        (orientationKSheafStalkIso k M x (E := E)).inv := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  -- move the isomorphisms of the right side to the left, so that the map is read from the stalk
  -- of `O_N` at `f x` to local homology at `f x`
  rw [Opens.sheafRestrictStalkMap_def]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv, Iso.eq_comp_inv, Iso.eq_inv_comp]
  simp only [Category.assoc]
  -- split the stalk map into the steps of `orientationSheafPullbackRestrictIso`, keeping the two
  -- steps on the side of `N` together, as the excision stalk lemma has them
  rw [orientationSheafPullbackRestrictIso_def, Iso.trans_hom, ← Iso.trans_assoc, Iso.trans_hom,
    Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp, Iso.app_hom]
  simp only [Category.assoc]
  rw [U.stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_assoc,
    stalkFunctor_map_orientationSheafRestrictIso_inv_comp_sheafRestrictStalkIso_hom_assoc]
  -- `erw`: the K-sheaf pullback in `orientationSheafPullbackRestrictIso` is along `U` seen as the
  -- type `↑↑U`, and the excision stalk lemma has `↥U`
  erw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso_assoc]
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans (ModuleCat.of k k) hf U.isOpen hU
    x.property, Iso.trans_hom, Iso.symm_hom]
  -- `erw`: the point `⟨↑x, _⟩` of `U` that Tau Ceti's lemma gives is `x` only up to eta
  erw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- the point `(f.comp (ContinuousMap.subtypeVal U)) x` is `f x` by definition, and it occurs in
  -- the type of the stalk, so it is not rewritten
  rfl

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E` and a
local homeomorphism `f : M → N`, the sheaf pullback along `f` of the sheaf of the orientation
K-sheaf of `N` is isomorphic to the sheaf of the orientation K-sheaf of `M`. It is glued
(`TopCat.Sheaf.glueIsoOfStalkMap`) from the isomorphisms `orientationSheafPullbackRestrictIso`
over the open sets on which `f` is an open embedding (`orientationSheafPullbackIso_def`). -/
def orientationSheafPullbackIso (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E N
  TopCat.Sheaf.glueIsoOfStalkMap (X := TopCat.of M) hf.isOpenCover_isOpenEmbedding_comp_val
    (fun U ↦ orientationSheafPullbackRestrictIso k f U.val U.property (E := E))
    (fun x ↦ (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) _ x).inv ≫
      (orientationKSheafStalkIso k N (f x) (E := E)).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).inv ≫
      (orientationKSheafStalkIso k M x (E := E)).inv)
    (fun U x hx ↦ sheafRestrictStalkMap_orientationSheafPullbackRestrictIso k f hf U.val
      U.property ⟨x, hx⟩)

theorem orientationSheafPullbackIso_def (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    orientationSheafPullbackIso k f hf (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E N
      TopCat.Sheaf.glueIsoOfStalkMap (X := TopCat.of M) hf.isOpenCover_isOpenEmbedding_comp_val
        (fun U ↦ orientationSheafPullbackRestrictIso k f U.val U.property (E := E))
        (fun x ↦ (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) _ x).inv ≫
          (orientationKSheafStalkIso k N (f x) (E := E)).hom ≫
          (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x
            (finrank ℝ E)).inv ≫
          (orientationKSheafStalkIso k M x (E := E)).inv)
        (fun U x hx ↦ sheafRestrictStalkMap_orientationSheafPullbackRestrictIso k f hf U.val
          U.property ⟨x, hx⟩) :=
  (rfl)

/-- The restriction of `orientationSheafPullbackIso` to an open set `U` on which `f` is an open
embedding is `orientationSheafPullbackRestrictIso`. -/
theorem sheafRestrict_map_orientationSheafPullbackIso_hom (f : C(M, N))
    (hf : IsLocalHomeomorph f) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    U.sheafRestrict.map (orientationSheafPullbackIso k f hf (E := E)).hom =
      (orientationSheafPullbackRestrictIso k f U hU (E := E)).hom := by
  rw [orientationSheafPullbackIso_def, TopCat.Sheaf.glueIsoOfStalkMap_hom]
  exact TopCat.Sheaf.sheafRestrict_map_glueHomOfStalkMap (X := TopCat.of M)
    hf.isOpenCover_isOpenEmbedding_comp_val _ _ ⟨U, hU⟩

/-- The map on stalks of `orientationSheafPullbackIso` at a point `x` of `M`. Read the stalk of
`f^* O_N` at `x` as the stalk of `O_N` at `f x` (`TopCat.Sheaf.stalkPullbackIso`) and the stalks
of the sheaves of orientation K-sheaves as local homology at points (`orientationKSheafStalkIso`):
the map `Hₙ(N, N ∖ {f x}) → Hₙ(M, M ∖ {x})`, `n = dim E`, that it gives is the inverse of the
local homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`. -/
@[reassoc]
theorem orientationSheafPullbackIso_stalk (f : C(M, N)) (hf : IsLocalHomeomorph f) (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
        (orientationSheafPullbackIso k f hf (E := E)).hom.hom ≫
      (orientationKSheafStalkIso k M x (E := E)).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).hom =
      (orientationKSheafStalkIso k N (f x) (E := E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  rw [orientationSheafPullbackIso_def, TopCat.Sheaf.glueIsoOfStalkMap_hom,
    TopCat.Sheaf.stalkFunctor_map_glueHomOfStalkMap_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- **The pullback along a homeomorphism agrees with the pushforward.** For Hausdorff spaces `M`
and `N` charted on a finite-dimensional real normed space `E`, manifolds without boundary, and a
homeomorphism `f : M → N`, the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` between the
sheaf pullback and the sheaf pushforward along `f` sends the morphism `f^* O_N ⟶ O_M` of
`orientationSheafPullbackIso` to the inverse `O_N ⟶ f_* O_M` of
`orientationSheafPushforwardIso`, `O_M` and `O_N` the sheaves of the orientation K-sheaves. -/
theorem homEquiv_orientationSheafPullbackIso_hom (f : C(M, N)) (hf : IsHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) (TopCat.ofHom f)).homEquiv _ _
        (orientationSheafPullbackIso k f hf.isOpenEmbedding.isLocalHomeomorph (E := E)).hom =
      (orientationSheafPushforwardIso k f hf (E := E)).inv := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  -- the composite with `orientationSheafPushforwardIso` is the identity on the stalk at each
  -- point `f x`, which `orientationKSheafStalkIso` reads in `Hₙ(N, N ∖ {f x})`
  rw [← Iso.comp_hom_eq_id]
  refine TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf.surjective y
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ (cancel_mono
    (orientationKSheafStalkIso k N (f x) (E := E)).hom).1 ?_
  simp only [Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    germ_orientationKSheafStalkIso_hom, orientationKSheafKRestrictSingleton_def,
    ObjectProperty.FullSubcategory.id_hom,
    CategoryTheory.Functor.map_id, TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  -- `erw`: the identity is that of the stalk written as the image of the stalk functor
  erw [Category.id_comp]
  rw [germ_orientationKSheafStalkIso_hom]
  have hstalk := orientationSheafPullbackIso_stalk k f hf.isOpenEmbedding.isLocalHomeomorph x
    (E := E)
  -- the local homology isomorphism of the homeomorphism `f` is its map of local homology
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap _ f hf.isOpenEmbedding]
    at hstalk
  -- read the right side through the stalk lemma of `orientationSheafPullbackIso`, then back on
  -- sections over `f⁻¹ V`; the steps are composed as terms, since the sections of the sheaf of a
  -- K-sheaf are those of the K-sheaf only by unfolding
  conv_rhs => rw [← germ_orientationKSheafStalkIso_hom k N (f x) V hV, ← hstalk]
  refine Eq.trans ?_ ((TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc (TopCat.ofHom f) _ x V hV
    _).trans (whisker_eq _ ((TopCat.Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).trans
      (whisker_eq _ (germ_orientationKSheafStalkIso_hom_assoc k M x _ _ _))))).symm
  rw [eqToHom_trans]
  refine (Category.assoc _ _ _).symm.trans ((comp_eqToHom_iff _ _ _).2 ?_)
  have hP := orientationSheafPushforwardIso_hom_app_kRestrict k f hf V {f x}
    (Set.singleton_subset_iff.2 hV) {x}
    (Set.singleton_subset_iff.2 (Opens.mem_map.2 hV)) (fun _ hy ↦ hf.injective hy) (E := E)
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ← TopCat.Sheaf.pullbackPushforwardUnit_def]
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ hP))).trans ?_)
  rw [orientationKSheafKRestrictSingleton_def]
  -- `rfl`: the two sides differ only in their bracketing and in how the pushforward of a
  -- morphism is written on `V`, by definition its component on `f⁻¹ V`
  rfl

/-- For an open embedding `f : M → N`, `orientationSheafPullbackIso` is excision: it is
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`, which identifies the sheaf pullback along `f`
with the sheaf of the K-sheaf pullback, followed by the sheaf of the excision isomorphism
`TauCeti.orientationKSheafPullbackIso` of `f`, with no restriction to an open set, unlike
`orientationSheafPullbackRestrictIso`. -/
theorem orientationSheafPullbackIso_eq_of_isOpenEmbedding (f : C(M, N))
    (hf : IsOpenEmbedding f) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    orientationSheafPullbackIso k f hf.isLocalHomeomorph (E := E) =
      (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := TopCat.ofHom f) hf.injective).app
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (TauCeti.orientationKSheafPullbackIso (M := M) (N := N) (ModuleCat.of k k) E
            (j := f) hf) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  refine Iso.ext (TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_)
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) _ x).hom).1 ?_
  refine (cancel_mono (orientationKSheafStalkIso k M x (E := E)).hom).1 ?_
  refine (cancel_mono (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    hf.isLocalHomeomorph x (finrank ℝ E)).hom).1 ?_
  simp only [Category.assoc]
  rw [orientationSheafPullbackIso_stalk,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationKSheafPullbackIso_assoc,
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _ hf,
    Iso.inv_hom_id, Category.comp_id]

/-- **Composition law of `orientationSheafPullbackIso`.** For local homeomorphisms `f : M → N` and
`g : N → P`, the isomorphism `(g ∘ f)^* O_P ≅ O_M` is the identification
`(g ∘ f)^* O_P ≅ f^* g^* O_P` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the
pullback along `f` of the isomorphism `g^* O_P ≅ O_N` and by the isomorphism `f^* O_N ≅ O_M`. -/
theorem orientationSheafPullbackIso_comp {P : Type w} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E P] (f : C(M, N)) (g : C(N, P)) (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E P
    orientationSheafPullbackIso k (g.comp f) (hg.comp hf) (E := E) =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom f)
          (g := TopCat.ofHom g) rfl).symm.app
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of P)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) P E)) ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).mapIso
          (orientationSheafPullbackIso k g hg (E := E)) ≪≫
        orientationSheafPullbackIso k f hf (E := E) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E P
  refine Iso.ext (TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_)
  -- compare both sides after `stalkPullbackIso` and the local homology isomorphisms
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (g.comp f)) _ x).hom).1 ?_
  refine (cancel_mono ((orientationKSheafStalkIso k M x (E := E)).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hg (f x)
      (finrank ℝ E)).hom)).1 ?_
  have hs :=
    TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans
      f g _ (orientationSheafPullbackIso k g hg (E := E))
      (orientationSheafPullbackIso k f hf (E := E)) x
  refine Eq.trans ?_ (eq_whisker hs _).symm
  have hgf := orientationSheafPullbackIso_stalk k (g.comp f) (hg.comp hf) x (E := E)
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_comp _ hg hf, Iso.trans_hom] at hgf
  simp only [Category.assoc]
  rw [hgf, orientationSheafPullbackIso_stalk_assoc]
  -- `exact`: the two sides differ by `(g.comp f) x = g (f x)` (`ContinuousMap.comp_apply`), which
  -- holds by definition and cannot be rewritten, since the point occurs in the types of the stalks
  exact (orientationSheafPullbackIso_stalk k g hg (f x) (E := E)).symm

/-- **Identity law of `orientationSheafPullbackIso`.** For the identity of `M`, the isomorphism
`(𝟙 M)^* O_M ≅ O_M` is the identification of the sheaf pullback along the identity with the
identity functor, `TopCat.Sheaf.pullbackIdIso`, at `O_M`. -/
theorem orientationSheafPullbackIso_id (hid : IsLocalHomeomorph (ContinuousMap.id M)) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationSheafPullbackIso k (ContinuousMap.id M) hid (E := E) =
      (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).app
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) := by
  have := ChartedSpace.locallyCompactSpace E M
  refine Iso.ext (TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_)
  have hx := orientationSheafPullbackIso_stalk k (ContinuousMap.id M) hid x (E := E)
  -- the local homology isomorphism of the identity is the identity; stated here because the map
  -- is `⇑(ContinuousMap.id M)`, which `rw` does not match with the `id` of the lemma
  have hL : TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hid x (finrank ℝ E) =
      Iso.refl _ :=
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_id _ hid x _
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (𝟙 (TopCat.of M)) _ x).hom).1 ?_
  rw [Iso.app_hom, TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app]
  refine (Iso.cancel_iso_hom_right _ _ (orientationKSheafStalkIso k M x (E := E) ≪≫
    TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hid x (finrank ℝ E))).1 ?_
  simp only [Iso.trans_hom, Category.assoc]
  refine hx.trans ?_
  rw [hL]
  -- `exact`: the point `ContinuousMap.id M x` is `x` only up to unfolding
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

section Trivialization

variable {j : C(M, E)} (hj : IsOpenEmbedding j) (ω : Orientation ℝ E (Fin (finrank ℝ E)))

/-- **The orientation sheaf pulled back along an open embedding into `E`.** For a Hausdorff space
`M` charted on `E`, an open embedding `j : M → E` and an orientation `ω` of `E`, the trivializations
`orientationSheafIsoOfIsOpenEmbedding` of the sheaves of the orientation K-sheaves of `E` (for the
identity of `E`) and of `M` (for `j`) are compatible with pulling back along `j`: the pullback
along `j` of the trivialization for `E`, followed by `orientationSheafPullbackIso`, is the
isomorphism `TopCat.Hom.locallyConstantModuleCatSheafPullbackIso` of the sheaves of locally
constant `k`-valued functions, followed by the trivialization for `M`. -/
theorem pullback_map_orientationSheafIsoOfIsOpenEmbedding_hom_comp_orientationSheafPullbackIso_hom :
    haveI := ChartedSpace.locallyCompactSpace E M
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
        (orientationSheafIsoOfIsOpenEmbedding k (j := ContinuousMap.id E) IsOpenEmbedding.id
          ω).hom ≫
      (orientationSheafPullbackIso k j hj.isLocalHomeomorph (E := E)).hom =
    ((TopCat.ofHom j).locallyConstantModuleCatSheafPullbackIso k k).hom ≫
      (orientationSheafIsoOfIsOpenEmbedding k hj ω).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have hid : IsOpenEmbedding (ContinuousMap.id E) := IsOpenEmbedding.id
  refine TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_
  rw [← cancel_epi
      ((TopCat.locallyConstantModuleCatSheafStalkEquiv (TopCat.of E) k k (j x)).toModuleIso.inv ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom j)
          (TopCat.locallyConstantModuleCatSheaf (TopCat.of E) k k) x).hom),
    ← cancel_mono ((orientationKSheafStalkIso k M x (E := E)).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hj.isLocalHomeomorph x
        (finrank ℝ E)).hom)]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc (TopCat.ofHom j)
      (orientationSheafIsoOfIsOpenEmbedding k (j := ContinuousMap.id E) hid ω).hom x,
    orientationSheafPullbackIso_stalk,
    TopCat.Hom.stalkFunctor_map_locallyConstantModuleCatSheafPullbackIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, TopCat.hom_ofHom]
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _ hj]
  have hE :=
    orientationKSheafSectionOfIsOpenEmbedding_app_comp_localHomologyIsoOfIsOpenEmbedding
      k hid ω (j x)
  have hid_hom : (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hid (j x)
      (finrank ℝ E)).hom = 𝟙 _ :=
    congrArg Iso.hom (TauCeti.localHomologyIsoOfIsOpenEmbedding_id _ (j x) _)
  exact (orientationSheafIsoOfIsOpenEmbedding_stalk k hid ω (j x)).trans ((whisker_eq _
    ((Category.comp_id _).symm.trans (whisker_eq _ hid_hom.symm))).trans (hE.trans
    ((orientationKSheafSectionOfIsOpenEmbedding_app_comp_localHomologyIsoOfIsOpenEmbedding
      k hj ω x).symm.trans (orientationSheafIsoOfIsOpenEmbedding_stalk_assoc k hj ω x _).symm)))

end Trivialization

end SymplecticGeometry

namespace SymplecticGeometry

section Corners

/-! ### Manifolds with corners

For spaces charted with corners, the orientation sheaf `orientationSheaf` is a pushforward from
the interior, and a local homeomorphism maps the interior of `M` onto an open set whose preimage
is the interior of `M`. Base change for this square of the inclusions of the interiors and the
restriction `IsLocalHomeomorph.restrictModelWithCornersInterior`, followed by the pushforward of
`orientationSheafPullbackIso` for that restriction, identifies the pullback of the orientation
sheaf of `N` with the orientation sheaf of `M`. -/

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' N]

/-- **The pullback of orientation sheaves along a local homeomorphism**, for Hausdorff spaces `M`
and `N` charted with corners on the same finite-dimensional real normed space `E`, with models
`I` and `I'`: for a local homeomorphism `f : M → N`, the sheaf pullback along `f` of the
orientation sheaf of `N` is isomorphic to the orientation sheaf of `M`. Both are pushforwards
from the interiors; base change along `f` for the inclusion of `N°` and the pushforward of
`orientationSheafPullbackIso` for the restriction `M° → N°` of `f` give the isomorphism
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_def`). -/
def orientationSheafPullbackIsoOfIsLocalHomeomorph (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj (orientationSheaf k N I') ≅
      orientationSheaf k M I :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
  (TopCat.Sheaf.pullback _ (TopCat.ofHom f)).mapIso (eqToIso (orientationSheaf_def k N I')) ≪≫
    @asIso _ _ _ _ ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (hf.ofHom_restrictModelWithCornersInterior_comp_subtypeVal I I' rfl)).app
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior N))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I'.interior N) E)))
      (IsOpen.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq _
        (f := TopCat.ofHom f) hf (I'.isOpen_interior_of_finiteDimensional N)
        (hf.preimage_modelWithCorners_interior I I' rfl) _ _) ≪≫
    (TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).mapIso
      (orientationSheafPullbackIso k (hf.restrictModelWithCornersInterior I I' rfl)
        (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) (E := E)) ≪≫
    eqToIso (orientationSheaf_def k M I).symm

theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_def (f : C(M, N))
    (hf : IsLocalHomeomorph f) :
    orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
      (TopCat.Sheaf.pullback _ (TopCat.ofHom f)).mapIso
          (eqToIso (orientationSheaf_def k N I')) ≪≫
        @asIso _ _ _ _ ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (hf.ofHom_restrictModelWithCornersInterior_comp_subtypeVal I I' rfl)).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior N))).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) (I'.interior N) E)))
          (IsOpen.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq _
            (f := TopCat.ofHom f) hf (I'.isOpen_interior_of_finiteDimensional N)
            (hf.preimage_modelWithCorners_interior I I' rfl) _ _) ≪≫
        (TopCat.Sheaf.pushforward _
            (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).mapIso
          (orientationSheafPullbackIso k (hf.restrictModelWithCornersInterior I I' rfl)
            (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) (E := E)) ≪≫
        eqToIso (orientationSheaf_def k M I).symm :=
  (rfl)


/-- The map on stalks of `orientationSheafPullbackIsoOfIsLocalHomeomorph` at a point `x` of the
interior `M°`. Read the stalk of the pullback at `x` as the stalk of the orientation sheaf of `N`
at `f x` (`TopCat.Sheaf.stalkPullbackIso`), and the stalks of the orientation sheaves at interior
points as local homology of the interiors (`orientationSheafInteriorStalkIso`): the map
`Hₙ(N°, N° ∖ {f x}) → Hₙ(M°, M° ∖ {x})`, `n = dim E`, that it gives is the inverse of the local
homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of the restriction
`M° → N°` of `f` at `x`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk (f : C(M, N))
    (hf : IsLocalHomeomorph f) (x : I.interior M) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k N I') x.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x.val).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom.hom ≫
      (orientationSheafInteriorStalkIso k M I x).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) x (finrank ℝ E)).hom =
      (orientationSheafInteriorStalkIso k N I'
        (hf.restrictModelWithCornersInterior I I' rfl x)).hom := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have hφ := orientationSheafPullbackIso_stalk k (hf.restrictModelWithCornersInterior I I' rfl)
    (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) x (E := E)
  rw [← Iso.eq_inv_comp] at hφ
  have hbc := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app
    (ModuleCat.{w} k) (hf.ofHom_restrictModelWithCornersInterior_comp_subtypeVal I I' rfl)
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior N))).inverse.obj
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I'.interior N) E)) x
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_def,
    orientationSheafInteriorStalkIso_def k N I']
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  simp only [Functor.map_comp, Category.assoc]
  -- the stalk map of the pushforward from `M°`, read through `orientationSheafInteriorStalkIso`
  rw [stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom_assoc]
  -- `erw`: the stalk of the pushforward at `x` and that of the presheaf pushforward at the image
  -- of `x` are the same only up to unfolding, so `rw [Category.assoc]` finds no instance; the
  -- first argument is given so that `erw` does not unfold `stalkPushforward` itself
  erw [Category.assoc (TopCat.Presheaf.stalkPushforward _ _ _ _),
    Category.assoc ((TopCat.Presheaf.stalkFunctor _ _).map _), hφ]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, asIso_hom]
  -- `erw`: `hbc` is stated at the image of `x` under the inclusion `M° → M`
  erw [reassoc_of% hbc, Iso.hom_inv_id_assoc, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp, Iso.trans_hom, TopCat.Presheaf.stalkPushforwardIso_hom]
  -- the two sides differ only in how the image of `x` in `N°` is written: as the inclusion
  -- `TopCat.ofHom (ContinuousMap.subtypeVal _)` applied to the image in `N°`, and as its value
  rfl


/-- The map on stalks of `orientationSheafPullbackIsoOfIsLocalHomeomorph` at a point `x` of the
interior `M°`, read in the local homology of `M` and `N` themselves. Read the stalk of the
pullback at `x` as the stalk of the orientation sheaf of `N` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), and the stalks of the orientation sheaves at interior points as
`Hₙ(M, M ∖ {x})` and `Hₙ(N, N ∖ {f x})`, `n = dim E`
(`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`): the map that it gives is the inverse
of the local homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
    (f : C(M, N)) (hf : IsLocalHomeomorph f) (x : I.interior M) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k N I') x.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x.val).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom.hom ≫
      (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val
        (finrank ℝ E)).hom =
      (orientationSheafStalkIsoOfMemInterior k N I'
        (hf.restrictModelWithCornersInterior I I' rfl x)).hom := by
  have hnat : (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
      (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) x (finrank ℝ E)).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal (I'.interior N))
        (S := {hf.restrictModelWithCornersInterior I I' rfl x})
        (T := {(hf.restrictModelWithCornersInterior I I' rfl x : N)})
        (fun _ hz ↦ Subtype.ext hz) (finrank ℝ E) =
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal (I.interior M))
        (S := {x}) (T := {x.val}) (fun _ hz ↦ Subtype.ext hz) (finrank ℝ E) ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val (finrank ℝ E)).hom :=
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap (ModuleCat.of k k)
      (hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) hf
      (a := ContinuousMap.subtypeVal _) (F := ContinuousMap.subtypeVal _) (fun _ ↦ rfl) x
      (fun _ hz ↦ Subtype.ext hz) (fun _ hz ↦ Subtype.ext hz) (finrank ℝ E)
  rw [orientationSheafStalkIsoOfMemInterior_hom, orientationSheafStalkIsoOfMemInterior_hom,
    Category.assoc, ← hnat]
  -- `exact`: the two sides write the image of `x` in `N°` differently, as the restriction of `f`
  -- applied to `x` and through the inclusion of `M°`
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_assoc k I I' f hf x _

/-- The map on stalks of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for manifolds `M` and
`N` without boundary, charted on `E` with the model `𝓘(ℝ, E)`, at any point `x` of `M`. Read the
stalk of the pullback at `x` as the stalk of the orientation sheaf of `N` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), and the stalks of the orientation sheaves as local homology
(`orientationSheafStalkLocalHomologyIso`): the map `Hₙ(N, N ∖ {f x}) → Hₙ(M, M ∖ {x})`,
`n = dim E`, that it gives is the inverse of the local homology isomorphism
`TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf
    [ChartedSpace E M] [ChartedSpace E N] (f : C(M, N)) (hf : IsLocalHomeomorph f) (x : M) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k N 𝓘(ℝ, E)) x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) 𝓘(ℝ, E) f hf).hom.hom ≫
      (orientationSheafStalkLocalHomologyIso k M x).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).hom =
      (orientationSheafStalkLocalHomologyIso k N (f x)).hom := by
  -- `x` as a point of the interior `M°`, which is all of `M`
  let x' : 𝓘(ℝ, E).interior M := ⟨x, by simp [ModelWithCorners.interior_eq_univ]⟩
  have hM := orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf k x'
  have hN := orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf k
    (hf.restrictModelWithCornersInterior 𝓘(ℝ, E) 𝓘(ℝ, E) rfl x')
  -- `erw`: `x'` and its image in `N°` are `x` and `f x` only up to unfolding the subtypes
  erw [← hM, ← hN]
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
    k _ _ f hf x'

/-- **Composition law of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.** For local
homeomorphisms `f : M → N` and `g : N → P` of spaces charted with corners on `E`, with models
`I`, `I'` and `I''`, the isomorphism `(g ∘ f)^* 𝔬_P ≅ 𝔬_M` of orientation sheaves is the
identification `(g ∘ f)^* 𝔬_P ≅ f^* g^* 𝔬_P` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the
pullback along `f` of the isomorphism `g^* 𝔬_P ≅ 𝔬_N` and by the isomorphism `f^* 𝔬_N ≅ 𝔬_M`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_comp {P : Type w} [TopologicalSpace P]
    [T2Space P] {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners ℝ E H'')
    [ChartedSpace H'' P] (f : C(M, N)) (g : C(N, P)) (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) :
    orientationSheafPullbackIsoOfIsLocalHomeomorph k I I'' (g.comp f) (hg.comp hf) =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom f)
          (g := TopCat.ofHom g) rfl).symm.app
          (orientationSheaf k P I'') ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).mapIso
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg) ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf := by
  have hf' := hf.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl
  have hg' := hg.isLocalHomeomorph_restrictModelWithCornersInterior I' I'' rfl
  refine Iso.ext (orientationSheaf_hom_ext k M I fun x ↦ ?_)
  -- compare both sides after `stalkPullbackIso` and the local homology isomorphisms
  -- of the restrictions to the interiors
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (g.comp f)) _ x.val).hom).1 ?_
  refine (cancel_mono ((orientationSheafInteriorStalkIso k M I x).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf' x (finrank ℝ E)).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hg'
      (hf.restrictModelWithCornersInterior I I' rfl x) (finrank ℝ E)).hom)).1 ?_
  have hs :=
    TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans
      f g _ (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg)
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf) x.val
  refine Eq.trans ?_ (eq_whisker hs _).symm
  have hgf := orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk k I I'' (g.comp f)
    (hg.comp hf) x
  -- the restriction of `g ∘ f` to the interiors is the composite of the restrictions of `f` and
  -- `g`, by definition
  have hc : TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
      ((hg.comp hf).isLocalHomeomorph_restrictModelWithCornersInterior (f := g.comp f) I I'' rfl)
        x (finrank ℝ E) =
      TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) (hg'.comp hf') x
        (finrank ℝ E) :=
    rfl
  rw [hc, TauCeti.localHomologyIsoOfIsLocalHomeomorph_comp _ hg' hf', Iso.trans_hom] at hgf
  simp only [Category.assoc]
  -- `refine`: `hgf` matches the goal only up to unfolding the restriction of `g ∘ f`
  refine hgf.trans ?_
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_assoc]
  -- `exact`: the two sides differ by how the images of `x` in `N` and `P` are written, which
  -- agree by definition and occur in the types of the stalks
  exact (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk k I' I'' g hg
    (hf.restrictModelWithCornersInterior I I' rfl x)).symm

/-- The composition law of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, for a local
homeomorphism `h : M → P` equal to `g ∘ f`, written as a comparison of morphisms
`f^* 𝔬_N ⟶ h^* 𝔬_P`: the isomorphism `f^* 𝔬_N ≅ 𝔬_M` followed by the inverse of `h^* 𝔬_P ≅ 𝔬_M`
is the pullback along `f` of the inverse of `g^* 𝔬_P ≅ 𝔬_N`, followed by the identification
`f^* g^* 𝔬_P ≅ h^* 𝔬_P` of `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (g : C(N, P))
    (h : C(M, P)) (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g)
    (hh : IsLocalHomeomorph h) (e : g.comp f = h) :
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I'' h hh).inv =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg).inv ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom f)
          (g := TopCat.ofHom g) (h := TopCat.ofHom h) (by rw [← e]; rfl)).hom.app
          (orientationSheaf k P I'') := by
  subst e
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I I' I'' f g hf hg]
  simp

/-- **Identity law of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.** For the identity of a
space `M` charted with corners, the isomorphism `(𝟙 M)^* 𝔬_M ≅ 𝔬_M` of orientation sheaves is
the identification of the sheaf pullback along the identity with the identity functor,
`TopCat.Sheaf.pullbackIdIso`, at `𝔬_M`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_id
    (hid : IsLocalHomeomorph (ContinuousMap.id M)) :
    orientationSheafPullbackIsoOfIsLocalHomeomorph k I I (ContinuousMap.id M) hid =
      (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).app
        (orientationSheaf k M I) := by
  have hid' := hid.isLocalHomeomorph_restrictModelWithCornersInterior I I rfl
  refine Iso.ext (orientationSheaf_hom_ext k M I fun x ↦ ?_)
  have hx := orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk k I I (ContinuousMap.id M) hid x
  -- the local homology isomorphism of the restriction of the identity to the interior, which is
  -- the identity of the interior by definition, is the identity
  have hL : TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hid' x
      (finrank ℝ E) = Iso.refl _ :=
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_id _ hid' x _
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (𝟙 (TopCat.of M)) _ x.val).hom).1 ?_
  rw [Iso.app_hom, TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app]
  refine (Iso.cancel_iso_hom_right _ _ (orientationSheafInteriorStalkIso k M I x ≪≫
    TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hid' x (finrank ℝ E))).1 ?_
  simp only [Iso.trans_hom, Category.assoc]
  refine hx.trans ?_
  rw [hL]
  -- `exact`: the image of `x` under the restriction of the identity is `x` only up to unfolding
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Changing the models of both sides of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.**
Let `M` carry charted structures on models `I₁` on `E₁` and `I₂` on `E₂` with the same interior,
and `N` likewise on `J₁` and `J₂`, with `dim E₁ = dim E₂`. For a local homeomorphism `f : M → N`,
the pullback of `𝔬_N^{J₁} = 𝔬_N^{J₂}` followed by the isomorphism `f^* 𝔬_N ≅ 𝔬_M` built from `I₂`
and `J₂` is the isomorphism built from `I₁` and `J₁` followed by `𝔬_M^{I₁} = 𝔬_M^{I₂}`. -/
@[reassoc]
theorem pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    {E₁ E₂ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₁ H₂ H₁' H₂' : Type*}
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₁'] [TopologicalSpace H₂']
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (J₁ : ModelWithCorners ℝ E₁ H₁') (J₂ : ModelWithCorners ℝ E₂ H₂')
    [ChartedSpace H₁ M] [ChartedSpace H₂ M] [ChartedSpace H₁' N] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : J₁.interior N = J₂.interior N) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE hN)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ f hf).hom =
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ f hf).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM) := by
  refine orientationSheaf_hom_ext k M I₂ fun x ↦ ?_
  -- compare both sides after `stalkPullbackIso` and the local homology isomorphism of `f` at `x`
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f)
    (orientationSheaf k N J₁) x.val).hom).1 ?_
  refine (cancel_mono ((orientationSheafStalkIsoOfMemInterior k M I₂ x).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val
      (finrank ℝ E₂)).hom)).1 ?_
  -- the local homology isomorphism of `f` commutes with the change of degree along `hE`
  have hdeg : ∀ {n m : ℕ} (h : n = m),
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x.val} : Set M)) h) ≫
        (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val m).hom =
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val n).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({f x.val} : Set N)) h) := by
    rintro n _ rfl; simp
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom,
    reassoc_of% (eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hM
      x.val (hM.symm ▸ x.prop) x.prop), hdeg hE,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior_assoc
      k I₁ J₁ f hf ⟨x.val, hM.symm ▸ x.prop⟩]
  -- `exact`: the images of `x` under the two restrictions of `f` are `f x` only up to unfolding
  exact eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k J₁ J₂ hE hN (f x)
    (hf.restrictModelWithCornersInterior I₁ J₁ rfl ⟨x.val, hM.symm ▸ x.prop⟩).prop
    (hf.restrictModelWithCornersInterior I₂ J₂ rfl x).prop

/-- **Changing the charts of the target of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.**
For charted structures on `N` on models `I₁`, `I₂` on `E` with the same interior, the pullback of
`𝔬_N^{I₁} = 𝔬_N^{I₂}` followed by the isomorphism built from `I₂` is the one built from `I₁`. -/
@[reassoc]
theorem pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] (I₁ : ModelWithCorners ℝ E H₁)
    (I₂ : ModelWithCorners ℝ E H₂) [ChartedSpace H₁ N] [ChartedSpace H₂ N]
    (h : I₁.interior N = I₂.interior N) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ rfl h)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I₂ f hf).hom =
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I₁ f hf).hom := by
  simpa using
    pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
      k I I I₁ I₂ rfl rfl h f hf

/-- **Changing the charts of the source of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.**
For charted structures on `M` on models `I₁`, `I₂` on `E` with the same interior, the isomorphism
built from `I₁` followed by `𝔬_M^{I₁} = 𝔬_M^{I₂}` is the one built from `I₂`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] (I₁ : ModelWithCorners ℝ E H₁)
    (I₂ : ModelWithCorners ℝ E H₂) [c₁ : ChartedSpace H₁ M] [c₂ : ChartedSpace H₂ M]
    (h : I₁.interior M = I₂.interior M) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ I' f hf).hom ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ rfl h) =
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I' f hf).hom := by
  simpa using
    (pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
      k I₁ I₂ I' I' rfl h rfl f hf).symm

/-- **With corners, the pullback along a homeomorphism agrees with the pushforward.** For
Hausdorff spaces `M` and `N` charted with corners on the same finite-dimensional real normed
space `E`, with models `I` and `I'`, and a homeomorphism `f : M → N`, the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` between the sheaf pullback and the sheaf pushforward
along `f` sends the morphism `f^* 𝔬_N ⟶ 𝔬_M` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`
to the inverse `𝔬_N ⟶ f_* 𝔬_M` of `orientationSheafPushforwardIsoOfIsHomeomorph`, `𝔬_M` and
`𝔬_N` the orientation sheaves. -/
theorem homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom (f : C(M, N))
    (hf : IsHomeomorph f) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) (TopCat.ofHom f)).homEquiv _ _
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f
          hf.isOpenEmbedding.isLocalHomeomorph).hom =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).inv := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have hf' := hf.isOpenEmbedding.isLocalHomeomorph
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_def,
    orientationSheafPushforwardIsoOfIsHomeomorph_def, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.hom, asIso_hom]
  -- the adjoint transpose of a composite through base change, then the boundaryless case for
  -- the restriction `M° → N°` of `f`
  rw [TopCat.Sheaf.homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp _
    (hf'.ofHom_restrictModelWithCornersInterior_comp_subtypeVal I I' rfl) _
    (orientationSheafPullbackIso k (hf'.restrictModelWithCornersInterior I I' rfl)
      (hf'.isLocalHomeomorph_restrictModelWithCornersInterior I I' rfl) (E := E)).hom _]
  rw [homEquiv_orientationSheafPullbackIso_hom k _
      (hf.isHomeomorph_restrictModelWithCornersInterior I I' rfl),
    TopCat.Sheaf.pushforwardCompPushforwardIso_hom_app]
  rw [orientationSheafPushforwardIso_congr k
    (hf.restrictModelWithCornersInterior_isLocalHomeomorph I I' rfl).symm _
    (hf.isHomeomorph_restrictModelWithCornersInterior I I' rfl)]
  simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans]

/-- **With corners, the transport along a homeomorphism is the pullback along its inverse.** For
Hausdorff spaces `M` and `N` charted with corners on the same finite-dimensional real normed
space `E`, with models `I` and `I'`, and a homeomorphism `φ : M ≃ₜ N`, the identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the pullback along `φ⁻¹` of `𝔬_M` with its
pushforward along `φ`, followed by the transport `φ_* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPushforwardIsoOfIsHomeomorph`, is the isomorphism `(φ⁻¹)^* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ⁻¹`, `𝔬_M` and `𝔬_N` the orientation
sheaves. -/
@[reassoc]
theorem pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap
          φ.isHomeomorph).hom =
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I φ.symm.toContinuousMap
        φ.symm.isLocalHomeomorph).hom := by
  -- compare the stalks at a point `y` of `N°`, read through `stalkPullbackIso` and in local
  -- homology: the stalk of `(φ⁻¹)^* 𝔬_M` at `y` is that of `𝔬_M` at `φ⁻¹ y`, and both sides end in
  -- `Hₙ(M, M ∖ {φ⁻¹ y})` after the local homology isomorphism of `φ⁻¹` at `y`
  refine orientationSheaf_hom_ext k N I' fun y ↦ ?_
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ.symm.toContinuousMap)
    (orientationSheaf k M I) y.val).hom).1 ?_
  refine (cancel_mono ((orientationSheafStalkIsoOfMemInterior k N I' y).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
      φ.symm.isLocalHomeomorph y.val (finrank ℝ E)).hom)).1 ?_
  -- the right side is then `orientationSheafStalkIsoOfMemInterior` of `M` at `φ⁻¹ y`
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I' I φ.symm.toContinuousMap φ.symm.isLocalHomeomorph y)).symm
  -- the left side is the same, followed by the maps of local homology of `φ` and `φ⁻¹`; the
  -- steps go through `eq_whisker` and `Eq.trans`, since `rw` finds the stalks of the two sides
  -- only up to unfolding
  refine (eq_whisker
    (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfIsHomeomorph
      k I I' φ y.val) _).trans ((Category.assoc _ _ _).trans ?_)
  refine
    (orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom_assoc
      k I I' φ.toContinuousMap φ.isHomeomorph
      (IsLocalHomeomorph.restrictModelWithCornersInterior (f := φ.symm.toContinuousMap) I' I
        φ.symm.isLocalHomeomorph rfl y) y.val (φ.apply_symm_apply y.val) y.prop _).trans
      ((whisker_eq _ ?_).trans (Category.comp_id _))
  refine (whisker_eq _ (TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap
    (ModuleCat.of k k) φ.symm.toContinuousMap φ.symm.isOpenEmbedding y.val _)).trans ?_
  exact TauCeti.localHomologyMap_comp_localHomologyMap_symm _ φ _ _ _

/-- On stalks, the isomorphism `(φ⁻¹)^* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inverse of a homeomorphism `φ : M ≃ₜ N`
is the stalk isomorphism of the transport along `φ`: at a point `y` of `N`, after
`TopCat.Sheaf.stalkPullbackIso`, its stalk map is `orientationSheafStalkIsoOfIsHomeomorph` of `φ`
at `φ⁻¹ y`, followed by the identification of the stalks of `𝔬_N` at `φ (φ⁻¹ y)` and at `y`. -/
theorem
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm
    (φ : M ≃ₜ N) (y : N) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ.symm.toContinuousMap)
        (orientationSheaf k M I) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N) y).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I φ.symm.toContinuousMap
          φ.symm.isLocalHomeomorph).hom.hom =
      (orientationSheafStalkIsoOfIsHomeomorph k I I' φ.toContinuousMap φ.isHomeomorph
          (φ.symm y)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (φ.apply_symm_apply y)) := by
  rw [← pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom]
  exact stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfIsHomeomorph
    k I I' φ y

/-- `homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom` on sections: for a
homeomorphism `f : M → N` and an open set `U` of `N`, the unit of the pullback adjunction along
`f` over `U`, followed by the component over `f⁻¹ U` of the isomorphism `f^* 𝔬_N ≅ 𝔬_M` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`, is the component over `U` of the inverse
`𝔬_N ⟶ f_* 𝔬_M` of `orientationSheafPushforwardIsoOfIsHomeomorph`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app
    (f : C(M, N)) (hf : IsHomeomorph f) (U : Opens (TopCat.of N)) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f) (orientationSheaf k N I')).app
        (Opposite.op U) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f
          hf.isOpenEmbedding.isLocalHomeomorph).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom f)).obj U)) =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).inv.hom.app (Opposite.op U) := by
  have h := TopCat.Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app (TopCat.ofHom f)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) (TopCat.ofHom f)).homEquiv _ _
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f
        hf.isOpenEmbedding.isLocalHomeomorph).hom) U
  rwa [Equiv.symm_apply_apply, homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom] at h

/-- The unit of the pullback adjunction followed by the isomorphism of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`, over an open set `U` of `N`, depends on the
local homeomorphism only up to the identification of preimages: for `f₁ = f₂`, the composite for
`f₁` is the composite for `f₂` followed by the restriction of `𝔬_M` from `f₂⁻¹ U` to the equal
set `f₁⁻¹ U`. -/
theorem
    pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_congr
    {f₁ f₂ : C(M, N)} (h : f₁ = f₂) (hf₁ : IsLocalHomeomorph f₁) (hf₂ : IsLocalHomeomorph f₂)
    (U : Opens (TopCat.of N)) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f₁) (orientationSheaf k N I')).app
        (Opposite.op U) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f₁ hf₁).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom f₁)).obj U)) =
      ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f₂) (orientationSheaf k N I')).app
          (Opposite.op U) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f₂ hf₂).hom.hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom f₂)).obj U))) ≫
        (orientationSheaf k M I).obj.map (eqToHom (by rw [h])) := by
  subst h
  simp

/-- `orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` on the images of sections under the
units of the pullback adjunctions: for local homeomorphisms `f : M → N` and `g : N → P` and an
open set `U` of `P`, the unit along `g` over `U`, the isomorphism `g^* 𝔬_P ≅ 𝔬_N` over `g⁻¹ U`,
the unit along `f` over `g⁻¹ U` and the isomorphism `f^* 𝔬_N ≅ 𝔬_M` over `f⁻¹ (g⁻¹ U)` compose
to the unit along `g ∘ f` over `U` followed by the isomorphism `(g ∘ f)^* 𝔬_P ≅ 𝔬_M` over
`(g ∘ f)⁻¹ U`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app
    {P : Type w} [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (g : C(N, P))
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) (U : Opens (TopCat.of P)) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom g) (orientationSheaf k P I'')).app
        (Opposite.op U) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom g)).obj U)) ≫
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f) (orientationSheaf k N I')).app
        (Opposite.op ((Opens.map (TopCat.ofHom g)).obj U)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom f)).obj ((Opens.map (TopCat.ofHom g)).obj U))) =
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (g.comp f))
          (orientationSheaf k P I'')).app (Opposite.op U) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I'' (g.comp f)
          (hg.comp hf)).hom.hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom (g.comp f))).obj U)) := by
  have h1 := TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app
    (TopCat.ofHom f) (TopCat.ofHom g) (orientationSheaf k P I'') U
  have h2 := TopCat.Sheaf.pullbackPushforwardUnit_naturality_app (TopCat.ofHom f)
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg).hom
    ((Opens.map (TopCat.ofHom g)).obj U)
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I I' I'' f g hf hg]
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.mapIso_hom]
  rw [reassoc_of% h2, ← reassoc_of% h1]
  -- the two sides differ only in writing `g ∘ f` as `TopCat.ofHom (g.comp f)` or as a composite
  -- in `TopCat`, and `(g ∘ f)⁻¹ U` as `f⁻¹ (g⁻¹ U)`, which agree by definition
  rfl

end Corners

end SymplecticGeometry

end
