/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Basic
public import SymplecticGeometry.Topology.Sheaves.BaseChange.Opens
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.Basic

/-!
# Pulling orientation sheaves of manifolds with corners back along a local homeomorphism

This file extends `OrientationSheaf/LocalHomeomorph/Basic.lean`, which builds
`SymplecticGeometry.orientationSheafPullbackIso` for spaces charted without boundary, to spaces
charted with corners and their orientation sheaves `orientationSheaf`.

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
boundary, for boundaryless models `I` and `I'` and charts of `M` and `N` on `E`, every point is
interior and the two readings of the stalks agree
(`orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso`), so through
`orientationSheafStalkLocalHomologyIso` the stalk map at any point is the inverse of the local
homology isomorphism of `f`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkLocalHomologyIso`).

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
(`pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`).
Both are compared on the stalks at points of `N°`: there the first is the map of local homology
of `φ`
(`orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`),
and the second is the inverse of the local homology isomorphism of `φ⁻¹`, which is the map of
local homology of `φ⁻¹` (`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap`).
In that statement the pullback along `φ⁻¹` is written `(TopCat.isoOfHomeo φ).inv` on the left and
`TopCat.ofHom φ.symm.toContinuousMap` on the right, which agree only by unfolding;
`pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom_eq`
states it with the `eqToHom` along `TopCat.isoOfHomeo_inv` between the two, for use where the
two spellings must be told apart.

For a homeomorphism `φ : M ≃ₜ N`, the file also reads the isomorphism `φ^* 𝔬_N ≅ 𝔬_M` on stalks
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph`):
through `TopCat.Sheaf.stalkPullbackIso`, its stalk map at `x` is the inverse of the stalk
isomorphism `orientationSheafStalkIsoOfHomeomorph` of `φ` at `x`. Its adjoint transpose is the
inverse of the transport `orientationSheafPushforwardIsoOfIsHomeomorph` of `φ.toContinuousMap`
(`homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`), and
`TopCat.Sheaf.stalkIsoOfHomeomorph_inv` reads the stalk maps of such a transpose, for any
isomorphism `φ_* F ≅ G` of sheaves, as the inverse of `TopCat.Sheaf.stalkIsoOfHomeomorph`.

For an open embedding `φ : M → M'` and a point `p` of the interior of `M`,
`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ` reads
the isomorphism, after the unit of the pullback adjunction, on germs at `p`: in local homology,
the germ at `p` of the image of a section of the orientation sheaf of `M'` is sent by the map of
local homology of `φ` to the germ of the section at `φ p`.
It is the counterpart for the orientation sheaves of manifolds with corners of
`SymplecticGeometry.pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ`. The
proof combines the stalk map of the isomorphism at interior points
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`)
with `TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding`, which
for an open embedding makes the local homology isomorphism the map of local homology.

## Main definitions

* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`: for a local homeomorphism
  `f` of spaces charted with corners, the pullback along `f` of the orientation sheaf of `N` is
  isomorphic to the orientation sheaf of `M`.

## Main results

* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk`: with corners, the
  map on stalks at an interior point is the inverse of the local homology isomorphism of the
  restriction of `f` to the interiors.
* `orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkLocalHomologyIso`:
  without boundary, the map on stalks is the inverse of the local homology isomorphism of `f`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` and
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_id`: the composition and
  identity laws of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`: the
  composition law for a map equal to `g ∘ f`, as an equation of morphisms.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comm`: the isomorphisms
  along the four sides of a commutative square of local homeomorphisms agree.
* `pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq`:
  the isomorphisms for two charted structures on `M` and on `N` with the same interiors agree
  through the equalities of their orientation sheaves.
* `SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`: with corners,
  for a homeomorphism, the adjunction between sheaf pullback and pushforward sends
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` to the inverse of
  `orientationSheafPushforwardIsoOfIsHomeomorph`.
* `pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`:
  with corners, for a homeomorphism `φ`, the transport along `φ`, read on the pullback along
  `φ⁻¹`, is `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ⁻¹`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm`:
  with corners, for a homeomorphism `φ`, the stalk map of the isomorphism for `φ⁻¹` is the
  stalk isomorphism `orientationSheafStalkIsoOfHomeomorph` of the transport along `φ`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  with corners, for a homeomorphism `φ`, the stalk map of the isomorphism for `φ` is the inverse
  of the stalk isomorphism `orientationSheafStalkIsoOfHomeomorph` of `φ`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app`: the
  composition law on the images of sections under the units.
* `pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_congr`:
  the unit followed by the isomorphism, for two equal local homeomorphisms.
* `pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ`: the
  unit followed by the isomorphism of an open embedding, on germs at interior points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Topology Manifold Module

universe w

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
  rw [hφ]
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
`N` without boundary for the models `I` and `I'`, and also charted on `E`, at any point `x` of
`M`. Read the stalk of the pullback at `x` as the stalk of the orientation sheaf of `N` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), and the stalks of the orientation sheaves as local homology
(`orientationSheafStalkLocalHomologyIso`): the map `Hₙ(N, N ∖ {f x}) → Hₙ(M, M ∖ {x})`,
`n = dim E`, that it gives is the inverse of the local homology isomorphism
`TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`. -/
@[reassoc]
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkLocalHomologyIso
    [BoundarylessManifold I M] [BoundarylessManifold I' N] [ChartedSpace E M] [ChartedSpace E N]
    (f : C(M, N)) (hf : IsLocalHomeomorph f) (x : M) :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k N I') x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom.hom ≫
      (orientationSheafStalkLocalHomologyIso k M I x).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).hom =
      (orientationSheafStalkLocalHomologyIso k N I' (f x)).hom := by
  -- `x` as a point of the interior `M°`, which is all of `M`
  let x' : I.interior M := ⟨x, by simp [ModelWithCorners.interior_eq_univ]⟩
  have hM := orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k I x'
  have hN := orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k I'
    (hf.restrictModelWithCornersInterior I I' rfl x')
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

/-- **`orientationSheafPullbackIsoOfIsLocalHomeomorph` around a commutative square.** Let `M'`,
`M`, `N'` and `N` be charted with corners on the same `E`, with models `I₀`, `I`, `J` and `I'`, and
let `φ : M' → M`, `ψ : M → N`, `ψ' : M' → N'` and `χ : N' → N` be local homeomorphisms with
`ψ ∘ φ = χ ∘ ψ'`. Two morphisms `φ^* ψ^* 𝔬_N ⟶ 𝔬_M'` agree:

* `φ^*` of the isomorphism `ψ^* 𝔬_N ≅ 𝔬_M`, then the isomorphism `φ^* 𝔬_M ≅ 𝔬_M'`;
* the identification `φ^* ψ^* ≅ ψ'^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, then `ψ'^*` of
  the isomorphism `χ^* 𝔬_N ≅ 𝔬_N'`, then the isomorphism `ψ'^* 𝔬_N' ≅ 𝔬_M'`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_comm {M' N' : Type w}
    [TopologicalSpace M'] [TopologicalSpace N'] [T2Space M'] [T2Space N'] {H₀ : Type*}
    [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E H₀) [ChartedSpace H₀ M'] {H₁ : Type*}
    [TopologicalSpace H₁] (J : ModelWithCorners ℝ E H₁) [ChartedSpace H₁ N'] (φ : C(M', M))
    (ψ : C(M, N)) (ψ' : C(M', N')) (χ : C(N', N)) (hφ : IsLocalHomeomorph φ)
    (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ') (hχ : IsLocalHomeomorph χ)
    (hw : ∀ x, ψ (φ x) = χ (ψ' x)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I φ hφ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (f := TopCat.ofHom φ)
        (g := TopCat.ofHom ψ) (f' := TopCat.ofHom ψ') (g' := TopCat.ofHom χ)
        (by ext x; exact hw x)).hom.app (orientationSheaf k N I') ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k J I' χ hχ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ J ψ' hψ').hom := by
  -- both sides are the isomorphism along the common composite, by the composition law
  have hh := hχ.comp hψ'
  rw [(Iso.comp_inv_eq _).mp (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₀ I I'
      φ ψ (χ.comp ψ') hφ hψ hh (ContinuousMap.ext hw)),
    (Iso.comp_inv_eq _).mp (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₀ J I'
      ψ' χ (χ.comp ψ') hψ' hχ hh rfl)]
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
`orientationSheafPushforwardIsoOfHomeomorph`, is the isomorphism `(φ⁻¹)^* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ⁻¹`, `𝔬_M` and `𝔬_N` the orientation
sheaves. -/
@[reassoc]
theorem pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom =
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
    (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph
      k I I' φ y.val) _).trans ((Category.assoc _ _ _).trans ?_)
  refine
    (orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom_assoc
      k I I' φ
      (IsLocalHomeomorph.restrictModelWithCornersInterior (f := φ.symm.toContinuousMap) I' I
        φ.symm.isLocalHomeomorph rfl y) y.val (φ.apply_symm_apply y.val) y.prop _).trans
      ((whisker_eq _ ?_).trans (Category.comp_id _))
  refine (whisker_eq _ (TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap
    (ModuleCat.of k k) φ.symm.toContinuousMap φ.symm.isOpenEmbedding y.val _)).trans ?_
  exact TauCeti.localHomologyMap_comp_localHomologyMap_symm _ φ _ _ _

/-- `pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`
with the pullback along `φ⁻¹` written as `(TopCat.isoOfHomeo φ).inv` on the left and as
`TopCat.ofHom φ.symm.toContinuousMap` on the right, joined by the `eqToHom` along
`TopCat.isoOfHomeo_inv`. Unlike that lemma, both sides have the same source without unfolding
`TopCat.isoOfHomeo`. -/
@[reassoc]
theorem
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom_eq
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom =
      eqToHom (congrArg (fun g ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) g).obj
          (orientationSheaf k M I))
          (TopCat.isoOfHomeo_inv (X := TopCat.of M) (Y := TopCat.of N) φ)) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I φ.symm.toContinuousMap
          φ.symm.isLocalHomeomorph).hom := by
  rw [pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom]
  -- `exact`: the `eqToHom` is between the pullbacks along `(TopCat.isoOfHomeo φ).inv` and
  -- `TopCat.ofHom φ.symm.toContinuousMap`, which are equal by unfolding, so it is an identity; this
  -- lemma states that equality once, so that its uses need no unfolding
  exact (Category.id_comp _).symm

/-- On stalks, the isomorphism `(φ⁻¹)^* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inverse of a homeomorphism `φ : M ≃ₜ N`
is the stalk isomorphism of the transport along `φ`: at a point `y` of `N`, after
`TopCat.Sheaf.stalkPullbackIso`, its stalk map is `orientationSheafStalkIsoOfHomeomorph` of `φ`
at `φ⁻¹ y`, followed by the identification of the stalks of `𝔬_N` at `φ (φ⁻¹ y)` and at `y`. -/
theorem
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_symm
    (φ : M ≃ₜ N) (y : N) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ.symm.toContinuousMap)
        (orientationSheaf k M I) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N) y).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I φ.symm.toContinuousMap
          φ.symm.isLocalHomeomorph).hom.hom =
      (orientationSheafStalkIsoOfHomeomorph k I I' φ (φ.symm y)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (φ.apply_symm_apply y)) := by
  -- through the bridging lemma, the isomorphism for `φ⁻¹` is the `eqToHom` from the pullback
  -- along `TopCat.ofHom φ.symm.toContinuousMap` to that along `(TopCat.isoOfHomeo φ).inv`,
  -- followed by the transport along `φ`, whose stalk maps are known
  have h := (eqToHom_comp_iff _ _ _).1
    (pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom_eq
      k I I' φ).symm
  rw [h, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_eqToHom_hom_assoc
      (TopCat.isoOfHomeo_inv (X := TopCat.of M) (Y := TopCat.of N) φ).symm,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph]
  -- what is left is the passage between the stalks of `𝔬_M` at points that are equal
  have key : ∀ p : M, p = φ.symm y → ∀ (h₁ : (orientationSheaf k M I).presheaf.stalk
      (TopCat.ofHom φ.symm.toContinuousMap y) = (orientationSheaf k M I).presheaf.stalk p)
      (h₂ : (orientationSheaf k N I').presheaf.stalk (φ p) =
        (orientationSheaf k N I').presheaf.stalk y),
      eqToHom h₁ ≫ (orientationSheafStalkIsoOfHomeomorph k I I' φ p).hom ≫ eqToHom h₂ =
        (orientationSheafStalkIsoOfHomeomorph k I I' φ (φ.symm y)).hom ≫
          eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (φ.apply_symm_apply y)) := by
    rintro p rfl h₁ h₂
    -- `exact`: `h₁` is between the stalks at `TopCat.ofHom φ.symm.toContinuousMap y` and at
    -- `φ.symm y`, which are the same point by the coercion of `TopCat.ofHom`; the statement
    -- itself is typed through that coercion, which joins the sources of its two sides
    exact (eq_whisker (eqToHom_refl _ _) _).trans (Category.id_comp _)
  exact key _ (by simp) _ _

/-- **The stalk maps of the isomorphism of orientation sheaves of a homeomorphism.** For a
homeomorphism `φ : M ≃ₜ N` and a point `x` of `M`, the stalk map at `x` of the isomorphism
`φ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, read on its source through
`TopCat.Sheaf.stalkPullbackIso`, is the inverse of the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` of `φ` at `x`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph
    (φ : M ≃ₜ N) (x : M) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)
        (orientationSheaf k N I') x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ.toContinuousMap
          φ.isOpenEmbedding.isLocalHomeomorph).hom.hom =
    (orientationSheafStalkIsoOfHomeomorph k I I' φ x).inv := by
  rw [← ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
      (TopCat.ofHom φ.toContinuousMap)).homEquiv _ _).symm_apply_apply
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ.toContinuousMap
        φ.isOpenEmbedding.isLocalHomeomorph).hom,
    homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I I' φ.toContinuousMap
      φ.isHomeomorph,
    orientationSheafStalkIsoOfHomeomorph_def, TopCat.Sheaf.stalkIsoOfHomeomorph_inv,
    orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `rfl`, not `rw [TopCat.isoOfHomeo_hom]`: the two sides now differ only in spelling the map
  -- along `φ` as `TopCat.ofHom φ.toContinuousMap` on the left and `(TopCat.isoOfHomeo φ).hom` on
  -- the right, equal by definition; the types of the stalks depend on that map, so a rewrite of
  -- one spelling into the other gives a motive that is not type correct
  rfl

/-- `homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom` on sections: for a
homeomorphism `φ : M ≃ₜ N` and an open set `U` of `N`, the unit of the pullback adjunction along
`φ` over `U`, followed by the component over `φ⁻¹ U` of the isomorphism `φ^* 𝔬_N ≅ 𝔬_M` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`, is the component over `U` of the inverse
`𝔬_N ⟶ φ_* 𝔬_M` of the transport `orientationSheafPushforwardIsoOfIsHomeomorph` of `φ` as a
continuous map. Both sides land in the sections of `𝔬_M` over `φ⁻¹ U`, the preimage under
`TopCat.ofHom φ.toContinuousMap`. -/
-- The proof of `IsLocalHomeomorph` is written with `(f := φ.toContinuousMap)` so that its type is
-- `IsLocalHomeomorph ⇑φ.toContinuousMap`, which is the function of the other arguments; with
-- `φ.isOpenEmbedding.isLocalHomeomorph` (type `IsLocalHomeomorph ⇑φ`) the motive of `rw` with
-- this lemma in `isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom` and
-- `orientationSheafBoundaryMap_germ_homeomorph` is not type-correct.
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app
    (φ : M ≃ₜ N) (U : Opens (TopCat.of N)) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom φ.toContinuousMap)
          (orientationSheaf k N I')).app (Opposite.op U) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ.toContinuousMap
          (φ.isHomeomorph.isOpenEmbedding (f := φ.toContinuousMap)).isLocalHomeomorph).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom φ.toContinuousMap)).obj U)) =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap
          φ.isHomeomorph).inv.hom.app (Opposite.op U) := by
  have h := TopCat.Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app
    (TopCat.ofHom φ.toContinuousMap)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
      (TopCat.ofHom φ.toContinuousMap)).homEquiv _ _
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ.toContinuousMap
        φ.isOpenEmbedding.isLocalHomeomorph).hom) U
  rwa [Equiv.symm_apply_apply,
    homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I I' _ φ.isHomeomorph] at h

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
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I I' I'' f g hf hg]
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.mapIso_hom]
  rw [TopCat.Sheaf.pullbackPushforwardUnit_naturality_app_assoc (TopCat.ofHom f)
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg).hom
      ((Opens.map (TopCat.ofHom g)).obj U),
    ← TopCat.Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_assoc
      (TopCat.ofHom f) (TopCat.ofHom g) (orientationSheaf k P I'') U]
  -- the two sides differ only in writing `g ∘ f` as `TopCat.ofHom (g.comp f)` or as a composite
  -- in `TopCat`, and `(g ∘ f)⁻¹ U` as `f⁻¹ (g⁻¹ U)`, which agree by definition
  rfl

/-- `orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app_assoc
    {P : Type w} [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (g : C(N, P))
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) (U : Opens (TopCat.of P))
    {Z : ModuleCat.{w} k}
    (h : (orientationSheaf k M I).presheaf.obj
      (Opposite.op ((Opens.map (TopCat.ofHom f)).obj ((Opens.map (TopCat.ofHom g)).obj U))) ⟶ Z) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom g) (orientationSheaf k P I'')).app
        (Opposite.op U) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I'' g hg).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom g)).obj U)) ≫
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f) (orientationSheaf k N I')).app
        (Opposite.op ((Opens.map (TopCat.ofHom g)).obj U)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom.hom.app
        (Opposite.op ((Opens.map (TopCat.ofHom f)).obj ((Opens.map (TopCat.ofHom g)).obj U))) ≫ h =
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (g.comp f))
          (orientationSheaf k P I'')).app (Opposite.op U) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I'' (g.comp f)
          (hg.comp hf)).hom.hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom (g.comp f))).obj U)) ≫ h :=
  ((reassoc_of% orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app
    k I I' I'' f g hf hg U) h).trans (Category.assoc _ _ _)

end Corners

section OpenEmbedding

open Opposite Set TauCeti

variable (k : Type w) [Ring k] {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace M'] [T2Space M']
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' M']

/-- **The isomorphism of orientation sheaves of an open embedding, on germs at interior
points.** Let `φ : M → M'` be an open embedding, `p` a point of the interior of `M` and `q = φ p`.
A section of the orientation sheaf of `M'` over an open `V ∋ q`, sent to the orientation sheaf of
`M` over `φ⁻¹ V` by the unit of the pullback adjunction and
`orientationSheafPullbackIsoOfIsLocalHomeomorph` of `φ`, has a germ at `p`, read in
`H_d(M, M ∖ p)` through `orientationSheafStalkIsoOfMemInterior` (`d = dim E`), that the map of
local homology of `φ` sends to the germ of the section at `q`, read in `H_d(M', M' ∖ q)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ
    (φ : C(M, M')) (hφ : IsOpenEmbedding φ) (V : Opens M') (p : I.interior M)
    (hpV : p.val ∈ (Opens.map (TopCat.ofHom φ)).obj V) (q : M') (hq : φ p = q)
    (hqI : q ∈ I'.interior M') (d : ℕ) (hd : Module.finrank ℝ E = d) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom φ) (orientationSheaf k M' I')).app
        (op V) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ hφ.isLocalHomeomorph).hom.hom.app
        (op ((Opens.map (TopCat.ofHom φ)).obj V)) ≫
      (orientationSheaf k M I).presheaf.germ _ p.val hpV ≫
      (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hd) ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {p.val}) (T := {q})
        (fun _ hx ↦ hφ.injective ((mem_singleton_iff.1 hx).trans hq.symm)) d =
    (orientationSheaf k M' I').presheaf.germ V q (hq ▸ hpV) ≫
      (orientationSheafStalkIsoOfMemInterior k M' I' ⟨q, hqI⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({q} : Set M')) hd) := by
  subst hq hd
  simp only [eqToHom_refl, Category.comp_id]
  have hS :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I I' φ hφ.isLocalHomeomorph p
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _ hφ,
    TauCeti.localHomologyIsoOfIsOpenEmbedding_hom] at hS
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    ← TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc]
  exact whisker_eq _ hS

end OpenEmbedding

end SymplecticGeometry

end
