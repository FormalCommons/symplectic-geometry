/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelBoundaryKSheaf
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Equivalence
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Restrict
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import Mathlib.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Sheaves.Restrict.IsOpen
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Trivialization
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationClass
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
public import TauCeti.Data.Set.Image
public import TauCeti.Topology.Sets.Opens.SubtypeVal
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Category.TopCat.RestrictMapsTo
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.Invariance
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Topology.ContinuousMap.Basic
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.InteriorPushforward
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TopDegreeCoefficients
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Boundaryless

/-!
# The orientation sheaves of a manifold with boundary

Let `M` be a Hausdorff space charted on the closed half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, for a nonzero continuous linear functional `f`, and let
`k` be a ring. Following Pardon, `M` carries two orientation sheaves of `k`-modules:

* `SymplecticGeometry.orientationRelBoundarySheaf k M hf`, the orientation sheaf of `M` relative
  to its boundary. The local homology groups `Hₙ(M, M ∖ K; k)` along the compact sets `K`,
  `n = dim E`, form a K-sheaf by Tau Ceti
  (`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`), named
  `SymplecticGeometry.orientationRelBoundaryKSheaf`, and the sheaf is the one that Tau Ceti's
  equivalence of sheaves and K-sheaves `TopCat.sheafEquivKSheaf` attaches to it.
* `SymplecticGeometry.orientationSheaf k M I`, the orientation sheaf of `M`: the pushforward along
  the inclusion `I.interior M → M` of the sheaf of the orientation K-sheaf
  `TauCeti.orientationKSheaf` of the interior, which is a manifold without boundary modelled on `E`
  (`ModelWithCorners.instChartedSpaceInterior`). Only the model with corners `I` enters, so it is
  defined for any `I` on a finite-dimensional `E`; the half-space case is
  `I = ContinuousLinearMap.halfSpaceModelWithCorners f hf`.

Each comes with the lemma `_def` that states its construction.

For an open `V ⊆ M` that contains `M°`,
`SymplecticGeometry.orientationSheafRestrictIsoPushforward` identifies the restriction of
`orientationSheaf k M I` to `V` with the pushforward along the inclusion `M° → V` of its
restriction to `M°`.

For Hausdorff spaces `M` and `N` charted on `E`, manifolds without boundary, and a homeomorphism
`f : M → N`, `SymplecticGeometry.orientationSheafPushforwardIso` identifies the pushforward along
`f` of the sheaf of the orientation K-sheaf of `M` with the sheaf of the orientation K-sheaf of
`N`. It combines the comparison of the pushforward of the sheaf of a K-sheaf along a proper map
with the sheaf of the pushforward K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`)
with `TauCeti.orientationKSheafPushforwardIso`, which reads
`TauCeti.localHomologyKPresheafPushforwardIso` for the orientation K-sheaves: the pushforward of
the local homology K-presheaf along a homeomorphism is the local homology K-presheaf of the
target, through the maps of local homology that the homeomorphism induces. Its lemma
`orientationSheafPushforwardIso_def` states the construction, and
`orientationSheafPushforwardIso_hom_app` gives the map of germs along a compact set `K ⊆ N` that
it induces: the map `Hₙ(M, M ∖ f⁻¹K) → Hₙ(N, N ∖ K)` of `f`. On sections,
`orientationSheafPushforwardIso_hom_app_kRestrict` says that the component on `K` of the image
of a section over `U ⊇ K` is the image under the map of `f` of its component on any compact
`L ⊆ f⁻¹U` that contains `f⁻¹K`. It is functorial in `f`:
`orientationSheafPushforwardIso_hom_comp` writes the isomorphism for `g ∘ f` as the pushforward
along `g` of the one for `f` followed by the one for `g`, and
`orientationSheafPushforwardIso_hom_id` says that the one for the identity is the identity. Both
follow from the corresponding lemmas for `TauCeti.orientationKSheafPushforwardIso`, which come
from the functoriality of the maps of local homology, and for
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`. `orientationSheafPushforwardIso_congr` moves
the isomorphism along an equality of homeomorphisms.

When `M` has no boundary, charted on `E` with the model `𝓘(ℝ, E)`, the interior is all of `M`
and its inclusion is a homeomorphism (`ModelWithCorners.isHomeomorph_subtypeVal_interior`). Then
`SymplecticGeometry.orientationSheafIso` identifies `orientationSheaf k M 𝓘(ℝ, E)` with the sheaf
of the orientation K-sheaf of `M` itself: it is `orientationSheafPushforwardIso` for that
inclusion (`orientationSheafIso_def`), and `orientationSheafIso_hom_app` reduces its maps of germs
to those of `orientationSheafPushforwardIso`.

More generally, when `M` is charted with a model `I` on `E` and has no boundary
(`BoundarylessManifold I M`), and also carries some charts on `E`,
`SymplecticGeometry.orientationSheafIsoOfBoundarylessManifold` identifies `orientationSheaf k M I`
with the sheaf of the orientation K-sheaf of `M`, in the same way, and
`orientationSheafIsoOfBoundarylessManifold_hom_app` gives its maps of germs. The orientation
K-sheaf is the local homology, which does not depend on the charts on `E`; they only make it a
K-sheaf. For a boundaryless model, such as `modelWithCornersHalfSpaceOrSelf 0`, Tau Ceti's
`TauCeti.BoundarylessModel` supplies them (`ModelWithCorners.boundarylessChartedSpace`).

For such a boundaryless `M` and an open `U ⊆ M`, itself charted on `E`,
`SymplecticGeometry.orientationSheafRestrictIso` identifies the restriction to `U` of the sheaf of
the orientation K-sheaf of `M` with the sheaf of the orientation K-sheaf of `U`. It is the
library's comparison of restriction of sheaves with pullback of K-sheaves
(`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`) followed by excision for the orientation
K-sheaf (`TauCeti.orientationKSheafPullbackIso`, built on
`TauCeti.localHomologyKPresheafPullbackIso`): at a compact `K ⊆ U`, the
inclusion induces an isomorphism `Hₙ(U, U ∖ K) ≅ Hₙ(M, M ∖ K)`. The restriction is stated
with `TopologicalSpace.Opens.sheafRestrict`; Mathlib's
`TopologicalSpace.Opens.sheafRestrictSheafEquivOver`
turns it into the restriction `F.over U` to the site over `U`.
`orientationSheafRestrictIso_hom_app_kRestrict` and `kGerm_orientationSheafRestrictIso_hom` say
what it does to sections and to their germs along a compact set.

For a space `M` charted on `E` with an open embedding `j : M → E`, such as an open subset of `E`
itself, and an orientation `ω` of `E`, the sheaf of the orientation K-sheaf of `M` is constant.
The orientation class of `ω`, a compatible family of generators of `Hₙ(E, E ∖ K; k)`
(`Orientation.orientationKSheafSection`), pulled back along `j` and carried through excision, is
a morphism `SymplecticGeometry.orientationKSheafSectionOfIsOpenEmbedding` from the constant
K-presheaf `k` to the orientation K-sheaf of `M`, an isomorphism at every point. So it
trivializes the sheaf (`TopCat.KSheaf.locallyConstantSMulIso`), and
`SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding` identifies the sheaf of locally
constant `k`-valued functions on `M` with it; `SymplecticGeometry.orientationSheafOpensIso` is
the case of an open subset `U` of `E`. This is the orientability of open subsets of `ℝⁿ` of
Hatcher, Section 3.3, in the form of sheaves.

For a Hausdorff `M` charted on `E`, an open `U ⊆ M` and an open embedding `U → E`,
`SymplecticGeometry.orientationSheafRestrictConstantIso` identifies the restriction to `U` of the
sheaf of the orientation K-sheaf of `M` with the constant sheaf `k` on `U`. On `U` the sheaf is
that of the orientation K-sheaf of `U` (`orientationSheafRestrictIso`), hence that of locally
constant functions (`orientationSheafIsoOfIsOpenEmbedding`), which form the constant sheaf
(`TopCat.constantSheafIsoLocallyConstantModuleCat`).

Consequently, for such `M`, a manifold without boundary, the sheaf of the orientation K-sheaf of
`M` is locally constant with value `k`, in the sense of Tau Ceti's
`CategoryTheory.Sheaf.IsLocallyConstantIn`: this is
`SymplecticGeometry.isLocallyConstantIn_orientationKSheaf`. Every point lies in the source `U`
of a chart, an open embedding `U → E`, so `orientationSheafRestrictConstantIso` applies; this is
local constancy on the site of opens
(`CategoryTheory.Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff'`).
Applied to the interior `I.interior M` of a manifold with corners, it says that the
sheaf that `orientationSheaf k M I` pushes forward is locally constant.

For any model with corners `I`, the orientation sheaf `orientationSheaf k M I` is itself
locally constant with value `k`: this is `SymplecticGeometry.orientationSheaf_isLocallyConstant`.
For a point `x`, let `U` be the source of the chart at `x` and `W = U ∩ M°`.
`SymplecticGeometry.orientationSheafRestrictChartSourceIso` identifies the restriction to `W` of
the sheaf that `orientationSheaf k M I` pushes forward with the constant sheaf `k` on `W`: Tau
Ceti's chart of the interior `OpenPartialHomeomorph.interiorExtend` embeds `W` openly in `E`, and
it is `orientationSheafRestrictConstantIso` for that embedding. The pushforward from `M°` of
a sheaf that is constant on such traces `U ∩ M°` is locally constant
(`ModelWithCorners.isLocallyConstantIn_pushforward_interior`), and
`orientationSheaf_isLocallyConstant` follows from the two.

Tau Ceti's orientation local
system `ModelWithCorners.orientationLocalSystem` is built from the same local homology groups of
the interior, with integer coefficients; this file does not compare it with the sheaves.

The section `Stalks` computes stalks. `SymplecticGeometry.orientationRelBoundarySheafStalkIso`
identifies the stalk of the relative sheaf at `x` with `Hₙ(M, M ∖ {x}; k)`, and
`SymplecticGeometry.isZero_stalk_orientationRelBoundarySheaf` shows that it vanishes at the
boundary points. `SymplecticGeometry.orientationSheafInteriorStalkIso` identifies the stalk of
`orientationSheaf k M I` at a point `x` of the interior `M°` with `Hₙ(M°, M° ∖ {x}; k)`. For a
manifold without boundary, `SymplecticGeometry.orientationSheafStalkLocalHomologyIso` identifies
the stalk at `x` with `Hₙ(M, M ∖ {x}; k)` through `orientationSheafIso` and
`SymplecticGeometry.orientationKSheafStalkIso`, its analogue for the sheaf of the orientation
K-sheaf. Each comes with a lemma that computes it on germs; for the last three, the germ of a
section goes to its component on `{x}`, `SymplecticGeometry.orientationKSheafKRestrictSingleton`
(on `M°` for the first). Its lemma `orientationKSheafKRestrictSingleton_comp_eqToHom` writes this
component followed by a further `eqToHom` as `kRestrict U {x}` followed by a single `eqToHom`.
Charts on two spaces of the same dimension give the same orientation K-sheaf
(`TauCeti.orientationKSheaf_congr_of_finrank_eq`), and
`SymplecticGeometry.eqToHom_comp_orientationKSheafStalkIso_hom` says that the two stalk
isomorphisms agree through that equality, up to the change of degree.
Over a nontrivial ring `k`, a chart
identifies these local homology groups with `k` (`TauCeti.nontrivial_localHomology_singleton`), so
the stalks of the orientation sheaf are nontrivial at the points of `M°`
(`SymplecticGeometry.nontrivial_stalk_orientationSheaf_of_mem_interior`) and at every point of a
manifold without boundary
(`SymplecticGeometry.nontrivial_stalk_orientationSheaf_modelWithCornersSelf`).

`OrientationSheaf/ExtensionByZero.lean` compares the two orientation sheaves on the interior and
identifies the relative one with an extension by zero.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: orientations of `ℝⁿ` and of its
  open subsets, and local homology of a manifold with coefficients in a ring, for the
  nontriviality of the stalks.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Manifold

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section RelBoundary

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]

/-- The **orientation sheaf of `M` relative to its boundary**, for `M` charted on the half-space
`{x | 0 ≤ f x}` of a real normed space `E` of dimension `n`, with `f ≠ 0`: the sheaf of
`k`-modules that corresponds, under the equivalence of sheaves and K-sheaves, to the K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of local homology along compact sets. -/
def orientationRelBoundarySheaf (hf : f ≠ 0) : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
    (orientationRelBoundaryKSheaf k M hf)

/-- The relative orientation sheaf is the sheaf that corresponds to the K-sheaf of local homology
in the dimension. -/
theorem orientationRelBoundarySheaf_def (hf : f ≠ 0) :
    orientationRelBoundarySheaf k M hf =
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (orientationRelBoundaryKSheaf k M hf) :=
  (rfl)

/-- The presheaf underlying the orientation sheaf relative to the boundary is the presheaf of
the K-presheaf of local homology in the dimension. -/
theorem orientationRelBoundarySheaf_presheaf (hf : f ≠ 0) :
    (orientationRelBoundarySheaf k M hf).presheaf =
      (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).toPresheaf :=
  (rfl)

end RelBoundary

section Interior

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- The **orientation sheaf** of a Hausdorff space `M` charted with corners on a
finite-dimensional real normed space `E`, with coefficients `k`: the pushforward along the
inclusion of the interior `I.interior M → M` of the sheaf of the orientation K-sheaf
`K ↦ Hₙ(M°, M° ∖ K; k)` of the interior `M°`, `n = dim E`, which is charted on `E`. -/
def orientationSheaf : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))

/-- The orientation sheaf is the pushforward from the interior of the sheaf that corresponds to
the orientation K-sheaf of the interior. -/
theorem orientationSheaf_def :
    orientationSheaf k M I =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) :=
  (rfl)

/-- The presheaf underlying the orientation sheaf is the pushforward from the interior `M°` of
the presheaf of the orientation K-sheaf of `M°`. -/
theorem orientationSheaf_presheaf :
    (orientationSheaf k M I).presheaf =
      (TopCat.Presheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.toPresheaf :=
  (rfl)

/-- For an open `V ⊆ M` that contains the interior `M°`, the restriction to `V` of the orientation
sheaf is the pushforward of its restriction to `M°` along the inclusion `M° → V`: the
orientation sheaf is a pushforward from `M°`, and restricting it to `V` is pushing forward to
`V` (`IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`). -/
def orientationSheafRestrictIsoPushforward (V : Opens (TopCat.of M)) (hV : I.interior M ⊆ V) :
    V.sheafRestrict.obj (orientationSheaf k M I) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hV) :
            TopCat.of (I.interior M) ⟶ TopCat.of V)).obj
        ((I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj (orientationSheaf k M I)) :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  V.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M I)) ≪≫
    (I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIsoPushforwardInclusion
      hV _ ≪≫
    (TopCat.Sheaf.pushforward _ _).mapIso
      (((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))).symm ≪≫
        (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
          (eqToIso (orientationSheaf_def k M I)).symm)

/-- The isomorphism `orientationSheafRestrictIsoPushforward` unfolds the orientation sheaf as a
pushforward from `M°`, restricts the pushforward to `V`, and identifies the sheaf it pushes forward
with the restriction of the orientation sheaf to `M°`. -/
theorem orientationSheafRestrictIsoPushforward_def (V : Opens (TopCat.of M))
    (hV : I.interior M ⊆ V) :
    orientationSheafRestrictIsoPushforward k M I V hV =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      V.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M I)) ≪≫
        (I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIsoPushforwardInclusion
          hV _ ≪≫
        (TopCat.Sheaf.pushforward _ _).mapIso
          (((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso
            (X := TopCat.of M) _).symm ≪≫
            (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
                (eqToIso (orientationSheaf_def k M I)).symm) :=
  (rfl)

end Interior

section Homeomorph

variable {M} {N : Type w} [TopologicalSpace N] [T2Space N] [ChartedSpace E M] [ChartedSpace E N]

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E`,
manifolds without boundary, and a homeomorphism `f : M → N`, the pushforward along `f` of the
sheaf of the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`, is isomorphic to the
sheaf of the orientation K-sheaf of `N`, through the maps of local homology that `f` induces
(`orientationSheafPushforwardIso_hom_app`). -/
def orientationSheafPushforwardIso (f : C(M, N)) (hf : IsHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E N
  (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom f) hf.isProperMap).app
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.mapIso
      (TauCeti.orientationKSheafPushforwardIso (ModuleCat.of k k) E f hf)

/-- The isomorphism `orientationSheafPushforwardIso` first identifies the pushforward along `f`
of the sheaf of the orientation K-sheaf of `M` with the sheaf of its pushforward K-sheaf
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), and then applies the inverse of the
equivalence of sheaves and K-sheaves on `N` to the isomorphism of orientation K-sheaves that `f`
induces (`TauCeti.orientationKSheafPushforwardIso`). -/
theorem orientationSheafPushforwardIso_def (f : C(M, N)) (hf : IsHomeomorph f) :
    orientationSheafPushforwardIso k (E := E) f hf =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E N
      (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom f) hf.isProperMap).app
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.mapIso
          (TauCeti.orientationKSheafPushforwardIso (ModuleCat.of k k) E f hf) :=
  (rfl)

/-- At a compact set `K ⊆ N`, the map of germs along `K` that `orientationSheafPushforwardIso`
induces is the map `Hₙ(M, M ∖ f⁻¹K) → Hₙ(N, N ∖ K)` that the homeomorphism `f` induces,
`n = dim E`, read through Tau Ceti's comparison of germs of a pushforward
(`TopCat.Presheaf.toKPresheafPushforwardIso`) and through the counits of the equivalences of
sheaves and K-sheaves on `M` and on `N`. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem orientationSheafPushforwardIso_hom_app (f : C(M, N)) (hf : IsHomeomorph f)
    (K : Compacts (TopCat.of N)) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    TopCat.Presheaf.toKPresheafFunctorMapApp
        (orientationSheafPushforwardIso k (E := E) f hf).hom.hom K =
      (TopCat.Presheaf.toKPresheafPushforwardIso _ hf.isProperMap
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).obj).hom.app
          (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).counitIso.hom.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).hom.app
          (Opposite.op (Compacts.properPreimage hf.isProperMap K)) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (Compacts.properPreimage hf.isProperMap K)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        eqToHom (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) M (Module.finrank ℝ E)
          (Opposite.op (Compacts.properPreimage hf.isProperMap K))) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := f ⁻¹' (K : Set N)) subset_rfl
          (Module.finrank ℝ E) ≫
        eqToHom (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) N (Module.finrank ℝ E)
          (Opposite.op K)).symm ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)).symm ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).counitIso.inv.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)).hom.app (Opposite.op K) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app _ (Opposite.op K),
    ← TopCat.sheafEquivKSheaf_functor_map_hom, orientationSheafPushforwardIso_def]
  dsimp only
  rw [Iso.trans_hom, Functor.map_comp, Iso.app_hom,
    TopCat.Sheaf.sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app,
    Functor.mapIso_hom, Equivalence.fun_inv_map]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ObjectProperty.FullSubcategory.comp_hom, TauCeti.orientationKSheafPushforwardIso_hom_hom,
    TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  -- `erw`: these compositions are of the natural transformations underlying morphisms of
  -- K-sheaves, which `rw` does not see as compositions in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KSheaf.pushforward_map_hom_app, NatTrans.comp_app, NatTrans.comp_app]
  simp only [eqToHom_app]
  erw [TauCeti.localHomologyKPresheafPushforwardIso_hom_app]
  -- the two sides differ only in how `TopCat.ofHom f` and the inverse of the counit are written,
  -- and in the proofs of the equalities in `eqToHom`
  rfl

/-- For a homeomorphism `f : M → N` of Hausdorff spaces charted on `E`, an open `U ⊆ N`, a compact
`K ⊆ U` and a compact `L ⊆ f⁻¹(U)` that contains `f⁻¹(K)`, the isomorphism
`orientationSheafPushforwardIso` followed by the component on `K` is the component on `L`
followed by the map `Hₙ(M, M ∖ L) → Hₙ(N, N ∖ K)` of `f`, `n = dim E`. -/
theorem orientationSheafPushforwardIso_hom_app_kRestrict (f : C(M, N)) (hf : IsHomeomorph f)
    (U : Opens N) (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (TopCat.ofHom f)).obj U) (hKL : f ⁻¹' K ⊆ L) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIso k (E := E) f hf).hom.hom.app (Opposite.op U) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict U K hK =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj U) L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f hKL (Module.finrank ℝ E) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)).symm := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  rw [orientationSheafPushforwardIso_def]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  -- `erw`: a composite of morphisms of sheaves is the composite of the morphisms of presheaves
  -- only by unfolding the full subcategory of sheaves
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- the sheaf of a morphism of K-sheaves acts on components by that morphism, read through the
  -- `eqToHom` of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`
  rw [← TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp
      (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) U
      ((TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict U K hK),
    Category.assoc, TopCat.sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict,
    TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict_assoc,
    TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  rw [← TopCat.KPresheaf.kRestrict_map _ _
    (homOfLE (show Compacts.properPreimage hf.isProperMap K ≤ L from hKL)).op hL]
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  rw [TauCeti.orientationKSheafPushforwardIso_hom_hom]
  -- `erw`: these compositions are of the natural transformations underlying morphisms of
  -- K-presheaves, which `rw` does not see as compositions in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [eqToHom_app, Functor.congr_hom (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E),
    TauCeti.localHomologyKPresheaf_map, TauCeti.localHomologyKPresheafPushforwardIso_hom_app,
    Category.assoc]
  -- `erw`: the `eqToHom`s are between the values of the orientation K-sheaf and of its pushforward,
  -- which agree only by unfolding the pushforward
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    TauCeti.localHomologyRestriction_comp_localHomologyMap_assoc]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- `orientationSheafPushforwardIso_hom_app_kRestrict` followed by a morphism `h` out of the value
of the orientation K-sheaf of `N` on `K`, with both composites associated to the right. -/
theorem orientationSheafPushforwardIso_hom_app_kRestrict_assoc (f : C(M, N)) (hf : IsHomeomorph f)
    (U : Opens N) (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (TopCat.ofHom f)).obj U) (hKL : f ⁻¹' K ⊆ L)
    {Z : ModuleCat.{w} k}
    (h : (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.obj (Opposite.op K) ⟶ Z) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIso k (E := E) f hf).hom.hom.app (Opposite.op U) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict U K hK ≫ h =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj U) L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f hKL (Module.finrank ℝ E) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)).symm ≫ h := by
  -- not generated by `@[reassoc]`: the sections of the pushforward along `f` over `U` are those
  -- over `f⁻¹ U` only by unfolding, so `Category.assoc` does not match the left side
  refine (Category.assoc _ _ _).symm.trans
    ((eq_whisker (orientationSheafPushforwardIso_hom_app_kRestrict k f hf U K hK L hL hKL)
      h).trans ?_)
  exact (Category.assoc _ _ _).trans <| whisker_eq _ <| (Category.assoc _ _ _).trans <|
    whisker_eq _ (Category.assoc _ _ _)

/-- **`orientationSheafPushforwardIso` respects composition.** For homeomorphisms `f : M → N` and
`g : N → P` of Hausdorff spaces charted on `E`, the isomorphism for `g ∘ f` is the pushforward
along `g` of the isomorphism for `f` followed by the isomorphism for `g`. The pushforward along
`g ∘ f` is, by definition, the pushforward along `f` followed by the one along `g`, and Mathlib's
comparison of the two (`CategoryTheory.Functor.sheafPushforwardContinuousComp`) is the
identity. -/
theorem orientationSheafPushforwardIso_hom_comp {P : Type w} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E P] (f : C(M, N)) (hf : IsHomeomorph f) (g : C(N, P))
    (hg : IsHomeomorph g) :
    (orientationSheafPushforwardIso k (E := E) (g.comp f) (hg.comp hf)).hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIso k f hf).hom ≫
        (orientationSheafPushforwardIso k g hg).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E P
  simp only [orientationSheafPushforwardIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [TauCeti.orientationKSheafPushforwardIso_hom_comp _ E f hf g hg, Functor.map_comp,
    Functor.map_comp, Category.assoc]
  -- The lemma is applied as a term, not rewritten with: the goal has `TopCat.ofHom (g.comp f)`
  -- where it has `TopCat.ofHom f ≫ TopCat.ofHom g`, and the two are equal only by definition.
  refine (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_assoc (TopCat.ofHom f)
    hf.isProperMap (TopCat.ofHom g) hg.isProperMap _ _).trans (whisker_eq _ ?_)
  exact ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _ hg.isProperMap).hom.naturality_assoc
    _ _).symm

/-- `orientationSheafPushforwardIso_hom_comp` composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafPushforwardIso_hom_comp_assoc {P : Type w} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E P] (f : C(M, N)) (hf : IsHomeomorph f) (g : C(N, P))
    (hg : IsHomeomorph g)
    {Z : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of P)}
    (h : haveI := ChartedSpace.locallyCompactSpace E P
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of P)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) P E) ⟶ Z) :
    (orientationSheafPushforwardIso k (E := E) (g.comp f) (hg.comp hf)).hom ≫ h =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIso k f hf).hom ≫
        (orientationSheafPushforwardIso k g hg).hom ≫ h := by
  apply reassoc_of% @orientationSheafPushforwardIso_hom_comp

/-- **`orientationSheafPushforwardIso` respects the identity.** The isomorphism for the identity of
`M` is the identity: the pushforward along the identity is, by definition, the sheaf itself, and
Mathlib's identification of the two (`CategoryTheory.Functor.sheafPushforwardContinuousId`) is the
identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem orientationSheafPushforwardIso_hom_id (hid : IsHomeomorph (ContinuousMap.id M)) :
    (orientationSheafPushforwardIso k (E := E) (ContinuousMap.id M) hid).hom = 𝟙 _ := by
  have := ChartedSpace.locallyCompactSpace E M
  simp only [orientationSheafPushforwardIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    TauCeti.orientationKSheafPushforwardIso_hom_id]
  -- `erw`: the identity is that of the pushforward of the orientation K-sheaf along the identity
  erw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans
    (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_id _)

/-- For equal homeomorphisms `f = g`, `orientationSheafPushforwardIso` for `f` is the
identification of the pushforwards along `f` and along `g`, followed by
`orientationSheafPushforwardIso` for `g`. -/
theorem orientationSheafPushforwardIso_congr {f g : C(M, N)} (h : f = g) (hf : IsHomeomorph f)
    (hg : IsHomeomorph g) :
    orientationSheafPushforwardIso k (E := E) f hf =
      eqToIso (by rw [h]) ≪≫ orientationSheafPushforwardIso k g hg := by
  subst h
  simp

end Homeomorph

section Boundaryless

variable [ChartedSpace E M]

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, a manifold
without boundary, the orientation sheaf of `M` for the model `𝓘(ℝ, E)` is isomorphic to the sheaf
that corresponds, under the equivalence of sheaves and K-sheaves, to the orientation K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of `M` itself, `n = dim E`. -/
def orientationSheafIso :
    orientationSheaf k M 𝓘(ℝ, E) ≅
      haveI := ChartedSpace.locallyCompactSpace E M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  eqToIso (orientationSheaf_def k M _) ≪≫
    orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
      (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := M))

/-- The isomorphism `orientationSheafIso` unfolds `orientationSheaf` into the pushforward along
the inclusion of the interior, which is a homeomorphism since the interior is all of `M`, and
then applies `orientationSheafPushforwardIso` to that inclusion. -/
theorem orientationSheafIso_def :
    orientationSheafIso k M (E := E) =
      eqToIso (orientationSheaf_def k M _) ≪≫
        orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
          (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := M)) :=
  (rfl)

/-- At a compact set `K ⊆ M`, the map of germs along `K` that `orientationSheafIso` induces is
the one that `orientationSheafPushforwardIso` induces for the inclusion of the interior `M°`,
which `orientationSheafPushforwardIso_hom_app` gives as the map `Hₙ(M°, M° ∖ K) → Hₙ(M, M ∖ K)`
of the inclusion, `n = dim E`. -/
@[simp]
theorem orientationSheafIso_hom_app (K : Compacts (TopCat.of M)) :
    TopCat.Presheaf.toKPresheafFunctorMapApp (orientationSheafIso k M (E := E)).hom.hom K =
      eqToHom (by rw [orientationSheaf_def]) ≫
        TopCat.Presheaf.toKPresheafFunctorMapApp
          (orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
            (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := M))).hom.hom K := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app, ← TopCat.Presheaf.toKPresheafFunctorMap_app,
    ← TopCat.sheafEquivKSheaf_functor_map_hom, ← TopCat.sheafEquivKSheaf_functor_map_hom,
    orientationSheafIso_def, Iso.trans_hom, Functor.map_comp, eqToIso.hom, eqToHom_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ObjectProperty.eqToHom_hom,
    eqToHom_app]
  -- the two `eqToHom`s differ only in how their source and target are written
  rfl

end Boundaryless

section BoundarylessManifold

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [BoundarylessManifold I M] [ChartedSpace E M]

/-- For a Hausdorff space `M` charted with a model with corners `I` on a finite-dimensional real
normed space `E`, with no boundary, and also charted on `E` itself, the orientation sheaf of `M`
for `I` is isomorphic to the sheaf that corresponds, under the equivalence of sheaves and
K-sheaves, to the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`. The charts on
`E` need not be related to those of `I`: they only make the local homology a K-sheaf. For a
boundaryless model `I`, `ModelWithCorners.boundarylessChartedSpace I M` gives such charts. -/
def orientationSheafIsoOfBoundarylessManifold :
    orientationSheaf k M I ≅
      haveI := ChartedSpace.locallyCompactSpace E M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  eqToIso (orientationSheaf_def k M I) ≪≫
    orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (I.interior M))
      (I.isHomeomorph_subtypeVal_interior (M := M))

/-- The isomorphism `orientationSheafIsoOfBoundarylessManifold` unfolds `orientationSheaf` into
the pushforward along the inclusion of the interior, which is a homeomorphism since `M` has no
boundary, and then applies `orientationSheafPushforwardIso` to that inclusion. -/
theorem orientationSheafIsoOfBoundarylessManifold_def :
    orientationSheafIsoOfBoundarylessManifold k M I =
      eqToIso (orientationSheaf_def k M I) ≪≫
        orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (I.interior M))
          (I.isHomeomorph_subtypeVal_interior (M := M)) :=
  (rfl)

/-- At a compact set `K ⊆ M`, the map of germs along `K` that
`orientationSheafIsoOfBoundarylessManifold` induces is the one that
`orientationSheafPushforwardIso` induces for the inclusion of the interior `M°`, which
`orientationSheafPushforwardIso_hom_app` gives as the map `Hₙ(M°, M° ∖ K) → Hₙ(M, M ∖ K)` of the
inclusion, `n = dim E`. -/
@[simp]
theorem orientationSheafIsoOfBoundarylessManifold_hom_app (K : Compacts (TopCat.of M)) :
    TopCat.Presheaf.toKPresheafFunctorMapApp
        (orientationSheafIsoOfBoundarylessManifold k M I).hom.hom K =
      eqToHom (by rw [orientationSheaf_def]) ≫
        TopCat.Presheaf.toKPresheafFunctorMapApp
          (orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (I.interior M))
            (I.isHomeomorph_subtypeVal_interior (M := M))).hom.hom K := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app, ← TopCat.Presheaf.toKPresheafFunctorMap_app,
    ← TopCat.sheafEquivKSheaf_functor_map_hom, ← TopCat.sheafEquivKSheaf_functor_map_hom,
    orientationSheafIsoOfBoundarylessManifold_def, Iso.trans_hom, Functor.map_comp, eqToIso.hom,
    eqToHom_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ObjectProperty.eqToHom_hom,
    eqToHom_app]
  -- the two `eqToHom`s differ only in how their source and target are written
  rfl

end BoundarylessManifold

/-- A Hausdorff space charted on `HalfSpaceOrSelf 0`, with the boundaryless model of dimension
`0`, gets charts on `ULift (EuclideanSpace ℝ (Fin 0))` from
`ModelWithCorners.boundarylessChartedSpace`, and for them its orientation sheaf is the sheaf of its
orientation K-sheaf. -/
example (M : Type w) [TopologicalSpace M] [T2Space M] [ChartedSpace (HalfSpaceOrSelf.{w} 0) M] :
    letI := (modelWithCornersHalfSpaceOrSelf.{w} 0).boundarylessChartedSpace M
    haveI := ChartedSpace.locallyCompactSpace (ULift.{w} (EuclideanSpace ℝ (Fin 0))) M
    orientationSheaf k M (modelWithCornersHalfSpaceOrSelf.{w} 0) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M (ULift.{w} (EuclideanSpace ℝ (Fin 0)))) :=
  letI := (modelWithCornersHalfSpaceOrSelf.{w} 0).boundarylessChartedSpace M
  orientationSheafIsoOfBoundarylessManifold k M (modelWithCornersHalfSpaceOrSelf.{w} 0)

section Restrict

variable {M} [ChartedSpace E M] (U : Opens (TopCat.of M))

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, a manifold
without boundary, and an open `U ⊆ M`, charted on `E` as an open subset, the restriction to `U`
of the sheaf of the orientation K-sheaf of `M` is isomorphic to the sheaf of the orientation
K-sheaf of `U`. On a compact `K ⊆ U` the underlying comparison of K-sheaves is the inverse of
excision, the map `Hₙ(U, U ∖ K) → Hₙ(M, M ∖ K)` induced by the inclusion, `n = dim E`. -/
def orientationSheafRestrictIso :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E U
    U.sheafRestrict.obj ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of U)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) U E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E U
  (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
      (TauCeti.orientationKSheafPullbackIso (M := U) (N := M) (ModuleCat.of k k) E
        (j := U.subtypeVal) U.isOpenEmbedding')

/-- The isomorphism `orientationSheafRestrictIso` is the comparison of the restriction of the
sheaf of a K-sheaf with the sheaf of its pullback, followed by the inverse of the equivalence of
sheaves and K-sheaves applied to excision for the orientation K-sheaf,
`TauCeti.orientationKSheafPullbackIso`. -/
theorem orientationSheafRestrictIso_def :
    orientationSheafRestrictIso k U (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E U
      (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (TauCeti.orientationKSheafPullbackIso (M := U) (N := M) (ModuleCat.of k k) E
            (j := U.subtypeVal) U.isOpenEmbedding') :=
  (rfl)

/-- On sections over an open `V ⊆ U`: the component on a compact `L ⊆ V` of the image of a section
`s` under `orientationSheafRestrictIso`, carried to `Hₙ(M, M ∖ L)` by the map that the inclusion
`U → M` induces, `n = dim E`, is the component of `s` on `L`, seen as a compact subset of `M`. -/
theorem orientationSheafRestrictIso_hom_app_kRestrict (V : Opens U) (L : Compacts U)
    (hL : (L : Set U) ⊆ V) :
    (orientationSheafRestrictIso k U (E := E)).hom.hom.app (Opposite.op V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict V L hL ≫
        CategoryStruct.comp
          (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) U (Module.finrank ℝ E)).obj
            (Opposite.op L))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) U E)))
          (TauCeti.localHomologyMap (ModuleCat.of k k) U.subtypeVal
            (T := Subtype.val '' (L : Set U)) (Subtype.val_injective.preimage_image _).subset
            (Module.finrank ℝ E)) =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).obj
          (Opposite.op (L.map _ continuous_subtypeVal)))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (L.map _ continuous_subtypeVal)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E U
  -- the statement has no `eqToHom` of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj` before the
  -- component on `L`, the lemma below has one: it is put in first
  rw [← TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp
      (TauCeti.orientationKSheaf (ModuleCat.of k k) U E) V
      ((TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict V L hL),
    orientationSheafRestrictIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
    TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict_assoc,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    TopCat.KSheaf.eqToHom_pullback_ofHom_subtypeVal_obj_obj_obj_symm_comp]
  -- the composite of the K-sheaf isomorphism with the map of local homology ends the goal, so it
  -- is rewritten with the lemma itself, behind the map before it
  exact whisker_eq _ (TauCeti.orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap
    (M := U) (N := M) (ModuleCat.of k k) E (j := U.subtypeVal)
    U.isOpenEmbedding' (Opposite.op L))

/-- The map of germs along a compact `K ⊆ U` that `orientationSheafRestrictIso` induces. Send the
germ along `K` of a section `s` over an open `V ⊇ K` of `U` to a germ of the sheaf of `U`, read
it in `Hₙ(U, U ∖ K)` through the counit of the equivalence of sheaves and K-sheaves, `n = dim E`,
and carry it to `Hₙ(M, M ∖ K)` by the map that the inclusion `U → M` induces: the result is the
component of `s` on `K`. -/
theorem kGerm_orientationSheafRestrictIso_hom (K : Compacts U) (V : Opens U)
    (h : (K : Set U) ⊆ V) :
    haveI := ChartedSpace.locallyCompactSpace E U
    TopCat.Presheaf.kGerm _ _ V h ≫
        (TopCat.Presheaf.toKPresheafFunctorMap
          (orientationSheafRestrictIso k U (E := E)).hom.hom).app (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of U)).counitIso.hom.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) U E)).hom.app (Opposite.op K) ≫
        CategoryStruct.comp
          (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) U (Module.finrank ℝ E)).obj
            (Opposite.op K))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) U E)))
          (TauCeti.localHomologyMap (ModuleCat.of k k) U.subtypeVal
            (T := Subtype.val '' (K : Set U)) (Subtype.val_injective.preimage_image _).subset
            (Module.finrank ℝ E)) =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).obj
          (Opposite.op (K.map _ continuous_subtypeVal)))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)
          (K.map _ continuous_subtypeVal) (Set.image_mono h))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (K.map _ continuous_subtypeVal)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) := by
  have := ChartedSpace.locallyCompactSpace E U
  -- `erw`: the germ is one of `U.sheafRestrict` of the sheaf of `M`, along a compact set of
  -- `TopCat.of U`; inside Mathlib's `Opens.sheafRestrict` the topology of `U` is still that of
  -- `(Opens.toTopCat (TopCat.of M)).obj U`, equal to that of `TopCat.of U` only by unfolding
  erw [TopCat.Presheaf.toKPresheafFunctorMap_app,
    TopCat.Presheaf.kGerm_toKPresheafFunctorMapApp_assoc,
    TopCat.sheafEquivKSheaf_counitIso_hom_app_hom,
    TopCat.KPresheaf.kGerm_toPresheafCounit_app_assoc]
  exact orientationSheafRestrictIso_hom_app_kRestrict k U V K h

end Restrict

section OpenSubset

variable {M} [ChartedSpace E M] {j : C(M, E)} (hj : Topology.IsOpenEmbedding j)
  (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, an open
embedding `j : M → E` and an orientation `ω` of `E`, the orientation class of `ω`
(`Orientation.orientationKSheafSection`) carried to `M`: a morphism from the constant K-presheaf
with value `k` to the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`. It is the
pullback of the class along `j`, followed by excision (`TauCeti.orientationKSheafPullbackIso`). -/
def orientationKSheafSectionOfIsOpenEmbedding :
    (Functor.const (Compacts (TopCat.of M))ᵒᵖ).obj (ModuleCat.of k k) ⟶
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj :=
  haveI := ChartedSpace.locallyCompactSpace E M
  (TopCat.KPresheaf.pullback (TopCat.ofHom j)).map
      (Orientation.orientationKSheafSection (ModuleCat.of k k) ω) ≫
    (TauCeti.orientationKSheafPullbackIso (M := M) (N := E) (ModuleCat.of k k) E hj).hom.hom

/-- The morphism `orientationKSheafSectionOfIsOpenEmbedding` is the pullback along `j` of the
orientation class of `ω`, followed by excision. -/
theorem orientationKSheafSectionOfIsOpenEmbedding_def :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationKSheafSectionOfIsOpenEmbedding k hj ω =
      (TopCat.KPresheaf.pullback (TopCat.ofHom j)).map
          (Orientation.orientationKSheafSection (ModuleCat.of k k) ω) ≫
        (TauCeti.orientationKSheafPullbackIso (M := M) (N := E) (ModuleCat.of k k) E hj).hom.hom :=
  (rfl)

/-- The component of `orientationKSheafSectionOfIsOpenEmbedding` at a compact `K ⊆ M` is that of
the orientation class of `ω` at `j(K)`, followed by the component at `K` of excision. -/
theorem orientationKSheafSectionOfIsOpenEmbedding_app (K : (Compacts (TopCat.of M))ᵒᵖ) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafSectionOfIsOpenEmbedding k hj ω).app K =
      (Orientation.orientationKSheafSection (ModuleCat.of k k) ω).app
          (Opposite.op (K.unop.map _ j.continuous)) ≫
        (TauCeti.orientationKSheafPullbackIso (M := M) (N := E) (ModuleCat.of k k) E
          hj).hom.hom.app K :=
  (rfl)

/-- At each point `x` of `M`, the component of `orientationKSheafSectionOfIsOpenEmbedding` is an
isomorphism `k ≅ Hₙ(M, M ∖ {x}; k)`, `n = dim E`. -/
instance isIso_orientationKSheafSectionOfIsOpenEmbedding_app_singleton (x : M) :
    IsIso ((orientationKSheafSectionOfIsOpenEmbedding k hj ω).app (Opposite.op {x})) := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationKSheafSectionOfIsOpenEmbedding_app]
  have h₁ : IsIso ((Orientation.orientationKSheafSection (ModuleCat.of k k) ω).app
      (Opposite.op (({x} : Compacts (TopCat.of M)).map _ j.continuous))) := by
    rw [Compacts.map_singleton]
    infer_instance
  -- the component of excision is that of its image in K-presheaves, an isomorphism there
  exact IsIso.comp_isIso' h₁ (((ObjectProperty.ι _).mapIso (TauCeti.orientationKSheafPullbackIso
    (M := M) (N := E) (ModuleCat.of k k) E hj)).app (Opposite.op {x})).isIso_hom

/-- **The orientation sheaf of an open subset of `E` is constant.** For a Hausdorff space `M`
charted on a finite-dimensional real normed space `E`, an open embedding `j : M → E`, a ring `k`,
and an orientation `ω` of `E`, the sheaf of the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`,
`n = dim E`, is isomorphic to the sheaf of locally constant `k`-valued functions on `M`. The
isomorphism sends a locally constant `f` on `V ⊆ M` to `f • s|_V`, where `s` is the global
section given by the orientation class of `ω` carried to `M`
(`orientationKSheafSectionOfIsOpenEmbedding`), whose germ freely generates every stalk. -/
def orientationSheafIsoOfIsOpenEmbedding :
    haveI := ChartedSpace.locallyCompactSpace E M
    TopCat.locallyConstantModuleCatSheaf (TopCat.of M) k k ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  TopCat.KSheaf.locallyConstantSMulIso (σ := orientationKSheafSectionOfIsOpenEmbedding k hj ω)
    fun _ ↦ inferInstance

/-- The isomorphism `orientationSheafIsoOfIsOpenEmbedding` is
`TopCat.KSheaf.locallyConstantSMulIso` for the orientation class of `ω` carried to `M`. -/
theorem orientationSheafIsoOfIsOpenEmbedding_def :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationSheafIsoOfIsOpenEmbedding k hj ω =
      TopCat.KSheaf.locallyConstantSMulIso (σ := orientationKSheafSectionOfIsOpenEmbedding k hj ω)
        fun _ ↦ inferInstance :=
  (rfl)

/-- For an open subset `U` of `E`, charted on `E` as an open subset, and an orientation `ω` of
`E`, the sheaf of the orientation K-sheaf of `U` is isomorphic to the sheaf of locally constant
`k`-valued functions on `U`: `orientationSheafIsoOfIsOpenEmbedding` for the inclusion `U → E`. -/
def orientationSheafOpensIso (U : Opens (TopCat.of E)) :
    haveI := ChartedSpace.locallyCompactSpace E U
    TopCat.locallyConstantModuleCatSheaf (TopCat.of U) k k ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of U)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) U E) :=
  orientationSheafIsoOfIsOpenEmbedding k (j := U.subtypeVal)
    U.isOpenEmbedding ω

/-- The isomorphism `orientationSheafOpensIso` is `orientationSheafIsoOfIsOpenEmbedding` for the
inclusion `U → E`. -/
theorem orientationSheafOpensIso_def (U : Opens (TopCat.of E)) :
    orientationSheafOpensIso k ω U =
      orientationSheafIsoOfIsOpenEmbedding k (j := U.subtypeVal)
        U.isOpenEmbedding ω :=
  (rfl)

end OpenSubset

section LocallyConstant

variable [ChartedSpace E M]

variable {M} in
/-- **The orientation sheaf is constant over an open set embedded in `E`.** For a Hausdorff space
`M` charted on a finite-dimensional real normed space `E`, a ring `k`, an open `U ⊆ M`, an open
embedding `j : U → E` and an orientation `ω` of `E`, the restriction to `U` of the sheaf of the
orientation K-sheaf of `M` is isomorphic to the constant sheaf `k` on `U`. It is the restriction
isomorphism `orientationSheafRestrictIso`, followed by the inverse of the trivialization
`orientationSheafIsoOfIsOpenEmbedding` for `j` and `ω`, and by the comparison of locally constant
functions with the constant sheaf. -/
def orientationSheafRestrictConstantIso (U : Opens (TopCat.of M)) {j : C(U, E)}
    (hj : Topology.IsOpenEmbedding j) (ω : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    haveI := ChartedSpace.locallyCompactSpace E M
    U.sheafRestrict.obj ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) ≅
      (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{w} k)).obj (ModuleCat.of k k) :=
  orientationSheafRestrictIso k U (E := E) ≪≫ (orientationSheafIsoOfIsOpenEmbedding k hj ω).symm ≪≫
    (TopCat.constantSheafIsoLocallyConstantModuleCat _ k k).symm

variable {M} in
/-- The isomorphism `orientationSheafRestrictConstantIso` is `orientationSheafRestrictIso`,
followed by the inverse of `orientationSheafIsoOfIsOpenEmbedding` and by the inverse of
`TopCat.constantSheafIsoLocallyConstantModuleCat`. -/
theorem orientationSheafRestrictConstantIso_def (U : Opens (TopCat.of M)) {j : C(U, E)}
    (hj : Topology.IsOpenEmbedding j) (ω : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    orientationSheafRestrictConstantIso k U hj ω =
      orientationSheafRestrictIso k U (E := E) ≪≫
        (orientationSheafIsoOfIsOpenEmbedding k hj ω).symm ≪≫
        (TopCat.constantSheafIsoLocallyConstantModuleCat _ k k).symm :=
  (rfl)

/-- **The orientation sheaf of a manifold without boundary is locally constant.** For a Hausdorff
space `M` charted on a finite-dimensional real normed space `E` and a ring `k`, the sheaf of the
orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`, is locally constant with value
`k`: every point of `M` has an open neighbourhood `U` over which the sheaf is isomorphic to the
restriction of the constant sheaf `k`. The proof takes for `U` the source of a chart.

For the interior `I.interior M` of a manifold with corners, charted on `E` by
`ModelWithCorners.instChartedSpaceInterior`, this is the local constancy of the sheaf that
`orientationSheaf k M I` pushes forward. -/
theorem isLocallyConstantIn_orientationKSheaf :
    haveI := ChartedSpace.locallyCompactSpace E M
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of M))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff']
  intro x
  let e := chartAt E x
  let U : Opens (TopCat.of M) := ⟨e.source, e.open_source⟩
  have hj : Topology.IsOpenEmbedding (⟨_, e.isOpenEmbedding_restrict.continuous⟩ : C(U, E)) :=
    e.isOpenEmbedding_restrict
  exact ⟨U, mem_chart_source E x, ModuleCat.of k k,
    ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ ()),
    ⟨orientationSheafRestrictConstantIso k U hj (Module.finBasis ℝ E).orientation⟩⟩

end LocallyConstant

section LocallyConstantBoundary

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- **The orientation sheaf of the interior is constant on a chart.** For a Hausdorff space `M`
charted with corners `I` on a finite-dimensional real normed space `E`, a ring `k` and a point
`x : M`, let `W` be the open set of interior points of `M` in the source of the chart at `x`, as an
open subset of the interior `M°`. The restriction to `W` of the sheaf of the orientation K-sheaf
of `M°` is isomorphic to the constant sheaf `k` on `W`. The extended chart at `x` embeds `W` openly
in `E` (`OpenPartialHomeomorph.interiorExtend`), and the isomorphism is
`orientationSheafRestrictConstantIso` for this embedding and the orientation of `E` given by
`Module.finBasis`. -/
def orientationSheafRestrictChartSourceIso (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        ⟨(chartAt H x).source, (chartAt H x).open_source⟩ :
          Opens (TopCat.of (I.interior M))).sheafRestrict.obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) ≅
      (constantSheaf (Opens.grothendieckTopology _) (ModuleCat.{w} k)).obj (ModuleCat.of k k) :=
  haveI : Nonempty (I.interior M) :=
    (I.dense_interior_of_finiteDimensional.nonempty (h := ⟨x⟩)).to_subtype
  let W : Opens (TopCat.of (I.interior M)) :=
    (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
      ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  -- in the chart of the interior given by the chart at `x`, whose source is `W`, `W` is open in `E`
  have hj := ((chartAt H x).interiorExtend I).isOpenEmbedding_restrict.comp
    (Homeomorph.isOpenEmbedding (Homeomorph.setCongr ((chartAt H x).interiorExtend_source I).symm))
  orientationSheafRestrictConstantIso k W (j := ⟨_, hj.continuous⟩) hj
    (Module.finBasis ℝ E).orientation

/-- The isomorphism `orientationSheafRestrictChartSourceIso` is
`orientationSheafRestrictConstantIso` for the interior points `W` of the source of the chart at
`x`, the open embedding of `W` in `E` given by the extended chart at `x`, and the orientation of
`E` given by `Module.finBasis`. -/
theorem orientationSheafRestrictChartSourceIso_def (x : M) :
    haveI : Nonempty (I.interior M) :=
      (I.dense_interior_of_finiteDimensional.nonempty (h := ⟨x⟩)).to_subtype
    let W : Opens (TopCat.of (I.interior M)) :=
      (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        ⟨(chartAt H x).source, (chartAt H x).open_source⟩
    ∀ hj : Topology.IsOpenEmbedding
        ((((chartAt H x).interiorExtend I).source.domRestrict ((chartAt H x).interiorExtend I)) ∘
          Homeomorph.setCongr ((chartAt H x).interiorExtend_source I).symm),
      orientationSheafRestrictChartSourceIso k M I x =
        orientationSheafRestrictConstantIso k W (j := ⟨_, hj.continuous⟩) hj
          (Module.finBasis ℝ E).orientation :=
  fun _ ↦ (rfl)

/-- **The orientation sheaf of a manifold with corners is locally constant.** For a Hausdorff
space `M` charted with corners `I` on a finite-dimensional real normed space `E`, and a ring `k`,
the orientation sheaf `orientationSheaf k M I` is locally constant with value `k`: every point of
`M` has an open neighbourhood `U` over which the sheaf is isomorphic to the restriction of the
constant sheaf `k`. The proof takes for `U` the source of a chart. The orientation sheaf of the
interior is constant on the interior points of `U` (`orientationSheafRestrictChartSourceIso`),
and its pushforward to `M` is then locally constant
(`ModelWithCorners.isLocallyConstantIn_pushforward_interior`). -/
theorem orientationSheaf_isLocallyConstant :
    (orientationSheaf k M I).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of M))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  rw [orientationSheaf_def]
  exact I.isLocallyConstantIn_pushforward_interior _ fun x ↦
    ⟨⟨(chartAt H x).source, (chartAt H x).open_source⟩, mem_chart_source _ x,
      ⟨orientationSheafRestrictChartSourceIso k M I x⟩⟩

end LocallyConstantBoundary

section Stalks

/-! ### Stalks

The stalks of the two orientation sheaves are local homology groups at a point. For the relative
sheaf this is `TopCat.KSheaf.sheafStalkIso`; for the sheaf of the orientation K-sheaf of a manifold
without boundary it is `orientationKSheafStalkIso`, and for the pushforward from the interior,
the comparison of stalks along an inducing map (`TopCat.Presheaf.stalkPushforwardIso`) followed
by it on the interior. At an interior point the first and last are related by excision,
`TauCeti.localHomologyIsoOfIsOpenEmbedding`. -/

section OrientationKSheaf

variable [ChartedSpace E M]

/-- For a Hausdorff space `M` charted on `E`, a manifold without boundary, the stalk at `x` of
the sheaf of the orientation K-sheaf of `M` is the local homology `Hₙ(M, M ∖ {x}; k)`,
`n = dim E`: the value of the orientation K-sheaf on `{x}` (`TopCat.KSheaf.sheafStalkIso`). -/
def orientationKSheafStalkIso (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).presheaf.stalk x ≅
      TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  TopCat.KSheaf.sheafStalkIso (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x ≪≫
    eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
      (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))

theorem orientationKSheafStalkIso_def (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationKSheafStalkIso k M (E := E) x =
      TopCat.KSheaf.sheafStalkIso (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x ≪≫
        eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) :=
  (rfl)

/-- For a Hausdorff space `M` charted on `E`, a manifold without boundary, and an open set `U`
that contains `x`, the map that sends a section over `U` of the sheaf of the orientation K-sheaf
of `M` to its component on `{x}`, in `Hₙ(M, M ∖ {x}; k)`, `n = dim E`. -/
def orientationKSheafKRestrictSingleton (x : M) (U : Opens M) (hx : x ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).presheaf.obj (Opposite.op U) ⟶
      TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) U) ≫
    (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict U {x}
      (Set.singleton_subset_iff.2 hx) ≫
    eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
      (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
    eqToHom (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) M
      (Module.finrank ℝ E) (Opposite.op ({x} : Compacts (TopCat.of M))))

/-- The map `orientationKSheafKRestrictSingleton` is the component `kRestrict U {x}` of the
orientation K-sheaf, read through `eqToHom`s that are identities by definition
(`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, `TauCeti.orientationKSheaf_obj`,
`TauCeti.localHomologyKPresheaf_obj`); with them, adjacent factors have the same objects without
unfolding, so the composite reassociates. -/
theorem orientationKSheafKRestrictSingleton_def (x : M) (U : Opens M) (hx : x ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationKSheafKRestrictSingleton k M (E := E) x U hx =
      eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) U) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict U {x}
          (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        eqToHom (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) M
          (Module.finrank ℝ E) (Opposite.op ({x} : Compacts (TopCat.of M)))) :=
  (rfl)

/-- The component on `{x}` of a section of the sheaf of the orientation K-sheaf, read through an
`eqToHom h` out of `Hₙ(M, M ∖ {x}; k)`, is the component `kRestrict U {x}` of the orientation
K-sheaf followed by a single `eqToHom`. -/
theorem orientationKSheafKRestrictSingleton_comp_eqToHom (x : M) (U : Opens M) (hx : x ∈ U)
    {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) = Z) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationKSheafKRestrictSingleton k M x U hx ≫ eqToHom h =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict U {x}
          (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (((congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)).trans
          (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) M (Module.finrank ℝ E)
            (Opposite.op ({x} : Compacts (TopCat.of M))))).trans h) := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationKSheafKRestrictSingleton_def]
  -- the composites are well typed only up to unfolding the sheaf of the K-sheaf, which
  -- `Category.assoc` in `simp` does not do, so they are reassociated by hand
  refine (Category.assoc _ _ _).trans <|
    (TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp _ _ _).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  rw [eqToHom_trans, eqToHom_trans]

/-- `orientationKSheafStalkIso` sends the germ at `x` of a section over an open set `U` to its
component on `{x}`, in `Hₙ(M, M ∖ {x}; k)` (`orientationKSheafKRestrictSingleton`). -/
@[reassoc (attr := simp)]
theorem germ_orientationKSheafStalkIso_hom (x : M) (U : Opens M) (hx : x ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).presheaf.germ U x hx ≫
        (orientationKSheafStalkIso k M x).hom =
      orientationKSheafKRestrictSingleton k M x U hx := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationKSheafStalkIso_def, Iso.trans_hom, eqToIso.hom,
    orientationKSheafKRestrictSingleton_def]
  -- a term: `rw`'s motive fails, as `localHomology` is the value on `{x}` only by unfolding
  exact TopCat.KSheaf.germ_sheafStalkIso_hom_assoc (X := TopCat.of M)
    (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x U hx _

variable {M} in
/-- For two charted structures on `M`, on spaces `E₁` and `E₂` of the same dimension, the
identification `orientationKSheafStalkIso` of the stalk at `x` for `E₂`, after the identification
of the stalks that the equality `TauCeti.orientationKSheaf_congr_of_finrank_eq` of the two
orientation K-sheaves gives, is that for `E₁` followed by the change of degree from `dim E₁` to
`dim E₂`. -/
theorem eqToHom_comp_orientationKSheafStalkIso_hom {E₁ E₂ : Type w} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [i₁ : ChartedSpace E₁ M] [i₂ : ChartedSpace E₂ M]
    (hE : Module.finrank ℝ E₁ = Module.finrank ℝ E₂) (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E₁ M
    eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
      (TopCat.of M)).inverse.obj K).presheaf.stalk x)
        (TauCeti.orientationKSheaf_congr_of_finrank_eq _ hE)) ≫
      (orientationKSheafStalkIso k M (E := E₂) x).hom =
    (orientationKSheafStalkIso k M (E := E₁) x).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M)) hE) := by
  have := ChartedSpace.locallyCompactSpace E₁ M
  rw [orientationKSheafStalkIso_def k M (E := E₁), orientationKSheafStalkIso_def k M (E := E₂)]
  -- the two K-sheaves are equal, and each is local homology by `orientationKSheaf_obj`
  have key : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (K₁ K₂ : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M))
      (hK : K₁ = K₂) (h₁ : K₁.obj = TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M n₁)
      (h₂ : K₂.obj = TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M n₂),
      eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
        (TopCat.of M)).inverse.obj K).presheaf.stalk x) hK) ≫
        (TopCat.KSheaf.sheafStalkIso K₂ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
            h₂)).hom =
      (TopCat.KSheaf.sheafStalkIso K₁ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
            h₁)).hom ≫
        eqToHom (congrArg (fun n ↦ (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M n).obj
          (Opposite.op ({x} : Compacts (TopCat.of M)))) hn) := by
    rintro n₁ _ rfl K₁ _ rfl h₁ h₂
    simp
  exact key _ _ hE _ _
    (TauCeti.orientationKSheaf_congr_of_finrank_eq _ hE)
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M (E := E₁))
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M (E := E₂))

end OrientationKSheaf

section RelBoundary

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]

/-- The stalk at `x` of the orientation sheaf of `M` relative to its boundary is the local
homology `Hₙ(M, M ∖ {x}; k)`, `n = dim E`: the value on `{x}` of the K-sheaf
`orientationRelBoundaryKSheaf` (`TopCat.KSheaf.sheafStalkIso`). -/
def orientationRelBoundarySheafStalkIso (hf : f ≠ 0) (x : M) :
    (orientationRelBoundarySheaf k M hf).presheaf.stalk x ≅
      TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  TopCat.KSheaf.sheafStalkIso (orientationRelBoundaryKSheaf k M hf) x

/-- The isomorphism `orientationRelBoundarySheafStalkIso` is `TopCat.KSheaf.sheafStalkIso` for
the K-sheaf `orientationRelBoundaryKSheaf` of local homology groups of `M`, after the `eqToIso`
that identifies the stalk in its type with the stalk of the sheaf of that K-sheaf
(`orientationRelBoundarySheaf_def`). -/
theorem orientationRelBoundarySheafStalkIso_def (hf : f ≠ 0) (x : M) :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
    orientationRelBoundarySheafStalkIso k M hf x =
      eqToIso (congrArg (fun P ↦ TopCat.Presheaf.stalk P x)
          (congrArg TopCat.Sheaf.presheaf (orientationRelBoundarySheaf_def k M hf))) ≪≫
        TopCat.KSheaf.sheafStalkIso (orientationRelBoundaryKSheaf k M hf) x :=
  (rfl)

/-- `orientationRelBoundarySheafStalkIso` sends the germ at `x` of a section over `U` to its
component on `{x}`, in `Hₙ(M, M ∖ {x}; k)`. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem germ_orientationRelBoundarySheafStalkIso_hom (hf : f ≠ 0) (x : M) (U : Opens M)
    (hx : x ∈ U) :
    (orientationRelBoundarySheaf k M hf).presheaf.germ U x hx ≫
        (orientationRelBoundarySheafStalkIso k M hf x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U))
        (orientationRelBoundarySheaf_presheaf k M hf)) ≫
      (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).kRestrict U {x}
        (Set.singleton_subset_iff.2 hx) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  rw [orientationRelBoundarySheafStalkIso_def, Iso.trans_hom, eqToIso.hom]
  -- a term, not `rw`: the codomain of `TopCat.KSheaf.sheafStalkIso` is the local homology only
  -- up to unfolding the exposed `TauCeti.localHomologyKPresheaf`, which `rw`'s motive does not do
  exact (TopCat.Presheaf.germ_eqToHom_stalk_assoc
    (congrArg TopCat.Sheaf.presheaf (orientationRelBoundarySheaf_def k M hf)) U x hx _).trans
    (congrArg _ (TopCat.KSheaf.germ_sheafStalkIso_hom (C := ModuleCat.{w} k)
      (orientationRelBoundaryKSheaf k M hf) x U hx))

/-- `germ_orientationRelBoundarySheafStalkIso_hom` composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem germ_orientationRelBoundarySheafStalkIso_hom_assoc (hf : f ≠ 0) (x : M) (U : Opens M)
    (hx : x ∈ U)
    {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) ⟶ Z) :
    (orientationRelBoundarySheaf k M hf).presheaf.germ U x hx ≫
        (orientationRelBoundarySheafStalkIso k M hf x).hom ≫ h =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U))
        (orientationRelBoundarySheaf_presheaf k M hf)) ≫
      (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).kRestrict U {x}
        (Set.singleton_subset_iff.2 hx) ≫ h := by
  apply reassoc_of% @germ_orientationRelBoundarySheafStalkIso_hom

variable {M} in
/-- The orientation sheaf of `M` relative to its boundary has zero stalks at the boundary points
of `M`: there the local homology of `M` vanishes in every degree. -/
theorem isZero_stalk_orientationRelBoundarySheaf (hf : f ≠ 0) {x : M}
    (hx : x ∈ (f.halfSpaceModelWithCorners hf).boundary M) :
    IsZero ((orientationRelBoundarySheaf k M hf).presheaf.stalk x) :=
  (TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero _
    (chartAt {x : E | 0 ≤ f x} x) hf (mem_chart_source _ x)
    ((f.mem_boundary_halfSpaceModelWithCorners_iff hf).1 hx) _).of_iso
    (orientationRelBoundarySheafStalkIso k M hf x)

end RelBoundary

section Interior

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- At a point `x` of the interior `M°` of `M`, the stalk of the orientation sheaf of `M` is the
local homology `Hₙ(M°, M° ∖ {x}; k)` of the interior, `n = dim E`. -/
def orientationSheafInteriorStalkIso (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      TauCeti.localHomology (ModuleCat.of k k) ({x} : Set (I.interior M)) (Module.finrank ℝ E) :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  TopCat.Presheaf.stalkPushforwardIso
      (TopCat.isInducing_ofHom_subtypeVal (I.interior M))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)).presheaf x ≪≫
    orientationKSheafStalkIso k (I.interior M) x

/-- The isomorphism `orientationSheafInteriorStalkIso` is the comparison of stalks along the
inclusion `M° → M`, followed by `orientationKSheafStalkIso` for `M°`, after an `eqToIso` from the
stalk to that of the pushforward (`orientationSheaf_def`). -/
theorem orientationSheafInteriorStalkIso_def (x : I.interior M) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    orientationSheafInteriorStalkIso k M I x =
      eqToIso (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦
          F.presheaf.stalk x.val) (orientationSheaf_def k M I)) ≪≫
        TopCat.Presheaf.stalkPushforwardIso
          (TopCat.isInducing_ofHom_subtypeVal (I.interior M))
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)).presheaf x ≪≫
        orientationKSheafStalkIso k (I.interior M) x :=
  (rfl)

/-- `orientationSheafInteriorStalkIso` sends the germ at `x` of a section over an open set `U` of
`M` to its component on `{x}`, in `Hₙ(M°, M° ∖ {x}; k)` (`orientationKSheafKRestrictSingleton`
for `M°`): a section of the orientation sheaf over `U` is a section of the orientation sheaf of
`M°` over `U ∩ M°`. The `eqToHom`s are identities by definition (`orientationSheaf_def`,
`TopCat.Sheaf.pushforward_obj_obj_obj`). -/
@[reassoc (attr := simp)]
theorem germ_orientationSheafInteriorStalkIso_hom (x : I.interior M) (U : Opens M)
    (hx : x.val ∈ U) :
    (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafInteriorStalkIso k M I x).hom =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      eqToHom (congrArg (fun F ↦ F.presheaf.obj (Opposite.op U)) (orientationSheaf_def k M I)) ≫
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) U) ≫
      orientationKSheafKRestrictSingleton k (I.interior M) x
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj U)
        (Opens.mem_map.2 hx) := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  rw [orientationSheafInteriorStalkIso_def]
  -- a term, not `rw`: the lemmas below meet the same stalks and sections only up to unfolding
  -- definitions (the presheaf of `TopCat.Sheaf.pushforward`,
  -- `TopCat.sheafEquivKSheaf_inverse_obj_obj`), which `rw`'s motive does not do
  refine (TopCat.Presheaf.germ_eqToHom_stalk_assoc
    (congrArg TopCat.Sheaf.presheaf (orientationSheaf_def k M I)) U x.val hx _).trans
    (congrArg _ ((TopCat.Presheaf.germ_stalkPushforwardIso_hom_assoc
      (TopCat.isInducing_ofHom_subtypeVal (I.interior M))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)).presheaf U x hx _).trans
      ?_))
  -- the open set stays `_`: written out, it gets the `TopCat` topology, with no `T2Space` found
  exact germ_orientationKSheafStalkIso_hom k (I.interior M) (E := E) x _ hx

variable [Nontrivial k] {M} in
/-- Over a nontrivial ring `k`, the stalk of the orientation sheaf of `M` at a point of the
interior `M°` is nontrivial. -/
theorem nontrivial_stalk_orientationSheaf_of_mem_interior (x : I.interior M) :
    Nontrivial ((orientationSheaf k M I).presheaf.stalk x.val) :=
  haveI := TauCeti.nontrivial_localHomology_singleton (ModuleCat.of k k) (chartAt E x)
    (mem_chart_source E x) rfl
  (orientationSheafInteriorStalkIso k M I x).toLinearEquiv.toEquiv.nontrivial

end Interior

section Boundaryless

variable [ChartedSpace E M]

/-- For a manifold `M` without boundary, charted on `E` with the model `𝓘(ℝ, E)`, the stalk at
`x` of the orientation sheaf of `M` is the local homology `Hₙ(M, M ∖ {x}; k)`, `n = dim E`:
`orientationSheafIso` followed by `orientationKSheafStalkIso`. -/
def orientationSheafStalkLocalHomologyIso (x : M) :
    (orientationSheaf k M 𝓘(ℝ, E)).presheaf.stalk x ≅
      TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  (TopCat.Presheaf.stalkFunctor _ (X := TopCat.of M) x).mapIso
      ((TopCat.Sheaf.forget _ _).mapIso (orientationSheafIso k M (E := E))) ≪≫
    orientationKSheafStalkIso k M x

theorem orientationSheafStalkLocalHomologyIso_def (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationSheafStalkLocalHomologyIso k M (E := E) x =
      (TopCat.Presheaf.stalkFunctor _ (X := TopCat.of M) x).mapIso
          ((TopCat.Sheaf.forget _ _).mapIso (orientationSheafIso k M (E := E))) ≪≫
        orientationKSheafStalkIso k M x :=
  (rfl)

/-- `orientationSheafStalkLocalHomologyIso` sends the germ at `x` of a section over an open set
`U` of `M` to the component on `{x}`, in `Hₙ(M, M ∖ {x}; k)`, of its image under
`orientationSheafIso` (`orientationKSheafKRestrictSingleton`). -/
@[reassoc (attr := simp)]
theorem germ_orientationSheafStalkLocalHomologyIso_hom (x : M) (U : Opens M) (hx : x ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationSheaf k M 𝓘(ℝ, E)).presheaf.germ U x hx ≫
        (orientationSheafStalkLocalHomologyIso k M x).hom =
      (orientationSheafIso k M (E := E)).hom.hom.app (Opposite.op U) ≫
        orientationKSheafKRestrictSingleton k M x U hx := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationSheafStalkLocalHomologyIso_def]
  -- `erw`: a sheaf's presheaf is its image under `TopCat.Sheaf.forget` only by unfolding
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, germ_orientationKSheafStalkIso_hom k M x U hx]
  -- `rfl`: the image of a morphism of sheaves under `TopCat.Sheaf.forget` is its underlying
  -- morphism of presheaves by definition
  rfl

variable [Nontrivial k] {M} in
/-- Over a nontrivial ring `k`, every stalk of the orientation sheaf of a manifold `M` without
boundary, charted on `E`, is nontrivial. -/
theorem nontrivial_stalk_orientationSheaf_modelWithCornersSelf (x : M) :
    Nontrivial ((orientationSheaf k M 𝓘(ℝ, E)).presheaf.stalk x) :=
  haveI := TauCeti.nontrivial_localHomology_singleton (ModuleCat.of k k) (chartAt E x)
    (mem_chart_source E x) rfl
  (orientationSheafStalkLocalHomologyIso k M x).toLinearEquiv.toEquiv.nontrivial

end Boundaryless

end Stalks

end SymplecticGeometry

end
