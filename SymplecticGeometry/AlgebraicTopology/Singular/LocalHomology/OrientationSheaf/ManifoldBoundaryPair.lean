/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.Topology.Sheaves.Restrict.IsOpen
public import SymplecticGeometry.Geometry.Manifold.Instances.ManifoldBoundaryPair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.HomeomorphFinrank
public import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import TauCeti.Geometry.Manifold.ModelTransport.Finrank
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.LocalHomeomorph
public import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# The orientation sheaf of a manifold with boundary inside a space

Tau Ceti's `TauCeti.IsManifoldBoundaryPair Y B n` says that a subset `Y` of a space `X`, with
boundary `B`, is an `n`-dimensional topological manifold; it singles out no charts. The charts
`TauCeti.IsManifoldBoundaryPair.chartedSpace h`, chosen at each point and modelled on
`SymplecticGeometry.HalfSpaceOrSelf n.toNat`, make `Y` a space charted with corners whose manifold
interior is `Y ∖ B`. This file defines the orientation sheaf of `(Y, B)` as the library's
`SymplecticGeometry.orientationSheaf` (Pardon, Definition A.6.2) for those charts, and shows that
the choice does not matter.

## Main definitions and results

* `TauCeti.IsManifoldBoundaryPair.orientationSheaf k h`: the orientation sheaf of `Y` with
  coefficients `k`, for the charts `h.chartedSpace` and the model
  `SymplecticGeometry.modelWithCornersHalfSpaceOrSelf n.toNat`; `Y` is assumed Hausdorff, since
  an `IsManifoldBoundaryPair` is only T₁.
* `TauCeti.IsManifoldBoundaryPair.orientationSheaf_isLocallyConstant`: the orientation sheaf of a
  manifold with boundary is locally constant with value `k`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_of_finrank_eq_of_interior_eq`: any charted
  structure on `Y`, on a model whose vector space has dimension `n.toNat` and with manifold
  interior the points of `Y` outside `B`, gives the same sheaf. This is
  `SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq` together with
  `TauCeti.IsManifoldBoundaryPair.interior_chartedSpace`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheaf_hom_ext`: a morphism of sheaves into
  `h.orientationSheaf k` is determined by its maps on the stalks at the points of `Y` outside `B`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso k h`: the isomorphism from the
  inverse image of `h.orientationSheaf k` along the inclusion `B → Y` to the orientation sheaf
  `h.boundary.orientationSheaf k` of `B`. For `n ≥ 1`, where the functional
  `f = halfSpaceFunctionalOrZero n.toNat` is nonzero and the charts read `Y` on the half-space
  of `f`, it is `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph`, the library's
  `SymplecticGeometry.orientationSheafBoundaryIso` (Pardon, Definition A.6.2) for the manifold
  boundary `∂Y` of these charts, charted on `ker f`, carried to `B` and its charts
  `h.boundary.chartedSpace` along the homeomorphism
  `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph : ∂Y ≃ₜ B`
  (`orientationSheafBoundaryIso_of_ne_zero`); for `n ≤ 0`, `B` is empty. Its stalk maps at the
  points of `B` are those of `SymplecticGeometry.orientationSheafStalkIso`, followed by
  `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom`).
* `TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph k I h hE φ`: for a
  homeomorphism `φ : M ≃ₜ Y` from a Hausdorff space charted with corners on a model `I` whose
  vector space has dimension `n.toNat`, the isomorphism from the pushforward along `φ` of the
  orientation sheaf of `M` to `h.orientationSheaf k`: the transport
  `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the charts
  `h.chartedSpace`. Its pair-to-pair form
  `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`,
  between two manifolds with boundary of the same dimension, is
  `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph` for the charts of both. Each
  comes with its stalk isomorphisms, their germ lemmas, and the lemmas
  (`orientationSheafStalkIsoOfHomeomorph_hom`,
  `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`) that write those as the
  stalk isomorphisms of the library's transports. The pair-to-pair stalk isomorphism is also
  `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` for the charts of both
  (`orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph`). The stalk map
  of the pair-to-pair transport at a point `q = φ p` is read through the comparison map
  `TopCat.Presheaf.stalkPushforward` at `p` and this stalk isomorphism
  (`stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`), and
  so is the stalk map of the pushforward of a morphism of sheaves `S` followed by that transport
  (`stalkFunctor_map_comp_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`).
* `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`:
  the same comparison by inverse image, `φ^* (h.orientationSheaf k) ≅ h'.orientationSheaf k`:
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` for the charts of both.
  The adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` along `φ` takes its `hom` to the
  `inv` of the pushforward transport
  (`homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`), by
  `SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap`: for `Y ⊆ N`, where `N` is a
  Hausdorff space charted with corners on a model of dimension `n.toNat` and `Y ∖ B` is open in
  `N`, the morphism from the inverse image along `Y → N` of the orientation sheaf of `N` to
  `h.orientationSheaf k`. It is the unit of the adjunction between restriction to the manifold
  interior `Y°` and the pushforward `ι_*` along its inclusion `ι`, followed by `ι_*` of
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictInteriorIso`, which identifies the
  restriction to `Y°` of that inverse image with the sheaf of the orientation K-sheaf of `Y°`
  through `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the open
  embedding `Y° → N`. Nothing is assumed of the boundary of `N`: the open embedding maps `Y°`
  into the manifold interior of `N` by the topological invariance of the boundary.
* `TauCeti.IsManifoldBoundaryPair.isIso_stalkFunctor_map_orientationSheafRestrictMap`: the
  restriction map is an isomorphism on stalks at the points of `Y` outside `B`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom`: in the namespace
  `TauCeti.IsManifoldBoundaryPair`, at a point `y` of `Y°`, with both stalks read in local
  homology at `y` (`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`) and carried to
  `Hₙ(Y°, Y° ∖ {y}; k)` along the open embeddings `Y° → N` and `Y° → Y`, the stalk map of the
  restriction map is the identity, so that it is the excision isomorphism
  `Hₙ(N, N ∖ {y}) ≅ Hₙ(Y, Y ∖ {y})`. The point `y` lies in the manifold interior of `N` by
  `TauCeti.IsManifoldBoundaryPair.inclusion_mem_interior`.
* `pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  in the namespace `TauCeti.IsManifoldBoundaryPair`, the restriction map on `Y°` as a morphism
  of sheaves rather than on stalks: the inverse image along the inclusion `j : Y° → Y` of the
  restriction map, followed by
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along `j`, is
  `TopCat.Sheaf.pullbackCompIsoOfEq` followed by `orientationSheafPullbackIsoOfIsLocalHomeomorph`
  along the open embedding `Y° → N`, up to the equality of the orientation sheaves of `Y°` for
  two charted structures. It is proved on stalks, from the previous result.
* `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality`:
  for a homeomorphism `φ : Y' ≃ₜ Y` from a second manifold with boundary `(Y', B')` of dimension
  `n` and a homeomorphism `ψ : B' ≃ₜ B` that agrees with `φ` on `B'`,
  `orientationSheafBoundaryIso` commutes on stalks with the stalk isomorphisms
  `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` of `φ` and of `ψ`. The charts
  of `h'` carried along `φ` need not be those of `h`: for `n ≥ 1` the proof combines the
  naturality of `SymplecticGeometry.orientationSheafStalkIso` under homeomorphisms between spaces
  with any charts (`orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom`)
  with the commuting square of the stalk isomorphisms
  `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of `boundaryHomeomorph` for
  `h'` and `h` and `SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph` of the restriction
  of `φ` to the manifold boundaries and of `ψ`
  (`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph_restrictModelWithCornersBoundary_apply`).
* `isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`: in the namespace
  `TauCeti.IsManifoldBoundaryPair`, for actions of a monoid on `Y'` and `Y` that `φ`
  intertwines, the pair-to-pair transport is a morphism of equivariant sheaves, by
  `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom`.
  For a group action, the inverse-image comparison is one as well
  (`isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`), by
  `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure k h ρ`: the equivariant
  structure for the charts `h.chartedSpace` on `h.orientationSheaf k` itself, so that equivariance
  needs no `eqToHom` of `orientationSheaf_def` (`isHom_comp_eqToHom_orientationSheaf_def_iff`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ}

/-- The **orientation sheaf** of a Hausdorff manifold with boundary `(Y, B)` of dimension `n`,
with coefficients `k`: the library's orientation sheaf `SymplecticGeometry.orientationSheaf` of
`Y` for the charts `h.chartedSpace` on the model `modelWithCornersHalfSpaceOrSelf n.toNat`: the
pushforward along the inclusion of `Y ∖ B`, the manifold interior of these charts, of the sheaf
of the orientation K-sheaf `K ↦ Hₙ(Y ∖ B, (Y ∖ B) ∖ K; k)` of `Y ∖ B`. -/
noncomputable def orientationSheaf (h : IsManifoldBoundaryPair Y B n) :
    TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) :=
  letI := h.chartedSpace
  SymplecticGeometry.orientationSheaf k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)

/-- The orientation sheaf of `(Y, B)` is the library's orientation sheaf of `Y` for the charts
`h.chartedSpace`. -/
theorem orientationSheaf_def (h : IsManifoldBoundaryPair Y B n) :
    h.orientationSheaf k =
      letI := h.chartedSpace
      SymplecticGeometry.orientationSheaf k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) :=
  (rfl)

/-- **The orientation sheaf of a manifold with boundary is locally constant.** For a Hausdorff
manifold with boundary `(Y, B)` of dimension `n`, the orientation sheaf `h.orientationSheaf k` is
locally constant with value `k`: this is `SymplecticGeometry.orientationSheaf_isLocallyConstant`
for the charts `h.chartedSpace`. -/
theorem orientationSheaf_isLocallyConstant (h : IsManifoldBoundaryPair Y B n) :
    (h.orientationSheaf k).IsLocallyConstantIn (Opens.grothendieckTopology (TopCat.of Y))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  let := h.chartedSpace
  rw [h.orientationSheaf_def k]
  exact SymplecticGeometry.orientationSheaf_isLocallyConstant k Y _

/-- **The orientation sheaf of a manifold with boundary does not depend on the charts.** For a
Hausdorff manifold with boundary `(Y, B)` of dimension `n`, any charted structure on `Y`, on a
model `I` whose vector space has dimension `n.toNat`, whose manifold interior is the set of
points of `Y` outside `B`, has the orientation sheaf `h.orientationSheaf k`. -/
theorem orientationSheaf_eq_of_finrank_eq_of_interior_eq (h : IsManifoldBoundaryPair Y B n)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H Y]
    (hE : finrank ℝ E = n.toNat) (hI : I.interior Y = {y : Y | (y : X) ∉ B}) :
    h.orientationSheaf k = SymplecticGeometry.orientationSheaf k Y I := by
  let := h.chartedSpace
  rw [orientationSheaf_def]
  exact SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ I
    (Module.finrank_ulift_euclideanSpace_fin_eq hE) (h.interior_chartedSpace.trans hI.symm)

/-- Two morphisms of sheaves into the orientation sheaf of a Hausdorff manifold with boundary
`(Y, B)` are equal if their maps on the stalks at the points of `Y` outside `B` are equal: the
stalks at the points of `B` need not be compared. -/
theorem orientationSheaf_hom_ext (h : IsManifoldBoundaryPair Y B n)
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y)} {φ ψ : F ⟶ h.orientationSheaf k}
    (hφψ : ∀ y : Y, (y : X) ∉ B →
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map φ.hom =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map ψ.hom) :
    φ = ψ := by
  let := h.chartedSpace
  exact SymplecticGeometry.orientationSheaf_hom_ext k Y _ fun y ↦
    hφψ y (h.interior_chartedSpace.subset y.property)

section Boundary

/-! ### The orientation sheaf along the boundary -/

/-- For the charts `h.chartedSpace`, the orientation sheaf of `(Y, B)` is the library's
orientation sheaf of `Y` for the half-space model of the nonzero functional
`halfSpaceFunctionalOrZero n.toNat`, which is the model of the charts
(`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`). -/
theorem orientationSheaf_eq_halfSpaceModelWithCorners (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    h.orientationSheaf k =
      letI := h.chartedSpace
      SymplecticGeometry.orientationSheaf k Y
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) := by
  rw [orientationSheaf_def, halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]

open Classical in
/-- **The orientation sheaf along the boundary.** For a Hausdorff manifold with boundary `(Y, B)`
of dimension `n`, the isomorphism of sheaves on `B` from the inverse image of the orientation
sheaf `h.orientationSheaf k` along the inclusion `B → Y` to the orientation sheaf
`h.boundary.orientationSheaf k` of `B`, a manifold of dimension `n - 1` without boundary.

For `n ≥ 1`, where the functional `f = halfSpaceFunctionalOrZero n.toNat` is nonzero, the charts
`h.chartedSpace` read `Y` on the half-space of `f`, and the isomorphism is
`SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph` for the homeomorphism
`boundaryHomeomorph : ∂Y ≃ₜ B` from the manifold boundary `∂Y`, charted on `ker f`, and the
charts `h.boundary.chartedSpace` of `B`: the library's `orientationSheafBoundaryIso` for `∂Y`,
carried to `B` (`orientationSheafBoundaryIso_of_ne_zero`). For `n ≤ 0`, where `f = 0`, `B` is
empty, and it is the isomorphism between sheaves on the empty space. -/
noncomputable def orientationSheafBoundaryIso (h : IsManifoldBoundaryPair Y B n) :
    haveI := h.t2Space_boundary
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion h.subset))).obj (h.orientationSheaf k) ≅
      h.boundary.orientationSheaf k :=
  haveI := h.t2Space_boundary
  letI := h.chartedSpace
  letI := h.boundary.chartedSpace
  if hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 then
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion h.subset))).mapIso
        (eqToIso (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)) ≪≫
      orientationSheafBoundaryIsoOfHomeomorph k Y hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
        (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
        (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf)
        (fun y ↦ Subtype.ext (h.coe_boundaryHomeomorph_apply hf y)) ≪≫
      eqToIso (h.boundary.orientationSheaf_def k).symm
  else
    haveI : IsEmpty (TopCat.of B) :=
      Set.isEmpty_coe_sort.2
        (h.boundary_eq_empty_of_halfSpaceFunctionalOrZero_eq_zero (not_ne_iff.1 hf))
    ⟨0, 0, TopCat.Sheaf.hom_ext_of_isEmpty _ _, TopCat.Sheaf.hom_ext_of_isEmpty _ _⟩

/-- Where the functional `halfSpaceFunctionalOrZero n.toNat` is nonzero, that is for `n ≥ 1`,
`orientationSheafBoundaryIso` is `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph`
for `boundaryHomeomorph`, from the manifold boundary of `Y` to `B` with its charts
`h.boundary.chartedSpace`. -/
theorem orientationSheafBoundaryIso_of_ne_zero (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    h.orientationSheafBoundaryIso k =
      haveI := h.t2Space_boundary
      letI := h.chartedSpace
      letI := h.boundary.chartedSpace
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion h.subset))).mapIso
          (eqToIso (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)) ≪≫
        orientationSheafBoundaryIsoOfHomeomorph k Y hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf)
          (fun y ↦ Subtype.ext (h.coe_boundaryHomeomorph_apply hf y)) ≪≫
        eqToIso (h.boundary.orientationSheaf_def k).symm := by
  rw [orientationSheafBoundaryIso, dite_eq_left hf]

/-- **The stalk maps of `orientationSheafBoundaryIso`.** Let
`halfSpaceFunctionalOrZero n.toNat` be nonzero, that is `n ≥ 1`, and let `y` be a point of the
manifold boundary `∂Y` of `Y` for the charts `h.chartedSpace`, read as the point
`z = boundaryHomeomorph y` of `B`. Read on the source through the stalk of the inverse image
(`TopCat.Sheaf.stalkPullbackIso`), the map on stalks at `z` of `orientationSheafBoundaryIso` is the
passage from the stalk of `h.orientationSheaf k` at `z` to that at `y`, the same point of `Y`,
followed by the library's stalk isomorphism `SymplecticGeometry.orientationSheafStalkIso` at `y`
for the half-space model of `halfSpaceFunctionalOrZero n.toNat`, and the transport
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of the stalks of orientation sheaves along
`boundaryHomeomorph`. The orientation sheaves of `Y` and of `B` are read through
`orientationSheaf_eq_halfSpaceModelWithCorners` and `orientationSheaf_def`. This is
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom`
for `boundaryHomeomorph`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom
    (h : IsManifoldBoundaryPair Y B n) (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    (y : letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y) :
    haveI := h.t2Space_boundary
    letI := h.chartedSpace
    letI := h.boundary.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h.orientationSheaf k) (h.boundaryHomeomorph hf y)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (h.boundaryHomeomorph hf y)).map
        (h.orientationSheafBoundaryIso k).hom.hom =
      (h.orientationSheaf k).presheaf.stalkSpecializes (specializes_of_eq (Subtype.ext
          (h.coe_boundaryHomeomorph_apply hf y).symm)) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (y : Y)).map
          (eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom ≫
        (SymplecticGeometry.orientationSheafStalkIso k Y hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) y).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
          (h.boundaryHomeomorph hf) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (h.boundaryHomeomorph hf y)).map
          (eqToHom (h.boundary.orientationSheaf_def k).symm).hom := by
  rw [orientationSheafBoundaryIso_of_ne_zero k h hf]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  open _root_.TopCat.Sheaf _root_.TopCat.Presheaf in
  rw [← stalkPullbackIso_hom_naturality_assoc,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIsoOfHomeomorph_hom_assoc,
    ← stalkSpecializes_stalkFunctor_map_assoc]

end Boundary

section Homeomorph

/-! ### Transport along a homeomorphism

For a homeomorphism `φ : M ≃ₜ Y` from a Hausdorff space `M` charted with corners on a model `I`
whose vector space has dimension `n.toNat`, the orientation sheaf of `M` is carried by `φ` to
`h.orientationSheaf k`: this is `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the
charts `h.chartedSpace`, read through `orientationSheaf_def`. Between two manifolds with boundary
of the same dimension, both charted on `modelWithCornersHalfSpaceOrSelf n.toNat`, it is
`orientationSheafPushforwardIsoOfHomeomorph`, read through `orientationSheaf_def` at both ends. -/

variable {M : Type w} [TopologicalSpace M] [T2Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- **The transport of orientation sheaves along a homeomorphism onto a manifold with
boundary.** For a Hausdorff manifold with boundary `(Y, B)` of dimension `n`, a Hausdorff space
`M` charted with corners on a model `I` whose vector space has dimension `n.toNat`, and a
homeomorphism `φ : M ≃ₜ Y`, the pushforward along `φ` of the orientation sheaf of `M` is
isomorphic to `h.orientationSheaf k`. It is
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the charts
`h.chartedSpace` of `Y`, read in `h.orientationSheaf k` through `orientationSheaf_def`. -/
noncomputable def orientationSheafPushforwardIsoOfHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of Y) φ).hom).obj
        (SymplecticGeometry.orientationSheaf k M I) ≅
      h.orientationSheaf k :=
  letI := h.chartedSpace
  orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm φ ≪≫
    eqToIso (h.orientationSheaf_def k).symm

/-- `orientationSheafPushforwardIsoOfHomeomorph` is the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the charts `h.chartedSpace`, read in
`h.orientationSheaf k` through `orientationSheaf_def`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_def (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) :
    h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ =
      letI := h.chartedSpace
      orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm φ ≪≫
        eqToIso (h.orientationSheaf_def k).symm :=
  (rfl)

/-- The stalk isomorphism of `orientationSheafPushforwardIsoOfHomeomorph` at a point `x` of `M`:
from the stalk at `x` of the orientation sheaf of `M` to the stalk at `φ x` of
`h.orientationSheaf k`. It is `TopCat.Sheaf.stalkIsoOfHomeomorph` for
`orientationSheafPushforwardIsoOfHomeomorph`. -/
noncomputable def orientationSheafStalkIsoOfHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (x : M) :
    (SymplecticGeometry.orientationSheaf k M I).presheaf.stalk x ≅
      (h.orientationSheaf k).presheaf.stalk (φ x) :=
  TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of M) (Y := TopCat.of Y) φ
    (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ) x

/-- `orientationSheafStalkIsoOfHomeomorph` is `TopCat.Sheaf.stalkIsoOfHomeomorph` for
`orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem orientationSheafStalkIsoOfHomeomorph_def (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (x : M) :
    h.orientationSheafStalkIsoOfHomeomorph k I hE φ x =
      TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of M) (Y := TopCat.of Y) φ
        (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfHomeomorph` is the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of the transport along `φ`
for the charts `h.chartedSpace`, followed by the identification of the stalks at `φ x` that
`orientationSheaf_def` gives. -/
theorem orientationSheafStalkIsoOfHomeomorph_hom (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (x : M) :
    letI := h.chartedSpace
    (h.orientationSheafStalkIsoOfHomeomorph k I hE φ x).hom =
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm φ x).hom ≫
        eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) ↦
          G.presheaf.stalk (φ x)) (h.orientationSheaf_def k).symm) := by
  rw [orientationSheafStalkIsoOfHomeomorph_def, orientationSheafPushforwardIsoOfHomeomorph_def,
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  exact TopCat.Sheaf.stalkIsoOfHomeomorph_trans_eqToIso_hom (X := TopCat.of M) (Y := TopCat.of Y)
    φ _ _ x

/-- `orientationSheafStalkIsoOfHomeomorph` sends the germ at `x` of a section over the preimage
`φ⁻¹ V` of an open set `V` of `Y` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem germ_orientationSheafStalkIsoOfHomeomorph_hom (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (V : TopologicalSpace.Opens Y) (x : M)
    (hx : φ x ∈ V) :
    (SymplecticGeometry.orientationSheaf k M I).presheaf.germ
          ((TopologicalSpace.Opens.map
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of Y) φ).hom).obj V) x hx ≫
        (h.orientationSheafStalkIsoOfHomeomorph k I hE φ x).hom =
      (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ).hom.hom.app (Opposite.op V) ≫
        (h.orientationSheaf k).presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom (X := TopCat.of M) (Y := TopCat.of Y) φ _ V x
    hx

/-- `germ_orientationSheafStalkIsoOfHomeomorph_hom` composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem germ_orientationSheafStalkIsoOfHomeomorph_hom_assoc (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (V : TopologicalSpace.Opens Y) (x : M)
    (hx : φ x ∈ V)
    {Z : ModuleCat.{w} k} (ψ : (h.orientationSheaf k).presheaf.stalk (φ x) ⟶ Z) :
    (SymplecticGeometry.orientationSheaf k M I).presheaf.germ
          ((TopologicalSpace.Opens.map
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of Y) φ).hom).obj V) x hx ≫
        (h.orientationSheafStalkIsoOfHomeomorph k I hE φ x).hom ≫ ψ =
      (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ).hom.hom.app (Opposite.op V) ≫
        (h.orientationSheaf k).presheaf.germ V (φ x) hx ≫ ψ :=
  ((reassoc_of% germ_orientationSheafStalkIsoOfHomeomorph_hom k I h hE φ V x hx) ψ).trans
    (Category.assoc _ _ _)

variable {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']

/-- **The transport of orientation sheaves along a homeomorphism between manifolds with
boundary.** For Hausdorff manifolds with boundary `(Y', B')` and `(Y, B)` of the same
dimension `n` and a homeomorphism `φ : Y' ≃ₜ Y`, the pushforward along `φ` of
`h'.orientationSheaf k` is isomorphic to `h.orientationSheaf k`. Both are charted on the model
`modelWithCornersHalfSpaceOrSelf n.toNat`, so it is
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph` for the charts `h'.chartedSpace`
and `h.chartedSpace`, with both orientation sheaves read through `orientationSheaf_def`. -/
noncomputable def orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).obj
        (h'.orientationSheaf k) ≅
      h.orientationSheaf k :=
  letI := h'.chartedSpace
  letI := h.chartedSpace
  (TopCat.Sheaf.pushforward _ _).mapIso (eqToIso (h'.orientationSheaf_def k)) ≪≫
    SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph k
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      φ ≪≫
    eqToIso (h.orientationSheaf_def k).symm

/-- `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` is the transport
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph` for the charts `h'.chartedSpace`
and `h.chartedSpace`, with both orientation sheaves read through `orientationSheaf_def`. -/
theorem orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ =
      letI := h'.chartedSpace
      letI := h.chartedSpace
      (TopCat.Sheaf.pushforward _ _).mapIso (eqToIso (h'.orientationSheaf_def k)) ≪≫
        SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) φ ≪≫
        eqToIso (h.orientationSheaf_def k).symm :=
  (rfl)

/-- **The transport of orientation sheaves along a homeomorphism between manifolds with
boundary, by inverse image.** For Hausdorff manifolds with boundary `(Y', B')` and `(Y, B)` of
the same dimension `n` and a homeomorphism `φ : Y' ≃ₜ Y`, the inverse image along `φ` of
`h.orientationSheaf k` is isomorphic to `h'.orientationSheaf k`. Both are charted on the model
`modelWithCornersHalfSpaceOrSelf n.toNat`, so it is
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` for the charts `h'.chartedSpace` and
`h.chartedSpace`, with both orientation sheaves read through `orientationSheaf_def` and the
pullback along `(TopCat.isoOfHomeo φ).hom` read as the pullback along
`TopCat.ofHom φ.toContinuousMap` through `TopCat.isoOfHomeo_hom`. -/
noncomputable def orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).obj
        (h.orientationSheaf k) ≅
      h'.orientationSheaf k :=
  letI := h'.chartedSpace
  letI := h.chartedSpace
  (TopCat.Sheaf.pullback _
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).mapIso
      (eqToIso (h.orientationSheaf_def k)) ≪≫
    eqToIso (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
      (SymplecticGeometry.orientationSheaf k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)))
      (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ)) ≪≫
    SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq k
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      rfl φ ≪≫
    eqToIso (h'.orientationSheaf_def k).symm

/-- `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` is the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` for the charts `h'.chartedSpace` and
`h.chartedSpace`, with both orientation sheaves read through `orientationSheaf_def` and the two
spellings of the pullback along `φ` joined by `TopCat.isoOfHomeo_hom`. -/
theorem orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ =
      letI := h'.chartedSpace
      letI := h.chartedSpace
      (TopCat.Sheaf.pullback _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).mapIso
          (eqToIso (h.orientationSheaf_def k)) ≪≫
        eqToIso (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
          (SymplecticGeometry.orientationSheaf k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)))
          (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ)) ≪≫
        SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) rfl φ ≪≫
        eqToIso (h'.orientationSheaf_def k).symm :=
  (rfl)

/-- **The two transports between manifolds with boundary are adjoint transposes.** For Hausdorff
manifolds with boundary `(Y', B')` and `(Y, B)` of the same dimension `n` and a homeomorphism
`φ : Y' ≃ₜ Y`, the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` along
`(TopCat.isoOfHomeo φ).hom` sends the morphism `φ^* (h.orientationSheaf k) ⟶ h'.orientationSheaf k`
of `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` to the inverse
`h.orientationSheaf k ⟶ φ_* (h'.orientationSheaf k)` of
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. This is
`SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom` for the charts
`h'.chartedSpace` and `h.chartedSpace`. -/
theorem homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).homEquiv _ _
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom =
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).inv := by
  let := h'.chartedSpace
  let := h.chartedSpace
  have key := homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom k
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    rfl φ
  rw [
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph]
    at key
  rw [orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom,
    eqToIso.inv, Category.assoc]
  -- the identifications through `orientationSheaf_def` at both ends pass through the adjunction
  conv_lhs => rw [Adjunction.homEquiv_naturality_left, ← Category.assoc,
    Adjunction.homEquiv_naturality_right, key]

/-- The stalk isomorphism of `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
at a point `y` of `Y'`: from the stalk at `y` of `h'.orientationSheaf k` to the stalk at `φ y` of
`h.orientationSheaf k`. It is `TopCat.Sheaf.stalkIsoOfHomeomorph` for
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
noncomputable def orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    (h'.orientationSheaf k).presheaf.stalk y ≅ (h.orientationSheaf k).presheaf.stalk (φ y) :=
  TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of Y') (Y := TopCat.of Y) φ
    (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ) y

/-- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` is
`TopCat.Sheaf.stalkIsoOfHomeomorph` for
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
theorem orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y =
      TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of Y') (Y := TopCat.of Y) φ
        (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ) y :=
  (rfl)

/-- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` is the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph` of the transport along `φ` for the
charts `h'.chartedSpace` and `h.chartedSpace`, between the identifications of the stalks of the
two orientation sheaves that `orientationSheaf_def` gives. -/
theorem orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y).hom =
      eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y') ↦
          G.presheaf.stalk y) (h'.orientationSheaf_def k)) ≫
        (SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) φ y).hom ≫
        eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) ↦
          G.presheaf.stalk (φ y)) (h.orientationSheaf_def k).symm) := by
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph_def]
  exact (TopCat.Sheaf.stalkIsoOfHomeomorph_mapIso_eqToIso_trans_hom (X := TopCat.of Y')
    (Y := TopCat.of Y) φ _ _ y).trans
      (whisker_eq _ (TopCat.Sheaf.stalkIsoOfHomeomorph_trans_eqToIso_hom (X := TopCat.of Y')
        (Y := TopCat.of Y) φ _ _ y))

/-- **Two transports of the orientation sheaf along a homeomorphism agree.** For Hausdorff
manifolds with boundary `(Y', B')` and `(Y, B)` of the same dimension `n`, a homeomorphism
`φ : Y' ≃ₜ Y` and a point `y` of `Y'`, the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` along `φ`, for the charts
`h'.chartedSpace` and `h.chartedSpace`, after the identification `orientationSheaf_def` of the
stalk at `y` of `h'.orientationSheaf k`, is
`orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` followed by the identification
`orientationSheaf_def` of the stalk at `φ y` of `h.orientationSheaf k`. -/
@[reassoc]
theorem orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (h'.orientationSheaf_def k)).hom ≫
      (SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph k
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) rfl φ y).hom =
    (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φ y)).map
        (eqToHom (h.orientationSheaf_def k)).hom := by
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom,
    SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def,
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph,
    ← SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph_def]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` sends the germ at `y` of a
section over the preimage `φ⁻¹ V` of an open set `V` of `Y` to the germ at `φ y` of its image over
`V` under `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
theorem germ_orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (V : TopologicalSpace.Opens Y) (y : Y') (hy : φ y ∈ V) :
    (h'.orientationSheaf k).presheaf.germ
          ((TopologicalSpace.Opens.map
            (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).obj V) y hy ≫
        (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y).hom =
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom.hom.app
          (Opposite.op V) ≫
        (h.orientationSheaf k).presheaf.germ V (φ y) hy := by
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  exact TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ _ V y
    hy

/-- `germ_orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem germ_orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom_assoc
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (V : TopologicalSpace.Opens Y) (y : Y') (hy : φ y ∈ V)
    {Z : ModuleCat.{w} k} (ψ : (h.orientationSheaf k).presheaf.stalk (φ y) ⟶ Z) :
    (h'.orientationSheaf k).presheaf.germ
          ((TopologicalSpace.Opens.map
            (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).obj V) y hy ≫
        (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y).hom ≫ ψ =
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom.hom.app
          (Opposite.op V) ≫
        (h.orientationSheaf k).presheaf.germ V (φ y) hy ≫ ψ :=
  ((reassoc_of% germ_orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    k h h' φ V y hy) ψ).trans (Category.assoc _ _ _)

/-- The stalk map of `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` at a
point `q` of `Y` with `φ p = q`: the map from the stalk at `q` of the pushforward to its stalk at
`φ p`, then the comparison map `TopCat.Presheaf.stalkPushforward` to the stalk at `p` of
`h'.orientationSheaf k`, then `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` at
`p`, and last the identification of the stalks of `h.orientationSheaf k` at `φ p` and at `q`. -/
theorem stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (p : Y') (q : Y) (hq : φ p = q) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) q).map
        (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom.hom =
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).obj
          (h'.orientationSheaf k)).presheaf.stalkSpecializes (specializes_of_eq hq) ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom
          (h'.orientationSheaf k).presheaf p ≫
        (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ p).hom ≫
        eqToHom (congrArg (h.orientationSheaf k).presheaf.stalk hq) := by
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  exact TopCat.Sheaf.stalkFunctor_map_iso_hom_of_homeomorph (X := TopCat.of Y') (Y := TopCat.of Y)
    φ _ p q hq

/-- For a morphism of sheaves `S : G ⟶ h'.orientationSheaf k` on `Y'` and a point `y` of `Y'`, the
stalk map at `(TopCat.isoOfHomeo φ).hom y` of the pushforward of `S` along
`(TopCat.isoOfHomeo φ).hom` followed by
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` is the comparison map
`TopCat.Presheaf.stalkPushforward` from the stalk of the pushforward of `G` at that point to that
of `G` at `y`, followed by the stalk map of `S` at `y`, the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` at `y` and the identification of
the stalks of `h.orientationSheaf k` at `φ y` and at `(TopCat.isoOfHomeo φ).hom y`. -/
theorem stalkFunctor_map_comp_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y')} (S : G ⟶ h'.orientationSheaf k) (y : Y') :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of Y)
        ((TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom y)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map S ≫
          (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom).hom =
      G.presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom y ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map S.hom ≫
        (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y).hom ≫
        eqToHom (congrArg (h.orientationSheaf k).presheaf.stalk (by simp)) := by
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph
    (X := TopCat.of Y') (Y := TopCat.of Y) φ
    (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ) S y

end Homeomorph

section RestrictMap

/-! ### Restriction from a manifold of the same dimension

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model `I` whose vector space `E` has dimension `n.toNat`, with
`Y ⊆ N` and `Y ∖ B` open in `N`. Write `Y°` for the points of `Y` outside `B`, the manifold
interior of `h.chartedSpace`. The inclusion `Y° → N` is an open embedding, so a local
homeomorphism, and it maps `Y°` into the manifold interior of `N` (topological invariance of the
boundary): no hypothesis on the boundary of `N` is needed. -/

variable {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

omit [T2Space Y] in
/-- The charts on the manifold interior `Y°` of `h.chartedSpace`, the points of `Y` outside `B`,
modelled on `E`, whose real dimension is `n.toNat`: the charts of `Y°` on `ULift ℝⁿ`
that `h.chartedSpace` induces, followed by the continuous linear isomorphism
`ContinuousLinearEquiv.ofFinrankEq` from `ULift ℝⁿ` to `E` (`ChartedSpace.ofFinrankEq`). -/
@[instance_reducible]
noncomputable def interiorChartedSpace (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) :
    letI := h.chartedSpace
    ChartedSpace E ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
  letI := h.chartedSpace
  ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ (Module.finrank_ulift_euclideanSpace_fin_eq hE)

omit [T2Space Y] in
/-- The charts `h.interiorChartedSpace hE` on `Y°` are those of `h.chartedSpace`, carried to `E`
by `ChartedSpace.ofFinrankEq`. -/
theorem interiorChartedSpace_def (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) :
    h.interiorChartedSpace hE =
      letI := h.chartedSpace
      ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ (Module.finrank_ulift_euclideanSpace_fin_eq hE) :=
  (rfl)

omit [T2Space Y] [T2Space N] in
/-- For `Y ⊆ N`, the inclusion into `N` of the manifold interior of `Y` for the charts
`h.chartedSpace`, the set of points of `Y` outside `B`, is an open embedding when `Y ∖ B` is open
in `N`. -/
theorem isOpenEmbedding_inclusion_comp_subtypeVal (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) :
    letI := h.chartedSpace
    IsOpenEmbedding ((ContinuousMap.inclusion hYN).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y))) := by
  let := h.chartedSpace
  have hs (y : Y) : y ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y ↔ (y : X) ∉ B :=
    Set.ext_iff.1 h.interior_chartedSpace y
  refine ⟨(IsEmbedding.inclusion hYN).comp IsEmbedding.subtypeVal, ?_⟩
  convert hopen using 1
  ext z
  simp only [ContinuousMap.coe_comp, Set.mem_range, Function.comp_apply, Set.mem_preimage,
    Set.mem_sdiff]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y.property, (hs y).1 hy⟩
  · rintro ⟨hz, hzB⟩
    exact ⟨⟨⟨z, hz⟩, (hs _).2 hzB⟩, rfl⟩

/-- For `(Y, B)` of dimension `n` inside `N` as above, the restriction to the manifold interior
`Y°` of the inverse image along `Y → N` of the orientation sheaf of `N` is isomorphic to the sheaf
of the orientation K-sheaf `K ↦ Hₙ(Y°, Y° ∖ K; k)` of `Y°`, whose pushforward to `Y` is
`h.orientationSheaf k`. It is the comparison `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`
of the restriction to `Y°` with the inverse image along `Y° → N`, followed by
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for this open embedding, with `Y°` charted on
`E` through a linear isomorphism with the vector space of the model of `h.chartedSpace`. -/
noncomputable def orientationSheafRestrictInteriorIso (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    (⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩ :
        TopologicalSpace.Opens (TopCat.of Y)).sheafRestrict.obj
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
        (SymplecticGeometry.orientationSheaf k N I)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
          (TopCat.of ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
          (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))) :=
  letI := h.chartedSpace
  letI := h.interiorChartedSpace hE
  (TopologicalSpace.Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
      (g := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
      rfl).app _ ≪≫
    orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I
      (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) _
      (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph ≪≫
    eqToIso (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
      (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
      ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
        (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) ≪≫
    orientationSheafIsoOfBoundarylessManifold k
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))

/-- The isomorphism `orientationSheafRestrictInteriorIso` is the comparison of the restriction to
`Y°` with the inverse image along `Y° → N`, then `orientationSheafPullbackIsoOfIsLocalHomeomorph`
for `Y°` charted on `E` by `h.interiorChartedSpace hE`, then the independence of
the orientation sheaf of `Y°` of these charts, then
`orientationSheafIsoOfBoundarylessManifold`. -/
theorem orientationSheafRestrictInteriorIso_def (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat) :
    orientationSheafRestrictInteriorIso k I h hYN hopen hE =
      letI := h.chartedSpace
      letI := h.interiorChartedSpace hE
      (TopologicalSpace.Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (g := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
          rfl).app _ ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) _
          (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph ≪≫
        eqToIso (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
          (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
          ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
            (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) ≪≫
        orientationSheafIsoOfBoundarylessManifold k
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) :=
  (rfl)

/-- **The restriction map of orientation sheaves** from a Hausdorff space `N`, charted with
corners on a model `I` whose vector space has dimension `n.toNat`, to a Hausdorff manifold with
boundary `(Y, B)` of dimension `n` with `Y ⊆ N` and `Y ∖ B` open in `N`: a morphism from the
inverse image along the inclusion `Y → N` of the orientation sheaf of `N` to
`h.orientationSheaf k`. For the inclusion `ι` of the manifold interior `Y°`, the points of `Y`
outside `B`, it is the unit of the adjunction between restriction to `Y°` and `ι_*`, followed by
`ι_*` of `orientationSheafRestrictInteriorIso`, which lands in `h.orientationSheaf k` as
`orientationSheaf_def` writes it. -/
noncomputable def orientationSheafRestrictMap (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N)
    (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
        (SymplecticGeometry.orientationSheaf k N I) ⟶ h.orientationSheaf k :=
  letI := h.chartedSpace
  (((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional
      Y).sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).homEquiv _ _
    (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom ≫
  eqToHom ((SymplecticGeometry.orientationSheaf_def k Y _).symm.trans
    (h.orientationSheaf_def k).symm)

/-- The restriction map `orientationSheafRestrictMap` is the morphism that the adjunction between
restriction to `Y°` and the pushforward along `Y° → Y` attaches to
`orientationSheafRestrictInteriorIso`, read in `h.orientationSheaf k` through
`orientationSheaf_def`. -/
theorem orientationSheafRestrictMap_def (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N)
    (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat) :
    h.orientationSheafRestrictMap k I hYN hopen hE =
      letI := h.chartedSpace
      (((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional
          Y).sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).homEquiv _ _
        (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom ≫
      eqToHom ((SymplecticGeometry.orientationSheaf_def k Y _).symm.trans
        (h.orientationSheaf_def k).symm) :=
  (rfl)

/-- **The restriction map of orientation sheaves is an isomorphism on stalks away from the
boundary.** At each point `y` of `Y` outside `B`, `orientationSheafRestrictMap` induces an
isomorphism of stalks at `y`: there the unit of the adjunction between restriction to `Y°` and
the pushforward along `Y° → Y` is an isomorphism on stalks, since `Y°` is open. -/
theorem isIso_stalkFunctor_map_orientationSheafRestrictMap (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat)
    {y : Y} (hy : (y : X) ∉ B) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      (h.orientationSheafRestrictMap k I hYN hopen hE).hom) := by
  let := h.chartedSpace
  have hs := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y
  have hyY : y ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := by
    rw [h.interior_chartedSpace]
    exact hy
  have := hs.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app_of_mem
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
      (SymplecticGeometry.orientationSheaf k N I)) hyY
  rw [orientationSheafRestrictMap_def, Adjunction.homEquiv_unit,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp]
  infer_instance


omit [T2Space Y] [T2Space N] in
/-- For `Y ⊆ N` with `Y ∖ B` open in `N`, a point of the manifold interior `Y°` of
`h.chartedSpace` lies, as a point of `N`, in the manifold interior of `N`: the open embedding
`Y° → N` is a local homeomorphism, which maps manifold interior points to manifold interior points
(`IsLocalHomeomorph.mapsTo_modelWithCorners_interior`). -/
theorem inclusion_mem_interior (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N)
    (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    ContinuousMap.inclusion hYN y.val ∈ I.interior N := by
  let := h.chartedSpace
  let := h.interiorChartedSpace hE
  exact (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
    |>.mapsTo_modelWithCorners_interior 𝓘(ℝ, E) I rfl
      (Set.eq_univ_iff_forall.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))) y)

/-- The stalk map of `orientationSheafRestrictMap` at a point `y` of the manifold interior `Y°`,
read in `Hₙ(Y, Y ∖ {y}; k)` through `orientationSheafStalkIsoOfMemInterior`. Through
`TopologicalSpace.Opens.sheafRestrictStalkIso`, it is the stalk map at `y` of
`orientationSheafRestrictInteriorIso`, read in `Hₙ(Y°, Y° ∖ {y}; k)` through
`orientationKSheafStalkIso`, followed by the isomorphism of local homology induced by the open
embedding `Y° → Y`. -/
theorem stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkIsoOfMemInterior
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom =
      (TopologicalSpace.Opens.sheafRestrictStalkIso (X := TopCat.of Y)
        ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
            (SymplecticGeometry.orientationSheaf k N I)) y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).hom := by
  let := h.chartedSpace
  have hs := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y
  have hpush := stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom_assoc k
    Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) y
    (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom
    (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
      _).hom
  rw [orientationSheafRestrictMap_def, Adjunction.homEquiv_unit,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom] at hpush
  simp only [Category.assoc, eqToHom_trans_assoc]
  refine (whisker_eq _ ((whisker_eq _ ?_).trans hpush)).trans ?_
  · rw [orientationSheafStalkIsoOfMemInterior_hom, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
    -- `rfl`: Tau Ceti writes the inclusion `Y° → Y` as the structure `⟨Subtype.val, _⟩`, which is
    -- `ContinuousMap.subtypeVal` by unfolding, and the two `eqToHom`s have the same type
    rfl
  · refine Eq.trans ?_
      (hs.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom_assoc
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
          (SymplecticGeometry.orientationSheaf k N I)) y _)
    refine whisker_eq _ (Eq.trans ?_ (whisker_eq _ (Iso.hom_inv_id_assoc _ _)).symm)
    -- `rfl`: the two sides differ only in how the stalk of the restriction is written, as `.obj`
    -- of a sheaf of the slice site or as `.presheaf`
    rfl

/-- `stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkIsoOfMemInterior`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem
stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkIsoOfMemInterior_assoc
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {Z : ModuleCat.{w} k}
    (ψ : TauCeti.localHomology (ModuleCat.of k k) ({(y : Y)} : Set Y)
      (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))) ⟶ Z) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom ≫ ψ =
      (TopologicalSpace.Opens.sheafRestrictStalkIso (X := TopCat.of Y)
        ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
            (SymplecticGeometry.orientationSheaf k N I)) y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).hom ≫ ψ :=
  ((reassoc_of%
    stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkIsoOfMemInterior
      k I h hYN hopen hE y) ψ).trans (whisker_eq _ (Category.assoc _ _ _))

/-- **The restriction map of orientation sheaves on the stalk at an interior point, in local
homology.** Let `y` be a point of the manifold interior `Y°` of `(Y, B)`, the points of `Y` outside
`B`. Read the stalk at `y` of the inverse image of the orientation sheaf of `N` as its stalk at
`y`, in `Hₙ(N, N ∖ {y}; k)` with `n = dim E` (`TopCat.Sheaf.stalkPullbackIso`,
`orientationSheafStalkIsoOfMemInterior`), and the stalk at `y` of `h.orientationSheaf k` in
`Hₙ(Y, Y ∖ {y}; k)` (`orientationSheafStalkIsoOfMemInterior`), and both in `Hₙ(Y°, Y° ∖ {y}; k)`,
through the isomorphisms of local homology induced by the open embeddings `Y° → N` and `Y° → Y`,
with the change of degree from `dim (ULift ℝⁿ)` to `dim E`. Then the stalk map of
`orientationSheafRestrictMap` at `y` is the identity: on stalks at interior points, the
restriction map is the excision isomorphism `Hₙ(N, N ∖ {y}) ≅ Hₙ(Y, Y ∖ {y})`. -/
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).inv ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE)) =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph y
        (finrank ℝ E)).inv := by
  let := h.chartedSpace
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  have hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E :=
    Module.finrank_ulift_euclideanSpace_fin_eq hE
  -- `Y°` charted on `E`, as in `orientationSheafRestrictInteriorIso`
  let := h.interiorChartedSpace hE
  have hyE : y ∈ 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ y
  have hyU : y ∈ 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))).interior
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ y
  have hint : 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) =
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))).interior
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) := by
    simp only [ModelWithCorners.interior_eq_univ]
  -- the local homology isomorphism of `Y° → Y` cancels
  have hcancel : ∀ {Z : ModuleCat.{w} k} (g : Z ⟶ _),
      g ≫ (orientationKSheafStalkIso k _ y).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
          (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))))).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
          (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))))).inv ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) =
      g ≫ (orientationKSheafStalkIso k _ y).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) := by
    intros
    simp only [Iso.hom_inv_id_assoc]
  -- the last two steps of `orientationSheafRestrictInteriorIso`, on stalks: the stalk isomorphism
  -- of `Y°` charted on `E`
  have hchart : (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) hfr.symm hint)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafIsoOfBoundarylessManifold k
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) =
      (orientationSheafStalkIsoOfMemInterior k _ 𝓘(ℝ, E) ⟨y, hyE⟩).hom := by
    have := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k 𝓘(ℝ, E)
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr.symm hint y hyE hyU
    rw [orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso] at this
    rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
    -- `rfl`: `orientationSheafStalkLocalHomologyIso` is the stalk map of
    -- `orientationSheafIsoOfBoundarylessManifold` followed by `orientationKSheafStalkIso`
    calc _ = (eqToHom _ ≫ (orientationSheafStalkLocalHomologyIso k _
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) y).hom) ≫
          eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) := by
          rw [orientationSheafStalkLocalHomologyIso_def]
          rfl
      _ = _ := by rw [this]; simp
  have hpull :=
    TopologicalSpace.Opens.stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map
      (ContinuousMap.inclusion hYN)
      ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
      (SymplecticGeometry.orientationSheaf k N I) y
  have hcorners := (Iso.eq_comp_inv (TauCeti.localHomologyIsoOfIsLocalHomeomorph
    (ModuleCat.of k k) hf y (finrank ℝ E))).2 (((Category.assoc _ _ _).trans
      (whisker_eq _ (Category.assoc _ _ _))).trans
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k 𝓘(ℝ, E) I _ hf ⟨y, hyE⟩))
  -- the composites below are combined with `Eq.trans` and whiskering rather than `rw`: their
  -- objects are written in several ways that agree only by unfolding (`h.orientationSheaf k`, the
  -- open sets of `TopCat.of Y`, the points of `N`), so that `rw` sees ill-typed terms
  refine (whisker_eq _
    (stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkIsoOfMemInterior_assoc k
      I h hYN hopen hE y _)).trans ?_
  refine (whisker_eq _ (whisker_eq _ (hcancel _))).trans ?_
  refine Eq.trans ?_ hcorners
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ hchart))
  refine Eq.trans ?_ (eq_whisker hpull _)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  -- `rfl`: `orientationSheafRestrictInteriorIso` is this composite (`_def`), whose stalk map
  -- unfolds to the composite of the stalk maps
  rfl

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_assoc
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {Z : ModuleCat.{w} k}
    (ψ : TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _) (finrank ℝ E) ⟶ Z) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).inv ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE)) ≫ ψ =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph y
        (finrank ℝ E)).inv ≫ ψ :=
  ((reassoc_of% stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom
    k I h hYN hopen hE y) ψ).trans (Category.assoc _ _ _)

/-- **On the manifold interior, the restriction map of orientation sheaves is the comparison along
an open embedding.** Let `j : Y° → Y` be the inclusion of the manifold interior `Y°` of `(Y, B)`,
the points of `Y` outside `B`. Chart `Y°` on `ULift ℝⁿ` by the charts of `h.chartedSpace`, as the
interior of `Y` (`ModelWithCorners.instChartedSpaceInterior`), and, for the open embedding
`incl ∘ j : Y° → N`, on `E` by `h.interiorChartedSpace hE`. Then the inverse image along
`j` of `orientationSheafRestrictMap`, read in the library's orientation sheaf of `Y` through
`orientationSheaf_def`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along `j`, is the identification
`j^* incl^* ≅ (incl ∘ j)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along the open embedding `incl ∘ j : Y° → N` and
by the equality of the orientation sheaves of `Y°` for its two charted structures. -/
@[reassoc]
theorem pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) :
    letI := h.chartedSpace
    letI := h.interiorChartedSpace hE
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)))).map
        (h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y).isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (ContinuousMap.subtypeVal _))
        (g := TopCat.ofHom (ContinuousMap.inclusion hYN))
        (h := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
        rfl).hom.app
        (SymplecticGeometry.orientationSheaf k N I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
          (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) := by
  let := h.chartedSpace
  have hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E :=
    Module.finrank_ulift_euclideanSpace_fin_eq hE
  let := h.interiorChartedSpace hE
  have hj' := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  refine SymplecticGeometry.orientationSheaf_hom_ext k _
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) fun x ↦ ?_
  have hxE : x.val ∈ 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ x.val
  refine (cancel_epi
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal _)) _ x.val).hom).1 ?_
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
    (SymplecticGeometry.orientationSheaf k N I) _).hom).1 ?_
  refine (cancel_mono ((orientationSheafStalkIsoOfMemInterior k _ _ x).hom ≫
    eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x.val} : Set _)) hfr))).1 ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc]
  -- the comparison along `Y° → Y`, on stalks
  have hcj :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      (ContinuousMap.subtypeVal _) hj'.isLocalHomeomorph x
  rw [← Category.assoc, ← Category.assoc] at hcj
  replace hcj := (Iso.eq_comp_inv _).2 hcj
  simp only [Category.assoc] at hcj
  have hprev := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom k I h hYN
    hopen hE x.val
  rw [← TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _
    hj'.isLocalHomeomorph hj'] at hprev
  rw [reassoc_of% hcj]
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))))
    (hprev.trans ?_)
  -- the identification `j^* incl^* ≅ (incl ∘ j)^*`, on stalks
  have hcomp :=
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
      (TopCat.ofHom (ContinuousMap.subtypeVal _)) (TopCat.ofHom (ContinuousMap.inclusion hYN))
      (h := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _))) rfl
      (SymplecticGeometry.orientationSheaf k N I) x.val
  rw [eqToHom_refl, Category.id_comp] at hcomp
  rw [← reassoc_of% hcomp, ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id_app, ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
    Category.id_comp]
  -- the change of charts on `Y°`, on stalks
  have hch := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr.symm
    ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
      (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm) x.val hxE x.property
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, reassoc_of% hch, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  -- the comparison along `Y° → N`, on stalks
  have hcf :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior k
      𝓘(ℝ, E) I _ hf ⟨x.val, hxE⟩
  rw [← Category.assoc, ← Category.assoc] at hcf
  -- `exact`: `hcf` names the point of `N` as the image of `⟨x, hxE⟩` under
  -- `IsLocalHomeomorph.restrictModelWithCornersInterior`, the goal as `⟨inclusion hYN x, _⟩`;
  -- these agree by definition
  exact ((Iso.eq_comp_inv _).2 hcf).symm.trans (Category.assoc _ _ _)

end RestrictMap

section Homeomorph

/-! ### Naturality under homeomorphisms of pairs -/

variable {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']

/-- **`orientationSheafBoundaryIso` is natural under homeomorphisms of pairs.** Let `(Y', B')` and
`(Y, B)` be Hausdorff manifolds with boundary of the same dimension `n`, in spaces `X'` and `X`,
`φ : Y' ≃ₜ Y` a homeomorphism, and `ψ : B' ≃ₜ B` a homeomorphism that agrees with `φ` on `B'`,
read in `X`. At a point `z` of `B'`, read through the stalks of the inverse images along
`B' → Y'` and `B → Y` (`TopCat.Sheaf.stalkPullbackIso`): the stalk map at `z` of
`h'.orientationSheafBoundaryIso k`, followed by the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` of `ψ` on the boundaries, equals
the stalk isomorphism of `φ` at `z`, followed by the identification of the stalks at the equal
points `φ z` and `ψ z` of `Y` and the stalk map at `ψ z` of `h.orientationSheafBoundaryIso k`.

For `n ≥ 1` this is the naturality of `SymplecticGeometry.orientationSheafStalkIso` under
homeomorphisms (`orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom`),
which allows different charts on the two sides, together with that of the transports along
`boundaryHomeomorph`; for `n ≤ 0`, `B'` is empty. -/
@[reassoc]
theorem stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality
    (h' : IsManifoldBoundaryPair Y' B' n) (h : IsManifoldBoundaryPair Y B n) (φ : Y' ≃ₜ Y)
    (ψ : B' ≃ₜ B) (hψ : ∀ z, (ψ z : X) = φ (Set.inclusion h'.subset z)) (z : B') :
    haveI := h.t2Space_boundary
    haveI := h'.t2Space_boundary
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h'.subset))
        (h'.orientationSheaf k) z).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (h'.orientationSheafBoundaryIso k).hom.hom ≫
      (h.boundary.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h'.boundary ψ
        z).hom =
    (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ
        (TopCat.ofHom (ContinuousMap.inclusion h'.subset) z)).hom ≫
      eqToHom (congrArg (h.orientationSheaf k).presheaf.stalk
        (show φ (TopCat.ofHom (ContinuousMap.inclusion h'.subset) z) =
          TopCat.ofHom (ContinuousMap.inclusion h.subset) (ψ z) from
          Subtype.ext (hψ z).symm)) ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h.orientationSheaf k) (ψ z)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (ψ z)).map
        (h.orientationSheafBoundaryIso k).hom.hom := by
  have := h.t2Space_boundary
  have := h'.t2Space_boundary
  by_cases hf : halfSpaceFunctionalOrZero.{w} n.toNat = 0
  · have hB' := h'.boundary_eq_empty_of_halfSpaceFunctionalOrZero_eq_zero hf
    obtain ⟨_, hz⟩ := z
    rw [hB'] at hz
    exact absurd hz (Set.notMem_empty _)
  let := h.chartedSpace
  let := h'.chartedSpace
  let := h.boundary.chartedSpace
  let := h'.boundary.chartedSpace
  obtain ⟨y, rfl⟩ := (h'.boundaryHomeomorph hf).surjective z
  have hpt := boundaryHomeomorph_restrictModelWithCornersBoundary_apply h' h hf φ ψ hψ
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_assoc k h' hf y]
  refine (cancel_mono
    (eqToHom (congrArg (h.boundary.orientationSheaf k).presheaf.stalk (hpt y).symm))).1 ?_
  have hnat := eqToHom_naturality (fun w : B ↦
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h.orientationSheaf k) w).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) w).map
        (h.orientationSheafBoundaryIso k).hom.hom) (hpt y).symm
  simp only [Category.assoc] at hnat
  -- `conv_rhs`: the left side is well typed only up to unfolding `ConcreteCategory.hom` of
  -- `TopCat.ofHom`, so a `rw` on the whole goal does not find the pattern
  conv_rhs => rw [Category.assoc, Category.assoc, Category.assoc, hnat]
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom k h hf
    (φ.restrictModelWithCornersBoundary
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl y)]
  have spec {Z : TopCat.{w}} (F : Z.Presheaf (ModuleCat.{w} k)) {a b : Z} (hab : a ⤳ b)
      (e : b = a) : F.stalkSpecializes hab = eqToHom (congrArg F.stalk e) :=
    (TopCat.Presheaf.eqToHom_congrArg_stalk F e).symm
  have hy' : TopCat.ofHom (ContinuousMap.inclusion h'.subset) (h'.boundaryHomeomorph hf y) =
      (y : Y') :=
    Subtype.ext (h'.coe_boundaryHomeomorph_apply hf y)
  have hey : TopCat.ofHom (ContinuousMap.inclusion h.subset) (h.boundaryHomeomorph hf
      (φ.restrictModelWithCornersBoundary
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl y)) =
      ((φ.restrictModelWithCornersBoundary
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl y : _) : Y) :=
    Subtype.ext (h.coe_boundaryHomeomorph_apply hf _)
  rw [spec _ _ hy', spec _ _ hey]
  simp only [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  -- on `B'`: the square of `∂Y' → B'`, the restriction of `φ`, `ψ`, and `∂Y → B`; on `Y'`: the
  -- naturality of `orientationSheafStalkIso` under `φ`
  rw [reassoc_of% (
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom
      k _ _ _ _ _ _ _ hpt y (by simp [ModelWithCorners.interior_eq_univ])),
    orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom_assoc]
  -- the transports along `φ` for the two equal models, at two equal points of `Y'`
  have key : ∀ (I' : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (HalfSpaceOrSelf.{w} n.toNat)) (_ : modelWithCornersHalfSpaceOrSelf.{w} n.toNat = I')
      (p q : Y') (_ : p = q) {A : ModuleCat.{w} k}
      (e₁ : A = (SymplecticGeometry.orientationSheaf k Y' I').presheaf.stalk q)
      (e₂ : A = (SymplecticGeometry.orientationSheaf k Y'
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)).presheaf.stalk p)
      (e₃ : (SymplecticGeometry.orientationSheaf k Y
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)).presheaf.stalk (φ p) =
          (SymplecticGeometry.orientationSheaf k Y I').presheaf.stalk (φ q))
      {C : ModuleCat.{w} k}
      (g : (SymplecticGeometry.orientationSheaf k Y I').presheaf.stalk (φ q) ⟶ C),
      eqToHom e₁ ≫ (SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph k I' I' φ q).hom ≫ g =
        eqToHom e₂ ≫ (SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) φ p).hom ≫ eqToHom e₃ ≫ g := by
    rintro _ rfl p _ rfl A rfl e₂ e₃ C g
    simp
  -- term steps: the composite of the transport along `φ` and `orientationSheafStalkIso` that the
  -- rewrite above produced is well typed only up to unfolding `restrictModelWithCornersBoundary`,
  -- so `rw` and `simp` cannot rewrite around it
  refine (key _ (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm _ _ hy' _ rfl
    ((congrArg (h.orientationSheaf k).presheaf.stalk (congrArg φ hy')).trans
      (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) ↦ F.presheaf.stalk (φ y))
        (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf))) _).trans ?_
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (by simp only [eqToHom_trans])))))

end Homeomorph

section Equivariant

/-! ### Equivariance of the transport between manifolds with boundary -/

variable {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']

/-- **The transport between manifolds with boundary is equivariant.** Let `(Y', B')` and `(Y, B)`
be Hausdorff manifolds with boundary of the same dimension `n`, let a monoid `G` act on `Y'`
through `σ` and on `Y` through `ρ`, and let `φ : Y' ≃ₜ Y` be a homeomorphism that intertwines the
two actions. The transport `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
of `φ`, read in the orientation sheaves for the charts `h'.chartedSpace` and `h.chartedSpace`
through `orientationSheaf_def`, is a morphism of equivariant sheaves: from the pushforward along
`φ` of the equivariant structure of the orientation sheaf of `Y'` for `σ` to that of `Y` for `ρ`.
This is `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom` for those
charts. -/
theorem isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) {G : Type*}
    [Monoid G] (σ : G →* (Y' ≃ₜ Y')) (ρ : G →* (Y ≃ₜ Y)) (φ : Y' ≃ₜ Y)
    (hφ : ∀ g x, φ (σ g x) = ρ g (φ x)) :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        σ).pushforward (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom hφ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ)
      ((TopCat.Sheaf.pushforward _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map
          (eqToHom (h'.orientationSheaf_def k).symm) ≫
        (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom ≫
        eqToHom (h.orientationSheaf_def k)) := by
  rw [orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id,
    Category.id_comp]
  let := h'.chartedSpace
  let := h.chartedSpace
  exact isHom_orientationSheafPushforwardIsoOfHomeomorph_hom k _ _ _ _ _ hφ

/-- **The inverse-image transport between manifolds with boundary is equivariant.** Let
`(Y', B')` and `(Y, B)` be Hausdorff manifolds with boundary of the same dimension `n`, let a
group `G` act on `Y'` through `σ` and on `Y` through `ρ`, and let `φ : Y' ≃ₜ Y` be a
homeomorphism that intertwines the two actions. The isomorphism
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` of `φ`, read in the orientation
sheaves for the charts `h.chartedSpace` and `h'.chartedSpace` through `orientationSheaf_def`, is a
morphism of equivariant sheaves: from the pullback along `φ` of the equivariant structure of the
orientation sheaf of `Y` for `ρ` to that of `Y'` for `σ`. This is
`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom` for those charts. -/
theorem isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) {G : Type*}
    [Group G] (σ : G →* (Y' ≃ₜ Y')) (ρ : G →* (Y ≃ₜ Y)) (φ : Y' ≃ₜ Y)
    (hφ : ∀ g x, φ (σ g x) = ρ g (φ x)) :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        ρ).pullback (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom hφ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) σ)
      ((TopCat.Sheaf.pullback _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map
          (eqToHom (h.orientationSheaf_def k).symm) ≫
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom ≫
        eqToHom (h'.orientationSheaf_def k)) := by
  rw [orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
  let := h'.chartedSpace
  let := h.chartedSpace
  have key := isHom_orientationSheafPullbackIsoOfFinrankEq_hom k
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    rfl σ ρ (MonoidHom.id G) φ hφ
  rw [EquivariantStructure.comap_id] at key
  exact (EquivariantStructure.isHom_eqToHom_pullback_of_eq _
    (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ) hφ hφ).comp key

/-! ### The equivariant structure of the orientation sheaf of a manifold with boundary -/

variable (h : IsManifoldBoundaryPair Y B n) {G : Type*} [Monoid G] (ρ : G →* (Y ≃ₜ Y))

/-- The **equivariant structure of the orientation sheaf** of `(Y, B)` for an action `ρ` of a
monoid on `Y`: `SymplecticGeometry.orientationSheafEquivariantStructure` for the charts
`h.chartedSpace`, as a structure on the sheaf `h.orientationSheaf k` itself. -/
noncomputable def orientationSheafEquivariantStructure :
    EquivariantStructure (Y := TopCat.of Y) ρ (h.orientationSheaf k) :=
  letI := h.chartedSpace
  SymplecticGeometry.orientationSheafEquivariantStructure k
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ

/-- The structure for the charts `h.chartedSpace`, transported along `orientationSheaf_def`. -/
theorem orientationSheafEquivariantStructure_def :
    h.orientationSheafEquivariantStructure k ρ =
      letI := h.chartedSpace
      (h.orientationSheaf_def k) ▸ SymplecticGeometry.orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ :=
  (rfl)

/-- The isomorphism of `g` is the pair-to-pair transport of `ρ g`. -/
theorem orientationSheafEquivariantStructure_iso (g : G) :
    (h.orientationSheafEquivariantStructure k ρ).iso g = (TopCat.Sheaf.forget _ _).mapIso
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h (ρ g)) := by
  rw [orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    orientationSheafEquivariantStructure,
    SymplecticGeometry.orientationSheafEquivariantStructure_iso]
  -- `orientationSheaf_def` holds by `rfl` in this file, so its `eqToIso`s are identities
  erw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]
  rfl

/-- The identification `orientationSheaf_def` is equivariant, from
`h.orientationSheafEquivariantStructure k ρ` to the structure for the charts `h.chartedSpace`. -/
theorem isHom_eqToHom_orientationSheaf_def :
    letI := h.chartedSpace
    EquivariantStructure.IsHom (h.orientationSheafEquivariantStructure k ρ)
      (SymplecticGeometry.orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ)
      (eqToHom (h.orientationSheaf_def k)) :=
  -- `orientationSheaf_def` holds by `rfl` in this file, so its `eqToHom` is the identity
  EquivariantStructure.IsHom.id _

/-- The inverse of the identification `orientationSheaf_def` is equivariant, from the structure
for the charts `h.chartedSpace` to `h.orientationSheafEquivariantStructure k ρ`. -/
theorem isHom_eqToHom_orientationSheaf_def_symm :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      (SymplecticGeometry.orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ)
      (h.orientationSheafEquivariantStructure k ρ)
      (eqToHom (h.orientationSheaf_def k).symm) :=
  EquivariantStructure.IsHom.id _

/-- A morphism `φ` into `h.orientationSheaf k` is equivariant for
`h.orientationSheafEquivariantStructure k ρ` if and only if `φ ≫ eqToHom (orientationSheaf_def)`
is equivariant for the structure for the charts `h.chartedSpace`. -/
theorem isHom_comp_eqToHom_orientationSheaf_def_iff
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y)} {e : EquivariantStructure ρ F}
    {φ : F ⟶ h.orientationSheaf k} :
    letI := h.chartedSpace
    EquivariantStructure.IsHom e
        (SymplecticGeometry.orientationSheafEquivariantStructure k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ)
        (φ ≫ eqToHom (h.orientationSheaf_def k)) ↔
      EquivariantStructure.IsHom e (h.orientationSheafEquivariantStructure k ρ) φ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ.comp (h.isHom_eqToHom_orientationSheaf_def k ρ)⟩
  simpa using hφ.comp (h.isHom_eqToHom_orientationSheaf_def_symm k ρ)

/-- A morphism `φ` out of `h.orientationSheaf k` is equivariant for
`h.orientationSheafEquivariantStructure k ρ` if and only if the composite
`eqToHom (orientationSheaf_def).symm ≫ φ` is equivariant for the structure for `h.chartedSpace`. -/
theorem isHom_eqToHom_orientationSheaf_def_symm_comp_iff
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y)} {e : EquivariantStructure ρ F}
    {φ : h.orientationSheaf k ⟶ F} :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
        (SymplecticGeometry.orientationSheafEquivariantStructure k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ) e
        (eqToHom (h.orientationSheaf_def k).symm ≫ φ) ↔
      EquivariantStructure.IsHom (h.orientationSheafEquivariantStructure k ρ) e φ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ (h.isHom_eqToHom_orientationSheaf_def_symm k ρ).comp hφ⟩
  simpa using (h.isHom_eqToHom_orientationSheaf_def k ρ).comp hφ

end Equivariant

end TauCeti.IsManifoldBoundaryPair

end
