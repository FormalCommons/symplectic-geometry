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
  stalk isomorphisms of the library's transports.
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
  refine SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ I ?_
    (h.interior_chartedSpace.trans hI.symm)
  rw [hE, finrank_ulift, finrank_euclideanSpace_fin]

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
      Set.isEmpty_coe_sort.2 (h.boundary_eq_empty_of_nonpos
        (by have := halfSpaceFunctionalOrZero_ne_zero_iff.not.1 hf; omega))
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
      (by rw [hE, finrank_ulift, finrank_euclideanSpace_fin]) φ ≪≫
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
          (by rw [hE, finrank_ulift, finrank_euclideanSpace_fin]) φ ≪≫
        eqToIso (h.orientationSheaf_def k).symm :=
  (rfl)

/-- The stalk isomorphism of `orientationSheafPushforwardIsoOfHomeomorph` at a point `x` of `M`:
from the stalk at `x` of the orientation sheaf of `M` to the stalk at `φ x` of
`h.orientationSheaf k`. It is `TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfHomeomorph`. -/
noncomputable def orientationSheafStalkIsoOfHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (x : M) :
    (SymplecticGeometry.orientationSheaf k M I).presheaf.stalk x ≅
      (h.orientationSheaf k).presheaf.stalk (φ x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ)) x

/-- `orientationSheafStalkIsoOfHomeomorph` is `TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem orientationSheafStalkIsoOfHomeomorph_def (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) (φ : M ≃ₜ Y) (x : M) :
    h.orientationSheafStalkIsoOfHomeomorph k I hE φ x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (h.orientationSheafPushforwardIsoOfHomeomorph k I hE φ)) x :=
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
          (by rw [hE, finrank_ulift, finrank_euclideanSpace_fin]) φ x).hom ≫
        eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) ↦
          G.presheaf.stalk (φ x)) (h.orientationSheaf_def k).symm) := by
  rw [orientationSheafStalkIsoOfHomeomorph_def, orientationSheafPushforwardIsoOfHomeomorph_def,
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the stalk isomorphisms take `IsInducing` of `(TopCat.isoOfHomeo φ).hom`, which is
  -- that of `φ` only by unfolding, so `rw` does not find the pattern
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_trans_eqToIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of Y) φ).hom) φ.isInducing _ _ x

/-- `orientationSheafStalkIsoOfHomeomorph` sends the germ at `x` of a section over the preimage
`φ⁻¹ V` of an open set `V` of `Y` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfHomeomorph`. -/
@[reassoc]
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
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of Y) φ).hom) _ _ V x hx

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

/-- The stalk isomorphism of `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
at a point `y` of `Y'`: from the stalk at `y` of `h'.orientationSheaf k` to the stalk at `φ y` of
`h.orientationSheaf k`. It is `TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
noncomputable def orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    (h'.orientationSheaf k).presheaf.stalk y ≅ (h.orientationSheaf k).presheaf.stalk (φ y) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ)) y

/-- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
theorem orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y)
    (y : Y') :
    h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ y =
      TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ)) y :=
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
  let f := (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom
  -- `exact`: the stalk isomorphisms take `IsInducing` of `(TopCat.isoOfHomeo φ).hom`, which is
  -- that of `φ` only by unfolding, so `rw` does not find the pattern
  exact (TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom (f := f)
    φ.isInducing _ _ y).trans
      (whisker_eq _ (TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_trans_eqToIso_hom (f := f)
        φ.isInducing _ _ y))

/-- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` sends the germ at `y` of a
section over the preimage `φ⁻¹ V` of an open set `V` of `Y` to the germ at `φ y` of its image over
`V` under `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`. -/
@[reassoc]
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
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom) _ _ V y hy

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
  haveI hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E := by
    rw [hE, finrank_ulift, finrank_euclideanSpace_fin]
  letI : ChartedSpace E ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ hfr
  (TopologicalSpace.Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
      (g := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
      rfl).app _ ≪≫
    orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I
      (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) _
      (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph ≪≫
    eqToIso (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) hfr.symm
      ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
        (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) ≪≫
    orientationSheafIso k ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)

/-- The isomorphism `orientationSheafRestrictInteriorIso` is the comparison of the restriction to
`Y°` with the inverse image along `Y° → N`, then `orientationSheafPullbackIsoOfIsLocalHomeomorph`
for `Y°` charted on `E` through `ChartedSpace.ofFinrankEq`, then the independence of
the orientation sheaf of `Y°` of these charts, then `orientationSheafIso`. -/
theorem orientationSheafRestrictInteriorIso_def (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N)) (hE : finrank ℝ E = n.toNat) :
    orientationSheafRestrictInteriorIso k I h hYN hopen hE =
      letI := h.chartedSpace
      haveI hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E := by
        rw [hE, finrank_ulift, finrank_euclideanSpace_fin]
      letI : ChartedSpace E ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
        ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ hfr
      (TopologicalSpace.Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (g := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
          rfl).app _ ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) _
          (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph ≪≫
        eqToIso (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) hfr.symm
          ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
            (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) ≪≫
        orientationSheafIso k ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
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

end RestrictMap

end TauCeti.IsManifoldBoundaryPair

end
