/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.Geometry.Manifold.Instances.ManifoldBoundaryPair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.Topology.Sheaves.BaseChange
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
* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso k h`: the isomorphism from the
  inverse image of `h.orientationSheaf k` along the inclusion `B → Y` to the orientation sheaf
  `h.boundary.orientationSheaf k` of `B`. For `n ≥ 1`, where the functional
  `f = halfSpaceFunctionalOrZero n.toNat` is nonzero and the charts read `Y` on the half-space
  of `f`, it is the library's `SymplecticGeometry.orientationSheafBoundaryIso` (Pardon,
  Definition A.6.2) for the manifold boundary `∂Y` of these charts, charted on `ker f`, moved to
  `B` along the homeomorphism `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph : ∂Y ≃ₜ B` and
  to the charts `h.boundary.chartedSpace` by
  `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`
  (`orientationSheafBoundaryIso_of_ne_zero`); for `n ≤ 0`, `B` is empty. Its stalk maps at the
  points of `B` are those of `SymplecticGeometry.orientationSheafStalkIso`, followed by
  `SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Module SymplecticGeometry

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

section Boundary

/-! ### The orientation sheaf along the boundary -/

omit [T2Space Y] in
/-- The inverse of `boundaryHomeomorph`, followed by the inclusion of the manifold boundary of
`Y` into `Y`, is the inclusion `B → Y`. -/
theorem boundaryHomeomorph_inv_comp_subtypeVal (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    letI := h.chartedSpace
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) (h.boundaryHomeomorph hf)).inv ≫
        TopCat.ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)) =
      TopCat.ofHom (ContinuousMap.inclusion h.subset) := by
  let := h.chartedSpace
  ext b
  simp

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
`h.chartedSpace` read `Y` on the half-space of `f`, and the isomorphism is the library's
`SymplecticGeometry.orientationSheafBoundaryIso` for the manifold boundary `∂Y`, charted on
`ker f`, carried to `B` along `boundaryHomeomorph : ∂Y ≃ₜ B`: through the factorization of the
inclusion `B → Y` by this homeomorphism (`TopCat.Sheaf.pullbackCompIsoOfEq`), the identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the inverse image along a homeomorphism with the
pushforward along its inverse, and the transport of orientation sheaves
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` (`orientationSheafBoundaryIso_of_ne_zero`).
For `n ≤ 0`, where `f = 0`, `B` is empty, and it is the isomorphism between sheaves on the empty
space. -/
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
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (h.boundaryHomeomorph_inv_comp_subtypeVal hf)).app _).symm ≪≫
      (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
          (h.boundaryHomeomorph hf))).app _ ≪≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
          (h.boundaryHomeomorph hf)).hom).mapIso
        (SymplecticGeometry.orientationSheafBoundaryIso k Y hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)) ≪≫
      orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _
        (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
        (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
        (h.boundaryHomeomorph hf) ≪≫
      eqToIso (h.boundary.orientationSheaf_def k).symm
  else
    haveI : IsEmpty (TopCat.of B) :=
      Set.isEmpty_coe_sort.2 (h.boundary_eq_empty_of_nonpos
        (by have := halfSpaceFunctionalOrZero_ne_zero_iff.not.1 hf; omega))
    ⟨0, 0, TopCat.Sheaf.hom_ext_of_isEmpty _ _, TopCat.Sheaf.hom_ext_of_isEmpty _ _⟩

/-- Where the functional `halfSpaceFunctionalOrZero n.toNat` is nonzero, that is for `n ≥ 1`,
`orientationSheafBoundaryIso` is the library's
`SymplecticGeometry.orientationSheafBoundaryIso` for the manifold boundary of `Y`, read for the
inclusion `B → Y` through `boundaryHomeomorph` and carried to the charts `h.boundary.chartedSpace`
of `B` by `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
theorem orientationSheafBoundaryIso_of_ne_zero (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    h.orientationSheafBoundaryIso k =
      haveI := h.t2Space_boundary
      letI := h.chartedSpace
      letI := h.boundary.chartedSpace
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion h.subset))).mapIso
          (eqToIso (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)) ≪≫
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (h.boundaryHomeomorph_inv_comp_subtypeVal hf)).app _).symm ≪≫
        (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
            (h.boundaryHomeomorph hf))).app _ ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
            (h.boundaryHomeomorph hf)).hom).mapIso
          (SymplecticGeometry.orientationSheafBoundaryIso k Y hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)) ≪≫
        orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
          (h.boundaryHomeomorph hf) ≪≫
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
`orientationSheaf_eq_halfSpaceModelWithCorners` and `orientationSheaf_def`. -/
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
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  have := h.t2Space_boundary
  let := h.chartedSpace
  let := h.boundary.chartedSpace
  -- the transport of `SymplecticGeometry.orientationSheafBoundaryIso` along
  -- `boundaryHomeomorph`, on stalks
  have htr :=
  stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    k _ (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
    (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf)
    (SymplecticGeometry.orientationSheafBoundaryIso k Y hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom
    (h.boundaryHomeomorph hf y)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at htr
  open _root_.TopCat.Sheaf in
  rw [← stalkPullbackIso_hom_naturality_assoc,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    reassoc_of% htr,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_hom_assoc]
  -- what is left is the passage between the stalks at points of `Y` and of `∂Y` that are equal
  have hpt (p : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)
      (hp : p = y) (a : Y) (pa : a = p) (r : (y : Y) ⤳ a)
      (e : h.boundaryHomeomorph hf p = h.boundaryHomeomorph hf y) :
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) a).map
          (eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom ≫
        eqToHom (congrArg (SymplecticGeometry.orientationSheaf k Y
          ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)).presheaf.stalk pa) ≫
        (SymplecticGeometry.orientationSheafStalkIso k Y hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) p).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf) p).hom ≫
        eqToHom (congrArg (SymplecticGeometry.orientationSheaf k B
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)).presheaf.stalk e) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (h.boundaryHomeomorph hf y)).map
          (eqToHom (h.boundary.orientationSheaf_def k).symm).hom =
      (h.orientationSheaf k).presheaf.stalkSpecializes r ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (y : Y)).map
          (eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom ≫
        (SymplecticGeometry.orientationSheafStalkIso k Y hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) y).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (h.boundaryHomeomorph hf y)).map
          (eqToHom (h.boundary.orientationSheaf_def k).symm).hom := by
    subst hp pa
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
      TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  -- `exact`: the goal has the stalks at the images of the points under
  -- `TopCat.ofHom (ContinuousMap.inclusion _)`, `TopCat.ofHom (ContinuousMap.subtypeVal _)` and
  -- `(TopCat.isoOfHomeo _).inv`, which are the points of `hpt` only by unfolding
  exact hpt _ (by simp) _ (Subtype.ext (by simp)) _ (by simp)
end Boundary

end TauCeti.IsManifoldBoundaryPair

end
