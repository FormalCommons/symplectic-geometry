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

/-- For `n ≥ 1`, the functional `halfSpaceFunctionalOrZero n.toNat` of the model of the charts
`h.chartedSpace` is nonzero. -/
theorem halfSpaceFunctionalOrZero_toNat_ne_zero (hn : 1 ≤ n) :
    halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 :=
  halfSpaceFunctionalOrZero_ne_zero_iff.2 (by omega)

omit [T2Space Y] in
/-- For the charts `h.chartedSpace`, the manifold boundary of `Y` for the half-space model of the
nonzero functional `f = halfSpaceFunctionalOrZero n.toNat` is the set of points of `Y` that lie in
`B`, the range of the inclusion `B → Y`. -/
theorem boundary_halfSpaceModelWithCorners (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    letI := h.chartedSpace
    ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y =
      Set.range (Set.inclusion h.subset) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, h.boundary_chartedSpace,
    Set.range_inclusion]

omit [T2Space Y] in
/-- The homeomorphism from the manifold boundary of `Y`, for the charts `h.chartedSpace` and the
half-space model of the nonzero functional `halfSpaceFunctionalOrZero n.toNat`, onto `B`, sending
a point to itself. -/
noncomputable def boundaryHomeomorph (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    letI := h.chartedSpace
    ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ≃ₜ B :=
  letI := h.chartedSpace
  (Homeomorph.setCongr (h.boundary_halfSpaceModelWithCorners hf)).trans
    (Topology.IsEmbedding.inclusion h.subset).toHomeomorph.symm

omit [T2Space Y] in
/-- The homeomorphism `boundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_boundaryHomeomorph_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    (y : letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y) :
    (h.boundaryHomeomorph hf y : X) = ((y : Y) : X) := by
  let := h.chartedSpace
  obtain ⟨b, hb⟩ := (h.boundary_halfSpaceModelWithCorners hf).le y.property
  have : h.boundaryHomeomorph hf y = b := by
    rw [boundaryHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
    exact Subtype.ext hb.symm
  rw [this]
  exact congrArg Subtype.val hb

omit [T2Space Y] in
/-- The inverse of `boundaryHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_boundaryHomeomorph_symm_apply (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) (b : B) :
    (((h.boundaryHomeomorph hf).symm b : Y) : X) = b := by
  conv_rhs => rw [← (h.boundaryHomeomorph hf).apply_symm_apply b]
  rw [coe_boundaryHomeomorph_apply]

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

/-- The hyperplane `ker f` of the functional `f = halfSpaceFunctionalOrZero n.toNat` and the
model vector space of the charts `h.boundary.chartedSpace` of `B` have the same dimension,
`n - 1`. -/
theorem finrank_ker_halfSpaceFunctionalOrZero_toNat (n : ℤ) :
    finrank ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
        ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ)) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (n - 1).toNat))) := by
  rw [finrank_ker_halfSpaceFunctionalOrZero, finrank_ulift, finrank_euclideanSpace_fin]
  omega

/-- The boundary of a Hausdorff manifold with boundary is Hausdorff. -/
theorem t2Space_boundary (h : IsManifoldBoundaryPair Y B n) : T2Space B :=
  (Topology.IsEmbedding.inclusion h.subset).t2Space

/-- **The orientation sheaf along the boundary.** For a Hausdorff manifold with boundary `(Y, B)`
of dimension `n`, the isomorphism of sheaves on `B` from the inverse image of the orientation
sheaf `h.orientationSheaf k` along the inclusion `B → Y` to the orientation sheaf
`h.boundary.orientationSheaf k` of `B`, a manifold of dimension `n - 1` without boundary.

For `n ≥ 1` the charts `h.chartedSpace` read `Y` on the half-space of the nonzero functional
`f = halfSpaceFunctionalOrZero n.toNat`, and the isomorphism is the library's
`SymplecticGeometry.orientationSheafBoundaryIso` for the manifold boundary `∂Y`, charted on
`ker f`, carried to `B` along `boundaryHomeomorph : ∂Y ≃ₜ B`: through the factorization of the
inclusion `B → Y` by this homeomorphism (`TopCat.Sheaf.pullbackCompIsoOfEq`), the identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the inverse image along a homeomorphism with the
pushforward along its inverse, and the transport of orientation sheaves
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` (`orientationSheafBoundaryIso_of_one_le`).
For `n ≤ 0`, `B` is empty, and it is the isomorphism between sheaves on the empty space. -/
noncomputable def orientationSheafBoundaryIso (h : IsManifoldBoundaryPair Y B n) :
    haveI := h.t2Space_boundary
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion h.subset))).obj (h.orientationSheaf k) ≅
      h.boundary.orientationSheaf k :=
  haveI := h.t2Space_boundary
  letI := h.chartedSpace
  letI := h.boundary.chartedSpace
  if hn : 1 ≤ n then
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion h.subset))).mapIso
        (eqToIso (h.orientationSheaf_eq_halfSpaceModelWithCorners k
          (halfSpaceFunctionalOrZero_toNat_ne_zero hn))) ≪≫
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (h.boundaryHomeomorph_inv_comp_subtypeVal
          (halfSpaceFunctionalOrZero_toNat_ne_zero hn))).app _).symm ≪≫
      (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
          (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn)))).app _ ≪≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
          (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn))).hom).mapIso
        (SymplecticGeometry.orientationSheafBoundaryIso k Y
          (halfSpaceFunctionalOrZero_toNat_ne_zero hn)
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
            (halfSpaceFunctionalOrZero_toNat_ne_zero hn))) ≪≫
      orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _
        (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
        (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
        (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn)) ≪≫
      eqToIso (h.boundary.orientationSheaf_def k).symm
  else
    haveI : IsEmpty (TopCat.of B) :=
      Set.isEmpty_coe_sort.2 (h.boundary_eq_empty_of_nonpos (by omega))
    ⟨0, 0, TopCat.Sheaf.hom_ext_of_isEmpty _ _, TopCat.Sheaf.hom_ext_of_isEmpty _ _⟩

/-- For `n ≥ 1`, `orientationSheafBoundaryIso` is the library's
`SymplecticGeometry.orientationSheafBoundaryIso` for the manifold boundary of `Y`, read for the
inclusion `B → Y` through `boundaryHomeomorph` and carried to the charts `h.boundary.chartedSpace`
of `B` by `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
theorem orientationSheafBoundaryIso_of_one_le (h : IsManifoldBoundaryPair Y B n) (hn : 1 ≤ n) :
    h.orientationSheafBoundaryIso k =
      haveI := h.t2Space_boundary
      letI := h.chartedSpace
      letI := h.boundary.chartedSpace
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion h.subset))).mapIso
          (eqToIso (h.orientationSheaf_eq_halfSpaceModelWithCorners k
            (halfSpaceFunctionalOrZero_toNat_ne_zero hn))) ≪≫
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (h.boundaryHomeomorph_inv_comp_subtypeVal
            (halfSpaceFunctionalOrZero_toNat_ne_zero hn))).app _).symm ≪≫
        (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
            (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn)))).app _ ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B)
            (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn))).hom).mapIso
          (SymplecticGeometry.orientationSheafBoundaryIso k Y
            (halfSpaceFunctionalOrZero_toNat_ne_zero hn)
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
              (halfSpaceFunctionalOrZero_toNat_ne_zero hn))) ≪≫
        orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
          (h.boundaryHomeomorph (halfSpaceFunctionalOrZero_toNat_ne_zero hn)) ≪≫
        eqToIso (h.boundary.orientationSheaf_def k).symm := by
  rw [orientationSheafBoundaryIso, dite_eq_left hn]

end Boundary

end TauCeti.IsManifoldBoundaryPair

end
