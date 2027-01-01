/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.BoundaryStalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapInclusion
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso

/-!
# The boundary map of orientation sheaves into a stratum of the boundary

Let `(F, bF)` be a Hausdorff manifold with boundary of dimension `n` inside a space `X`, and let
`(C, bC)` be a Hausdorff manifold with boundary of dimension `m = n - 1` with `C ⊆ bF` and
`C ∖ bC` open in `bF`. All are `TauCeti.IsManifoldBoundaryPair`s. This file defines the morphism
of orientation sheaves from `F` to `C` that passes to the boundary `bF` of `F` by the boundary
isomorphism, and then restricts from the manifold `bF`, without boundary and of the same
dimension as `C`, to `C`. It is the boundary map of the square of condition 3 of
[Pardon2016, Definition 6.1.6], with the boundary isomorphism of [Pardon2016, Definition A.6.2].

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap k hF hC hmn hCbF hCopen`: the
  morphism from the inverse image along `C → F` of `hF.orientationSheaf k` to
  `hC.orientationSheaf k` made of the comparison `TopCat.Sheaf.pullbackCompIsoOfEq` of the
  inverse images along `C → F` and `C → bF → F`, the inverse image along `C → bF` of
  `hF.orientationSheafBoundaryIso`, and `hC.orientationSheafRestrictMap` for the charts
  `hF.boundary.chartedSpace` of `bF`. Its unfolding is `orientationSheafBoundaryMap_def`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafBoundaryMap`: the map is an isomorphism,
  by `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafRestrictMap`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap`:
  read through `TopCat.Sheaf.stalkPullbackIso`, the stalk map of the map at a point of `C` is
  made of the stalk maps of its factors.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap_germ_comp_localHomologyMap`: at a
  point `y` of `C ∖ bC`, the germ of a section carried by the map to `C`, read in local homology
  of `C` and mapped to that of `bF` by the inclusion, is its germ at `y` read in local homology of
  the boundary, `TauCeti.IsManifoldBoundaryPair.orientationSheafGermBoundaryLocalHomology`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6
  and Appendix A.6.
-/

public section

open CategoryTheory SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {F bF C bC : Set X}
  [T2Space F] [T2Space C] {n m : ℤ}

/-- **The boundary map of orientation sheaves.** Let `(F, bF)` be a Hausdorff manifold with
boundary of dimension `n` and `(C, bC)` a Hausdorff manifold with boundary of dimension
`m = n - 1` with `C ⊆ bF` and `C ∖ bC` open in `bF`. This is the morphism of sheaves of
`k`-modules on `C` from the inverse image of `hF.orientationSheaf k` along `C → F` to
`hC.orientationSheaf k`: the inverse image to `C` of the boundary isomorphism
`orientationSheafBoundaryIso` of `F`, followed by the restriction map
`orientationSheafRestrictMap` from `bF` to `C`. The inverse images along `C → F` and
`C → bF → F` are identified by `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
noncomputable def orientationSheafBoundaryMap (hF : IsManifoldBoundaryPair F bF n)
    (hC : IsManifoldBoundaryPair C bC m) (hmn : m = n - 1) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))).obj
        (hF.orientationSheaf k) ⟶ hC.orientationSheaf k :=
  haveI := hF.t2Space_boundary
  letI := hF.boundary.chartedSpace
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (TopCat.ofHom_inclusion_comp_ofHom_inclusion hCbF hF.subset)).app _).inv ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hCbF))).map
      ((hF.orientationSheafBoundaryIso k).hom ≫ eqToHom (hF.boundary.orientationSheaf_def k)) ≫
    hC.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat) hCbF
      hCopen (by rw [Module.finrank_ulift_euclideanSpace_fin, hmn])

/-- The boundary map `orientationSheafBoundaryMap` is the comparison of the inverse images along
`C → F` and `C → bF → F`, then the inverse image along `C → bF` of
`orientationSheafBoundaryIso` of `F`, read in the orientation sheaf of `bF` for its charts
through `orientationSheaf_def`, then `orientationSheafRestrictMap` from `bF`, with charts
`hF.boundary.chartedSpace`, to `C`. -/
theorem orientationSheafBoundaryMap_def (hF : IsManifoldBoundaryPair F bF n)
    (hC : IsManifoldBoundaryPair C bC m) (hmn : m = n - 1) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    orientationSheafBoundaryMap k hF hC hmn hCbF hCopen =
      haveI := hF.t2Space_boundary
      letI := hF.boundary.chartedSpace
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.ofHom_inclusion_comp_ofHom_inclusion hCbF hF.subset)).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hCbF))).map
          ((hF.orientationSheafBoundaryIso k).hom ≫
            eqToHom (hF.boundary.orientationSheaf_def k)) ≫
        hC.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat) hCbF
          hCopen (by rw [Module.finrank_ulift_euclideanSpace_fin, hmn]) :=
  (rfl)

/-- **The boundary map of orientation sheaves is an isomorphism.** Its restriction map is one by
`isIso_orientationSheafRestrictMap`, and its other factors are the inverse image of an
isomorphism and a comparison of inverse images. -/
instance isIso_orientationSheafBoundaryMap (hF : IsManifoldBoundaryPair F bF n)
    (hC : IsManifoldBoundaryPair C bC m) (hmn : m = n - 1) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    IsIso (orientationSheafBoundaryMap k hF hC hmn hCbF hCopen) := by
  have := hF.t2Space_boundary
  let := hF.boundary.chartedSpace
  have := hC.isIso_orientationSheafRestrictMap k
    (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat) hCbF hCopen
    (by rw [Module.finrank_ulift_euclideanSpace_fin, hmn])
  rw [orientationSheafBoundaryMap_def]
  infer_instance

open _root_.TopCat.Sheaf in
/-- **The boundary map on stalks.** At a point `y` of `C`, read through the stalk
`TopCat.Sheaf.stalkPullbackIso` of the inverse image along `C → F`, the stalk map of
`orientationSheafBoundaryMap` is the identification of the stalks of the orientation sheaf of
`F` at the equal points `y` and `y ∈ bF`, the stalk of the inverse image along `bF → F`, the
stalk map of `orientationSheafBoundaryIso`, the reading of the orientation sheaf of `bF` in its
charts, the stalk of the inverse image along `C → bF`, and the stalk map of
`orientationSheafRestrictMap` at `y`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap
    (hF : IsManifoldBoundaryPair F bF n) (hC : IsManifoldBoundaryPair C bC m) (hmn : m = n - 1)
    (hCbF : C ⊆ bF) (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (y : C) :
    haveI := hF.t2Space_boundary
    letI := hF.boundary.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset))) (hF.orientationSheaf k)
        y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMap k hF hC hmn hCbF hCopen).hom =
    eqToHom (congrArg (hF.orientationSheaf k).presheaf.stalk
      ((ConcreteCategory.congr_hom
        (TopCat.ofHom_inclusion_comp_ofHom_inclusion hCbF hF.subset) y).symm.trans
        (TopCat.comp_app (TopCat.ofHom (ContinuousMap.inclusion hCbF))
          (TopCat.ofHom (ContinuousMap.inclusion hF.subset)) y))) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion hF.subset)) (hF.orientationSheaf k)
        (TopCat.ofHom (ContinuousMap.inclusion hCbF) y)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hCbF) y)).map
        (hF.orientationSheafBoundaryIso k).hom.hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hCbF) y)).map
        (eqToHom (hF.boundary.orientationSheaf_def k)).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion hCbF))
        (SymplecticGeometry.orientationSheaf k bF
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (hC.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          hCbF hCopen (by rw [Module.finrank_ulift_euclideanSpace_fin, hmn])).hom := by
  have := hF.t2Space_boundary
  let := hF.boundary.chartedSpace
  rw [orientationSheafBoundaryMap_def, Iso.app_inv, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]

open _root_.TopologicalSpace in
/-- **The boundary map on germs, read in local homology.** Let `y` be a point of `C ∖ bC` and `s`
a section of `hF.orientationSheaf k` over an open set `U ∋ y` of `F`. Send the germ of `s` at `y`
to the stalk of the inverse image along `C → F` (`TopCat.Sheaf.stalkPullbackIso`), apply the
stalk map of `orientationSheafBoundaryMap`, read the result in `H_d(C, C ∖ {y}; k)` through
`orientationSheafStalkLocalHomologyIso` of `hC`, and map it to `H_d(bF, bF ∖ {y}; k)` by the
inclusion `C → bF`. The result is the germ of `s` at `y ∈ bF` read in local homology of the
boundary, `orientationSheafGermBoundaryLocalHomology`. Since the map of local homology of the
inclusion is an isomorphism (`isIso_localHomologyMap_inclusion`), this determines the stalk map
of `orientationSheafBoundaryMap` at `y`. -/
theorem orientationSheafBoundaryMap_germ_comp_localHomologyMap
    (hF : IsManifoldBoundaryPair F bF n) (hC : IsManifoldBoundaryPair C bC m) (hmn : m = n - 1)
    (hCbF : C ⊆ bF) (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (y : C) (hy : (y : X) ∉ bC)
    {U : Opens F} (hyU : TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)) y ∈ U)
    {d : ℕ} (hd : m.toNat = d) :
    letI := hC.chartedSpace
    (hF.orientationSheaf k).presheaf.germ U _ hyU ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset))) (hF.orientationSheaf k)
        y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMap k hF hC hmn hCbF hCopen).hom ≫
      (hC.orientationSheafStalkLocalHomologyIso k hd
        ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩).hom ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hCbF)
        (ContinuousMap.preimage_inclusion_singleton hCbF y).subset d =
    hF.orientationSheafGermBoundaryLocalHomology k (m := d) (by rw [← hd, hmn]) U
      (Set.inclusion hCbF y) hyU := by
  have := hF.t2Space_boundary
  let := hF.boundary.chartedSpace
  let := hC.chartedSpace
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap_assoc,
    orientationSheafStalkLocalHomologyIso_hom_def]
  simp only [Category.assoc]
  rw [
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
      k _ hC hCbF hCopen _ ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩
      (Module.finrank_ulift_euclideanSpace_fin.trans hd)
      (by rw [Module.finrank_ulift_euclideanSpace_fin, ← hd, hmn])]
  refine Eq.trans ?_ (orientationSheafGermBoundaryLocalHomology_eq k hF _ U _ hyU).symm
  -- `rfl`: the two sides differ only in how they write the point `y ∈ bF` (through `TopCat.ofHom`
  -- of an inclusion or through `Set.inclusion`), which agree by unfolding, and in the `eqToHom`
  -- between the stalks of `hF.orientationSheaf k` at these equal points
  rfl

end TauCeti.IsManifoldBoundaryPair

end
