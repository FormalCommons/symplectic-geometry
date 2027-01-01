/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryMap
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso

/-!
# Orientation sheaves at a corner, through one face

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d` inside a space `X` (at a
corner `B` has no boundary, `bB = ∅`, but the construction does not use this), let `(F, bF)` be
a manifold with boundary of the same dimension with `F ⊆ B` and `F ∖ bF` open in `B` (a face
of `B`), and let `(C, bC)` be a manifold with boundary of dimension `d - 1` with
`C ⊆ bF` and `C ∖ bC` open in `bF` (a stratum of the boundary of that face). All are
`TauCeti.IsManifoldBoundaryPair`s. This file defines the morphism of orientation sheaves from
`B` to `C` that passes through the face `F`: restrict from `B` to `F`, pass to the boundary
`bF` by the boundary isomorphism, and restrict from `bF` to `C`. Such maps enter the
orientations of implicit atlases with cell-like stratification [Pardon2016, Definition 6.1.6];
the boundary isomorphism is that of [Pardon2016, Definition A.6.2]. At a corner of codimension
two, where `C` lies in the boundaries of two faces, there are two of them, one for each face;
this is why the face is an argument. Each factor of the map is an isomorphism, so the map is one.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafCornerMap k hB hF hC`: the morphism from the
  inverse image along `C → B` of `hB.orientationSheaf k` to `hC.orientationSheaf k` made of
  the inverse image to `C` of `hF.orientationSheafRestrictMap` (for the charts
  `hB.chartedSpace` of `B`) and the boundary map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap` from `F` to `C`, with
  `TopCat.Sheaf.pullbackCompIsoOfEq` between the iterated inverse images. Its unfolding is
  `orientationSheafCornerMap_def`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafCornerMap`: the map is an isomorphism,
  by `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafRestrictMap` for its restriction
  map from `B` to `F` and `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafBoundaryMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6
  and Appendix A.6.
-/

public section

open CategoryTheory SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB F bF C bC : Set X}
  [T2Space B] [T2Space F] [T2Space C] {d : ℤ}

/-- **The map of orientation sheaves through a face at a corner.** Let `(B, bB)` be a
Hausdorff manifold with boundary of dimension `d` (at a corner, `bB = ∅`), `(F, bF)` a
Hausdorff manifold with boundary of dimension `d` with `F ⊆ B` and `F ∖ bF` open in `B`, and
`(C, bC)` a Hausdorff manifold with boundary of dimension `d - 1` with `C ⊆ bF` and `C ∖ bC`
open in `bF`. This is the morphism of sheaves of `k`-modules on `C` from the inverse image
of `hB.orientationSheaf k` along `C → B` to `hC.orientationSheaf k` that goes through `F`:
the inverse image to `C` of the restriction map `orientationSheafRestrictMap` from `B` to `F`,
then the boundary map `orientationSheafBoundaryMap` from `F` to `C`, which passes through the
boundary isomorphism of `F` and the restriction map from `bF` to `C`. The inverse images along
`C → B` and `C → F → B` are identified by `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
noncomputable def orientationSheafCornerMap (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans (hF.subset.trans hFB))))).obj
        (hB.orientationSheaf k) ⟶ hC.orientationSheaf k :=
  letI := hB.chartedSpace
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB)).app _).inv ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hFB))).map
          (eqToHom (hB.orientationSheaf_def k)) ≫
        hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB
          hFopen Module.finrank_ulift_euclideanSpace_fin) ≫
    orientationSheafBoundaryMap k hF hC rfl hCbF hCopen

/-- The map `orientationSheafCornerMap` through the face `F` is the comparison of the inverse
images along `C → B` and `C → F → B`, then the inverse image along `C → F` of
`orientationSheafRestrictMap` from `B`, with charts `hB.chartedSpace`, to `F`, the orientation
sheaf of `B` being read through `orientationSheaf_def`, then `orientationSheafBoundaryMap` from
`F` to `C`. -/
theorem orientationSheafCornerMap_def (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen =
      letI := hB.chartedSpace
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB)).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.inclusion hFB))).map
              (eqToHom (hB.orientationSheaf_def k)) ≫
            hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB
              hFopen Module.finrank_ulift_euclideanSpace_fin) ≫
        orientationSheafBoundaryMap k hF hC rfl hCbF hCopen :=
  (rfl)

/-- **The map of orientation sheaves through a face at a corner is an isomorphism.** Its
restriction map from `B` to `F` is one by `isIso_orientationSheafRestrictMap`, its boundary map
by `isIso_orientationSheafBoundaryMap`, and its other factor is a comparison of inverse
images. -/
instance isIso_orientationSheafCornerMap (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    IsIso (orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen) := by
  let := hB.chartedSpace
  have := hF.isIso_orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
    hFB hFopen Module.finrank_ulift_euclideanSpace_fin
  rw [orientationSheafCornerMap_def]
  infer_instance

end TauCeti.IsManifoldBoundaryPair

end
