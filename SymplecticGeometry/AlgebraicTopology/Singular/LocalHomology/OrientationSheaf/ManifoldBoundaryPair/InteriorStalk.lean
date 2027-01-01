/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk

/-!
# Germs of the orientation sheaf of a manifold with boundary, read in local homology

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d = n + 1` inside a space `X`, a
`TauCeti.IsManifoldBoundaryPair`. At a point `x` of the manifold interior of `B` for the charts
`hB.chartedSpace`, the stalk of `hB.orientationSheaf k` is the local homology
`H_(n+1)(B, B ∖ {x}; k)`, through `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def` and
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`. This file names the map that sends a
section over an open set `U ∋ x` to its germ at `x`, read in that local homology, so that
statements about such germs need not write the composite out.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafGermLocalHomology k hB hd U x hxU`: the map from
  the sections of `hB.orientationSheaf k` over `U` to `H_(n+1)(B, B ∖ {x}; k)` that takes the germ
  at `x` and reads it through `orientationSheafStalkIsoOfMemInterior`. Its unfolding is
  `orientationSheafGermLocalHomology_def`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6 (the
  orientation sheaf as the sheaf of local homology).
-/

public section

open CategoryTheory Opposite TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB : Set X} [T2Space B]
  {d : ℤ}

/-- **The germ of a section of the orientation sheaf, read in local homology.** Let `(B, bB)` be
a Hausdorff manifold with boundary of dimension `d = n + 1`, `U` an open set of `B`, and `x` a
point of `U` in the manifold interior of `B` for the charts `hB.chartedSpace`. This is the map
from the sections of `hB.orientationSheaf k` over `U` to `H_(n+1)(B, B ∖ {x}; k)` that takes the
germ at `x`, passes to the library's orientation sheaf by `orientationSheaf_def`, and reads the
stalk at `x` as local homology through `orientationSheafStalkIsoOfMemInterior`, whose degree is
the dimension `n + 1` of the model. -/
noncomputable def orientationSheafGermLocalHomology (hB : IsManifoldBoundaryPair B bB d) {n : ℕ}
    (hd : d = n + 1) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.obj (op U) ⟶
      localHomology (ModuleCat.of k k) ({x.val} : Set B) (n + 1) :=
  letI := hB.chartedSpace
  (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
      (eqToHom (hB.orientationSheaf_def k)).hom ≫
    (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
      x).hom ≫
    eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
      (show Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin d.toNat))) = n + 1 by
        rw [Module.finrank_ulift_euclideanSpace_fin]; omega))

/-- `orientationSheafGermLocalHomology` is the germ at `x`, followed by the stalk map of
`orientationSheaf_def`, by `orientationSheafStalkIsoOfMemInterior`, and by the identification of
the degree `finrank ℝ (ULift (EuclideanSpace ℝ (Fin d.toNat)))` with `n + 1`. -/
theorem orientationSheafGermLocalHomology_def (hB : IsManifoldBoundaryPair B bB d) {n : ℕ}
    (hd : d = n + 1) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    hB.orientationSheafGermLocalHomology k hd U x hxU =
      letI := hB.chartedSpace
      (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
          (eqToHom (hB.orientationSheaf_def k)).hom ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (show Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin d.toNat))) = n + 1 by
            rw [Module.finrank_ulift_euclideanSpace_fin]; omega)) :=
  (rfl)

end TauCeti.IsManifoldBoundaryPair

end
