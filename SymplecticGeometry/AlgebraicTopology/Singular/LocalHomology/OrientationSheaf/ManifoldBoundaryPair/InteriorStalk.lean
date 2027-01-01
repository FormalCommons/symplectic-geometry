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

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d` inside a space `X`, a
`TauCeti.IsManifoldBoundaryPair`. At a point `x` of the manifold interior of `B` for the charts
`hB.chartedSpace`, the stalk of `hB.orientationSheaf k` is the local homology
`H_m(B, B ∖ {x}; k)`, `m = d.toNat`, through `TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`
and `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`. This file names the map that sends
a section over an open set `U ∋ x` to its germ at `x`, read in that local homology, so that
statements about such germs need not write the composite out.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafGermLocalHomology k hB hm U x hxU`: the map from
  the sections of `hB.orientationSheaf k` over `U` to `H_m(B, B ∖ {x}; k)`, for `hm : d.toNat = m`,
  that takes the germ at `x` and reads it through `orientationSheafStalkIsoOfMemInterior`. Its
  unfolding is `orientationSheafGermLocalHomology_def`.

## Main results

* `orientationSheafGermLocalHomology_eq`: the same map, written as the passage to the library's
  orientation sheaf on sections, followed by the germ there.
* `orientationSheafGermLocalHomology_res`: the map commutes with restriction, as
  `TopCat.Presheaf.germ_res` does for germs.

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
a Hausdorff manifold with boundary of dimension `d`, `m = d.toNat`, `U` an open set of `B`, and `x`
a point of `U` in the manifold interior of `B` for the charts `hB.chartedSpace`. This is the map
from the sections of `hB.orientationSheaf k` over `U` to `H_m(B, B ∖ {x}; k)` that takes the germ
at `x`, passes to the library's orientation sheaf by `orientationSheaf_def`, and reads the stalk
at `x` as local homology through `orientationSheafStalkIsoOfMemInterior`, whose degree is the
dimension `m` of the model. -/
noncomputable def orientationSheafGermLocalHomology (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.obj (op U) ⟶
      localHomology (ModuleCat.of k k) ({x.val} : Set B) m :=
  letI := hB.chartedSpace
  (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
      (eqToHom (hB.orientationSheaf_def k)).hom ≫
    (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
      x).hom ≫
    eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
      (Module.finrank_ulift_euclideanSpace_fin.trans hm))

/-- `orientationSheafGermLocalHomology` is the germ at `x`, followed by the stalk map of
`orientationSheaf_def`, by `orientationSheafStalkIsoOfMemInterior`, and by the identification of
the degree `finrank ℝ (ULift (EuclideanSpace ℝ (Fin d.toNat)))` with `m`. -/
theorem orientationSheafGermLocalHomology_def (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    hB.orientationSheafGermLocalHomology k hm U x hxU =
      letI := hB.chartedSpace
      (hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
          (eqToHom (hB.orientationSheaf_def k)).hom ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)) :=
  (rfl)

/-- `orientationSheafGermLocalHomology` passes a section to the library's orientation sheaf
`SymplecticGeometry.orientationSheaf k B (modelWithCornersHalfSpaceOrSelf d.toNat)` by
`orientationSheaf_def`, takes its germ at `x` there, reads it through
`orientationSheafStalkIsoOfMemInterior`, and identifies the degree with `m`. -/
theorem orientationSheafGermLocalHomology_eq (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) (U : Opens B)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    hB.orientationSheafGermLocalHomology k hm U x hxU =
      letI := hB.chartedSpace
      (eqToHom (hB.orientationSheaf_def k)).hom.app (op U) ≫
        (SymplecticGeometry.orientationSheaf k B
          (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
          x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
          (Module.finrank_ulift_euclideanSpace_fin.trans hm)) := by
  rw [orientationSheafGermLocalHomology_def, TopCat.Presheaf.stalkFunctor_map_germ_assoc]

/-- `orientationSheafGermLocalHomology` commutes with restriction: for `U ⊆ V` and `x ∈ U`,
restricting a section from `V` to `U` and reading its germ at `x` in local homology is reading
its germ at `x` from `V`. This is `TopCat.Presheaf.germ_res` for this map. -/
@[reassoc]
theorem orientationSheafGermLocalHomology_res (hB : IsManifoldBoundaryPair B bB d) {m : ℕ}
    (hm : d.toNat = m) {U V : Opens B} (i : U ⟶ V)
    (x : letI := hB.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B)
    (hxU : x.val ∈ U) :
    (hB.orientationSheaf k).presheaf.map i.op ≫
        hB.orientationSheafGermLocalHomology k hm U x hxU =
      hB.orientationSheafGermLocalHomology k hm V x (i.le hxU) := by
  rw [orientationSheafGermLocalHomology_def, orientationSheafGermLocalHomology_def,
    TopCat.Presheaf.germ_res_assoc]

end TauCeti.IsManifoldBoundaryPair

end
