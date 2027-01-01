/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.RelativeClass

/-!
# A relative class giving the germs of a section of the orientation sheaf of a pair

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d = n + 1` inside a space `X`,
`s` a section of its orientation sheaf `hB.orientationSheaf k` over an open set `U` of `B`, and
`K ⊆ B` a compact subset of `X` whose points lie in `U`. This file gives a class
`β ∈ H_(n+1)(B, P; k)`, where `P` is the set of points of `B` outside `K` or in `bB`, whose image in
`H_(n+1)(B, B ∖ {x}; k)` is the germ of `s` at `x` for every point `x` of `K ∖ bB`
(`TauCeti.IsManifoldBoundaryPair.exists_singularHomology_eq_germ_orientationSheaf`). The germ is
read through `orientationSheaf_def` and `orientationSheafStalkIsoOfMemInterior` for the charts
`hB.chartedSpace`, as in the hypothesis `hs` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`.

This is `SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`, which is stated for
a space charted on `EuclideanHalfSpace (n + 1)`, read for the charts of the pair: these are charts
on the half-space of the nonzero functional `halfSpaceFunctionalOrZero d.toNat`, which
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace` turns into charts on
`EuclideanHalfSpace (n + 1)` with the same interior and boundary, the boundary being `bB`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.exists_singularHomology_eq_germ_orientationSheaf`: for a
  compact `K ⊆ B` inside `U`, a class of `H_(n+1)(B, P; k)`, with `P` the points of `B` outside `K`
  or in `bB`, that gives the germs of `s` at the points of `K ∖ bB`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6 (the
  orientation sheaf as the sheaf of local homology).
-/

public section

open CategoryTheory Opposite TopologicalSpace Set SymplecticGeometry
open scoped Manifold Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB : Set X} [T2Space B]
  {d : ℤ}

/-- **A relative class giving the germs of a section of the orientation sheaf of a pair.** Let
`(B, bB)` be a Hausdorff manifold with boundary of dimension `d = n + 1`, `s` a section of
`hB.orientationSheaf k` over an open `U` of `B`, `K ⊆ B` a compact subset of `X` whose points lie in
`U`, and `P` the set of points of `B` outside `K` or in `bB`. There is a class
`β ∈ H_(n+1)(B, P; k)` whose image in `H_(n+1)(B, B ∖ {x}; k)` is the germ of `s` at `x`, read
through `orientationSheaf_def` and `orientationSheafStalkIsoOfMemInterior` for the charts
`hB.chartedSpace`, for every point `x` of the manifold interior of `B` outside `P`, that is, in
`K ∖ bB`. -/
theorem exists_singularHomology_eq_germ_orientationSheaf (hB : IsManifoldBoundaryPair B bB d)
    {n : ℕ} (hd : d = n + 1) {U : Opens B} (s : (hB.orientationSheaf k).presheaf.obj (op U))
    {K : Set X} (hK : IsCompact K) (hKB : K ⊆ B) (hKU : ∀ x : B, (x : X) ∈ K → x ∈ U)
    {P : Set B} (hP : ∀ x : B, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bB) :
    ∃ β : ↑((TopPair.ofSubset (X := TopCat.of B) P).singularHomology (ModuleCat.of k k) (n + 1)),
      letI := hB.chartedSpace
      ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B) (hxU : x.val ∈ U)
        (hxP : x.val ∉ P),
        ((hB.orientationSheaf k).presheaf.germ U x.val hxU ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
            (eqToHom (hB.orientationSheaf_def k)).hom ≫
          (orientationSheafStalkIsoOfMemInterior k B
            (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) x).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set B))
            (show Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin d.toNat))) = n + 1 by
              rw [Module.finrank_ulift_euclideanSpace_fin]; omega))) s =
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) (subset_compl_singleton_iff.2 hxP))
            (ModuleCat.of k k) (n + 1) β := by
  let := hB.chartedSpace
  have hn : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin d.toNat))) = n + 1 := by
    rw [Module.finrank_ulift_euclideanSpace_fin]; omega
  have hf : halfSpaceFunctionalOrZero.{w} d.toNat ≠ 0 :=
    halfSpaceFunctionalOrZero_ne_zero_iff.2 (by omega)
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn B
  have hI : (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interiorOpens B =
      (𝓡∂ (n + 1)).interiorOpens B := by
    rw [ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn B,
      halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  have hKc : IsCompact ((↑) ⁻¹' K : Set B) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 hKB]
    exact hK
  have hPeq : P = ((↑) ⁻¹' K : Set B)ᶜ ∪ (𝓡∂ (n + 1)).boundary B := by
    rw [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn B,
      halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, hB.boundary_chartedSpace]
    ext x
    exact hP x
  subst hPeq
  obtain ⟨β, hβ⟩ := SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf k hn hI
    ((eqToHom (hB.orientationSheaf_def k)).hom.app (op U) s) hKc hKU
  refine ⟨β, fun x hxU hxP ↦ ?_⟩
  rw [← hβ x hxU hxP, ← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rw [Category.assoc, ConcreteCategory.comp_apply]

end TauCeti.IsManifoldBoundaryPair

end
