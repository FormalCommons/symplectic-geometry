/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.PolyhedronPair
public import SymplecticGeometry.Topology.Category.TopPair
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold

/-!
# The pair of a product stratum, read through the product triangulation

Let `X` and `Y` be cells, `s` a stratum of `X` and `t` a stratum of `Y`, and write `K_s` and `K_t`
for their subcomplexes. The subcomplex of `(s, t)` in the product of cells `X.prod Y` is the
staircase product `K_s.orderedProdLex K_t`, and its boundary subcomplex contains
`∂K_s.orderedProdLex K_t ⊔ K_s.orderedProdLex ∂K_t` (the two are equal, by
`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`, but only the
inclusion is used here). So the pair of polyhedra of the staircase product of the pairs
`(K_s, ∂K_s)` and `(K_t, ∂K_t)` maps into the pair of polyhedra of the subcomplex of `(s, t)` and
its boundary subcomplex, by the identity of ambient spaces.

This file shows that two maps of pairs, from the product of the pairs of polyhedra of `K_s` and
`K_t` to the pair of `(s, t)` in the product of cells, are equal
(`orderedProdLexPolyhedronPairIso_hom_comp_realizationPolyhedronPairIso_hom`, in the namespace
`SymplecticGeometry.PLCell`):

* the isomorphism with the pair of polyhedra of the staircase product
  (`AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso`), followed by the inclusion above
  and by the triangulation homeomorphism of `X.prod Y`
  (`SymplecticGeometry.PLCell.realizationPolyhedronPairIso` for `(s, t)`);
* the product of the triangulation homeomorphisms of the pairs of `s` and `t`, followed by the
  identification of the product of the pairs of `s` and `t` with the pair of `(s, t)`
  (`SymplecticGeometry.PLCell.prodClosedStratumPairIso`).

On ambient points both are the triangulation homeomorphism of `X.prod Y`, which is
`AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph` followed by the product of the
triangulation homeomorphisms of `X` and `Y` (`TauCeti.OrderedTriangulation.prod_e`).

These are the maps through which the comparison of the staircase product with the cross product of
pairs (`singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology`, in the
namespace `TauCeti.OrderedSimplicialChain`) and the identification of orientation modules with
singular homology (`SymplecticGeometry.PLCell.orientationEquivSingularHomology`) see the product
stratum.

## Main results

* `SymplecticGeometry.PLCell.mapsTo_realizationPolyhedronPairIso_hom_fst`: on ambient spaces,
  `realizationPolyhedronPairIso` sends the polyhedron of the boundary subcomplex into the union of
  the lower closed strata, so that it is a map of pairs of subsets.
* `orderedProdLexPolyhedronPairIso_hom_comp_realizationPolyhedronPairIso_hom`, in the namespace
  `SymplecticGeometry.PLCell`: the two maps of pairs above agree.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex

variable (X Y : PLCell.{u})

/-- The polyhedron of `∂K_s.orderedProdLex K_t ⊔ K_s.orderedProdLex ∂K_t`, for the subcomplexes
`K_s` of a stratum `s` of `X` and `K_t` of a stratum `t` of `Y` and their boundary subcomplexes,
lies in the polyhedron of the boundary subcomplex of the subcomplex of `(s, t)` in `X.prod Y`. -/
theorem realizationPolyhedron_orderedProdLex_sup_subset_prod_pseudomanifoldBoundary
    (s : X.Idx) (t : Y.Idx) :
    AbstractSimplicialComplex.realizationPolyhedron (X.prod Y).triangulation.K
        (((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).orderedProdLex (Y.subcomplex t) ⊔
          (X.subcomplex s).orderedProdLex ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t))) ⊆
      AbstractSimplicialComplex.realizationPolyhedron (X.prod Y).triangulation.K
        (((X.prod Y).subcomplex (s, t)).pseudomanifoldBoundary ((X.prod Y).dim (s, t))) := by
  refine AbstractSimplicialComplex.realizationPolyhedron_mono fun σ hσ ↦ ?_
  have hσ' := orderedProdLex_sup_orderedProdLex_le (pseudomanifoldBoundary_le _ _)
    (pseudomanifoldBoundary_le _ _) hσ
  refine (mem_pseudomanifoldBoundary_orderedProdLex_iff (X.isPseudomanifold s).isPure
    (Y.isPseudomanifold t).isPure).mpr ⟨hσ', ?_⟩
  rcases hσ with hσ | hσ
  · exact Or.inl ((mem_orderedProdLex_iff_of_mem hσ').mp hσ).1
  · exact Or.inr ((mem_orderedProdLex_iff_of_mem hσ').mp hσ).2

/-- On ambient spaces, `PLCell.realizationPolyhedronPairIso` sends the polyhedron of the boundary
subcomplex of the subcomplex of `s` into the union of the closed strata below `s`. -/
theorem mapsTo_realizationPolyhedronPairIso_hom_fst (s : X.Idx) :
    MapsTo (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)
      (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)))
      (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) := fun x hx ↦ by
  rw [mem_preimage, realizationPolyhedronPairIso_hom_fst_apply, X.preimage_Iio s]
  exact mem_image_of_mem _ hx

/-- **The pair of a product stratum, read through the product triangulation, is the product of
the pairs.** For strata `s` of `X` and `t` of `Y`, the following two morphisms of pairs, from the
product of the pairs of polyhedra of the subcomplexes of `s` and `t` and their boundary
subcomplexes to the pair of `(s, t)` in `X.prod Y`, are equal:

* `AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso`, followed by the inclusion of the
  pair of polyhedra of the staircase product of the pairs into that of the subcomplex of `(s, t)`
  and its boundary subcomplex, and by `(X.prod Y).realizationPolyhedronPairIso (s, t)`;
* the product of the maps of ambient spaces of `X.realizationPolyhedronPairIso s` and
  `Y.realizationPolyhedronPairIso t`, as a map of pairs of subsets, followed by
  `PLCell.prodClosedStratumPairIso`. -/
theorem orderedProdLexPolyhedronPairIso_hom_comp_realizationPolyhedronPairIso_hom
    (s : X.Idx) (t : Y.Idx) :
    (X.triangulation.K.orderedProdLexPolyhedronPairIso Y.triangulation.K
        (PreAbstractSimplicialComplex.finite_faces _)
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))
        ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t))).hom ≫
      TopPair.ofInclusionInclusion _ _
        (X.realizationPolyhedron_orderedProdLex_sup_subset_prod_pseudomanifoldBoundary Y s t)
        subset_rfl ≫
      ((X.prod Y).realizationPolyhedronPairIso (s, t)).hom =
    TopPair.ofSubsetMap
        (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom ⊗ₘ
          TopPair.Hom.fst (Y.realizationPolyhedronPairIso t).hom)
        (TopCat.mapsTo_tensorHom_preimage_union _ _
          (X.mapsTo_realizationPolyhedronPairIso_hom_fst s)
          (Y.mapsTo_realizationPolyhedronPairIso_hom_fst t)) ≫
      (X.prodClosedStratumPairIso Y s t).hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext p
  refine Subtype.ext ?_
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [realizationPolyhedronPairIso_hom_fst_apply, TopPair.ofInclusionInclusion_fst_apply,
    AbstractSimplicialComplex.coe_orderedProdLexPolyhedronPairIso_hom_fst_apply,
    prodClosedStratumPairIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, TopCat.tensor_apply]
  -- the triangulation of `X.prod Y` is the product triangulation by definition
  refine (OrderedTriangulation.prod_e_apply X.triangulation Y.triangulation _).trans ?_
  rw [Homeomorph.apply_symm_apply,
    realizationPolyhedronPairIso_hom_fst_apply, realizationPolyhedronPairIso_hom_fst_apply]

end PLCell

end SymplecticGeometry

end
