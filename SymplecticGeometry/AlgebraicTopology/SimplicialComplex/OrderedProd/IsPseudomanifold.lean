/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Connected
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure

/-!
# Staircase products of pseudomanifolds

If `K` and `L` are oriented pseudomanifolds of dimensions `k` and `l`
(`PreAbstractSimplicialComplex.IsPseudomanifold`) on linearly ordered vertex types, their
staircase product `K.orderedProdLex L` on `α ×ₗ β` is an oriented pseudomanifold of dimension
`k + l`. Its boundary subcomplex consists of the faces whose first projection lies in the boundary
of `K` or whose second projection lies in the boundary of `L`
(`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`).

Each condition was proved for the product on its own:

* purity and a top simplex: `PreAbstractSimplicialComplex.IsPure.orderedProdLex` and
  `PreAbstractSimplicialComplex.exists_mem_orderedProdLex_card_eq`;
* one or two cofacets: `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_one_or_two`;
* connectedness: `PreAbstractSimplicialComplex.reflTransGen_facetAdj_orderedProdLex`;
* a coherent orientation, the signed staircase product of those of the factors:
  `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex`. A factor of
  dimension `0` is a single vertex (`PreAbstractSimplicialComplex.isPseudomanifold_zero_iff`), so
  it has finitely many vertices
  (`PreAbstractSimplicialComplex.IsPseudomanifold.finite_vertices_of_zero`), and
  `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left`
  and `_right` apply. When both dimensions are `0`, no orientation is asked.

## Main results

* `PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`: the staircase product of
  pseudomanifolds of dimensions `k` and `l` is a pseudomanifold of dimension `k + l`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}

/-- The staircase product of oriented pseudomanifolds of dimensions `k` and `l` is an oriented
pseudomanifold of dimension `k + l`. Its boundary subcomplex is described by
`mem_pseudomanifoldBoundary_orderedProdLex_iff`. -/
theorem IsPseudomanifold.orderedProdLex (hK : K.IsPseudomanifold k)
    (hL : L.IsPseudomanifold l) : (K.orderedProdLex L).IsPseudomanifold (k + l) where
  isPure := hK.isPure.orderedProdLex hL.isPure
  exists_facet := by
    obtain ⟨s, hs, hsc⟩ := hK.exists_facet
    obtain ⟨t, ht, htc⟩ := hL.exists_facet
    exact exists_mem_orderedProdLex_card_eq hs hsc ht htc
  ncard_cofacets _ hτ hτc :=
    ncard_cofacets_orderedProdLex_eq_one_or_two (fun _ => hK.isPure.card_le)
      (fun _ => hL.isPure.card_le) hK.ncard_cofacets hL.ncard_cofacets hτ hτc
  facets_connected _ hσ hσc _ hσ' hσ'c :=
    reflTransGen_facetAdj_orderedProdLex (fun _ => hK.isPure.card_le)
      (fun _ => hL.isPure.card_le) hK.facets_connected hL.facets_connected hσ hσc hσ' hσ'c
  exists_isCoherentOrientation n hn := by
    match k, l, hK, hL with
    | 0, 0, _, _ => omega
    | 0, p + 1, hK, hL =>
      obtain rfl : n = p := by omega
      obtain ⟨cL, hcL⟩ := hL.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ := IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left
        hK.isPure hK.finite_vertices_of_zero hL.isPure hcL
      exact ⟨c, hc⟩
    | m + 1, 0, hK, hL =>
      obtain rfl : n = m := by omega
      obtain ⟨cK, hcK⟩ := hK.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ := IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_right
        hK.isPure hcK hL.isPure hL.finite_vertices_of_zero
      exact ⟨c, hc⟩
    | m + 1, p + 1, hK, hL =>
      obtain rfl : n = m + p + 1 := by omega
      obtain ⟨cK, hcK⟩ := hK.exists_isCoherentOrientation _ rfl
      obtain ⟨cL, hcL⟩ := hL.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ :=
        IsCoherentOrientation.exists_orderedProdLex hK.isPure hL.isPure hcK hcL
      exact ⟨c, hc⟩

end PreAbstractSimplicialComplex

end
