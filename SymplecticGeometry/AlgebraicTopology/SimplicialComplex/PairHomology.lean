/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PairCellularChain
public import TauCeti.AlgebraicTopology.Cellular.Comparison

/-!
# Relative ordered simplicial homology of a pair is singular homology of the pair of polyhedra

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, and `L ≤ M` two
families of finite vertex sets closed under nonempty subsets (`PreAbstractSimplicialComplex`),
typically subcomplexes of `K`. This file identifies, in every degree, the homology of the relative
ordered chain complex `TauCeti.relativeOrderedSimplicialChainComplex K R M L` with the relative
singular homology of the pair of polyhedra `(|M|, |L|)`, the points of the realization `|K|`
whose barycentric support lies in `M`, respectively in `L`.

The polyhedron of `M` is a CW complex relative to the polyhedron of `L`
(`AbstractSimplicialComplex.realizationSubcomplexRelCWComplex K h`), and its cellular chain
complex is the relative ordered chain complex
(`TauCeti.cellularChainComplexRealizationPairIso K R h`). Tau Ceti's comparison
`TauCeti.cellularSingularHomologyIso` of cellular homology of a relative CW complex with the
singular homology of the pair it forms with its base then gives the isomorphism. The construction
follows that of Tau Ceti's absolute comparison
`TauCeti.orderedSimplicialHomologyIsoSingularHomology`,
with the relative cellular chains in place of the absolute ones.

Hatcher proves the comparison for pairs of Δ-complexes, of which the pairs here are a case, from
the absolute one by the five lemma, for the map induced by the chain map from simplicial to
singular chains. This file goes through cellular homology instead, and does not show that its
isomorphism is the one induced by that chain map.

## Main definitions

* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology K R h n`: the degree-`n` homology
  of the relative ordered chains of `(M, L)` is the degree-`n` singular homology of the pair of
  polyhedra of `M` and `L` in `|K|`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Theorem 2.27 (simplicial and
  singular homology of pairs agree) and Theorem 2.35 (cellular and singular homology agree).
-/

public section

noncomputable section

open CategoryTheory Topology

universe u

namespace AbstractSimplicialComplex

open TauCeti

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- The pair of polyhedra `(|M|, |L|)` in the realization of `K`, for `L ≤ M`: the points of
`|K|` whose barycentric support lies in `M`, with the subspace of those whose support lies in
`L`. -/
abbrev realizationPolyhedronPair : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of (Realization K))
    (s := {x : Realization K | x.val.support ∈ L}) (t := {x | x.val.support ∈ M})
    fun _ hx ↦ h hx

/-- The pair of the relative CW structure on the polyhedron of `M` and its base is the pair of
polyhedra `(|M|, |L|)`. -/
theorem complexBasePair_realizationSubcomplexRelCWComplex :
    letI := realizationCWComplex K
    @complexBasePair _ _ _ _ (realizationSubcomplex K M : Set (Realization K))
        (realizationSubcomplexRelCWComplex K h) =
      realizationPolyhedronPair K h :=
  letI := realizationCWComplex K
  (@complexBasePair_eq_ofInclusion _ _ _ _ _ (realizationSubcomplexRelCWComplex K h)).trans
    (TopPair.ofInclusion_congr _ _ (coe_realizationSubcomplex (K := K) L)
      (coe_realizationSubcomplex (K := K) M))

end AbstractSimplicialComplex

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type u) [Ring R] {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- **Relative simplicial homology is relative singular homology.** For `L ≤ M`, the homology of
the relative ordered chain complex of the pair `(M, L)` is, in each degree, the relative singular
homology of the pair of polyhedra `(|M|, |L|)` in the realization of `K`. -/
def relativeOrderedSimplicialHomologyIsoSingularHomology (n : ℕ) :
    (relativeOrderedSimplicialChainComplex K R M L).homology n ≅
      (K.realizationPolyhedronPair h).singularHomology (ModuleCat.of R R) n :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (cellularChainComplexRealizationPairIso K R h).symm ≪≫
    cellularSingularHomologyIso (realizationSubcomplex K M : Set (Realization K))
      (ModuleCat.of R R) n ≪≫
    eqToIso (congrArg (fun P : TopPair ↦ P.singularHomology (ModuleCat.of R R) n)
      (K.complexBasePair_realizationSubcomplexRelCWComplex h))

/-- The isomorphism `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` is the
homology map of the inverse of the identification of relative cellular chains with relative
ordered chains, followed by the cellular–singular comparison for the relative CW structure on the
polyhedron of `M` and the identification of its pair with the pair of polyhedra. -/
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relativeOrderedSimplicialHomologyIsoSingularHomology K R h n).hom =
      HomologicalComplex.homologyMap (cellularChainComplexRealizationPairIso K R h).inv n ≫
        (cellularSingularHomologyIso (realizationSubcomplex K M : Set (Realization K))
          (ModuleCat.of R R) n).hom ≫
        eqToHom (congrArg (fun P : TopPair ↦ P.singularHomology (ModuleCat.of R R) n)
          (K.complexBasePair_realizationSubcomplexRelCWComplex h)) :=
  (rfl)

end TauCeti

end
