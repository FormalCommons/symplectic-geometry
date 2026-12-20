/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# The triple of polyhedra and its connecting morphism

Let `K` be an abstract simplicial complex and `N ≤ L ≤ M` three families of finite vertex sets
closed under nonempty subsets (`PreAbstractSimplicialComplex`). Their polyhedra `|N| ⊆ |L| ⊆ |M|`
in the realization `|K|` form a triple of nested subsets, Tau Ceti's `TopTriple.ofInclusions`,
which this file names `AbstractSimplicialComplex.realizationPolyhedronTriple K hNL hLM`. Its outer
and inner pairs are, by definition, the pairs of polyhedra
`AbstractSimplicialComplex.realizationPolyhedronPair K hLM` and
`AbstractSimplicialComplex.realizationPolyhedronPair K hNL`, so Tau Ceti's connecting morphism
`TopTriple.singularHomologyδ` of the triple, `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N|)` for `m + 1 = n`, goes
between the singular homology of these pairs. It thus composes with the identification
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` of relative simplicial homology
with relative singular homology of pairs of polyhedra, and Tau Ceti's lemmas about
`TopTriple.singularHomologyδ` apply to it as they stand.

That connecting morphism factors through the case of a smaller third family `N' ≤ N`, in
particular through `N' = ⊥`, whose polyhedron is empty: it is the connecting morphism of
`(|M|, |L|, |N'|)` followed by the map of pairs `(|L|, |N'|) ⟶ (|L|, |N|)` that the identity of
`K` induces. This is
Tau Ceti's `TauCeti.TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter`, with that
map of pairs written as `AbstractSimplicialComplex.realizationPolyhedronPairMap` of the identity.

## Main definitions

* `AbstractSimplicialComplex.realizationPolyhedronTriple K hNL hLM`: the triple of polyhedra
  `|N| ⊆ |L| ⊆ |M|` in the realization of `K`.

## Main results

* `AbstractSimplicialComplex.realizationPolyhedronTriple_singularHomologyδ_comp_singularHomologyMap`
  says that, for `N' ≤ N ≤ L ≤ M`, the connecting morphism of `(|M|, |L|, |N'|)` followed by the
  map `Hₘ(|L|, |N'|) ⟶ Hₘ(|L|, |N|)` of the identity is the connecting morphism of
  `(|M|, |L|, |N|)`.
* `AbstractSimplicialComplex.realizationPolyhedronPairMap_id_eq_totalToOuter`: the map of pairs
  of polyhedra `(|L|, |N'|) ⟶ (|L|, |N|)` of the identity is Tau Ceti's map from the total pair to
  the outer pair of the triple of polyhedra `|N'| ⊆ |N| ⊆ |L|`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the long exact sequence of
  a triple.
* [S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapter I, the exact sequence of a triple.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe v u w

namespace AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι)
  {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
  {N L M : PreAbstractSimplicialComplex ι} (hNL : N ≤ L) (hLM : L ≤ M)

/-- The triple of polyhedra `|N| ⊆ |L| ⊆ |M|` in the realization of `K`, for `N ≤ L ≤ M`, as
Tau Ceti's triple of nested subsets of `Realization K`. Its outer pair is
`realizationPolyhedronPair K hLM` and its inner pair is `realizationPolyhedronPair K hNL`, by
definition. -/
abbrev realizationPolyhedronTriple : TopTriple :=
  TopTriple.ofInclusions (X := TopCat.of (Realization K))
    (s := {x : Realization K | x.val.support ∈ N}) (t := {x | x.val.support ∈ L})
    (w := {x | x.val.support ∈ M}) (setOf_support_mem_mono hNL) (setOf_support_mem_mono hLM)

variable [LinearOrder ι] {N' : PreAbstractSimplicialComplex ι} (hN'N : N' ≤ N)

/-- For `N' ≤ N ≤ L`, the map of pairs of polyhedra `(|L|, |N'|) ⟶ (|L|, |N|)` of the identity of
`K` is the map from the total pair to the outer pair of the triple of polyhedra
`|N'| ⊆ |N| ⊆ |L|`. -/
theorem realizationPolyhedronPairMap_id_eq_totalToOuter :
    realizationPolyhedronPairMap
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
        (hN'N.trans hNL) hNL (by simp)
        (by simpa using hN'N) =
      TopTriple.totalToOuter.app (realizationPolyhedronTriple K hN'N hNL) := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp only [coe_realizationPolyhedronPairMap_fst_apply, TopTriple.totalToOuter_app_fst,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ContinuousMap.id_apply]
  exact congrArg Subtype.val (ConcreteCategory.id_apply x).symm

/-- **The connecting morphism of a triple of polyhedra through a smaller third term.** For
`N' ≤ N ≤ L ≤ M`, the connecting morphism `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N'|)` followed by the map
`Hₘ(|L|, |N'|) ⟶ Hₘ(|L|, |N|)` induced by the identity of `K`, for instance for `N' = ⊥`, is the
connecting morphism `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N|)`. -/
@[reassoc]
theorem realizationPolyhedronTriple_singularHomologyδ_comp_singularHomologyMap (n m : ℕ)
    (hm : m + 1 = n := by lia) :
    (realizationPolyhedronTriple K (hN'N.trans hNL) hLM).singularHomologyδ R n m hm ≫
        TopPair.singularHomologyMap
          (realizationPolyhedronPairMap
            (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
            (hN'N.trans hNL) hNL (by simp)
            (by simpa using hN'N)) R m =
      (realizationPolyhedronTriple K hNL hLM).singularHomologyδ R n m hm := by
  rw [realizationPolyhedronPairMap_id_eq_totalToOuter K hNL hN'N]
  exact TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter R
    (setOf_support_mem_mono hN'N) (setOf_support_mem_mono hNL) (setOf_support_mem_mono hLM) n m hm

end AbstractSimplicialComplex

end
