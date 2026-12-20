/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# The connecting morphism of a triple of polyhedra

Let `K` be an abstract simplicial complex and `N ≤ L ≤ M` three families of finite vertex sets
closed under nonempty subsets (`PreAbstractSimplicialComplex`). Their polyhedra `|N| ⊆ |L| ⊆ |M|`
in the realization `|K|` form a triple of nested subsets, Tau Ceti's `TopTriple.ofInclusions`,
whose outer and inner pairs are, by definition, the pairs of polyhedra
`AbstractSimplicialComplex.realizationPolyhedronPair K (L ≤ M)` and
`AbstractSimplicialComplex.realizationPolyhedronPair K (N ≤ L)`. This file names the connecting
morphism `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N|)` of that triple, for `m + 1 = n`, with source and target
written as the singular homology of these pairs, so that it composes with the identification
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` of relative simplicial homology
with relative singular homology of pairs of polyhedra.

The connecting morphism factors through the case of a smaller third family `N' ≤ N`, in
particular through `N' = ⊥`, whose polyhedron is empty: it is the connecting morphism of
`(|M|, |L|, |N'|)` followed by the map of pairs `(|L|, |N'|) ⟶ (|L|, |N|)` that the identity of
`K` induces. This is
Tau Ceti's `TauCeti.TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter`, with that
map of pairs written as `AbstractSimplicialComplex.realizationPolyhedronPairMap` of the identity.

## Main definitions

* `AbstractSimplicialComplex.realizationPolyhedronTripleδ K R hNL hLM n m hm`: the connecting
  morphism `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N|)` of the triple of polyhedra, with coefficients `R`, and
  `AbstractSimplicialComplex.realizationPolyhedronTripleδ_def`, which gives it as Tau Ceti's
  connecting morphism of the triple `TopTriple.ofInclusions` of the polyhedra.

## Main results

* `AbstractSimplicialComplex.realizationPolyhedronTripleδ_comp_singularHomologyMap`: for
  `N' ≤ N ≤ L ≤ M`, the connecting morphism of `(|M|, |L|, |N'|)` followed by the map
  `Hₘ(|L|, |N'|) ⟶ Hₘ(|L|, |N|)` of the identity is the connecting morphism of `(|M|, |L|, |N|)`.
* `AbstractSimplicialComplex.realizationPolyhedronPairMap_id_eq_totalToOuter`: the map of pairs
  of polyhedra `(|L|, |N'|) ⟶ (|L|, |N|)` of the identity is Tau Ceti's map from the total pair to
  the outer pair of the triple `|N'| ⊆ |N| ⊆ |L|`.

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

/-- The connecting morphism `Hₙ(|M|, |L|) ⟶ Hₘ(|L|, |N|)` in singular homology with coefficients
`R`, for `m + 1 = n`, of the triple of polyhedra `|N| ⊆ |L| ⊆ |M|` in the realization of `K`,
from the relative homology of the pair of polyhedra of `L ≤ M` to that of `N ≤ L`. -/
def realizationPolyhedronTripleδ (n m : ℕ) (hm : m + 1 = n := by lia) :
    (realizationPolyhedronPair K hLM).singularHomology R n ⟶
      (realizationPolyhedronPair K hNL).singularHomology R m :=
  (TopTriple.ofInclusions (X := TopCat.of (Realization K))
    (s := {x : Realization K | x.val.support ∈ N}) (t := {x | x.val.support ∈ L})
    (w := {x | x.val.support ∈ M}) (fun _ hx ↦ hNL hx) fun _ hx ↦ hLM hx).singularHomologyδ
    R n m hm

/-- The connecting morphism of the triple of polyhedra `|N| ⊆ |L| ⊆ |M|` is Tau Ceti's
connecting morphism of the triple `TopTriple.ofInclusions` of these nested subsets of the
realization, whose outer and inner pairs are the pairs of polyhedra of `L ≤ M` and of `N ≤ L`. -/
theorem realizationPolyhedronTripleδ_def (n m : ℕ) (hm : m + 1 = n) :
    realizationPolyhedronTripleδ K R hNL hLM n m hm =
      (TopTriple.ofInclusions (X := TopCat.of (Realization K))
        (s := {x : Realization K | x.val.support ∈ N}) (t := {x | x.val.support ∈ L})
        (w := {x | x.val.support ∈ M}) (fun _ hx ↦ hNL hx) fun _ hx ↦ hLM hx).singularHomologyδ
        R n m hm :=
  (rfl)

variable [LinearOrder ι] {N' : PreAbstractSimplicialComplex ι} (hN'N : N' ≤ N)

/-- For `N' ≤ N ≤ L`, the map of pairs of polyhedra `(|L|, |N'|) ⟶ (|L|, |N|)` of the identity of
`K` is the map from the total pair to the outer pair of the triple `|N'| ⊆ |N| ⊆ |L|`. -/
theorem realizationPolyhedronPairMap_id_eq_totalToOuter :
    realizationPolyhedronPairMap
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
        (hN'N.trans hNL) hNL (by simp)
        (by simpa using hN'N) =
      TopTriple.totalToOuter.app (TopTriple.ofInclusions (X := TopCat.of (Realization K))
        (s := {x : Realization K | x.val.support ∈ N'}) (t := {x | x.val.support ∈ N})
        (w := {x | x.val.support ∈ L}) (fun _ hx ↦ hN'N hx) fun _ hx ↦ hNL hx) := by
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
theorem realizationPolyhedronTripleδ_comp_singularHomologyMap (n m : ℕ) (hm : m + 1 = n) :
    realizationPolyhedronTripleδ K R (hN'N.trans hNL) hLM n m hm ≫
        TopPair.singularHomologyMap
          (realizationPolyhedronPairMap
            (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
            (hN'N.trans hNL) hNL (by simp)
            (by simpa using hN'N)) R m =
      realizationPolyhedronTripleδ K R hNL hLM n m hm := by
  rw [realizationPolyhedronPairMap_id_eq_totalToOuter K hNL hN'N, realizationPolyhedronTripleδ_def,
    realizationPolyhedronTripleδ_def]
  exact TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter R
    (fun _ hx ↦ hN'N hx) (fun _ hx ↦ hNL hx) (fun _ hx ↦ hLM hx) n m hm

end AbstractSimplicialComplex

end
