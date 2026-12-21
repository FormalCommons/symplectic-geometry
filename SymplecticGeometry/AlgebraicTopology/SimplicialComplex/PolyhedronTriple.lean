/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import TauCeti.AlgebraicTopology.Singular.Triple
import SymplecticGeometry.AlgebraicTopology.Cellular.SubcomplexTriple
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PairConnecting
import TauCeti.AlgebraicTopology.Cellular.Naturality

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

For `L ≤ M` and the triple `|⊥| ⊆ |L| ⊆ |M|`, whose last term is empty, the file also shows that
the identification `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` carries the
connecting morphism of the short exact sequence `C(L) ⟶ C(M) ⟶ C(M, L)` of ordered chains, followed
by the quotient map onto `C(L, ⊥)`, to the connecting morphism of that triple. The proof goes
through cellular homology: the polyhedron of `L` is a subcomplex of the polyhedron of `M`, whose
CW structure relative to it is the one that defines the identification for `(M, L)`. The cellular
identifications carry the simplicial connecting morphism to the cellular one
(`TauCeti.realizationSubcomplexOfLE_δ_comp_homologyMap`), the cellular–singular comparison
carries that to the connecting morphism of the triple
(`Topology.RelCWComplex.Subcomplex.cellularSingularHomologyIso_hom_comp_singularHomologyδ`), and
the comparison for `(L, ⊥)` through the quotient map is the absolute comparison for the polyhedron
of `L`
(`TauCeti.homologyMap_π_bot_comp_relativeOrderedSimplicialHomologyIsoSingularHomology_hom`), up to
the change between its two CW structures, as a subcomplex of `|K|` and of the polyhedron of `M`,
which Tau Ceti's `TauCeti.cellularSingularHomologyIso_hom_naturality` handles.

The general triple `N ≤ L ≤ M` follows from this case with no further topology. The connecting
morphism of `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` is the one of the pair followed by the quotient map
onto `C(L, N)`
(`TauCeti.relativeOrderedSimplicialChainComplexTripleShortComplex_δ_eq_comp_homologyMap_π`).
That quotient map factors through `C(L, ⊥)` by the map that the identity of `K` induces, so the
naturality of the identification in simplicial maps of pairs moves it to the map of pairs of
polyhedra `(|L|, |⊥|) ⟶ (|L|, |N|)`. The factorization above, through the smaller third term
`⊥`, then gives the connecting morphism of `(|M|, |L|, |N|)`.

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
* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_singularHomologyδ`:
  for `L ≤ M`, the simplicial connecting morphism of `C(L) ⟶ C(M) ⟶ C(M, L)`, followed by the
  quotient map onto `C(L, ⊥)` and the identification for `(L, ⊥)`, is the identification for
  `(M, L)` followed by the connecting morphism of the triple of polyhedra `(|M|, |L|, |⊥|)`.
* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_triple_singularHomologyδ`:
  for `N ≤ L ≤ M`, the identifications for `(M, L)` and `(L, N)` carry the connecting morphism of
  `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` to the connecting morphism of the triple of polyhedra
  `(|M|, |L|, |N|)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the long exact sequence of
  a triple; Theorem 2.27 (simplicial and singular homology of pairs agree) and Theorem 2.35
  (cellular and singular homology agree), with their long exact sequences.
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

namespace TauCeti

open _root_.AbstractSimplicialComplex Topology

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type u) [Ring R] {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- **The relative simplicial–singular comparison commutes with the connecting morphism of a
pair.** For `L ≤ M`, the connecting morphism `Hₙ₊₁(C(M, L)) ⟶ Hₙ(C(L))` of the short exact
sequence `C(L) ⟶ C(M) ⟶ C(M, L)` of ordered chains, followed by the homology map of the quotient
map `C(L) ⟶ C(L, ⊥)` and by the identification
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` for `(L, ⊥)`, is the
identification for `(M, L)` followed by the connecting morphism `Hₙ₊₁(|M|, |L|) ⟶ Hₙ(|L|, |⊥|)`
of the triple of polyhedra `|⊥| ⊆ |L| ⊆ |M|`. The polyhedron of `⊥` is empty, so the target is
the singular homology of the polyhedron of `L`. -/
@[reassoc]
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_singularHomologyδ
    (n : ℕ) :
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact (K := K) R h).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexπ (K := K) R L ⊥) n ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology K R (bot_le : ⊥ ≤ L) n).hom =
      (relativeOrderedSimplicialHomologyIsoSingularHomology K R h (n + 1)).hom ≫
        (realizationPolyhedronTriple K bot_le h).singularHomologyδ (ModuleCat.of R R) (n + 1) n
          rfl := by
  let := realizationCWComplex K
  -- The polyhedron of `L` as a subcomplex of the polyhedron of `M`, with its absolute structure;
  -- the structure on the polyhedron of `M` relative to it is `realizationSubcomplexRelCWComplex`.
  set E := realizationSubcomplexOfLE K h
  -- The simplicial connecting morphism is the cellular one of `E ⊆ |M|`, transported.
  have h1 : (relativeOrderedSimplicialChainComplexShortComplex_shortExact (K := K) R h).δ
        (n + 1) n rfl ≫
        HomologicalComplex.homologyMap (cellularChainComplexRealizationSubcomplexIso K R L).inv n =
      HomologicalComplex.homologyMap (cellularChainComplexRealizationPairIso K R h).inv (n + 1) ≫
        (E.shortExact_cellularChainComplexShortComplex (ModuleCat.of R R)).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap
          (RelCWComplex.Subcomplex.cellularChainComplexIsoOfCoeEq
            (coe_realizationSubcomplexOfLE K h) (ModuleCat.of R R)).hom n := by
    have hδ := realizationSubcomplexOfLE_δ_comp_homologyMap K h R n =≫
      HomologicalComplex.homologyMap (cellularChainComplexRealizationSubcomplexIso K R L).inv n
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      Category.comp_id] at hδ
    rw [← cancel_epi (HomologicalComplex.homologyMap
      (cellularChainComplexRealizationPairIso K R h).hom (n + 1))]
    simp only [← HomologicalComplex.homologyMap_comp_assoc, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id, Category.id_comp]
    exact hδ.symm
  -- The comparison for the absolute structure on `|L|` is that for `E`, through the identity,
  -- which is cellular between the two structures.
  have h2 := cellularSingularHomologyIso_hom_naturality (E : Set (Realization K))
    (realizationSubcomplex K L : Set (Realization K))
    (RelCWComplex.Subcomplex.isCellular_inclusion_le_of_coe_eq
      (coe_realizationSubcomplexOfLE K h)) (ModuleCat.of R R) n
  have hsE : (RelCWComplex.skeletonLT (E : Set (Realization K)) 0 : Set (Realization K)) =
      {x | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)} :=
    RelCWComplex.skeletonLT_zero_eq_base.trans (by ext x; simp)
  have hsL : (RelCWComplex.skeletonLT (realizationSubcomplex K L : Set (Realization K)) 0 :
      Set (Realization K)) = {x | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)} :=
    RelCWComplex.skeletonLT_zero_eq_base.trans (by ext x; simp)
  have h3 := TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := ModuleCat.of R R)
    hsE ((coe_realizationSubcomplexOfLE K h).trans (coe_realizationSubcomplex L)) hsL
    (coe_realizationSubcomplex (K := K) L)
    (complexBasePairMap _ _
      (RelCWComplex.Subcomplex.isCellular_inclusion_le_of_coe_eq
        (coe_realizationSubcomplexOfLE K h)))
    (𝟙 (realizationPolyhedronPair K (bot_le : ⊥ ≤ L))) (fun _ ↦ by
      simp only [complexBasePairMap_fst, TopPair.Hom.fst_id, ConcreteCategory.id_apply,
        TopCat.hom_ofHom]
      exact ContinuousMap.inclusion_apply_coe _ _) n
  rw [TopPair.singularHomologyMap_id, Category.comp_id] at h3
  -- The cellular connecting morphism of `E ⊆ |M|` and the connecting morphism of the triple
  -- `(|M|, E, ∅)`, which is the triple of polyhedra written with other sets.
  have h4 := E.cellularSingularHomologyIso_hom_comp_singularHomologyδ (ModuleCat.of R R) n
  have hpE := congrArg (TopPair.singularHomology · (ModuleCat.of R R) n)
    (TopPair.ofInclusion_congr (X := TopCat.of (Realization K))
      (RelCWComplex.skeletonLT (E : Set (Realization K)) 0).subset_complex E.base_subset
      (RelCWComplex.skeletonLT_zero_eq_base (C := (E : Set (Realization K)))) rfl)
  have hpL := congrArg (TopPair.singularHomology · (ModuleCat.of R R) n)
    (TopPair.ofInclusion_congr (X := TopCat.of (Realization K))
      (s' := {x : Realization K | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)})
      (t' := {x | x.val.support ∈ L}) E.base_subset (fun _ hx ↦ (bot_le : ⊥ ≤ L) hx)
      (by ext x; simp) ((coe_realizationSubcomplexOfLE K h).trans (coe_realizationSubcomplex L)))
  have h5 := TopTriple.singularHomologyδ_ofInclusions_congr (Y := TopCat.of (Realization K))
    (s' := {x : Realization K | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)})
    (t' := {x | x.val.support ∈ L}) (x' := {x | x.val.support ∈ M})
    (ModuleCat.of R R) E.base_subset E.subset_complex (fun _ hx ↦ (bot_le : ⊥ ≤ L) hx)
    (fun _ hx ↦ h hx) (by ext x; simp)
    ((coe_realizationSubcomplexOfLE K h).trans (coe_realizationSubcomplex L))
    (coe_realizationSubcomplex (K := K) M) n hpL rfl
  rw [homologyMap_π_bot_comp_relativeOrderedSimplicialHomologyIsoSingularHomology_hom,
    reassoc_of% h1, RelCWComplex.Subcomplex.cellularChainComplexIsoOfCoeEq_hom]
  -- The source of `homologyMap` and the target of the cellular connecting morphism are the same
  -- object written differently, so `rw` cannot reassociate here; the steps below are
  -- whiskerings of `h2`, …, `h5`.
  refine (_ ≫= Category.assoc _ _ _).trans ?_
  refine (_ ≫= _ ≫= (reassoc_of% h2) _).trans ?_
  refine (_ ≫= _ ≫= _ ≫= h3).trans ?_
  refine (_ ≫= _ ≫= _ ≫= (eqToHom_trans hpE hpL).symm).trans ?_
  refine (_ ≫= (reassoc_of% h4) _).trans ?_
  refine (_ ≫= _ ≫= _ ≫= h5).trans ?_
  rw [relativeOrderedSimplicialHomologyIsoSingularHomology_hom]
  simp only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.assoc]
  -- The two sides differ only in the proofs inside `eqToHom`, in writing the relative structure
  -- `realizationSubcomplexRelCWComplex K h` as `E.relCWComplex`, which is its definition, and in
  -- writing the triple of polyhedra as the triple of sets that it abbreviates.
  rfl

variable {N : PreAbstractSimplicialComplex ι} (hNL : N ≤ L)

/-- **The relative simplicial–singular comparison commutes with the connecting morphism of a
triple.** For `N ≤ L ≤ M`, the connecting morphism `Hₙ₊₁(C(M, L)) ⟶ Hₙ(C(L, N))` of the short
exact sequence `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` of relative ordered chains, followed by the
identification `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` for `(L, N)`, is
the identification for `(M, L)` followed by the connecting morphism
`Hₙ₊₁(|M|, |L|) ⟶ Hₙ(|L|, |N|)` of the triple of polyhedra `|N| ⊆ |L| ⊆ |M|`. -/
@[reassoc]
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_triple_singularHomologyδ
    (n : ℕ) :
    (relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact (K := K) R hNL h).δ
        (n + 1) n rfl ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology K R hNL n).hom =
      (relativeOrderedSimplicialHomologyIsoSingularHomology K R h (n + 1)).hom ≫
        (realizationPolyhedronTriple K hNL h).singularHomologyδ (ModuleCat.of R R) (n + 1) n
          rfl := by
  -- The quotient map onto `C(L, N)` is the one onto `C(L, ⊥)` followed by the map of relative
  -- chains that the identity of `K` induces.
  have hπ : relativeOrderedSimplicialChainComplexπ (K := K) R L N =
      relativeOrderedSimplicialChainComplexπ R L ⊥ ≫
        relativeOrderedSimplicialChainComplexSimplicialMap R
          (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
          (by simp) (by simp) := by
    rw [relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map R _ _ le_rfl bot_le,
      ← orderedSimplicialChainComplexOnInclusion_comp_π,
      orderedSimplicialChainComplexOnInclusion_refl, Category.id_comp]
  rw [relativeOrderedSimplicialChainComplexTripleShortComplex_δ_eq_comp_homologyMap_π, hπ,
    HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality R _ (bot_le : ⊥ ≤ L) hNL,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_comp_singularHomologyδ_assoc,
    realizationPolyhedronTriple_singularHomologyδ_comp_singularHomologyMap K (ModuleCat.of R R)
      hNL h bot_le (n + 1) n rfl]

end TauCeti

end
