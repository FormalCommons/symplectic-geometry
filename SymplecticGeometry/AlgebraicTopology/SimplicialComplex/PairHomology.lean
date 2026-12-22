/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PolyhedronMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PairCellularChain
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Cellular.Comparison
import SymplecticGeometry.AlgebraicTopology.Cellular.Naturality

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
singular chains. This file goes through cellular homology instead. That its isomorphism is the
one induced by that chain map, `TauCeti.relativeAffineSingularChainMap`, is
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap` in
`AffinePairHomology.lean`.

The identification is natural in simplicial maps `f : K → K'` of pairs, that is with
`M.map f ≤ M'` and `L.map f ≤ L'`. This follows from the naturality of the identification of
relative cellular chains with relative ordered chains
(`TauCeti.cellularChainComplexRealizationPairIso_hom_naturality`) and from Tau Ceti's naturality
of the cellular–singular comparison, `TauCeti.cellularSingularHomologyIso_hom_naturality`, in the
form `TauCeti.cellularSingularHomologyIso_hom_naturality_ofInclusion`, which passes from the pair
of the relative CW structure to the pair of polyhedra. The proof adapts the proof of naturality of
Tau Ceti's absolute comparison `TauCeti.OrderedSimplicialComplexCat.homologyIsoSingularHomology`,
with the relative cellular chains and the map of pairs of polyhedra in place of the absolute ones.

## Main definitions

* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology K R h n`: the degree-`n` homology
  of the relative ordered chains of `(M, L)` is the degree-`n` singular homology of the pair of
  polyhedra of `M` and `L` in `|K|`.
* `AbstractSimplicialComplex.realizationPolyhedronPairMap f h h' hM hL`: the map of pairs of
  polyhedra `(|M|, |L|) ⟶ (|M'|, |L'|)` that the realization of `f` restricts to.

## Main results

* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality`: the
  identification carries the homology map of the relative chain map of `f` to the map of relative
  singular homology induced by `realizationPolyhedronPairMap f h h' hM hL`.
* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality_inclusion`: the
  same for the inclusion `C(M, L) ⟶ C(M', L')` of relative chain complexes, for `M ≤ M'` and
  `L ≤ L'`, and the inclusion of pairs of polyhedra.
* `TauCeti.homologyMap_π_bot_comp_relativeOrderedSimplicialHomologyIsoSingularHomology_hom`: for
  the pair `(L, ⊥)`, the identification composed with the homology map of the quotient map
  `C(L) ⟶ C(L, ⊥)` is the comparison of the cellular homology of `|L|`, with its absolute CW
  structure, with its singular homology. The two CW structures on `|L|`, with base `∅` and with
  base `|⊥|`, which is empty too, are compared by the naturality of the cellular–singular
  comparison for the identity of `|L|`.
* `AbstractSimplicialComplex.realizationPolyhedronPairMap_id`,
  `AbstractSimplicialComplex.realizationPolyhedronPairMap_comp`: the maps of pairs of polyhedra
  respect identities and composites of simplicial maps.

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
    (s := realizationPolyhedron K L) (t := realizationPolyhedron K M)
    (realizationPolyhedron_mono h)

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

/-- The pair of the absolute CW structure on the polyhedron of `L`, a subcomplex of `|K|`, and its
empty base is the pair of polyhedra `(|L|, |⊥|)`: the polyhedron of `⊥` is empty too. -/
theorem complexBasePair_realizationSubcomplex :
    letI := realizationCWComplex K
    complexBasePair (realizationSubcomplex K L : Set (Realization K)) =
      realizationPolyhedronPair K (bot_le : ⊥ ≤ L) :=
  letI := realizationCWComplex K
  (complexBasePair_eq_ofInclusion _).trans
    (TopPair.ofInclusion_congr _ _ (realizationPolyhedron_bot K).symm
      (coe_realizationSubcomplex (K := K) L))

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

/-- **The comparison for `(L, ⊥)` through the quotient map is the absolute comparison of `|L|`.**
The homology map of the quotient map from the chains supported on `L` onto the relative chains
of `(L, ⊥)`, followed by `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` for
`(L, ⊥)`, is the homology map of the inverse of the identification
`TauCeti.cellularChainComplexRealizationSubcomplexIso` of the cellular chains of the polyhedron of
`L` (with its absolute CW structure, as a subcomplex of `|K|`) with the chains supported on `L`,
followed by Tau Ceti's cellular–singular comparison `TauCeti.cellularSingularHomologyIso` for that
structure and the identification of its pair with the pair of polyhedra `(|L|, |⊥|)`. -/
@[reassoc]
theorem homologyMap_π_bot_comp_relativeOrderedSimplicialHomologyIsoSingularHomology_hom
    (n : ℕ) :
    letI := realizationCWComplex K
    HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexπ (K := K) R L ⊥) n ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology K R (bot_le : ⊥ ≤ L) n).hom =
      HomologicalComplex.homologyMap (cellularChainComplexRealizationSubcomplexIso K R L).inv n ≫
        (cellularSingularHomologyIso (realizationSubcomplex K L : Set (Realization K))
          (ModuleCat.of R R) n).hom ≫
        eqToHom (congrArg (fun P : TopPair ↦ P.singularHomology (ModuleCat.of R R) n)
          (K.complexBasePair_realizationSubcomplex (L := L))) := by
  let := realizationCWComplex K
  have hchain := cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom K R
    (bot_le : ⊥ ≤ L)
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hchain
  -- The bases of the two CW structures on `|L|`, the empty set and the polyhedron of `⊥`, are
  -- both the polyhedron of `⊥`.
  have hs : (RelCWComplex.skeletonLT (realizationSubcomplex K L : Set (Realization K)) 0 :
      Set (Realization K)) = realizationPolyhedron K ⊥ :=
    RelCWComplex.skeletonLT_zero_eq_base.trans
      (realizationPolyhedron_bot K).symm
  have hs' : (@RelCWComplex.skeletonLT _ _ _ (realizationSubcomplex K L : Set (Realization K)) _
      (realizationSubcomplexRelCWComplex K (bot_le : ⊥ ≤ L)) 0 : Set (Realization K)) =
        realizationPolyhedron K ⊥ :=
    (@RelCWComplex.skeletonLT_zero_eq_base _ _ _ _ _
      (realizationSubcomplexRelCWComplex K (bot_le : ⊥ ≤ L))).trans
      (coe_realizationSubcomplex (K := K) ⊥)
  -- The identity of `|L|` is cellular from the absolute structure to the one relative to `|⊥|`.
  have hpair := cellularSingularHomologyIso_hom_naturality_ofInclusion
    (instC' := realizationSubcomplexRelCWComplex K bot_le) _ _
    (isCellular_id_realizationSubcomplexRelCWComplex K bot_le) (ModuleCat.of R R) n
    hs (coe_realizationSubcomplex (K := K) L) hs'
    (coe_realizationSubcomplex (K := K) L) (𝟙 (realizationPolyhedronPair K (bot_le : ⊥ ≤ L)))
    (fun _ ↦ by rw [TopPair.Hom.fst_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply])
  rw [TopPair.singularHomologyMap_id, Category.comp_id] at hpair
  rw [relativeOrderedSimplicialHomologyIsoSingularHomology_hom,
    ← HomologicalComplex.homologyMap_comp_assoc, ← hchain,
    HomologicalComplex.homologyMap_comp_assoc]
  -- `hpair` is stated with other proofs of the equalities of pairs inside its `eqToHom`s.
  exact _ ≫= hpair

end TauCeti

namespace AbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {L M : PreAbstractSimplicialComplex ι} {L' M' : PreAbstractSimplicialComplex κ}
  (h : L ≤ M) (h' : L' ≤ M')

/-- For `M.map f ≤ M'` and `L.map f ≤ L'`, the realization of the simplicial map `f` restricts to
a map of pairs of polyhedra `(|M|, |L|) ⟶ (|M'|, |L'|)`. -/
def realizationPolyhedronPairMap (hM : M.map f ≤ M') (hL : L.map f ≤ L') :
    realizationPolyhedronPair K h ⟶ realizationPolyhedronPair K' h' :=
  TopPair.ofInclusionMap _ _ (f.polyhedronMap hM) fun x hx ↦ by
    rw [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply,
      ← PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply f hL ⟨x, hx⟩]
    exact (f.polyhedronMap hL ⟨x, hx⟩).property

/-- The map of ambient spaces of `realizationPolyhedronPairMap f h h' hM hL` is the map of
polyhedra of `f`. -/
theorem realizationPolyhedronPairMap_fst (hM : M.map f ≤ M') (hL : L.map f ≤ L') :
    TopPair.Hom.fst (realizationPolyhedronPairMap f h h' hM hL) =
      TopCat.ofHom (f.polyhedronMap hM) :=
  TopPair.ofInclusionMap_fst _ _

/-- The map `realizationPolyhedronPairMap f h h' hM hL` sends a point of the polyhedron of `M` to
its image under the realization of `f`. -/
@[simp]
theorem coe_realizationPolyhedronPairMap_fst_apply (hM : M.map f ≤ M') (hL : L.map f ≤ L')
    (x : realizationPolyhedron K M) :
    Subtype.val (TopPair.Hom.fst (realizationPolyhedronPairMap f h h' hM hL) x) =
      f.realizationMap x := by
  rw [realizationPolyhedronPairMap_fst]
  exact PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply f hM x

/-- The map `realizationPolyhedronPairMap f h h' hM hL` sends a point of the polyhedron of `L` to
its image under the realization of `f`. -/
@[simp]
theorem coe_realizationPolyhedronPairMap_snd_apply (hM : M.map f ≤ M') (hL : L.map f ≤ L')
    (x : realizationPolyhedron K L) :
    Subtype.val (TopPair.Hom.snd (realizationPolyhedronPairMap f h h' hM hL) x) =
      f.realizationMap x := by
  unfold realizationPolyhedronPairMap
  exact (TopPair.ofInclusionMap_snd_apply _ _ _).trans
    (PreAbstractSimplicialComplex.SimplicialMap.coe_polyhedronMap_apply f hM _)

/-- The map of pairs of polyhedra of the identity of `K` is the identity. -/
@[simp]
theorem realizationPolyhedronPairMap_id [LinearOrder ι]
    (hM : M.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      M)
    (hL : L.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      L) :
    realizationPolyhedronPairMap _ h h hM hL = 𝟙 _ := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp

open PreAbstractSimplicialComplex.SimplicialMap (map_comp_le) in
/-- The map of pairs of polyhedra of a composite of simplicial maps is the composite of the maps
of pairs of polyhedra. -/
theorem realizationPolyhedronPairMap_comp {ν : Type u} [LinearOrder ν]
    {K'' : AbstractSimplicialComplex ν}
    {L'' M'' : PreAbstractSimplicialComplex ν} (h'' : L'' ≤ M'')
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    (hM : M.map f ≤ M') (hL : L.map f ≤ L') (hM' : M'.map g ≤ M'') (hL' : L'.map g ≤ L'')
    (hM'' : M.map (g.comp f) ≤ M'' := map_comp_le hM hM')
    (hL'' : L.map (g.comp f) ≤ L'' := map_comp_le hL hL') :
    realizationPolyhedronPairMap (g.comp f) h h'' hM'' hL'' =
      realizationPolyhedronPairMap f h h' hM hL ≫
        realizationPolyhedronPairMap g h' h'' hM' hL' := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]

end AbstractSimplicialComplex

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : _root_.AbstractSimplicialComplex ι}
  {K' : _root_.AbstractSimplicialComplex κ} (R : Type u) [Ring R]
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {L M : PreAbstractSimplicialComplex ι} {L' M' : PreAbstractSimplicialComplex κ}
  (h : L ≤ M) (h' : L' ≤ M')

/-- **Naturality in simplicial maps of pairs.** For a simplicial map `f : K → K'` with
`M.map f ≤ M'` and `L.map f ≤ L'`, the identifications
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` of `(M, L)` and of `(M', L')` carry
the homology map of the relative chain map of `f` to the map of relative singular homology induced
by the realization of `f`, as a map of pairs of polyhedra `(|M|, |L|) ⟶ (|M'|, |L'|)`. -/
@[reassoc]
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality (hM : M.map f ≤ M')
    (hL : L.map f ≤ L') (n : ℕ) :
    HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL)
          n ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology K' R h' n).hom =
      (relativeOrderedSimplicialHomologyIsoSingularHomology K R h n).hom ≫
        TopPair.singularHomologyMap (realizationPolyhedronPairMap f h h' hM hL)
          (ModuleCat.of R R) n := by
  let := realizationCWComplex K
  let := realizationCWComplex K'
  let := realizationSubcomplexRelCWComplex K h
  let := realizationSubcomplexRelCWComplex K' h'
  have hchain := cellularChainComplexRealizationPairIso_hom_naturality (R := R) h f h' hM hL
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hchain
  have hpair := cellularSingularHomologyIso_hom_naturality_ofInclusion _ _
    (isCellular_realizationSubcomplexMap_relCWComplex f h h' hM hL) (ModuleCat.of R R) n
    ((RelCWComplex.skeletonLT_zero_eq_base
        (C := (realizationSubcomplex K M : Set (Realization K)))).trans
      (coe_realizationSubcomplex (K := K) L))
    (coe_realizationSubcomplex (K := K) M)
    ((RelCWComplex.skeletonLT_zero_eq_base
        (C := (realizationSubcomplex K' M' : Set (Realization K')))).trans
      (coe_realizationSubcomplex (K := K') L'))
    (coe_realizationSubcomplex (K := K') M')
    (realizationPolyhedronPairMap f h h' hM hL)
    (fun x ↦ by
      rw [coe_realizationSubcomplexMap_apply, coe_realizationPolyhedronPairMap_fst_apply])
  rw [relativeOrderedSimplicialHomologyIsoSingularHomology_hom,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom,
    ← HomologicalComplex.homologyMap_comp_assoc, ← hchain,
    HomologicalComplex.homologyMap_comp_assoc, Category.assoc]
  -- `hpair` is stated with other proofs of the equalities of pairs inside its `eqToHom`s.
  exact _ ≫= hpair

variable {R} in
/-- **Naturality in inclusions of pairs.** For `M ≤ M'` and `L ≤ L'`, the identifications
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` of `(M, L)` and of `(M', L')` carry
the homology map of the inclusion of relative chain complexes `C(M, L) ⟶ C(M', L')` to the map of
relative singular homology induced by the inclusion of pairs of polyhedra
`(|M|, |L|) ⟶ (|M'|, |L'|)`. -/
@[reassoc]
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality_inclusion
    {L' M' : PreAbstractSimplicialComplex ι} (h' : L' ≤ M') (hM : M ≤ M') (hL : L ≤ L') (n : ℕ) :
    HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap R hM hL) n ≫
        (relativeOrderedSimplicialHomologyIsoSingularHomology K R h' n).hom =
      (relativeOrderedSimplicialHomologyIsoSingularHomology K R h n).hom ≫
        TopPair.singularHomologyMap
          (TopPair.ofInclusionInclusion _ _ (realizationPolyhedron_mono hL)
            (realizationPolyhedron_mono hM))
          (ModuleCat.of R R) n := by
  classical
  rw [← relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality R _ h h']
  congr 2
  refine TopPair.eq_ofInclusionInclusion _ _ _ fun x ↦ ?_
  rw [coe_realizationPolyhedronPairMap_fst_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ContinuousMap.id_apply]

end TauCeti

end
