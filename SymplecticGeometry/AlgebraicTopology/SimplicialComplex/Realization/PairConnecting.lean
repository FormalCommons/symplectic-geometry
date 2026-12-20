/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PairCellularChain
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import SymplecticGeometry.AlgebraicTopology.Cellular.Map

/-!
# The connecting morphism of a pair of polyhedra in cellular and simplicial chains

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, and `L ≤ M` two
families of finite vertex sets closed under nonempty subsets. The polyhedron of `L` is a subcomplex
`E = AbstractSimplicialComplex.realizationSubcomplexOfLE K h` of the polyhedron of `M` with its
absolute CW structure, and the cellular chain complexes of `E`, of the polyhedron of `M` and of
the polyhedron of `M` relative to `E` form a short exact sequence
(`Topology.RelCWComplex.Subcomplex.shortExact_cellularChainComplexShortComplex`). So do the
ordered simplicial chains `C(L) ⟶ C(M) ⟶ C(M, L)`
(`TauCeti.relativeOrderedSimplicialChainComplexShortComplex_shortExact`). This file shows that the
cellular identifications of the three terms form an isomorphism of these short complexes, so that
the two connecting morphisms correspond (Hatcher, Section 2.2).

The first term needs a comparison: `E` carries the CW structure of a subcomplex of the polyhedron
of `M`, whose cells are the cells of the polyhedron of `M` that lie in `L`, whereas
`TauCeti.cellularChainComplexRealizationSubcomplexIso K R L` is stated for the polyhedron of `L`
as a subcomplex of `|K|`. The two structures have the same characteristic maps, so the identity is
cellular in both directions and induces an isomorphism of cellular chain complexes
(`TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso`). The square of the inclusions
follows from `TauCeti.cellularChainComplexRealizationSubcomplexIso_hom_comp_ι` for `L` and `M`,
since the inclusion of the chains supported on `M` into all chains is a monomorphism, and the
square of the projections is
`TauCeti.cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom`. The
correspondence of the connecting morphisms is then Mathlib's
`HomologicalComplex.HomologySequence.δ_naturality`.

## Main definitions and results

* `TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso K h R`: the cellular chain complexes
  of the polyhedron of `L` with its structure as a subcomplex of the polyhedron of `M` and with
  its structure as a subcomplex of `|K|` are isomorphic, by the chain maps of the identity.
* `TauCeti.cellularChainComplexMap_inclusion_comp_cellularChainComplexRealizationSubcomplexIso_hom`:
  the square of the inclusions.
* `TauCeti.cellularChainComplexShortComplexRealizationIso K h R`: the isomorphism from the short
  complex of cellular chain complexes of `E ⊆ |M|` to
  `TauCeti.relativeOrderedSimplicialChainComplexShortComplex R h`.
* `TauCeti.realizationSubcomplexOfLE_δ_comp_homologyMap`: the connecting morphism of the
  cellular short exact sequence, followed by the identification of the homology of `E` with that
  of `C(L)`, is the identification of the relative homology followed by the connecting morphism of
  `C(L) ⟶ C(M) ⟶ C(M, L)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair in simplicial homology) and Section 2.2 (cellular homology of a CW pair).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe v u

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- The identity of the polyhedron of `L`, written as the inclusion of a set into an equal set, is
cellular from its CW structure as the subcomplex
`AbstractSimplicialComplex.realizationSubcomplexOfLE K h` of the polyhedron of `M` to its CW
structure as a subcomplex of `|K|`: both have the characteristic maps of `|K|`. -/
theorem isCellular_inclusion_realizationSubcomplexOfLE_realizationSubcomplex :
    letI := realizationCWComplex K
    IsCellular (realizationSubcomplexOfLE K h : Set (Realization K))
      (realizationSubcomplex K L : Set (Realization K))
      (TopCat.ofHom (ContinuousMap.inclusion (coe_realizationSubcomplexOfLE K h).le)) :=
  letI := realizationCWComplex K
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun n i ↦
    ⟨⟨i.val.val, by simpa only [realizationSubcomplexOfLE_I, mem_preimage] using i.property⟩,
      fun _ _ _ ↦ rfl⟩

/-- The identity of the polyhedron of `L`, written as the inclusion of a set into an equal set, is
cellular from its CW structure as a subcomplex of `|K|` to its CW structure as the subcomplex
`AbstractSimplicialComplex.realizationSubcomplexOfLE K h` of the polyhedron of `M`: both have the
characteristic maps of `|K|`. -/
theorem isCellular_inclusion_realizationSubcomplex_realizationSubcomplexOfLE :
    letI := realizationCWComplex K
    IsCellular (realizationSubcomplex K L : Set (Realization K))
      (realizationSubcomplexOfLE K h : Set (Realization K))
      (TopCat.ofHom (ContinuousMap.inclusion (coe_realizationSubcomplexOfLE K h).ge)) :=
  letI := realizationCWComplex K
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun n i ↦
    ⟨⟨⟨i.val, (mem_realizationSubcomplex_I_iff _).2
        (h ((mem_realizationSubcomplex_I_iff _).1 i.property))⟩,
      by simpa only [realizationSubcomplexOfLE_I, mem_preimage] using i.property⟩,
      fun _ _ _ ↦ rfl⟩

variable {A : Type*} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A]

/-- The cellular chain complexes of the polyhedron of `L`, with its CW structure as the subcomplex
`AbstractSimplicialComplex.realizationSubcomplexOfLE K h` of the polyhedron of `M` and with its CW
structure as a subcomplex of `|K|`, are isomorphic by the cellular chain maps of the identity. -/
def cellularChainComplexRealizationSubcomplexOfLEIso (R : A) :
    letI := realizationCWComplex K
    cellularChainComplex (realizationSubcomplexOfLE K h : Set (Realization K)) R ≅
      cellularChainComplex (realizationSubcomplex K L : Set (Realization K)) R :=
  letI := realizationCWComplex K
  { hom := cellularChainComplexMap _ _
      (isCellular_inclusion_realizationSubcomplexOfLE_realizationSubcomplex K h) R
    inv := cellularChainComplexMap _ _
      (isCellular_inclusion_realizationSubcomplex_realizationSubcomplexOfLE K h) R
    hom_inv_id := by
      rw [← cellularChainComplexMap_comp,
        cellularChainComplexMap_congr _ _ _ (isCellular_id _) (by ext; rfl),
        cellularChainComplexMap_id]
    inv_hom_id := by
      rw [← cellularChainComplexMap_comp,
        cellularChainComplexMap_congr _ _ _ (isCellular_id _) (by ext; rfl),
        cellularChainComplexMap_id] }

/-- The morphism `TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` is the cellular chain
map of the identity of the polyhedron of `L`. -/
theorem cellularChainComplexRealizationSubcomplexOfLEIso_hom (R : A) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationSubcomplexOfLEIso K h R).hom =
      cellularChainComplexMap _ _
        (isCellular_inclusion_realizationSubcomplexOfLE_realizationSubcomplex K h) R :=
  (rfl)

/-- The inverse of `TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` is the cellular
chain map of the identity of the polyhedron of `L`. -/
theorem cellularChainComplexRealizationSubcomplexOfLEIso_inv (R : A) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationSubcomplexOfLEIso K h R).inv =
      cellularChainComplexMap _ _
        (isCellular_inclusion_realizationSubcomplex_realizationSubcomplexOfLE K h) R :=
  (rfl)

variable {K} (R : Type u) [Ring R]

/-- The cellular chain map of the inclusion of the polyhedron of `L` into the polyhedron of `M`,
followed by the identification `TauCeti.cellularChainComplexRealizationSubcomplexIso` for `M`, is
the comparison `TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` followed by the
identification for `L` and the inclusion `C(L) ⟶ C(M)` of supported chains. -/
@[reassoc]
theorem cellularChainComplexMap_inclusion_comp_cellularChainComplexRealizationSubcomplexIso_hom :
    letI := realizationCWComplex K
    cellularChainComplexMap (realizationSubcomplexOfLE K h : Set (Realization K))
        (realizationSubcomplex K M : Set (Realization K))
        (realizationSubcomplexOfLE K h).isCellular_inclusion (ModuleCat.of R R) ≫
        (cellularChainComplexRealizationSubcomplexIso K R M).hom =
      (cellularChainComplexRealizationSubcomplexOfLEIso K h (ModuleCat.of R R)).hom ≫
        (cellularChainComplexRealizationSubcomplexIso K R L).hom ≫
          orderedSimplicialChainComplexOnInclusion R h := by
  let := realizationCWComplex K
  rw [← cancel_mono (orderedSimplicialChainComplexOnι R M), Category.assoc, Category.assoc,
    Category.assoc, orderedSimplicialChainComplexOnInclusion_comp_ι,
    cellularChainComplexRealizationSubcomplexIso_hom_comp_ι,
    cellularChainComplexRealizationSubcomplexIso_hom_comp_ι,
    cellularChainComplexRealizationSubcomplexOfLEIso_hom, ← cellularChainComplexMap_comp_assoc,
    ← cellularChainComplexMap_comp_assoc]
  -- Both composites are the inclusion of the polyhedron of `L` into `|K|`.
  exact congrArg (· ≫ _) (cellularChainComplexMap_congr _ _ _ _ (by ext; rfl) _)

variable (K)

/-- The isomorphism from the short complex `C(E) ⟶ C(|M|) ⟶ C(|M|, E)` of cellular chain
complexes of the polyhedron `E` of `L` as a subcomplex of the polyhedron of `M` to the short
complex `C(L) ⟶ C(M) ⟶ C(M, L)` of ordered simplicial chain complexes. Its components are
`TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` followed by
`TauCeti.cellularChainComplexRealizationSubcomplexIso` for `L`, then
`TauCeti.cellularChainComplexRealizationSubcomplexIso` for `M`, and
`TauCeti.cellularChainComplexRealizationPairIso`. -/
def cellularChainComplexShortComplexRealizationIso :
    letI := realizationCWComplex K
    (realizationSubcomplexOfLE K h).cellularChainComplexShortComplex (ModuleCat.of R R) ≅
      relativeOrderedSimplicialChainComplexShortComplex (K := K) R h :=
  letI := realizationCWComplex K
  ShortComplex.isoMk
    (cellularChainComplexRealizationSubcomplexOfLEIso K h (ModuleCat.of R R) ≪≫
      cellularChainComplexRealizationSubcomplexIso K R L)
    (cellularChainComplexRealizationSubcomplexIso K R M)
    (cellularChainComplexRealizationPairIso K R h)
    (by
      simp only [Iso.trans_hom, Category.assoc]
      exact (cellularChainComplexMap_inclusion_comp_cellularChainComplexRealizationSubcomplexIso_hom
        h R).symm)
    (cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom K R h).symm

/-- The first component of `TauCeti.cellularChainComplexShortComplexRealizationIso` is
`TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` followed by
`TauCeti.cellularChainComplexRealizationSubcomplexIso` for `L`. -/
theorem cellularChainComplexShortComplexRealizationIso_hom_τ₁ :
    (cellularChainComplexShortComplexRealizationIso K h R).hom.τ₁ =
      (cellularChainComplexRealizationSubcomplexOfLEIso K h (ModuleCat.of R R)).hom ≫
        (cellularChainComplexRealizationSubcomplexIso K R L).hom :=
  (rfl)

/-- The second component of `TauCeti.cellularChainComplexShortComplexRealizationIso` is
`TauCeti.cellularChainComplexRealizationSubcomplexIso` for `M`. -/
theorem cellularChainComplexShortComplexRealizationIso_hom_τ₂ :
    (cellularChainComplexShortComplexRealizationIso K h R).hom.τ₂ =
      (cellularChainComplexRealizationSubcomplexIso K R M).hom :=
  (rfl)

/-- The third component of `TauCeti.cellularChainComplexShortComplexRealizationIso` is
`TauCeti.cellularChainComplexRealizationPairIso`. -/
theorem cellularChainComplexShortComplexRealizationIso_hom_τ₃ :
    (cellularChainComplexShortComplexRealizationIso K h R).hom.τ₃ =
      (cellularChainComplexRealizationPairIso K R h).hom :=
  (rfl)

/-- **The cellular identifications carry the connecting morphism of a subcomplex to that of the
relative ordered chains.** For `L ≤ M`, the connecting morphism `Hₙ₊₁(|M|, |L|) ⟶ Hₙ(|L|)` of the
short exact sequence of cellular chain complexes of the polyhedron of `L` as a subcomplex of the
polyhedron of `M`, followed by the identification of the cellular homology of the polyhedron of
`L` with the homology of `C(L)` (`TauCeti.cellularChainComplexRealizationSubcomplexOfLEIso` then
`TauCeti.cellularChainComplexRealizationSubcomplexIso`), is the identification
`TauCeti.cellularChainComplexRealizationPairIso` of the relative homology followed by the
connecting morphism of the short exact sequence `C(L) ⟶ C(M) ⟶ C(M, L)`. -/
@[reassoc]
theorem realizationSubcomplexOfLE_δ_comp_homologyMap (n : ℕ) :
    letI := realizationCWComplex K
    ((realizationSubcomplexOfLE K h).shortExact_cellularChainComplexShortComplex
          (ModuleCat.of R R)).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap
          ((cellularChainComplexRealizationSubcomplexOfLEIso K h (ModuleCat.of R R)).hom ≫
            (cellularChainComplexRealizationSubcomplexIso K R L).hom) n =
      HomologicalComplex.homologyMap (cellularChainComplexRealizationPairIso K R h).hom (n + 1) ≫
        (relativeOrderedSimplicialChainComplexShortComplex_shortExact (K := K) R h).δ
          (n + 1) n rfl :=
  letI := realizationCWComplex K
  HomologicalComplex.HomologySequence.δ_naturality
    (cellularChainComplexShortComplexRealizationIso K h R).hom _ _ (n + 1) n rfl

end TauCeti
