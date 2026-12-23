/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CarrierApproximation
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Sperner

/-!
# The chain induced on a finite subdivision has the same relative singular class

Let `K` be a geometric simplicial complex in a real normed space `E`, pure of dimension `n + 1`,
and `L` a finite subdivision of `K`, both with linear orders on their vertices. A relative top
cycle `c` of the vertex scheme of `K` (`PreAbstractSimplicialComplex.relativeTopCycles`) induces
the chain `Geometry.SimplicialComplex.subdivisionChain K L hL c` on `L`, which is a relative top
cycle of the vertex scheme of `L`
(`Geometry.SimplicialComplex.subdivisionChain_mem_relativeTopCycles`).
Read as affine singular chains, both are relative cycles of the pair formed by the realization of
the vertex scheme and the polyhedron of its pseudomanifold boundary. This file shows that the two
relative classes agree, once compared through a continuous map `ψ : |V(L)| → |V(K)|` of the
realizations that commutes with the comparison maps into `E`, such as the homeomorphism
`Geometry.SimplicialComplex.IsSubdivision.vertexSchemeRealizationHomeomorph` through
`|L| = |K|` when `K` is finite too. Such a map sends the polyhedron of the pseudomanifold boundary
of `L` into that of `K`, so it is a map of pairs. This is the invariance of the relative
fundamental class under subdivision that Pardon's proof of Lemma 8.7.4 relies on, for an
arbitrary finite subdivision.

The carrier vertex map `λ` of the subdivision is a simplicial approximation of `ψ`
(`IsSubdivision.isSimplicialApproximation_carrierSimplicialMap`), it sends the pseudomanifold
boundary of `L` into that of `K` (`IsSubdivision.map_pseudomanifoldBoundary_le`), and its chain
map sends the induced chain back to `c` (the oriented Sperner lemma,
`Geometry.SimplicialComplex.map_carrierVertexMap_subdivisionChain`). The relative
simplicial–singular comparison is natural for simplicial approximations
(`IsSimplicialApproximation.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality`),
it is the homology map of the affine singular chain map
(`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap`), and the
identification of relative top cycles with top-degree relative homology is natural
(`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology_relativeTopCyclesMap`). Together
they give the result.

The induced chain and the oriented Sperner lemma have integer coefficients, while the comparison
of relative simplicial with relative singular homology takes its coefficient ring in the universe
of the vertices. So the main theorem moves both relative top cycles to a ring `S` in the universe
of `E` along a ring isomorphism `e : ℤ ≃+* S`, such as `ULift.ringEquiv.symm`
(`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`); the change of coefficients commutes
with the chain map of the carrier vertex map
(`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv_relativeTopCyclesMap`).

## Main definitions

* `Geometry.SimplicialComplex.IsSubdivision.realizationPolyhedronPairHom`: the map of pairs
  `(|V(L)|, |∂V(L)|) ⟶ (|V(K)|, |∂V(K)|)` given by such a map `ψ`.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.realizationToAmbient_mem_biUnion_pseudomanifoldBoundary`
  — a point of `|V(L)|` over the pseudomanifold boundary of `L` has its image in `E` in the convex
  hull of a face of the pseudomanifold boundary of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.support_mem_pseudomanifoldBoundary`: a point of
  `|V(L)|` over the pseudomanifold boundary of `L` has its image in `|V(K)|` over the
  pseudomanifold boundary of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain`:
  the map of pairs sends the relative singular class of the affine chain of the induced chain to
  that of `c`, with coefficients in any ring `S` in the universe of `E` with a ring
  isomorphism `ℤ ≃+* S`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
* [J. R. Munkres, *Elements of Algebraic Topology*][Munkres1984], §17.
-/

public section

noncomputable section

universe u

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti CategoryTheory

namespace Geometry.SimplicialComplex

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {k : ℕ}

/-- Let `L` be a locally finite subdivision of a geometric complex `K` that is pure of dimension
`k`. If the barycentric support of a point `x` of the realization of the vertex scheme of `L` is a
face of the pseudomanifold boundary of that vertex scheme, then the image of `x` in `E` lies in
the convex hull of a face of the pseudomanifold boundary of `K`. -/
theorem IsSubdivision.realizationToAmbient_mem_biUnion_pseudomanifoldBoundary
    (h : L.IsSubdivision K) (hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hK : K.IsPure k) {x : Realization L.vertexScheme}
    (hx : x.val.support ∈ L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k) :
    L.realizationToAmbient x ∈ ⋃ ρ ∈ K.pseudomanifoldBoundary k, convexHull ℝ (ρ : Set E) := by
  have hσL : x.val.support ∈ L.vertexScheme := pseudomanifoldBoundary_le _ k hx
  rw [Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff,
    h.mem_pseudomanifoldBoundary_iff hLf hK (mem_vertexScheme_iff.1 hσL)] at hx
  exact hx ((realizationToAmbient_mem_convexHull_map_iff ⟨_, hσL⟩ x).2 subset_rfl)

/-- **Points over the pseudomanifold boundary.** Let `L` be a locally finite subdivision of a
geometric complex `K` that is pure of dimension `k`, and let `x` and `y` be points of the
realizations of the vertex schemes of `L` and of `K` with the same image in `E`. If the
barycentric support of `x` is a face of the pseudomanifold boundary of the vertex scheme of `L`,
then that of `y` is a face of the pseudomanifold boundary of the vertex scheme of `K`. -/
theorem IsSubdivision.support_mem_pseudomanifoldBoundary (h : L.IsSubdivision K)
    (hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    {x : Realization L.vertexScheme} {y : Realization K.vertexScheme}
    (hxy : K.realizationToAmbient y = L.realizationToAmbient x)
    (hx : x.val.support ∈ L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k) :
    y.val.support ∈ K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k := by
  -- The image of `x` lies in the convex hull of a face `ρ` of the boundary of `K`, and then the
  -- support of `y` is a subset of the face of the vertex scheme that `ρ` gives.
  obtain ⟨ρ, hρ, hpρ⟩ :=
    Set.mem_iUnion₂.1 (h.realizationToAmbient_mem_biUnion_pseudomanifoldBoundary hLf hK hx)
  have hρK : ρ ∈ K.faces := pseudomanifoldBoundary_le _ k hρ
  rw [← hxy, realizationToAmbient_mem_convexHull_face_iff ⟨ρ, hρK⟩] at hpρ
  have hρ' : (K.vertexSchemeFaceEquiv.symm ⟨ρ, hρK⟩).val ∈
      K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k := by
    rwa [Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff,
      map_vertexSchemeFaceEquiv_symm_apply_coe]
  exact (isRelLowerSet_faces _ hρ').2 hpρ (support_nonempty K.vertexScheme y)

/-- Let `L` be a locally finite subdivision of a geometric complex `K` that is pure of dimension
`k`, and `ψ : |V(L)| → |V(K)|` a continuous map between the realizations of the vertex schemes
that commutes with the comparison maps into `E`, such as
`IsSubdivision.vertexSchemeRealizationHomeomorph`. Then `ψ` is a map of pairs from the realization
of the vertex scheme of `L` and the polyhedron of its pseudomanifold boundary to the same pair
for `K`. -/
def IsSubdivision.realizationPolyhedronPairHom (h : L.IsSubdivision K)
    (hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x) :
    realizationPolyhedronPair L.vertexScheme
        (pseudomanifoldBoundary_le L.vertexScheme.toPreAbstractSimplicialComplex k) ⟶
      realizationPolyhedronPair K.vertexScheme
        (pseudomanifoldBoundary_le K.vertexScheme.toPreAbstractSimplicialComplex k) :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨ψ x.val, mem_realizationPolyhedron.2 (support_mem K.vertexScheme _)⟩,
      (ψ.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    fun _ hx ↦
      mem_realizationPolyhedron.2 <|
        h.support_mem_pseudomanifoldBoundary hLf hK (hψ _) (mem_realizationPolyhedron.1 hx)

theorem IsSubdivision.realizationPolyhedronPairHom_def (h : L.IsSubdivision K)
    (hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x) :
    h.realizationPolyhedronPairHom hLf hK ψ hψ =
      TopPair.ofInclusionMap _ _
        ⟨fun x ↦ ⟨ψ x.val, mem_realizationPolyhedron.2 (support_mem K.vertexScheme _)⟩,
          (ψ.continuous.comp continuous_subtypeVal).subtype_mk _⟩
        fun _ hx ↦
          mem_realizationPolyhedron.2 <|
            h.support_mem_pseudomanifoldBoundary hLf hK (hψ _) (mem_realizationPolyhedron.1 hx) :=
  (rfl)

/-- The map of pairs `IsSubdivision.realizationPolyhedronPairHom` sends a point to its image
under `ψ`. -/
@[simp]
theorem IsSubdivision.coe_realizationPolyhedronPairHom_fst_apply (h : L.IsSubdivision K)
    (hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x)
    (x : realizationPolyhedron L.vertexScheme L.vertexScheme.toPreAbstractSimplicialComplex) :
    (TopPair.Hom.fst (h.realizationPolyhedronPairHom hLf hK ψ hψ) x).val = ψ x.val := by
  rw [realizationPolyhedronPairHom_def, TopPair.ofInclusionMap_fst_apply, ContinuousMap.coe_mk]

end Pair

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {n : ℕ} [LinearOrder K.vertices] [LinearOrder L.vertices]

/-- **The induced chain on a finite subdivision has the same relative singular class.** Let `K` be
a geometric complex in a real normed space, pure of dimension `n + 1`, and `L` a finite
subdivision of `K`, both with linear orders on their vertices. Let `ψ : |V(L)| → |V(K)|` be a
continuous map between the realizations of the vertex schemes that commutes with the comparison
maps into the ambient space, such as `IsSubdivision.vertexSchemeRealizationHomeomorph` when `K`
is finite too. Let `e : ℤ ≃+* S` be a ring isomorphism onto a ring `S` in the universe of the
ambient space, such as `ULift.ringEquiv.symm`. For a relative top cycle `c` of the vertex scheme
of `K`, with integer coefficients, move the coefficients of `c` and of `subdivisionChain K L hL c`
to `S` by `e` (`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`), read their classes in
top-degree relative homology (`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`), and
map them to relative singular homology by the affine singular chain map, which reads each simplex
as its affine singular simplex. Then the map of pairs `IsSubdivision.realizationPolyhedronPairHom`
given by `ψ`, from `|V(L)|` and the polyhedron of its pseudomanifold boundary to the same pair for
`K`, sends the class of the affine chain of `subdivisionChain K L hL c` to that of the affine
chain of `c`. -/
theorem IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain {S : Type u} [Ring S]
    (e : ℤ ≃+* S) (h : L.IsSubdivision K) (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hc : c ∈ K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ (n + 1)) :
    TopPair.singularHomologyMap
        (h.realizationPolyhedronPairHom (locallyFinite_convexHull_of_finite hL) hK ψ hψ)
        (ModuleCat.of S S) (n + 1)
        (HomologicalComplex.homologyMap (relativeAffineSingularChainMap S
            (pseudomanifoldBoundary_le L.vertexScheme.toPreAbstractSimplicialComplex (n + 1)))
          (n + 1) (relativeTopCyclesEquivHomology le_rfl
            (fun _ => (isPure_vertexScheme_iff.2
              (h.isPure (locallyFinite_convexHull_of_finite hL) hK)).card_le)
            (L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCyclesAddEquiv e (n + 1)
              ⟨subdivisionChain K L hL c, subdivisionChain_mem_relativeTopCycles h hK hL hc⟩))) =
      HomologicalComplex.homologyMap (relativeAffineSingularChainMap S
          (pseudomanifoldBoundary_le K.vertexScheme.toPreAbstractSimplicialComplex (n + 1)))
        (n + 1) (relativeTopCyclesEquivHomology le_rfl
          (fun _ => (isPure_vertexScheme_iff.2 hK).card_le)
          (K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCyclesAddEquiv e (n + 1)
            ⟨c, hc⟩)) := by
  have hLf := locallyFinite_convexHull_of_finite hL
  have hKm : L.vertexScheme.toPreAbstractSimplicialComplex.map h.carrierSimplicialMap ≤
      K.vertexScheme.toPreAbstractSimplicialComplex := h.carrierSimplicialMap.map_le
  have hB : (L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (n + 1)).map
        h.carrierSimplicialMap ≤
      K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (n + 1) :=
    h.map_pseudomanifoldBoundary_le hLf hK
  have hl : h.carrierSimplicialMap.IsSimplicialApproximation ψ :=
    h.isSimplicialApproximation_carrierSimplicialMap hψ
  -- The chain map of the carrier vertex map sends the induced chain back to `c`.
  have hzc : relativeTopCyclesMap ℤ hKm hB
      ⟨subdivisionChain K L hL c, subdivisionChain_mem_relativeTopCycles h hK hL hc⟩ = ⟨c, hc⟩ := by
    refine Subtype.ext ?_
    rw [coe_relativeTopCyclesMap_apply]
    have hmap : addSingletonsMap (⇑h.carrierSimplicialMap) hKm =
        addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le :=
      DFunLike.coe_injective (by
        rw [coe_addSingletonsMap, coe_addSingletonsMap, h.coe_carrierSimplicialMap])
    rw [hmap]
    exact map_carrierVertexMap_subdivisionChain h hK hL c
  rw [← relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    ← relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap, ← hzc,
    relativeTopCyclesAddEquiv_relativeTopCyclesMap,
    relativeTopCyclesEquivHomology_relativeTopCyclesMap (g := h.carrierSimplicialMap) le_rfl le_rfl
      _ _ hKm hB]
  exact (ConcreteCategory.congr_hom
    (hl.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality
      S hKm hB (h.realizationPolyhedronPairHom hLf hK ψ hψ)
      (h.coe_realizationPolyhedronPairHom_fst_apply hLf hK ψ hψ) (n + 1)) _).symm

end Geometry.SimplicialComplex

end
