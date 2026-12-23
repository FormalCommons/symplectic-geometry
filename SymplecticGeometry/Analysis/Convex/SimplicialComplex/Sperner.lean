/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Carrier
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# The carrier vertex map on the chain induced on a subdivision

Let `K` and `L` be geometric simplicial complexes in a real normed space `E`, with linear orders on
their vertices, `L` finite with `|L| ⊆ |K|`, and let `λ = carrierVertexMap` send each vertex of `L`
to a vertex of its carrier in `K`. Assume that `λ` sends faces of `L` to faces of `K`, as it does
when `L` subdivides `K` (`Geometry.SimplicialComplex.IsSubdivision.carrierSimplicialMap`).

This file studies the image under the ordered chain map of `λ` (through
`PreAbstractSimplicialComplex.addSingletonsMap`) of the chain
`Geometry.SimplicialComplex.subdivisionChain K L hL c` induced on `L` by an `(n + 1)`-chain `c`
of `K`. This composite is the algebraic subdivision followed by a simplicial approximation of the
identity. When `L` subdivides `K` and `K` is pure of dimension `n + 1`, the oriented form of
Sperner's lemma says that it is the identity.

## Main results

* `Geometry.SimplicialComplex.map_carrierVertexMap_subdivisionChain_single`: for an
  `(n + 1)`-simplex `σ` of `K`, the image of the chain induced by `σ` is a multiple of `σ`. Each
  simplex of `L` in the support of the induced chain lies in the convex hull of `σ`, so `λ` sends
  its vertices into `σ`; its image is then `0` or `±σ`.

The proof adapts that of Tau Ceti's
`TauCeti.OrderedSimplicialChain.subset_of_mem_support_map_subdivision`, for the abstract
subdivision operator `TauCeti.subdivision`, to the geometric `subdivisionChain` and
`carrierVertexMap`. It closes, as the first step of the proof of
`TauCeti.OrderedSimplicialChain.map_comp_subdivision` does, with
`TauCeti.OrderedSimplicialChain.eq_single_of_forall_mem_support_subset`.

## References

* [J. R. Munkres, *Elements of Algebraic Topology*][Munkres1984], §17.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] [LinearOrder L.vertices] {n : ℕ}

/-- **The carrier vertex map on the chain induced by a top simplex.** Let `L` be a finite complex
with `|L| ⊆ |K|` whose faces the carrier vertex map `λ` sends to faces of `K`. For an
`(n + 1)`-simplex `σ` of the vertex scheme of `K`, the ordered chain map of `λ` sends the chain
that `σ` induces on `L` to a multiple of `σ`: its coefficient at every other `(n + 1)`-simplex
of `K` is `0`. For a subdivision `h : L.IsSubdivision K`, take `hLK = h.space_eq.le` and
`hf = h.carrierSimplicialMap.map_le`. -/
theorem map_carrierVertexMap_subdivisionChain_single (hLK : L.space ⊆ K.space)
    (hf : L.vertexScheme.toPreAbstractSimplicialComplex.map (carrierVertexMap hLK) ≤
      K.vertexScheme.toPreAbstractSimplicialComplex)
    (hL : L.faces.Finite)
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    OrderedSimplicialChain.map ℤ (addSingletonsMap (carrierVertexMap hLK) hf) (n + 1)
        (subdivisionChain K L hL (Finsupp.single σ 1)) =
      Finsupp.single σ (OrderedSimplicialChain.map ℤ (addSingletonsMap (carrierVertexMap hLK) hf)
        (n + 1) (subdivisionChain K L hL (Finsupp.single σ 1)) σ) := by
  refine OrderedSimplicialChain.eq_single_of_forall_mem_support_subset fun d hd => ?_
  obtain ⟨t, ht, hdt⟩ :=
    OrderedSimplicialChain.exists_mem_support_val_eq_image_of_mem_support_map hd
  obtain ⟨σ', hσ', htσ⟩ :=
    exists_mem_support_convexHull_subset_of_mem_support_subdivisionChain hL ht
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hσ')] at htσ
  rw [hdt, coe_addSingletonsMap]
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  have hvσ := carrierVertexMap_mem_of_mem_convexHull hLK
    (map_subtype_mem_faces_of_realizationCell σ)
    (htσ (subset_convexHull ℝ _ (Finset.mem_map_of_mem _ hv)))
  obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hvσ
  rw [Function.Embedding.coe_subtype, Subtype.val_inj] at hwv
  exact hwv ▸ hw

end Geometry.SimplicialComplex

end
