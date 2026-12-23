/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Carrier
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.SubdivisionChainFace
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# The carrier vertex map on the chain induced on a subdivision

Let `K` and `L` be geometric simplicial complexes in a real normed space `E`, with linear orders on
their vertices, `L` finite with `|L| ⊆ |K|`, and let `λ = carrierVertexMap` send each vertex of `L`
to a vertex of its carrier in `K`. Assume that `λ` sends faces of `L` to faces of `K`, as it does
when `L` subdivides `K` (`Geometry.SimplicialComplex.IsSubdivision.map_carrierVertexMap_le`).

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
* `Geometry.SimplicialComplex.map_carrierVertexMap_subdivisionChain`: the oriented Sperner
  lemma. When `L` subdivides `K` and `K` is pure of dimension `n + 1`, the image of
  `subdivisionChain K L hL c` is `c`.

The oriented Sperner lemma is proved for the chains `single σ 1` by induction on `n`. The image
of the induced chain is `single σ a` by the first result. The chain map commutes with the
boundary, and the boundary of the induced chain is a sum over the facets `ρ` of `σ` of
the chains induced on the parts of `L` over the closed simplices of `ρ`
(`Geometry.SimplicialComplex.boundary_subdivisionChain_single`; in dimension `1`, of the vertices
of `σ` read in `L`, `Geometry.SimplicialComplex.boundary_subdivisionChain_single_zero`). Since
the carrier vertex map commutes with the inclusions of these parts
(`Geometry.SimplicialComplex.inclusion_carrierVertexMap`), the induction hypothesis, applied to the
restrictions of `K` and `L` to the closed simplex of each `ρ`, shows that the boundary of
`single σ a` is that of `single σ 1`, so `a = 1` by
`TauCeti.OrderedSimplicialChain.boundary_single_eq_zero_iff`. Linearity gives every chain `c`.
This adapts the proof of Tau Ceti's `TauCeti.OrderedSimplicialChain.map_comp_subdivision`,
which shows the analogous identity for the abstract subdivision operator `TauCeti.subdivision`
and a vertex map sending each barycenter into its face, by the same comparison of boundaries;
here the induction runs over the restrictions to the faces of `σ` instead of through the
subdivision of the boundary.

The proof of the first result adapts that of Tau Ceti's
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
`hf = h.map_carrierVertexMap_le`. -/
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

/-- A `0`-cell of the vertex scheme of a subdivision `L` of `K` whose point is a vertex `ρ` of `K`
goes to `ρ` under the ordered chain map of the carrier vertex map. -/
theorem map_carrierVertexMap_single_vertexCell (h : L.IsSubdivision K)
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      0) (a : ℤ) :
    OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) 0
        (Finsupp.single (h.vertexCell ρ) a) = Finsupp.single ρ a := by
  have hc : (↑(h.vertexCell ρ).val.val : Set L.vertices).Subsingleton :=
    Finset.card_le_one_iff_subsingleton.mp (h.vertexCell ρ).property.le
  rw [OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (hc.strictMonoOn _)]
  congr 1
  refine RealizationCell.ext (Finset.map_injective (Function.Embedding.subtype _) ?_)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (h.vertexCell ρ).property
  have hvρ := h.map_subtype_vertexCell ρ
  rw [hv, Finset.map_singleton, Function.Embedding.coe_subtype] at hvρ
  have hvK : (v : E) ∈ K.vertices := by
    obtain ⟨w, -, hw⟩ := Finset.mem_map.1 (hvρ ▸ Finset.mem_singleton_self (v : E))
    exact hw ▸ w.property
  rw [RealizationCell.val_val_map, hv, Finset.image_singleton, Finset.map_singleton,
    Function.Embedding.coe_subtype, coe_addSingletonsMap,
    coe_carrierVertexMap_of_mem_vertices _ hvK, hvρ]

/-- Let `L` be a finite subdivision of `K` and `ρ` a `(k + 1)`-simplex of the vertex scheme of
`K`. If the ordered chain map of the carrier vertex map of the part of `L` over the closed simplex
of `ρ` sends the chain induced there by each `(k + 1)`-simplex back to it, then the ordered chain
map of the carrier vertex map of `L` sends `faceSubdivisionChain K L hL ρ` to `ρ`. -/
private theorem map_carrierVertexMap_faceSubdivisionChain (h : L.IsSubdivision K)
    (hL : L.faces.Finite) {k : ℕ}
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1))
    (ih : letI := subcomplexLinearOrder (restrictConvexHull_le (K := K)
        (B := convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
      letI := subcomplexLinearOrder (restrictConvexHull_le (K := L) (B := (K.restrictConvexHull
        (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :
          Set E))).space))
      ∀ ρ' : RealizationCell (addSingletons (K.restrictConvexHull (convexHull ℝ
          (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).vertices
          (K.restrictConvexHull (convexHull ℝ
            (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :
              Set E))).vertexScheme.toPreAbstractSimplicialComplex) (k + 1),
        OrderedSimplicialChain.map ℤ (addSingletonsMap (carrierVertexMap
            (h.restrictConvexHull restrictConvexHull_le).space_eq.le)
            (h.restrictConvexHull restrictConvexHull_le).map_carrierVertexMap_le) (k + 1)
          (subdivisionChain _ _ (hL.subset fun _ hs => restrictConvexHull_le hs)
            (Finsupp.single ρ' 1)) = Finsupp.single ρ' 1) :
    OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (k + 1)
        (faceSubdivisionChain K L hL ρ) = Finsupp.single ρ 1 := by
  -- The vertex orders of `faceSubdivisionChain`.
  let := subcomplexLinearOrder (restrictConvexHull_le (K := K)
    (B := convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
  let := subcomplexLinearOrder (restrictConvexHull_le (K := L) (B := (K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space))
  have hKρ : K.restrictConvexHull
      (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) ≤ K :=
    restrictConvexHull_le
  have hLρ : L.restrictConvexHull (K.restrictConvexHull
      (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :
        Set E))).space ≤ L :=
    restrictConvexHull_le
  have hρ := h.restrictConvexHull hKρ
  -- The carrier vertex map commutes with the inclusions.
  have hcomp :
      (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le).comp
          (addSingletonsMap (vertexSchemeInclusion hLρ) (vertexSchemeInclusion hLρ).map_le) =
        (addSingletonsMap (vertexSchemeInclusion hKρ) (vertexSchemeInclusion hKρ).map_le).comp
          (addSingletonsMap (carrierVertexMap hρ.space_eq.le) hρ.map_carrierVertexMap_le) :=
    DFunLike.ext _ _ fun v => by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
        coe_addSingletonsMap, coe_vertexSchemeInclusion]
      exact (inclusion_carrierVertexMap hKρ hLρ _ _ v).symm
  have hρ' := map_subtype_realizationCellOfMemFaces (L := K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
    (mem_restrictConvexHull_faces.2 ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩)
    (by rw [Finset.card_map, ρ.property])
  have hmono := strictMono_addSingletonsMap
    (by rw [coe_vertexSchemeInclusion]; exact strictMono_inclusion_subcomplexLinearOrder hKρ)
    (vertexSchemeInclusion hKρ).map_le
  rw [faceSubdivisionChain_def, ← LinearMap.comp_apply, ← OrderedSimplicialChain.map_comp, hcomp,
    OrderedSimplicialChain.map_comp, LinearMap.comp_apply, ih,
    OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (hmono.strictMonoOn _)]
  congr 1
  refine RealizationCell.ext (Finset.map_injective (Function.Embedding.subtype _) ?_)
  rw [map_subtype_map_addSingletonsMap_vertexSchemeInclusion, hρ']

/-- If the ordered chain map of the carrier vertex map takes the boundary of the chain induced by
an `(n + 1)`-simplex `σ` to the boundary of `σ`, it takes that chain to `σ`. -/
private theorem map_carrierVertexMap_subdivisionChain_single_of_boundary (h : L.IsSubdivision K)
    (hL : L.faces.Finite)
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (hb : OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) n
        (OrderedSimplicialChain.boundary ℤ n (subdivisionChain K L hL (Finsupp.single σ 1))) =
      OrderedSimplicialChain.boundary ℤ n (Finsupp.single σ 1)) :
    OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (n + 1)
        (subdivisionChain K L hL (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
  have hs := map_carrierVertexMap_subdivisionChain_single h.space_eq.le
    h.map_carrierVertexMap_le hL σ
  obtain ⟨a, ha⟩ : ∃ a, OrderedSimplicialChain.map ℤ
      (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (n + 1)
      (subdivisionChain K L hL (Finsupp.single σ 1)) = Finsupp.single σ a := ⟨_, hs⟩
  rw [← LinearMap.comp_apply, ← OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply,
    ha] at hb
  have h0 := (OrderedSimplicialChain.boundary_single_eq_zero_iff ℤ σ (a - 1)).1
    (by rw [Finsupp.single_sub, map_sub, hb, sub_self])
  rw [ha, sub_eq_zero.1 h0]

/-- The ordered chain map of the carrier vertex map sends the chain that an `(n + 1)`-simplex `σ`
of a pure complex `K` of dimension `n + 1` induces on a finite subdivision back to `σ`. -/
private theorem map_carrierVertexMap_subdivisionChain_single_eq (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (n + 1)
        (subdivisionChain K L hL (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
  induction n generalizing K L with
  | zero =>
    refine map_carrierVertexMap_subdivisionChain_single_of_boundary h hL σ ?_
    rw [boundary_subdivisionChain_single_zero h hK hL σ, map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single (OrderedSimplicialChain.boundary ℤ 0 _)]
    exact Finsupp.sum_congr fun ρ _ => map_carrierVertexMap_single_vertexCell h ρ _
  | succ m ih =>
    refine map_carrierVertexMap_subdivisionChain_single_of_boundary h hL σ ?_
    rw [boundary_subdivisionChain_single h hK hL σ, map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single (OrderedSimplicialChain.boundary ℤ (m + 1) _)]
    refine Finsupp.sum_congr fun ρ _ => ?_
    -- The vertex orders of `faceSubdivisionChain K L hL ρ`, for the induction hypothesis.
    let := subcomplexLinearOrder (restrictConvexHull_le (K := K)
      (B := convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
    let := subcomplexLinearOrder (restrictConvexHull_le (K := L) (B := (K.restrictConvexHull
      (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space))
    rw [map_zsmul, map_carrierVertexMap_faceSubdivisionChain h hL ρ fun ρ' =>
        ih (h.restrictConvexHull restrictConvexHull_le) (isPure_restrictConvexHull_convexHull
          (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property])) _ ρ',
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The oriented Sperner lemma.** Let `L` be a finite subdivision of a geometric complex `K` that
is pure of dimension `n + 1`, both with linear orders on their vertices. The ordered chain map of
the carrier vertex map, a simplicial approximation of the identity, sends the chain
`subdivisionChain K L hL c` induced on `L` by an `(n + 1)`-chain `c` of `K` back to `c`.

At an `(n + 1)`-simplex `σ` of `K`, this says that the `(n + 1)`-simplices `t` of `L` inside `σ`
whose vertices the carrier vertex map sends onto those of `σ`, each counted with the sign
comparing the orientation of `t` with that of `σ` times the sign of the reordering of its image
vertices, add up to `1`. -/
theorem map_carrierVertexMap_subdivisionChain (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    (c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)) :
    OrderedSimplicialChain.map ℤ
        (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (n + 1)
        (subdivisionChain K L hL c) = c := by
  have : OrderedSimplicialChain.map ℤ
      (addSingletonsMap (carrierVertexMap h.space_eq.le) h.map_carrierVertexMap_le) (n + 1) ∘ₗ
        subdivisionChain K L hL = LinearMap.id :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring
      (map_carrierVertexMap_subdivisionChain_single_eq h hK hL σ)
  exact LinearMap.congr_fun this c

end Geometry.SimplicialComplex

end
