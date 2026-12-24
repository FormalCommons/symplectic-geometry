/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Cofacets
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Sides
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Cofacet counts and boundaries in subdivisions of pure complexes

Let `L` be a locally finite subdivision of a geometric simplicial complex `K` that is pure of
dimension `k`, and let `τ` be a `(k - 1)`-simplex of `L`, a face with `k` vertices. This file
counts the `k`-simplices of `L` that contain `τ`, its cofacets
(`PreAbstractSimplicialComplex.cofacets`):

* if the convex hull of `τ` lies in that of a `(k - 1)`-simplex `ρ` of `K`, then `τ` has as many
  cofacets in `L` as `ρ` has in `K`;
* otherwise `τ` has exactly two cofacets in `L`.

Hence if every `(k - 1)`-simplex of `K` lies in one or two `k`-simplices, so does every
`(k - 1)`-simplex of `L`. Read on the vertex schemes, this is the condition `ncard_cofacets` of
`PreAbstractSimplicialComplex.IsPseudomanifold`. The converse holds too: each `(k - 1)`-simplex
`ρ` of `K` has its cofacet count read off a `(k - 1)`-simplex of `L` whose convex hull lies in
that of `ρ`, which exists because the `(k - 1)`-simplices of `L` inside the convex hull of `ρ`
cover it.

The convex hull of each `k`-simplex `t` of `L` lies in that of exactly one `k`-simplex `σ` of `K`:
the open simplex of `t` lies in that of `σ`, which meets the convex hull of no other face of `K`
than those containing `σ`. The cofacets of `τ` in `L` are thus sorted by the `k`-simplex of `K`
whose convex hull contains theirs, and the counts inside one `k`-simplex of `K` are those of
`IsSubdivision.encard_setOf_convexHull_subset_eq_one` and
`IsSubdivision.encard_setOf_convexHull_subset_eq_two`. In the first case, the `k`-simplices of
`K` that receive a cofacet of `τ` are those containing `ρ`, and each receives one: this matches
the cofacets of `τ` with those of `ρ`. In the second
case, a point of the open simplex of `τ` lies in the open simplex of the one `k`-simplex of `K`
that receives the cofacets, and it receives two.

The boundary subcomplex of `L`, as a pseudomanifold of dimension `k`
(`PreAbstractSimplicialComplex.pseudomanifoldBoundary`), is then read off that of `K`: a face of
`L` lies in it exactly when its convex hull lies in the union of the convex hulls of the faces of
the boundary subcomplex of `K`. No condition on the cofacet counts of `K` is needed. A face of
`L` with `k` vertices and one cofacet has its convex hull in that of a face of `K` with `k`
vertices, by the second count, and that face has one cofacet, by the first. Conversely, if the
convex hull of a face `s` of `L` lies in that union, then the centroid of `s`, and so all of its
convex hull, lies in the convex hull of a face `ρ` of `K` with `k` vertices and one cofacet. By
`IsSubdivision.exists_coface_of_convexHull_subset`, the face `s` lies in a face of `L` with `k`
vertices whose convex hull lies in that of `ρ`, and that face has one cofacet by the first count.

The carrier vertex map (`Geometry.SimplicialComplex.carrierVertexMap`) then sends a face `t` of
the boundary subcomplex of `L` into that of `K`: the centroid of `t` lies in the convex hull
of a face `ρ` of the boundary subcomplex of `K`, so its carrier in `K` is a subset of `ρ`,
and the carrier vertex map sends every vertex of `t` into that carrier.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.existsUnique_mem_cofacets_convexHull_subset` and
  `Geometry.SimplicialComplex.IsSubdivision.exists_mem_cofacets_convexHull_subset`: when the
  convex hull of `τ` lies in that of a `(k - 1)`-simplex `ρ` of `K`, each `k`-simplex of `K`
  containing `ρ` has exactly one cofacet of `τ` in its convex hull, and each cofacet of `τ` lies in
  the convex hull of such a `k`-simplex.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_of_convexHull_subset`: the count
  when the convex hull of `τ` lies in that of a `(k - 1)`-simplex `ρ` of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.exists_cofacets_eq_setOf_convexHull_subset`: when
  the convex hull of `τ` lies in that of no `(k - 1)`-simplex of `K`, the cofacets of `τ` are the
  faces of `L` containing `τ` inside one `k`-simplex `σ` of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_two`: the count otherwise.
* `Geometry.SimplicialComplex.IsSubdivision.sOppSide_affineSpan_of_mem_cofacets`: in that case,
  the outer vertices of two distinct cofacets of `τ` lie strictly on opposite sides of the affine
  span of `τ`.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_one_or_two`: every
  `(k - 1)`-simplex of `L` lies in one or two `k`-simplices if those of `K` do.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_vertexScheme_eq_one_or_two`: the same
  on the vertex schemes.
* `Geometry.SimplicialComplex.IsSubdivision.exists_ncard_cofacets_eq`: each `(k - 1)`-simplex of
  `K` has as many cofacets as a `(k - 1)`-simplex of `L` inside its convex hull.
* `Geometry.SimplicialComplex.IsSubdivision.forall_ncard_cofacets_eq_one_or_two_iff` and
  `Geometry.SimplicialComplex.IsSubdivision.forall_ncard_cofacets_vertexScheme_eq_one_or_two_iff`:
  with the converse, every `(k - 1)`-simplex of `L` lies in one or two `k`-simplices exactly when
  every `(k - 1)`-simplex of `K` does, on the complexes and on the vertex schemes.
* `Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_iff`: the faces of the
  boundary subcomplex of `L` are those whose convex hulls lie in the underlying space of the
  boundary subcomplex of `K`.
* `Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff`: the boundary
  subcomplex of the vertex scheme of a geometric complex is that of the complex.
* `Geometry.SimplicialComplex.forall_reflTransGen_facetAdj_vertexScheme_iff`: the top simplices
  of the vertex scheme are connected through codimension-one faces exactly when those of the
  complex are.
* `Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_vertexScheme_iff`: the
  description of the boundary subcomplex of `L` on the vertex schemes.
* `Geometry.SimplicialComplex.IsSubdivision.map_pseudomanifoldBoundary_le`: the carrier vertex map
  sends the boundary subcomplex of the vertex scheme of `L` into that of `K`. Together with
  `PreAbstractSimplicialComplex.SimplicialMap.map_le` for `IsSubdivision.carrierSimplicialMap`,
  these are the two hypotheses of `PreAbstractSimplicialComplex.relativeTopCyclesMap`.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7 (subdivisions of cells, in the proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)).
-/

public section

open Set
open PreAbstractSimplicialComplex (mem_cofacets)

namespace Geometry.SimplicialComplex

section VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The cofacets of a face of the vertex scheme of a geometric complex `K` are as many as those
of the corresponding face of `K`. -/
theorem ncard_cofacets_vertexScheme (K : SimplicialComplex 𝕜 E) (k : ℕ)
    (τ : Finset K.vertices) :
    (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard =
      (K.cofacets k (τ.map (Function.Embedding.subtype (· ∈ K.vertices)))).ncard := by
  classical
  rw [Finset.map_eq_image, Function.Embedding.coe_subtype,
    ← PreAbstractSimplicialComplex.ncard_cofacets_map_image Subtype.val_injective,
    map_val_vertexScheme]

/-- A property of the cofacet counts of the faces with `k` vertices holds on the vertex scheme of
a geometric complex `K` exactly when it holds on `K`. -/
theorem forall_ncard_cofacets_vertexScheme_iff (K : SimplicialComplex 𝕜 E) (k : ℕ)
    (P : ℕ → Prop) :
    (∀ ρ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, ρ.card = k →
      P (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k ρ).ncard) ↔
      ∀ ρ ∈ K.faces, ρ.card = k → P (K.cofacets k ρ).ncard := by
  constructor
  · intro hP ρ hρ hρk
    obtain ⟨ρ', hρ', rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hρ
    rw [← ncard_cofacets_vertexScheme]
    exact hP ρ' hρ' (by rwa [Finset.card_map] at hρk)
  · intro hP ρ hρ hρk
    rw [ncard_cofacets_vertexScheme]
    exact hP _ (mem_vertexScheme_iff.1 hρ) (by rw [Finset.card_map, hρk])

/-- Two faces of the vertex scheme of a geometric complex `K` are joined by a chain of faces with
`k + 1` vertices, consecutive ones sharing a face with `k` vertices, exactly when the corresponding
faces of `K` are. -/
theorem reflTransGen_facetAdj_vertexScheme_iff (K : SimplicialComplex 𝕜 E) (k : ℕ)
    {σ σ' : Finset K.vertices} :
    Relation.ReflTransGen (K.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) σ σ' ↔
      Relation.ReflTransGen (K.FacetAdj k) (σ.map (Function.Embedding.subtype (· ∈ K.vertices)))
        (σ'.map (Function.Embedding.subtype (· ∈ K.vertices))) := by
  classical
  rw [Finset.map_eq_image, Finset.map_eq_image, Function.Embedding.coe_subtype,
    ← PreAbstractSimplicialComplex.reflTransGen_facetAdj_map_image_iff Subtype.val_injective,
    map_val_vertexScheme]

/-- Any two faces with `k + 1` vertices of the vertex scheme of a geometric complex `K` are joined
by a chain of faces with `k + 1` vertices, consecutive ones sharing a face with `k` vertices,
exactly when any two faces of `K` with `k + 1` vertices are: the condition `facets_connected` of
`PreAbstractSimplicialComplex.IsPseudomanifold` holds on the vertex scheme exactly when it holds
on the faces of `K`. -/
theorem forall_reflTransGen_facetAdj_vertexScheme_iff (K : SimplicialComplex 𝕜 E) (k : ℕ) :
    (∀ σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ.card = k + 1 →
      ∀ σ' ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ'.card = k + 1 →
        Relation.ReflTransGen (K.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) σ σ') ↔
      ∀ σ ∈ K.faces, σ.card = k + 1 → ∀ σ' ∈ K.faces, σ'.card = k + 1 →
        Relation.ReflTransGen (K.FacetAdj k) σ σ' := by
  constructor
  · intro hK σ hσ hσk σ' hσ' hσ'k
    obtain ⟨σ, hσK, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ
    obtain ⟨σ', hσ'K, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ'
    rw [Finset.card_map] at hσk hσ'k
    exact (reflTransGen_facetAdj_vertexScheme_iff K k).1 (hK σ hσK hσk σ' hσ'K hσ'k)
  · intro hK σ hσ hσk σ' hσ' hσ'k
    rw [reflTransGen_facetAdj_vertexScheme_iff]
    exact hK _ (mem_vertexScheme_iff.1 hσ) (by rw [Finset.card_map, hσk])
      _ (mem_vertexScheme_iff.1 hσ') (by rw [Finset.card_map, hσ'k])

/-- A face of the vertex scheme of a geometric complex `K` lies in the boundary subcomplex of the
vertex scheme exactly when the corresponding face of `K` lies in the boundary subcomplex of `K`. -/
theorem mem_pseudomanifoldBoundary_vertexScheme_iff (K : SimplicialComplex 𝕜 E) (k : ℕ)
    {σ : Finset K.vertices} :
    σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k ↔
      σ.map (Function.Embedding.subtype (· ∈ K.vertices)) ∈ K.pseudomanifoldBoundary k := by
  rw [vertexScheme_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict fun _ hv =>
      Geometry.SimplicialComplex.mem_vertices.2 (PreAbstractSimplicialComplex.mem_vertices.1 hv),
    PreAbstractSimplicialComplex.mem_restrict_iff_map]

end VertexScheme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {s t t' σ τ ρ : Finset E} {k : ℕ}

/-- **Matching cofacets over a codimension-one face.** Let `L` be a locally finite subdivision of
a pure `k`-dimensional complex `K`, `τ` a face of `L` with `k` vertices, and `ρ` a face of `K` with
`k` vertices whose convex hull contains that of `τ`. For each `k`-simplex `σ` of `K` containing
`ρ`, exactly one `k`-simplex of `L` containing `τ` has its convex hull in that of `σ`. -/
theorem IsSubdivision.existsUnique_mem_cofacets_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k) (hρk : ρ.card = k)
    (hτρ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) (hσ : σ ∈ K.cofacets k ρ) :
    ∃! t, t ∈ L.cofacets k τ ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  obtain ⟨hσ, hσk, hρσ⟩ := mem_cofacets.1 hσ
  obtain ⟨t, ht⟩ := encard_eq_one.1 <| h.encard_setOf_convexHull_subset_eq_one hL
    (hK.maximal_of_card_eq hσ hσk) hτ (by omega) hρσ (by omega) hτρ
  have hmem : ∀ t', t' ∈ L.cofacets k τ ∧ convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (σ : Set E) ↔
      t' ∈ {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} := fun t' => by
    rw [mem_cofacets, hσk]
    exact ⟨fun ⟨⟨ht', ht'k, hτt'⟩, ht'σ⟩ => ⟨ht', ht'k, hτt', ht'σ⟩,
      fun ⟨ht', ht'k, hτt', ht'σ⟩ => ⟨⟨ht', ht'k, hτt'⟩, ht'σ⟩⟩
  refine ⟨t, (hmem t).2 (ht ▸ mem_singleton t), fun t' ht' => ?_⟩
  simpa only [ht, mem_singleton_iff] using (hmem t').1 ht'

/-- Let `L` be a subdivision of a pure `k`-dimensional complex `K`, `τ` a face of `L` with `k`
vertices, and `ρ` a face of `K` with `k` vertices whose convex hull contains that of `τ`. Then the
convex hull of each `k`-simplex of `L` containing `τ` lies in that of a `k`-simplex of `K`
containing `ρ`. -/
theorem IsSubdivision.exists_mem_cofacets_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hτ : τ ∈ L.faces) (hτk : τ.card = k) (hρ : ρ ∈ K.faces) (hρk : ρ.card = k)
    (hτρ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) (ht : t ∈ L.cofacets k τ) :
    ∃ σ ∈ K.cofacets k ρ, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  obtain ⟨ht, -, hτt⟩ := mem_cofacets.1 ht
  obtain ⟨σ, hσ, hσk, htσ⟩ := h.exists_card_eq_convexHull_subset_convexHull hK ht
  -- A point of the open simplex of `τ` lies in the convex hulls of `ρ` and of `σ`, so `ρ ⊆ σ`.
  have hx := L.centroid_mem_intrinsicInterior_convexHull hτ
  have hρσ : ρ ⊆ σ := subset_of_mem_intrinsicInterior_of_convexHull_subset hτ hρ hσ
    (hτk.trans hρk.symm) hτρ hx
    (htσ (convexHull_mono (Finset.coe_subset.2 hτt) (intrinsicInterior_subset hx)))
  exact ⟨σ, mem_cofacets.2 ⟨hσ, hσk, hρσ⟩, htσ⟩

/-- **Cofacets of a subdivision over a codimension-one face.** Let `L` be a locally finite
subdivision of a pure `k`-dimensional complex `K`, `τ` a face of `L` with `k` vertices, and `ρ` a
face of `K` with `k` vertices whose convex hull contains that of `τ`. Then `τ` lies in as many
`k`-simplices of `L` as `ρ` lies in `k`-simplices of `K`. -/
theorem IsSubdivision.ncard_cofacets_eq_of_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k) (hρ : ρ ∈ K.faces) (hρk : ρ.card = k)
    (hτρ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    (L.cofacets k τ).ncard = (K.cofacets k ρ).ncard := by
  have hone := fun σ (hσ : σ ∈ K.cofacets k ρ) =>
    h.existsUnique_mem_cofacets_convexHull_subset hL hK hτ hτk hρk hτρ hσ
  symm
  refine ncard_congr (fun σ hσ => (hone σ hσ).choose) (fun σ hσ => (hone σ hσ).choose_spec.1.1)
    (fun σ σ' hσ hσ' he => ?_) (fun t ht => ?_)
  · -- A cofacet lies in the convex hull of only one `k`-simplex of `K`.
    obtain ⟨ht', htσ⟩ := (hone σ hσ).choose_spec.1
    obtain ⟨ht, htk, -⟩ := mem_cofacets.1 ht'
    obtain ⟨-, htσ'⟩ := (hone σ' hσ').choose_spec.1
    rw [← he] at htσ'
    exact eq_of_convexHull_subset_of_card_eq ht (mem_cofacets.1 hσ).1 (mem_cofacets.1 hσ').1
      (htk.trans (mem_cofacets.1 hσ).2.1.symm) (htk.trans (mem_cofacets.1 hσ').2.1.symm) htσ htσ'
  · obtain ⟨σ, hσ, htσ⟩ := h.exists_mem_cofacets_convexHull_subset hK hτ hτk hρ hρk hτρ ht
    exact ⟨σ, hσ, ((hone σ hσ).choose_spec.2 t ⟨ht, htσ⟩).symm⟩

/-- **Cofacets of a subdivision inside one top simplex.** Let `L` be a subdivision of a pure
`k`-dimensional complex `K`, and `τ` a face of `L` with `k` vertices whose convex hull lies in
that of no face of `K` with `k` vertices. Then there is a `k`-simplex `σ` of `K` whose convex hull
contains that of `τ` and such that the cofacets of `τ` in `L` are exactly the faces of `L` with as
many vertices as `σ` that contain `τ` and whose convex hulls lie in that of `σ`. -/
theorem IsSubdivision.exists_cofacets_eq_setOf_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hρ : ∀ ρ ∈ K.faces, ρ.card = k → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    ∃ σ ∈ K.faces, σ.card = k + 1 ∧ convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) ∧
      L.cofacets k τ = {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} := by
  classical
  obtain ⟨σ, hσ, hσk, hτσ⟩ := h.exists_card_eq_convexHull_subset_convexHull hK hτ
  refine ⟨σ, hσ, hσk, hτσ, ?_⟩
  -- A point of the open simplex of `τ` lies in the open simplex of `σ`, so `σ` is the only
  -- `k`-simplex of `K` whose convex hull contains that of a cofacet of `τ`.
  have hx := L.centroid_mem_intrinsicInterior_convexHull hτ
  have hxσ := Finset.centroid_mem_intrinsicInterior_convexHull_of_forall_not_subset (K.indep hσ)
    (L.indep hτ) (by omega) hτσ
    (not_convexHull_subset_of_subset_of_card_eq hσ (L.nonempty_of_mem_faces hτ) hτk hρ)
  ext t
  rw [mem_cofacets]
  refine ⟨fun ⟨ht, htk, hτt⟩ => ?_, fun ⟨ht, htk, hτt, _⟩ => ⟨ht, htk.trans hσk, hτt⟩⟩
  obtain ⟨σ', hσ', hσ'k, htσ'⟩ := h.exists_card_eq_convexHull_subset_convexHull hK ht
  obtain rfl : σ = σ' := Finset.eq_of_subset_of_card_le
    (subset_of_mem_intrinsicInterior_of_mem_convexHull hσ hσ' hxσ
      (htσ' (convexHull_mono (Finset.coe_subset.2 hτt) (intrinsicInterior_subset hx))))
    (by rw [hσk, hσ'k])
  exact ⟨ht, htk.trans hσk.symm, hτt, htσ'⟩

/-- **Cofacets of a subdivision away from the codimension-one faces.** Let `L` be a locally
finite subdivision of a pure `k`-dimensional complex `K`, and `τ` a face of `L` with `k` vertices
whose convex hull lies in that of no face of `K` with `k` vertices. Then `τ` lies in exactly two
`k`-simplices of `L`. -/
theorem IsSubdivision.ncard_cofacets_eq_two (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hρ : ∀ ρ ∈ K.faces, ρ.card = k → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    (L.cofacets k τ).ncard = 2 := by
  obtain ⟨σ, hσ, hσk, hτσ, hset⟩ := h.exists_cofacets_eq_setOf_convexHull_subset hK hτ hτk hρ
  rw [hset, ncard_def, h.encard_setOf_convexHull_subset_eq_two hL (hK.maximal_of_card_eq hσ hσk)
    hτ (by omega) hτσ (not_convexHull_subset_of_subset_of_card_eq hσ (L.nonempty_of_mem_faces hτ)
      hτk hρ), ENat.toNat_ofNat]

/-- **Two cofacets of a subdivision lie on opposite sides.** Let `L` be a subdivision of a pure
`k`-dimensional complex `K`, and `τ` a face of `L` with `k` vertices whose convex hull lies in
that of no face of `K` with `k` vertices. If `t` and `t'` are distinct cofacets of `τ` in `L`,
then a vertex `a` of `t` outside `τ` and a vertex `b` of `t'` outside `τ` lie strictly on opposite
sides of the affine span of `τ`. -/
theorem IsSubdivision.sOppSide_affineSpan_of_mem_cofacets (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hρ : ∀ ρ ∈ K.faces, ρ.card = k → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E))
    (ht : t ∈ L.cofacets k τ) (ht' : t' ∈ L.cofacets k τ) (htt' : t ≠ t') {a b : E}
    (ha : a ∈ t) (haτ : a ∉ τ) (hb : b ∈ t') (hbτ : b ∉ τ) :
    (affineSpan ℝ (τ : Set E)).SOppSide a b := by
  obtain ⟨σ, hσ, hσk, -, hset⟩ := h.exists_cofacets_eq_setOf_convexHull_subset hK hτ hτk hρ
  rw [hset] at ht ht'
  obtain ⟨ht, htσk, hτt, htσ⟩ := ht
  obtain ⟨ht', ht'σk, hτt', ht'σ⟩ := ht'
  -- Both cofacets have the affine span of `σ`.
  exact sOppSide_affineSpan_of_affineSpan_eq ht ht' htt' hτt hτt' (L.nonempty_of_mem_faces hτ)
    (by omega) (by omega)
    ((affineSpan_eq_of_convexHull_subset ht hσ htσk htσ).trans
      (affineSpan_eq_of_convexHull_subset ht' hσ ht'σk ht'σ).symm) ha haτ hb hbτ

/-- If every face of `K` with `k` vertices lies in one or two `k`-simplices of `K`, a pure
`k`-dimensional complex, then the same holds in every locally finite subdivision `L` of `K`. -/
theorem IsSubdivision.ncard_cofacets_eq_one_or_two (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hK' : ∀ ρ ∈ K.faces, ρ.card = k →
      (K.cofacets k ρ).ncard = 1 ∨ (K.cofacets k ρ).ncard = 2)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k) :
    (L.cofacets k τ).ncard = 1 ∨ (L.cofacets k τ).ncard = 2 := by
  by_cases hρ : ∃ ρ ∈ K.faces, ρ.card = k ∧ convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)
  · obtain ⟨ρ, hρ, hρk, hτρ⟩ := hρ
    rw [h.ncard_cofacets_eq_of_convexHull_subset hL hK hτ hτk hρ hρk hτρ]
    exact hK' ρ hρ hρk
  · push Not at hρ
    exact Or.inr (h.ncard_cofacets_eq_two hL hK hτ hτk hρ)

/-- **Subdivisions keep the cofacet condition of pseudomanifolds.** Let `L` be a locally finite
subdivision of a pure `k`-dimensional complex `K`. If every `(k - 1)`-simplex of the vertex
scheme of `K` lies in one or two of its `k`-simplices, so does every `(k - 1)`-simplex of the
vertex scheme of `L`: this is the condition `ncard_cofacets` of
`PreAbstractSimplicialComplex.IsPseudomanifold`. -/
theorem IsSubdivision.ncard_cofacets_vertexScheme_eq_one_or_two (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hK' : ∀ ρ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, ρ.card = k →
      (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k ρ).ncard = 1 ∨
        (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k ρ).ncard = 2) :
    ∀ τ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ.card = k →
      (L.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard = 1 ∨
        (L.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard = 2 :=
  (forall_ncard_cofacets_vertexScheme_iff L k fun n => n = 1 ∨ n = 2).2 fun _ hτ hτk =>
    h.ncard_cofacets_eq_one_or_two hL hK
      ((forall_ncard_cofacets_vertexScheme_iff K k fun n => n = 1 ∨ n = 2).1 hK') hτ hτk

/-- **A codimension-one face of `K` has the cofacet count of a face of a subdivision.** Let `L`
be a locally finite subdivision of a pure `k`-dimensional complex `K`, and `ρ` a face of `K` with
`k` vertices. Then some face of `L` with `k` vertices, whose convex hull lies in that of `ρ`, lies
in as many `k`-simplices of `L` as `ρ` lies in `k`-simplices of `K`. -/
theorem IsSubdivision.exists_ncard_cofacets_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hρ : ρ ∈ K.faces) (hρk : ρ.card = k) :
    ∃ τ ∈ L.faces, τ.card = k ∧ convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E) ∧
      (L.cofacets k τ).ncard = (K.cofacets k ρ).ncard := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
    Nat.exists_eq_add_one.2 (hρk ▸ (K.nonempty_of_mem_faces hρ).card_pos)
  obtain ⟨τ, hτ, hτk, hτρ⟩ := h.exists_card_eq_convexHull_subset hL hρ hρk
  exact ⟨τ, hτ, hτk, hτρ, h.ncard_cofacets_eq_of_convexHull_subset hL hK hτ hτk hρ hρk hτρ⟩

/-- **The cofacet condition of pseudomanifolds holds on a subdivision exactly when it holds on
the complex.** Let `L` be a locally finite subdivision of a pure `k`-dimensional complex `K`. Every
face of `L` with `k` vertices lies in one or two `k`-simplices of `L` if and only if every face of
`K` with `k` vertices lies in one or two `k`-simplices of `K`. The direction from `L` to `K` is read
off `IsSubdivision.exists_ncard_cofacets_eq`; the direction from `K` to `L` is
`IsSubdivision.ncard_cofacets_eq_one_or_two`. -/
theorem IsSubdivision.forall_ncard_cofacets_eq_one_or_two_iff (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k) :
    (∀ τ ∈ L.faces, τ.card = k → (L.cofacets k τ).ncard = 1 ∨ (L.cofacets k τ).ncard = 2) ↔
      ∀ ρ ∈ K.faces, ρ.card = k → (K.cofacets k ρ).ncard = 1 ∨ (K.cofacets k ρ).ncard = 2 := by
  refine ⟨fun hL' ρ hρ hρk => ?_, fun hK' _ hτ hτk =>
    h.ncard_cofacets_eq_one_or_two hL hK hK' hτ hτk⟩
  obtain ⟨τ, hτ, hτk, -, he⟩ := h.exists_ncard_cofacets_eq hL hK hρ hρk
  rw [← he]
  exact hL' τ hτ hτk

/-- **The cofacet condition of pseudomanifolds holds on a subdivision exactly when it holds on
the complex, on the vertex schemes.** Let `L` be a locally finite subdivision of a pure
`k`-dimensional complex `K`. Every `(k - 1)`-simplex of the vertex scheme of `L` lies in one or two
of its `k`-simplices if and only if every `(k - 1)`-simplex of the vertex scheme of `K` does: the
condition `ncard_cofacets` of `PreAbstractSimplicialComplex.IsPseudomanifold` holds on one vertex
scheme exactly when it holds on the other. -/
theorem IsSubdivision.forall_ncard_cofacets_vertexScheme_eq_one_or_two_iff
    (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k) :
    (∀ τ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ.card = k →
      (L.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard = 1 ∨
        (L.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard = 2) ↔
      ∀ ρ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, ρ.card = k →
        (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k ρ).ncard = 1 ∨
          (K.vertexScheme.toPreAbstractSimplicialComplex.cofacets k ρ).ncard = 2 :=
  (forall_ncard_cofacets_vertexScheme_iff L k fun n => n = 1 ∨ n = 2).trans <|
    (h.forall_ncard_cofacets_eq_one_or_two_iff hL hK).trans
      (forall_ncard_cofacets_vertexScheme_iff K k fun n => n = 1 ∨ n = 2).symm

/-- **The pseudomanifold boundary of a subdivision.** Let `L` be a locally finite subdivision of a
pure `k`-dimensional complex `K`. A face of `L` lies in the boundary subcomplex of `L`, as a
pseudomanifold of dimension `k`, exactly when its convex hull lies in the underlying space of the
boundary subcomplex of `K`, the union of the convex hulls of its faces. -/
theorem IsSubdivision.mem_pseudomanifoldBoundary_iff (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hs : s ∈ L.faces) :
    s ∈ L.pseudomanifoldBoundary k ↔
      convexHull ℝ (s : Set E) ⊆ ⋃ ρ ∈ K.pseudomanifoldBoundary k, convexHull ℝ (ρ : Set E) := by
  rw [PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary]
  constructor
  · -- A face of `L` with `k` vertices and one cofacet has its convex hull in that of a face of
    -- `K` with `k` vertices, which has one cofacet too.
    rintro ⟨-, τ, hτ, hτk, hτ1, hsτ⟩
    by_cases hρ : ∃ ρ ∈ K.faces, ρ.card = k ∧
        convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)
    · obtain ⟨ρ, hρ, hρk, hτρ⟩ := hρ
      have hρ1 := h.ncard_cofacets_eq_of_convexHull_subset hL hK hτ hτk hρ hρk hτρ
      refine (convexHull_mono (Finset.coe_subset.2 hsτ)).trans <| hτρ.trans ?_
      exact subset_biUnion_of_mem (u := fun ρ : Finset E => convexHull ℝ (ρ : Set E))
        (PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary.2
          ⟨K.nonempty_of_mem_faces hρ, ρ, hρ, hρk, hρ1 ▸ hτ1, subset_rfl⟩)
    · push Not at hρ
      have := h.ncard_cofacets_eq_two hL hK hτ hτk hρ
      omega
  · intro hsub
    -- The centroid of `s` lies in the convex hull of a face `ρ` of `K` with `k` vertices and one
    -- cofacet, hence so does the convex hull of `s`.
    have hx := L.centroid_mem_intrinsicInterior_convexHull hs
    obtain ⟨ρ', hρ', hxρ'⟩ := mem_iUnion₂.1 (hsub (intrinsicInterior_subset hx))
    obtain ⟨-, ρ, hρ, hρk, hρ1, hρ'ρ⟩ :=
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary.1 hρ'
    obtain ⟨σ, hσ, hsσ⟩ := h.exists_convexHull_subset hs
    have hsρ := subset_convexHull_of_mem_intrinsicInterior hσ hsσ hρ hx
      (convexHull_mono (Finset.coe_subset.2 hρ'ρ) hxρ')
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
      Nat.exists_eq_add_one.2 (hρk ▸ (K.nonempty_of_mem_faces hρ).card_pos)
    obtain ⟨τ, hτ, hsτ, hτk, hτρ⟩ := h.exists_coface_of_convexHull_subset hL hρ hρk hs hsρ
    refine ⟨L.nonempty_of_mem_faces hs, τ, hτ, hτk, ?_, hsτ⟩
    rw [h.ncard_cofacets_eq_of_convexHull_subset hL hK hτ hτk hρ hρk hτρ, hρ1]

/-- **The pseudomanifold boundary of a subdivision, on the vertex schemes.** Let `L` be a locally
finite subdivision of a pure `k`-dimensional complex `K`. A face of the vertex scheme of `L` lies
in its boundary subcomplex, as a pseudomanifold of dimension `k`, exactly when its convex hull lies
in the union of the convex hulls of the faces of the boundary subcomplex of the vertex scheme of
`K`. -/
theorem IsSubdivision.mem_pseudomanifoldBoundary_vertexScheme_iff (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    {σ : Finset L.vertices} (hσ : σ ∈ L.vertexScheme) :
    σ ∈ L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k ↔
      convexHull ℝ (σ.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        ⋃ ρ ∈ K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k,
          convexHull ℝ (ρ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  rw [Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff,
    h.mem_pseudomanifoldBoundary_iff hL hK (mem_vertexScheme_iff.1 hσ)]
  -- The faces of the boundary subcomplex of `K` are those of the vertex scheme, read as points.
  suffices hU : (⋃ ρ ∈ K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k,
      convexHull ℝ (ρ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) =
      ⋃ ρ ∈ K.pseudomanifoldBoundary k, convexHull ℝ (ρ : Set E) by rw [hU]
  refine Subset.antisymm (iUnion₂_subset fun ρ hρ => ?_) (iUnion₂_subset fun ρ hρ => ?_)
  · exact subset_biUnion_of_mem (u := fun ρ : Finset E => convexHull ℝ (ρ : Set E))
      ((Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff K k).1 hρ)
  · obtain ⟨ρ', -, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1
      (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ k hρ)
    exact subset_biUnion_of_mem
      (u := fun ρ : Finset K.vertices =>
        convexHull ℝ (ρ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
      ((Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff K k).2 hρ)

/-- **The carrier vertex map preserves the pseudomanifold boundary.** Let `L` be a locally finite
subdivision of a pure `k`-dimensional complex `K`. The carrier vertex map sends each face of the
boundary subcomplex of the vertex scheme of `L`, as a pseudomanifold of dimension `k`, to a face of
the boundary subcomplex of the vertex scheme of `K`. This is the hypothesis `hB` of
`PreAbstractSimplicialComplex.relativeTopCyclesMap` for the vertex map of
`IsSubdivision.carrierSimplicialMap`, whose hypothesis `hK` is
`PreAbstractSimplicialComplex.SimplicialMap.map_le`. -/
theorem IsSubdivision.map_pseudomanifoldBoundary_le [DecidableEq K.vertices]
    (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k) :
    (L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k).map
        h.carrierSimplicialMap ≤
      K.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k := by
  refine (PreAbstractSimplicialComplex.SimplicialMap.map_le_iff _).2 fun σ hσ => ?_
  have hσL : σ ∈ L.vertexScheme :=
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ k hσ
  have hσL' := mem_vertexScheme_iff.1 hσL
  -- The centroid of `σ` lies in the convex hull of a face `ρ` of the boundary of `K`.
  have hx := L.centroid_mem_intrinsicInterior_convexHull hσL'
  obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1
    ((h.mem_pseudomanifoldBoundary_vertexScheme_iff hL hK hσL).1 hσ (intrinsicInterior_subset hx))
  -- The carrier of the centroid is a subset of `ρ`, and contains the image of `σ`.
  have hcρ := carrier_subset_of_mem_convexHull
    (mem_vertexScheme_iff.1 (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ k hρ)) hxρ
  refine (PreAbstractSimplicialComplex.isRelLowerSet_faces _ hρ).2 (fun w hw => ?_)
    ((PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary.1 hσ).1.image _)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨w', hw', hw'e⟩ := Finset.mem_map.1 <|
    hcρ (h.carrierVertexMap_mem_carrier hσL' hx (Finset.mem_map_of_mem _ hv))
  rwa [IsSubdivision.coe_carrierSimplicialMap, ← Subtype.ext hw'e]

end Geometry.SimplicialComplex

end
