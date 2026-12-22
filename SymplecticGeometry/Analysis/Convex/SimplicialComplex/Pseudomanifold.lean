/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Cofacets
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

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
`PreAbstractSimplicialComplex.IsPseudomanifold`.

The convex hull of each `k`-simplex `t` of `L` lies in that of exactly one `k`-simplex `σ` of `K`:
the open simplex of `t` lies in that of `σ`, which meets the convex hull of no other face of `K`
than those containing `σ`. The cofacets of `τ` in `L` are thus sorted by the `k`-simplex of `K`
whose convex hull contains theirs, and the counts inside one `k`-simplex of `K` are those of
`IsSubdivision.encard_setOf_convexHull_subset_eq_one` and
`IsSubdivision.encard_setOf_convexHull_subset_eq_two`. In the first case, the `k`-simplices of
`K` that receive a cofacet of `τ` are those containing `ρ`, and each receives one. In the second
case, a point of the open simplex of `τ` lies in the open simplex of the one `k`-simplex of `K`
that receives the cofacets, and it receives two.

The boundary subcomplex of `L`, as a pseudomanifold of dimension `k`
(`PreAbstractSimplicialComplex.pseudomanifoldBoundary`), is then read off that of `K`: a face of
`L` lies in it exactly when its convex hull lies in the union of the convex hulls of the faces of
the boundary subcomplex of `K`. No condition on the cofacet counts of `K` is needed. A face of
`L` with `k` vertices and one cofacet has its convex hull in that of a face of `K` with `k`
vertices, by the second count, and that face has one cofacet, by the first. Conversely, if the
convex hull of a face `s` of `L` lies in that union, then the centroid of `s`, and so all of its
convex hull, lies in the convex hull of a face `ρ` of `K` with `k` vertices and one cofacet. The
faces of `L` inside the convex hull of `ρ` subdivide the faces of `K` inside it
(Tau Ceti's `IsSubdivision.restrictConvexHull`), which form a pure complex of dimension `k - 1`, so
by `IsSubdivision.isPure` the face `s` lies in one of them with `k` vertices, which has one cofacet
by the first count.

## Main results

* `Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_convexHull_subset`: if the
  convex hull of a face `s` of a complex lies in that of a face `t` of another, with as many
  vertices, a face of the second complex whose convex hull meets the open simplex of `s`
  contains `t`.
* `Geometry.SimplicialComplex.eq_of_convexHull_subset_of_card_eq`: the convex hull of a face `s`
  of a complex lies in that of at most one face of another complex with as many vertices.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_of_convexHull_subset`: the count
  when the convex hull of `τ` lies in that of a `(k - 1)`-simplex `ρ` of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_two`: the count otherwise.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_one_or_two`: every
  `(k - 1)`-simplex of `L` lies in one or two `k`-simplices if those of `K` do.
* `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_vertexScheme_eq_one_or_two`: the same
  on the vertex schemes.
* `Geometry.SimplicialComplex.IsSubdivision.convexHull_subset_of_mem_intrinsicInterior`: if a
  point of the open simplex of a face of a subdivision lies in the convex hull of a face of the
  subdivided complex, so does the whole convex hull of the first face.
* `Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_iff`: the faces of the
  boundary subcomplex of `L` are those whose convex hulls lie in the underlying space of the
  boundary subcomplex of `K`.
* `Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff`: the boundary
  subcomplex of the vertex scheme of a geometric complex is that of the complex.
* `Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_vertexScheme_iff`: the
  description of the boundary subcomplex of `L` on the vertex schemes.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7 (subdivisions of cells, in the proof of
  Lemma 8.7.4).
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
  rw [vertexScheme_toPreAbstractSimplicialComplex, Finset.map_eq_image,
    Function.Embedding.coe_subtype,
    ← PreAbstractSimplicialComplex.ncard_cofacets_map_image Subtype.val_injective,
    PreAbstractSimplicialComplex.map_val_restrict fun _ hτ _ hx => mem_vertices_of_mem_faces hτ hx]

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
  {s t t' τ ρ : Finset E} {x : E} {k : ℕ}

/-- Let `s` be a face of `L` and `t` a face of `K`, for geometric complexes `K` and `L`, with as
many vertices as each other and the convex hull of `s` inside that of `t`. If a point of the open
simplex of `s` lies in the convex hull of a face `t'` of `K`, then `t ⊆ t'`. -/
theorem subset_of_mem_intrinsicInterior_of_convexHull_subset (hs : s ∈ L.faces)
    (ht : t ∈ K.faces) (ht' : t' ∈ K.faces) (hst : s.card = t.card)
    (hconv : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt' : x ∈ convexHull ℝ (t' : Set E)) : t ⊆ t' := by
  refine subset_of_mem_intrinsicInterior_of_mem_convexHull ht ht' ?_ hxt'
  refine TauCeti.intrinsicInterior_mono_of_affineSpan_eq hconv ?_ hx
  rw [affineSpan_convexHull, affineSpan_convexHull]
  exact affineSpan_eq_of_convexHull_subset hs ht hst hconv

/-- Let `s` be a face of `L` and `t`, `t'` faces of `K`, for geometric complexes `K` and `L`, all
three with the same number of vertices. If the convex hull of `s` lies in those of `t` and `t'`,
then `t = t'`. -/
theorem eq_of_convexHull_subset_of_card_eq (hs : s ∈ L.faces) (ht : t ∈ K.faces)
    (ht' : t' ∈ K.faces) (hst : s.card = t.card) (hst' : s.card = t'.card)
    (hconv : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hconv' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t' : Set E)) : t = t' := by
  have hx := L.centroid_mem_intrinsicInterior_convexHull hs
  exact Finset.eq_of_subset_of_card_le
    (subset_of_mem_intrinsicInterior_of_convexHull_subset hs ht ht' hst hconv hx
      (hconv' (intrinsicInterior_subset hx)))
    (by rw [← hst, ← hst'])

/-- **Cofacets of a subdivision over a codimension-one face.** Let `L` be a locally finite
subdivision of a pure `k`-dimensional complex `K`, `τ` a face of `L` with `k` vertices, and `ρ` a
face of `K` with `k` vertices whose convex hull contains that of `τ`. Then `τ` lies in as many
`k`-simplices of `L` as `ρ` lies in `k`-simplices of `K`. -/
theorem IsSubdivision.ncard_cofacets_eq_of_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k) (hρ : ρ ∈ K.faces) (hρk : ρ.card = k)
    (hτρ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    (L.cofacets k τ).ncard = (K.cofacets k ρ).ncard := by
  classical
  -- Inside each `k`-simplex `σ ⊇ ρ` of `K` lies exactly one cofacet of `τ`.
  have hone : ∀ σ ∈ K.cofacets k ρ, ∃ t, {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} = {t} := fun σ hσ' => by
    obtain ⟨hσ, hσk, hρσ⟩ := mem_cofacets.1 hσ'
    exact encard_eq_one.1 <| h.encard_setOf_convexHull_subset_eq_one hL
      (hK.maximal_of_card_eq hσ hσk) hτ (by omega) hρσ (by omega) hτρ
  set f : ∀ σ ∈ K.cofacets k ρ, Finset E := fun σ hσ => (hone σ hσ).choose
  have hf : ∀ σ (hσ : σ ∈ K.cofacets k ρ), f σ hσ ∈ {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} := fun σ hσ => by
    rw [(hone σ hσ).choose_spec]
    exact mem_singleton _
  symm
  refine ncard_congr f (fun σ hσ => ?_) (fun σ σ' hσ hσ' he => ?_) (fun t ht' => ?_)
  · obtain ⟨ht, htk, hτt, -⟩ := hf σ hσ
    exact mem_cofacets.2 ⟨ht, htk.trans (mem_cofacets.1 hσ).2.1, hτt⟩
  · -- A cofacet lies in the convex hull of only one `k`-simplex of `K`.
    obtain ⟨ht, htk, -, htσ⟩ := hf σ hσ
    obtain ⟨-, htk', -, htσ'⟩ := hf σ' hσ'
    rw [← he] at htk' htσ'
    exact eq_of_convexHull_subset_of_card_eq ht (mem_cofacets.1 hσ).1 (mem_cofacets.1 hσ').1
      htk htk' htσ htσ'
  · -- The `k`-simplex of `K` whose convex hull contains that of a cofacet contains `ρ`.
    obtain ⟨ht, htk, hτt⟩ := mem_cofacets.1 ht'
    obtain ⟨σ, hσ, hσk, htσ⟩ := h.exists_convexHull_subset_card_eq hK ht
    have hx := L.centroid_mem_intrinsicInterior_convexHull hτ
    have hρσ : ρ ⊆ σ := subset_of_mem_intrinsicInterior_of_convexHull_subset hτ hρ hσ
      (hτk.trans hρk.symm) hτρ hx
      (htσ (convexHull_mono (Finset.coe_subset.2 hτt) (intrinsicInterior_subset hx)))
    have hσ' : σ ∈ K.cofacets k ρ := mem_cofacets.2 ⟨hσ, hσk, hρσ⟩
    refine ⟨σ, hσ', ?_⟩
    have hmem : t ∈ {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} :=
      ⟨ht, htk.trans hσk.symm, hτt, htσ⟩
    rw [(hone σ hσ').choose_spec] at hmem
    exact hmem.symm

/-- **Cofacets of a subdivision away from the codimension-one faces.** Let `L` be a locally
finite subdivision of a pure `k`-dimensional complex `K`, and `τ` a face of `L` with `k` vertices
whose convex hull lies in that of no face of `K` with `k` vertices. Then `τ` lies in exactly two
`k`-simplices of `L`. -/
theorem IsSubdivision.ncard_cofacets_eq_two (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hτ : τ ∈ L.faces) (hτk : τ.card = k)
    (hρ : ∀ ρ ∈ K.faces, ρ.card = k → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    (L.cofacets k τ).ncard = 2 := by
  classical
  obtain ⟨σ, hσ, hσk, hτσ⟩ := h.exists_convexHull_subset_card_eq hK hτ
  have hρσ : ∀ ρ ⊆ σ, ρ.card = τ.card →
      ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E) := fun ρ hρσ hρτ =>
    hρ ρ (K.down_closed hσ hρσ (Finset.card_pos.1 (hρτ ▸ (L.nonempty_of_mem_faces hτ).card_pos)))
      (hρτ.trans hτk)
  -- Every cofacet of `τ` has its convex hull in that of `σ`: a point of the open simplex of `τ`
  -- lies in the open simplex of `σ`.
  have hx := L.centroid_mem_intrinsicInterior_convexHull hτ
  have hxσ := Finset.mem_intrinsicInterior_convexHull_of_forall_not_subset_erase (K.indep hσ)
    hτσ hx fun v hv => hρσ _ (Finset.erase_subset v σ) (by rw [Finset.card_erase_of_mem hv]; omega)
  have hset : L.cofacets k τ = {t ∈ L.faces | t.card = σ.card ∧ τ ⊆ t ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)} := by
    ext t
    rw [mem_cofacets]
    refine ⟨fun ⟨ht, htk, hτt⟩ => ?_, fun ⟨ht, htk, hτt, _⟩ => ⟨ht, htk.trans hσk, hτt⟩⟩
    obtain ⟨σ', hσ', hσ'k, htσ'⟩ := h.exists_convexHull_subset_card_eq hK ht
    obtain rfl : σ = σ' := Finset.eq_of_subset_of_card_le
      (subset_of_mem_intrinsicInterior_of_mem_convexHull hσ hσ' hxσ
        (htσ' (convexHull_mono (Finset.coe_subset.2 hτt) (intrinsicInterior_subset hx))))
      (by rw [hσk, hσ'k])
    exact ⟨ht, htk.trans hσk.symm, hτt, htσ'⟩
  rw [hset, ncard_def, h.encard_setOf_convexHull_subset_eq_two hL (hK.maximal_of_card_eq hσ hσk)
    hτ (by omega) hτσ hρσ, ENat.toNat_ofNat]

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
        (L.vertexScheme.toPreAbstractSimplicialComplex.cofacets k τ).ncard = 2 := by
  intro τ hτ hτk
  rw [ncard_cofacets_vertexScheme]
  refine h.ncard_cofacets_eq_one_or_two hL hK (fun ρ hρ hρk => ?_)
    (mem_vertexScheme_iff.1 hτ) (by rw [Finset.card_map, hτk])
  obtain ⟨ρ', hρ', rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hρ
  rw [← ncard_cofacets_vertexScheme]
  exact hK' ρ' hρ' (by rwa [Finset.card_map] at hρk)

/-- Let `L` be a subdivision of `K`, `s` a face of `L` and `t` a face of `K`. If a point of the
open simplex of `s` lies in the convex hull of `t`, then the whole convex hull of `s` does. -/
theorem IsSubdivision.convexHull_subset_of_mem_intrinsicInterior (h : L.IsSubdivision K)
    (hs : s ∈ L.faces) (ht : t ∈ K.faces) (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨σ, hσ, hsσ⟩ := h.exists_convexHull_subset hs
  -- `x` lies in the open simplex of a face `σ'` of `σ`, and `σ' ⊆ t`.
  obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
    exists_mem_faces_subset_mem_intrinsicInterior hσ (hsσ (intrinsicInterior_subset hx))
  have hσ't := subset_of_mem_intrinsicInterior_of_mem_convexHull hσ' ht hxσ' hxt
  -- The convex hull of `σ'` is an extreme subset of that of `σ` containing `x`.
  have hF : IsExtreme ℝ (convexHull ℝ (σ : Set E)) (convexHull ℝ (σ' : Set E)) := by
    simpa [Set.inter_eq_right.2 (Finset.coe_subset.2 hσ'σ)] using
      AffineIndependent.isExtreme_convexHull_inter (K.indep hσ) (σ' : Set E)
  refine fun y hy => convexHull_mono (Finset.coe_subset.2 hσ't) ?_
  obtain ⟨z, hz, hxyz⟩ := TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx hy
  exact hF.left_mem_of_mem_openSegment (hsσ hy) (hsσ hz) (intrinsicInterior_subset hxσ') hxyz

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
    have hsρ := h.convexHull_subset_of_mem_intrinsicInterior hs hρ hx
      (convexHull_mono (Finset.coe_subset.2 hρ'ρ) hxρ')
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
      Nat.exists_eq_add_one.2 (hρk ▸ (K.nonempty_of_mem_faces hρ).card_pos)
    -- The faces of `L` inside the convex hull of `ρ` subdivide the simplex `ρ`, so they form a
    -- pure complex of dimension `j`.
    set A := K.restrictConvexHull (convexHull ℝ (ρ : Set E))
    have hρA : ρ ∈ A.faces := mem_restrictConvexHull_faces.2 ⟨hρ, subset_rfl⟩
    have hA : A.space ⊆ convexHull ℝ (ρ : Set E) :=
      space_restrictConvexHull_subset.trans inter_subset_right
    have hN : A.IsPure j := by
      refine PreAbstractSimplicialComplex.isPure_iff.2 fun t ht => ?_
      obtain ⟨ht, htB⟩ := mem_restrictConvexHull_faces.1 ht
      have hc := K.centroid_mem_intrinsicInterior_convexHull ht
      have htρ := subset_of_mem_intrinsicInterior_of_mem_convexHull ht hρ hc
        (htB (intrinsicInterior_subset hc))
      exact ⟨ρ, hρA, htρ, hρk⟩
    have hM : LocallyFinite fun f : (L.restrictConvexHull A.space).faces =>
        convexHull ℝ (f : Set E) :=
      hL.comp_injective (g := Set.inclusion fun _ ht => (mem_restrictConvexHull_faces.1 ht).1)
        (Set.inclusion_injective _)
    obtain ⟨τ, hτ, hsτ, hτk⟩ :=
      ((h.restrictConvexHull restrictConvexHull_le).isPure hM hN).exists_coface
        (mem_restrictConvexHull_faces.2 ⟨hs, hsρ.trans (convexHull_subset_space hρA)⟩)
    obtain ⟨hτ, hτA⟩ := mem_restrictConvexHull_faces.1 hτ
    refine ⟨L.nonempty_of_mem_faces hs, τ, hτ, hτk, ?_, hsτ⟩
    rw [h.ncard_cofacets_eq_of_convexHull_subset hL hK hτ hτk hρ hρk (hτA.trans hA), hρ1]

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

end Geometry.SimplicialComplex

end
