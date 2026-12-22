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
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Cofacet counts in subdivisions of pure complexes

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

end Geometry.SimplicialComplex

end
