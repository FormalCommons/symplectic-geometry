/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.Analysis.Normed.Affine.GeneralPosition
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict

/-!
# Connectedness of the top simplices of a subdivision of a simplex

Let `L` be a locally finite subdivision of a geometric simplicial complex `K`, and `σ` a face of
`K` with `k + 1` vertices. The faces of `L` with `k + 1` vertices whose convex hulls lie in that of
`σ` are joined to each other by chains of faces with `k + 1` vertices, any two consecutive ones
sharing a face with `k` vertices (`PreAbstractSimplicialComplex.FacetAdj`). When `K` is the
complex of the faces of a single simplex `σ`, this says that any two top simplices of a
subdivision of `σ` are joined by such a chain.

The proof follows the general-position argument for subdivisions of a simplex. Take points `p`
and `q` in the open simplices of two such faces `t₁` and `t₂`. These open simplices are open in
the affine span of `σ`, which has dimension `k`, and the faces of `L` inside `σ` with fewer than
`k` vertices are finitely many and span affine subspaces of dimension at most `k - 2`; so `p` and
`q` can be chosen with the segment between them missing all of these subspaces
(`AffineSubspace.exists_disjoint_segment_of_finrank_add_two_le`). The segment lies in the convex
hull of `σ`, which is covered by the convex hulls of the faces of `L` with `k + 1` vertices inside
it. Split these faces into those joined to `t₁` by a chain and the others. The unions of the
convex hulls of the two classes are closed and cover the segment; if `t₂` were not joined to `t₁`,
both would meet the segment, so they would meet at a point `y` of it. Then `y` lies in the convex
hull of `t ∩ t'` for faces `t`, `t'` of the two classes, and since `y` avoids the faces with fewer
than `k` vertices, `t ∩ t'` has `k` vertices, so `t` and `t'` are adjacent, a contradiction.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.convexHull_subset_biUnion_card_eq`: the convex hull
  of a face of `K` with `k + 1` vertices is covered by the convex hulls of the faces of `L` with
  `k + 1` vertices inside it.
* `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj`: any two faces of `L` with
  `k + 1` vertices inside the convex hull of a face of `K` with `k + 1` vertices are joined by a
  chain of adjacent faces of `L` with `k + 1` vertices.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions and general position).
-/

public section

open Set Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {σ t₁ t₂ : Finset E} {k : ℕ}

/-- **The top simplices of a subdivision cover a simplex.** Let `L` be a locally finite
subdivision of `K`, and `σ` a face of `K` with `k + 1` vertices. Every point of the convex hull of
`σ` lies in the convex hull of a face of `L` with `k + 1` vertices whose convex hull lies in that
of `σ`. -/
theorem IsSubdivision.convexHull_subset_biUnion_card_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) :
    convexHull ℝ (σ : Set E) ⊆ ⋃ t ∈ {t ∈ L.faces | t.card = k + 1 ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}, convexHull ℝ (t : Set E) := by
  intro x hx
  -- The faces of `L` inside the convex hull of `σ` subdivide the faces of `σ`, a pure complex of
  -- dimension `k`.
  set A := K.restrictConvexHull (convexHull ℝ (σ : Set E))
  have hσA : σ ∈ A.faces := mem_restrictConvexHull_faces.2 ⟨hσ, subset_rfl⟩
  have hA : A.space ⊆ convexHull ℝ (σ : Set E) :=
    space_restrictConvexHull_subset.trans inter_subset_right
  have h' := h.restrictConvexHull (A := A) restrictConvexHull_le
  have hxL : x ∈ (L.restrictConvexHull A.space).space := by
    rw [h'.space_eq]
    exact convexHull_subset_space hσA hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxL
  obtain ⟨t, ht, hst, htk⟩ := (h'.isPure (locallyFinite_convexHull_of_le restrictConvexHull_le hL)
    (isPure_restrictConvexHull_convexHull hσ hσk)).exists_coface hs
  obtain ⟨htL, htA⟩ := mem_restrictConvexHull_faces.1 ht
  exact mem_iUnion₂.2 ⟨t, ⟨htL, htk, htA.trans hA⟩, convexHull_mono (Finset.coe_subset.2 hst) hxs⟩

/-- **The top simplices of a subdivision of a simplex are connected through faces of codimension
one.** Let `L` be a locally finite subdivision of `K`, for instance a finite one, and `σ` a face of
`K` with `k + 1` vertices. Any two faces `t₁`, `t₂` of `L` with `k + 1` vertices whose convex
hulls lie in that of `σ` are joined by a chain of faces of `L` with `k + 1` vertices, any two
consecutive ones sharing a face of `L` with `k` vertices.

When `K` is the complex of the faces of `σ`, the convex hull of every face of `L` lies in that of
`σ`, and this says that any two top simplices of `L` are joined by such a chain. -/
theorem IsSubdivision.reflTransGen_facetAdj (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) (ht₁ : t₁ ∈ L.faces) (ht₁k : t₁.card = k + 1)
    (ht₁σ : convexHull ℝ (t₁ : Set E) ⊆ convexHull ℝ (σ : Set E)) (ht₂ : t₂ ∈ L.faces)
    (ht₂k : t₂.card = k + 1) (ht₂σ : convexHull ℝ (t₂ : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    Relation.ReflTransGen (L.FacetAdj k) t₁ t₂ := by
  classical
  set T := {t ∈ L.faces | t.card = k + 1 ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}
  set P := affineSpan ℝ (σ : Set E)
  have hfin := finite_faces_restrictConvexHull hL (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hTfin : T.Finite := hfin.subset fun t ht => mem_restrictConvexHull_faces.2 ⟨ht.1, ht.2.2⟩
  have ht₁T : t₁ ∈ T := ⟨ht₁, ht₁k, ht₁σ⟩
  have ht₂T : t₂ ∈ T := ⟨ht₂, ht₂k, ht₂σ⟩
  -- The open simplex of a member of `T` is open in the affine span of `σ`.
  have hsub (t : Finset E) (ht : t ∈ T) : intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ⊆ P :=
    intrinsicInterior_subset.trans (ht.2.2.trans (convexHull_subset_affineSpan _))
  have hopen (t : Finset E) (ht : t ∈ T) : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)),
      intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ∈ 𝓝[P] x := fun x hx => by
    have := TauCeti.intrinsicInterior_mem_nhdsWithin_affineSpan hx
    rwa [affineSpan_convexHull,
      affineSpan_eq_of_convexHull_subset ht.1 hσ (ht.2.1.trans hσk.symm) ht.2.2] at this
  -- A segment between the open simplices of `t₁` and `t₂` that misses the affine spans of the
  -- faces of `L` inside `σ` with fewer than `k` vertices.
  set S := {s ∈ L.faces | s.card < k ∧ convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E)}
  let ι := ↥S
  have : Countable ι := (hfin.subset fun s (hs : s ∈ S) =>
    mem_restrictConvexHull_faces.2 ⟨hs.1, hs.2.2⟩).countable.to_subtype
  have : FiniteDimensional ℝ P.direction := finite_direction_affineSpan_of_finite ℝ σ.finite_toSet
  have : ∀ s : ι, FiniteDimensional ℝ (affineSpan ℝ (s.val : Set E)).direction := fun s =>
    finite_direction_affineSpan_of_finite ℝ s.val.finite_toSet
  have hPk : Module.finrank ℝ P.direction + 1 = k + 1 :=
    (finrank_direction_affineSpan_add_one hσ).trans hσk
  obtain ⟨p, hp, q, hq, hpq⟩ := P.exists_disjoint_segment_of_finrank_add_two_le
    (hsub t₁ ht₁T) (hsub t₂ ht₂T) (hopen t₁ ht₁T) (hopen t₂ ht₂T)
    ⟨_, L.centroid_mem_intrinsicInterior_convexHull ht₁⟩
    ⟨_, L.centroid_mem_intrinsicInterior_convexHull ht₂⟩
    (fun s : ι => affineSpan ℝ (s.val : Set E)) fun s _ => by
      have := finrank_direction_affineSpan_add_one s.property.1
      have := s.property.2.1
      omega
  -- The faces of `T` joined to `t₁`, and the others, cover the segment by closed sets.
  by_contra hne
  set C := {t ∈ T | Relation.ReflTransGen (L.FacetAdj k) t₁ t}
  have hclosed (S : Set (Finset E)) (hS : S ⊆ T) :
      IsClosed (⋃ t ∈ S, convexHull ℝ (t : Set E)) :=
    (hTfin.subset hS).isClosed_biUnion fun t _ => t.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hseg : segment ℝ p q ⊆
      (⋃ t ∈ C, convexHull ℝ (t : Set E)) ∪ ⋃ t ∈ T \ C, convexHull ℝ (t : Set E) := by
    intro y hy
    have hyσ : y ∈ convexHull ℝ (σ : Set E) := (convex_convexHull ℝ _).segment_subset
      (ht₁σ (intrinsicInterior_subset hp)) (ht₂σ (intrinsicInterior_subset hq)) hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hσ hσk hyσ)
    by_cases htC : Relation.ReflTransGen (L.FacetAdj k) t₁ t
    · exact Or.inl (mem_iUnion₂.2 ⟨t, ⟨ht, htC⟩, hyt⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨t, ⟨ht, fun h => htC h.2⟩, hyt⟩)
  obtain ⟨y, hy, hyC, hyC'⟩ := isPreconnected_closed_iff.1 (convex_segment p q).isPreconnected
    _ _ (hclosed _ (sep_subset _ _)) (hclosed _ sdiff_subset) hseg
    ⟨p, left_mem_segment ℝ p q, mem_iUnion₂.2 ⟨t₁, ⟨ht₁T, .refl⟩, intrinsicInterior_subset hp⟩⟩
    ⟨q, right_mem_segment ℝ p q,
      mem_iUnion₂.2 ⟨t₂, ⟨ht₂T, fun h => hne h.2⟩, intrinsicInterior_subset hq⟩⟩
  -- At a common point `y`, a face joined to `t₁` and one that is not share `k` vertices.
  obtain ⟨t, ⟨htT, htC⟩, hyt⟩ := mem_iUnion₂.1 hyC
  obtain ⟨t', ⟨ht'T, ht'C⟩, hyt'⟩ := mem_iUnion₂.1 hyC'
  have hy' : y ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← L.convexHull_inter_convexHull htT.1 ht'T.1]
    exact ⟨hyt, hyt'⟩
  have hne' : (t ∩ t').Nonempty :=
    Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy'⟩)
  have hu : t ∩ t' ∈ L.faces := L.down_closed htT.1 Finset.inter_subset_left hne'
  have hk : k ≤ (t ∩ t').card := by
    by_contra! hlt
    refine disjoint_left.1 (hpq ⟨t ∩ t', hu, hlt, ?_⟩) hy (convexHull_subset_affineSpan _ hy')
    exact (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)).trans htT.2.2
  have htt' : t ≠ t' := by
    rintro rfl
    exact ht'C ⟨htT, htC⟩
  have hcard : (t ∩ t').card = k := by
    refine le_antisymm ?_ hk
    by_contra! hgt
    have h₁ : t ∩ t' = t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [htT.2.1]; omega)
    have h₂ : t ∩ t' = t' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ht'T.2.1]; omega)
    exact htt' (h₁.symm.trans h₂)
  exact ht'C ⟨ht'T, htC.tail <| PreAbstractSimplicialComplex.facetAdj_iff.2 ⟨t ∩ t', hu, hcard,
    PreAbstractSimplicialComplex.mem_cofacets.2 ⟨htT.1, htT.2.1, Finset.inter_subset_left⟩,
    PreAbstractSimplicialComplex.mem_cofacets.2 ⟨ht'T.1, ht'T.2.1, Finset.inter_subset_right⟩⟩⟩

end Geometry.SimplicialComplex

end
