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
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Topology.Connected.Basic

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
it (`IsSubdivision.convexHull_subset_biUnion_card_eq`). The traces of these finitely many faces on
the segment are closed and cover it, and the segment is connected, so Tau Ceti's
`IsPreconnected.transGen_of_iUnion_of_isClosed` joins `t₁` to `t₂` by a chain of such faces in
which consecutive ones meet at a point `y` of the segment. Then `y` lies in the convex hull of
`t ∩ t'`, and since `y` avoids the faces with fewer than `k` vertices, two distinct consecutive
faces `t`, `t'` share `k` vertices, so they are adjacent
(`PreAbstractSimplicialComplex.facetAdj_of_card_inter_eq`).

## Main results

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
  have : Finite T :=
    (hfin.subset fun t (ht : t ∈ T) =>
      mem_restrictConvexHull_faces.2 ⟨ht.1, ht.2.2⟩).to_subtype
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
  have : Countable S := (hfin.subset fun s (hs : s ∈ S) =>
    mem_restrictConvexHull_faces.2 ⟨hs.1, hs.2.2⟩).countable.to_subtype
  have : FiniteDimensional ℝ P.direction := finite_direction_affineSpan_of_finite ℝ σ.finite_toSet
  have : ∀ s : S, FiniteDimensional ℝ (affineSpan ℝ (s.val : Set E)).direction := fun s =>
    finite_direction_affineSpan_of_finite ℝ s.val.finite_toSet
  have hPk : Module.finrank ℝ P.direction + 1 = k + 1 :=
    (finrank_direction_affineSpan_add_one hσ).trans hσk
  obtain ⟨p, hp, q, hq, hpq⟩ := P.exists_disjoint_segment_of_finrank_add_two_le
    (hsub t₁ ht₁T) (hsub t₂ ht₂T) (hopen t₁ ht₁T) (hopen t₂ ht₂T)
    ⟨_, L.centroid_mem_intrinsicInterior_convexHull ht₁⟩
    ⟨_, L.centroid_mem_intrinsicInterior_convexHull ht₂⟩
    (fun s : S => affineSpan ℝ (s.val : Set E)) fun s _ => by
      have := finrank_direction_affineSpan_add_one s.property.1
      have := s.property.2.1
      omega
  -- The traces of the members of `T` on the segment are closed and cover it, so consecutive
  -- members of a chain of them meet on the segment.
  set c : T → Set E := fun t => convexHull ℝ ((t : Finset E) : Set E) ∩ segment ℝ p q
  have hU : ⋃ t, c t = segment ℝ p q := by
    refine (iUnion_subset fun t => inter_subset_right).antisymm fun y hy => ?_
    have hyσ : y ∈ convexHull ℝ (σ : Set E) := (convex_convexHull ℝ _).segment_subset
      (ht₁σ (intrinsicInterior_subset hp)) (ht₂σ (intrinsicInterior_subset hq)) hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hσ hσk hyσ)
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt, hy⟩
  have hchain := IsPreconnected.transGen_of_iUnion_of_isClosed (s := c) (locallyFinite_of_finite _)
    (hU ▸ (convex_segment p q).isPreconnected)
    (fun t => (t.val.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).inter
      (convexHull_pair (𝕜 := ℝ) p q ▸ (toFinite {p, q}).isClosed_convexHull (𝕜 := ℝ)))
    ⟨t₁, ht₁T⟩ ⟨t₂, ht₂T⟩ ⟨p, intrinsicInterior_subset hp, left_mem_segment ℝ p q⟩
    ⟨q, intrinsicInterior_subset hq, right_mem_segment ℝ p q⟩
  -- Two distinct members of `T` that meet at a point `y` of the segment share `k` vertices.
  refine hchain.to_reflTransGen.lift' Subtype.val fun t t' ⟨y, ⟨hyt, hy⟩, hyt', _⟩ => ?_
  obtain rfl | htt' := eq_or_ne t t'
  · exact .refl
  have hy' : y ∈ convexHull ℝ ((t.val ∩ t'.val : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← L.convexHull_inter_convexHull t.prop.1 t'.prop.1]
    exact ⟨hyt, hyt'⟩
  have hne : (t.val ∩ t'.val).Nonempty :=
    Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy'⟩)
  have hk : k ≤ (t.val ∩ t'.val).card := by
    by_contra! hlt
    refine disjoint_left.1 (hpq ⟨t.val ∩ t'.val, L.down_closed t.prop.1 Finset.inter_subset_left
      hne, hlt, ?_⟩) hy (convexHull_subset_affineSpan _ hy')
    exact (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)).trans t.prop.2.2
  have hcard : (t.val ∩ t'.val).card = k := by
    refine le_antisymm ?_ hk
    by_contra! hgt
    have h₁ : t.val ∩ t'.val = t.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [t.prop.2.1]; omega)
    have h₂ : t.val ∩ t'.val = t'.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t'.prop.2.1]; omega)
    exact htt' (Subtype.ext (h₁.symm.trans h₂))
  exact .single (PreAbstractSimplicialComplex.facetAdj_of_card_inter_eq t.prop.1 t'.prop.1
    t.prop.2.1 t'.prop.2.1 hne hcard)

end Geometry.SimplicialComplex

end
