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
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Cofacets
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.Analysis.Normed.Affine.GeneralPosition
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Topology.Connected.Basic

/-!
# Connectedness of the top simplices of a subdivision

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

From there the connectedness goes over to the whole of `L` when `K` is pure of dimension `k` and
its `k`-simplices are connected in the same way. Each `k`-simplex of `L` lies in the convex hull
of a `k`-simplex of `K`. If two `k`-simplices `σ`, `σ'` of `K` share a `(k - 1)`-simplex `ρ`,
then some `(k - 1)`-simplex `τ` of `L` lies in the convex hull of `ρ`, since the `(k - 1)`-simplices
of `L` inside `ρ` cover it, and `τ` has a cofacet inside `σ` and another inside `σ'`
(`IsSubdivision.encard_setOf_convexHull_subset_eq_one`); these two are adjacent along `τ`. Along a
chain of adjacent `k`-simplices of `K`, the local step joins the `k`-simplices of `L` inside each
of them, and these crossings link consecutive ones.

The converse holds as well: if the `k`-simplices of `L` are connected in this way, so are those of
`K`. Each `k`-simplex of `L` lies in the convex hull of exactly one `k`-simplex of `K`. If two
adjacent `k`-simplices of `L` lie in `k`-simplices `σ`, `σ'` of `K`, their common
`(k - 1)`-simplex lies in the convex hull of `σ ∩ σ'`, so `σ ∩ σ'` has at least `k` vertices, and
`σ = σ'` or `σ` and `σ'` are adjacent. A chain in `L` between `k`-simplices inside two given
`k`-simplices of `K` thus gives a chain in `K` between them.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj`: any two faces of `L` with
  `k + 1` vertices inside the convex hull of a face of `K` with `k + 1` vertices are joined by a
  chain of adjacent faces of `L` with `k + 1` vertices;
  `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_and_convexHull_subset`: the
  chain can be taken inside that convex hull.
* `Geometry.SimplicialComplex.IsSubdivision.exists_facetAdj_of_facetAdj`: when `K` is pure of
  dimension `k`, two adjacent `k`-simplices of `K` contain, in their convex hulls, two adjacent
  `k`-simplices of `L`.
* `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_of_forall`: if the
  `k`-simplices of a pure `k`-dimensional `K` are connected through `(k - 1)`-simplices, so are
  those of `L`.
* `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_vertexScheme`: the same on the
  vertex schemes.
* `Geometry.SimplicialComplex.eq_or_facetAdj_of_facetAdj`: two adjacent `k`-simplices of `L`
  inside the convex hulls of `k`-simplices `σ`, `σ'` of `K` give `σ = σ'` or `σ` adjacent to `σ'`.
* `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_of_forall_subdivision`: if the
  `k`-simplices of `L` are connected through `(k - 1)`-simplices, so are those of a pure
  `k`-dimensional `K`.
* `IsSubdivision.reflTransGen_facetAdj_vertexScheme_of_forall_subdivision`:
  the same on the vertex schemes.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions and general position).
-/

public section

open Set Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {σ σ' t₁ t₂ : Finset E} {k : ℕ}

/-- **The top simplices of a subdivision of a simplex are connected through faces of codimension
one, inside the simplex.** Let `L` be a locally finite subdivision of `K`, for instance a finite
one, and `σ` a face of `K` with `k + 1` vertices. Any two faces `t₁`, `t₂` of `L` with `k + 1`
vertices whose convex hulls lie in that of `σ` are joined by a chain of faces of `L` with `k + 1`
vertices, any two consecutive ones sharing a face of `L` with `k` vertices, and each of them with
its convex hull in that of `σ`. -/
theorem IsSubdivision.reflTransGen_facetAdj_and_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) (ht₁ : t₁ ∈ L.faces) (ht₁k : t₁.card = k + 1)
    (ht₁σ : convexHull ℝ (t₁ : Set E) ⊆ convexHull ℝ (σ : Set E)) (ht₂ : t₂ ∈ L.faces)
    (ht₂k : t₂.card = k + 1) (ht₂σ : convexHull ℝ (t₂ : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    Relation.ReflTransGen (fun t t' => L.FacetAdj k t t' ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) ∧
        convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (σ : Set E)) t₁ t₂ := by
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
  exact .single ⟨PreAbstractSimplicialComplex.facetAdj_of_card_inter_eq t.prop.1 t'.prop.1
    t.prop.2.1 t'.prop.2.1 hne hcard, t.prop.2.2, t'.prop.2.2⟩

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
    Relation.ReflTransGen (L.FacetAdj k) t₁ t₂ :=
  Relation.ReflTransGen.mono (fun _ _ hadj => hadj.1) _ _
    (h.reflTransGen_facetAdj_and_convexHull_subset hL hσ hσk ht₁ ht₁k ht₁σ ht₂ ht₂k ht₂σ)

/-- **Crossing a codimension-one face of `K` in a subdivision.** Let `L` be a locally finite
subdivision of a pure `k`-dimensional complex `K`, and `σ`, `σ'` two `k`-simplices of `K` sharing a
`(k - 1)`-simplex of `K`. Then some `k`-simplex of `L` inside the convex hull of `σ` and some
`k`-simplex of `L` inside the convex hull of `σ'` share a `(k - 1)`-simplex of `L`. -/
theorem IsSubdivision.exists_facetAdj_of_facetAdj (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hσσ' : K.FacetAdj k σ σ') :
    ∃ t ∈ L.faces, t.card = k + 1 ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) ∧
      ∃ t' ∈ L.faces, t'.card = k + 1 ∧
        convexHull ℝ (t' : Set E) ⊆ convexHull ℝ (σ' : Set E) ∧ L.FacetAdj k t t' := by
  obtain ⟨ρ, hρ, hρk, hσρ, hσ'ρ⟩ := PreAbstractSimplicialComplex.facetAdj_iff.1 hσσ'
  obtain ⟨hσ, hσk, hρσ⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 hσρ
  obtain ⟨hσ', hσ'k, hρσ'⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 hσ'ρ
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hρ
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
    Nat.exists_eq_add_one.2 (hρk ▸ Finset.card_pos.2 ⟨v, hv⟩)
  -- A `(k - 1)`-simplex `τ` of `L` inside the convex hull of `ρ`.
  obtain ⟨τ, ⟨hτ, hτk, hτρ⟩, -⟩ :=
    mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hρ hρk (subset_convexHull ℝ _ hv))
  -- It has a cofacet inside the convex hull of each `k`-simplex of `K` containing `ρ`.
  have hcof (s : Finset E) (hs : s ∈ K.faces) (hsk : s.card = j + 1 + 1) (hρs : ρ ⊆ s) :
      ∃ t ∈ L.faces, t.card = j + 1 + 1 ∧ τ ⊆ t ∧
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
    obtain ⟨t, ht, htk, hτt, hts⟩ := nonempty_of_encard_ne_zero <| by
      rw [h.encard_setOf_convexHull_subset_eq_one hL (hK.maximal_of_card_eq hs hsk) hτ
        (by omega) hρs (hρk.trans hτk.symm) hτρ]
      exact one_ne_zero
    exact ⟨t, ht, htk.trans hsk, hτt, hts⟩
  obtain ⟨t, ht, htk, hτt, htσ⟩ := hcof σ hσ hσk hρσ
  obtain ⟨t', ht', ht'k, hτt', ht'σ'⟩ := hcof σ' hσ' hσ'k hρσ'
  exact ⟨t, ht, htk, htσ, t', ht', ht'k, ht'σ', PreAbstractSimplicialComplex.facetAdj_iff.2
    ⟨τ, hτ, hτk, PreAbstractSimplicialComplex.mem_cofacets.2 ⟨ht, htk, hτt⟩,
      PreAbstractSimplicialComplex.mem_cofacets.2 ⟨ht', ht'k, hτt'⟩⟩⟩

/-- **Subdivisions keep the connectedness of the top simplices.** Let `L` be a locally finite
subdivision, for instance a finite one, of a pure `k`-dimensional complex `K`. If any two
`k`-simplices of `K` are joined by a chain of `k`-simplices of `K`, any two consecutive ones
sharing a `(k - 1)`-simplex, then any two `k`-simplices of `L` are joined by such a chain in `L`. -/
theorem IsSubdivision.reflTransGen_facetAdj_of_forall (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hK' : ∀ σ ∈ K.faces, σ.card = k + 1 → ∀ σ' ∈ K.faces, σ'.card = k + 1 →
      Relation.ReflTransGen (K.FacetAdj k) σ σ')
    (ht₁ : t₁ ∈ L.faces) (ht₁k : t₁.card = k + 1) (ht₂ : t₂ ∈ L.faces)
    (ht₂k : t₂.card = k + 1) :
    Relation.ReflTransGen (L.FacetAdj k) t₁ t₂ := by
  obtain ⟨σ₁, hσ₁, hσ₁k, ht₁σ₁⟩ := h.exists_convexHull_subset_card_eq hK ht₁
  obtain ⟨σ₂, hσ₂, hσ₂k, ht₂σ₂⟩ := h.exists_convexHull_subset_card_eq hK ht₂
  -- Follow a chain from `σ₁` to `σ₂` in `K`: every `k`-simplex of `L` inside a `k`-simplex of the
  -- chain is joined to `t₁`.
  suffices H : ∀ σ, Relation.ReflTransGen (K.FacetAdj k) σ₁ σ → σ ∈ K.faces →
      σ.card = k + 1 → ∀ t ∈ L.faces, t.card = k + 1 →
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) →
          Relation.ReflTransGen (L.FacetAdj k) t₁ t from
    H σ₂ (hK' σ₁ hσ₁ hσ₁k σ₂ hσ₂ hσ₂k) hσ₂ hσ₂k t₂ ht₂ ht₂k ht₂σ₂
  intro σ hchain
  induction hchain with
  | refl => exact fun hσ hσk t ht htk htσ =>
      h.reflTransGen_facetAdj hL hσ hσk ht₁ ht₁k ht₁σ₁ ht htk htσ
  | @tail σ σ' _ hσσ' ih =>
    intro hσ' hσ'k t ht htk htσ'
    obtain ⟨ρ, -, -, hσρ, -⟩ := PreAbstractSimplicialComplex.facetAdj_iff.1 hσσ'
    obtain ⟨hσ, hσk, -⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 hσρ
    obtain ⟨u, hu, huk, huσ, u', hu', hu'k, hu'σ', huu'⟩ :=
      h.exists_facetAdj_of_facetAdj hL hK hσσ'
    exact ((ih hσ hσk u hu huk huσ).tail huu').trans
      (h.reflTransGen_facetAdj hL hσ' hσ'k hu' hu'k hu'σ' ht htk htσ')

/-- **Subdivisions keep the connectedness of the top simplices, on the vertex schemes.** Let `L`
be a locally finite subdivision of a pure `k`-dimensional complex `K`. If any two `k`-simplices of
the vertex scheme of `K` are joined by a chain of adjacent `k`-simplices, then so are any two
`k`-simplices of the vertex scheme of `L`: this is the condition `facets_connected` of
`PreAbstractSimplicialComplex.IsPseudomanifold`. -/
theorem IsSubdivision.reflTransGen_facetAdj_vertexScheme (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hK' : ∀ σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ.card = k + 1 →
      ∀ σ' ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ'.card = k + 1 →
        Relation.ReflTransGen (K.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) σ σ') :
    ∀ τ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ.card = k + 1 →
      ∀ τ' ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ'.card = k + 1 →
        Relation.ReflTransGen (L.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) τ τ' := by
  intro τ hτ hτk τ' hτ' hτ'k
  rw [reflTransGen_facetAdj_vertexScheme_iff]
  refine h.reflTransGen_facetAdj_of_forall hL hK (fun σ hσ hσk σ' hσ' hσ'k => ?_)
    (mem_vertexScheme_iff.1 hτ) (by rw [Finset.card_map, hτk])
    (mem_vertexScheme_iff.1 hτ') (by rw [Finset.card_map, hτ'k])
  obtain ⟨σ, hσK, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ
  obtain ⟨σ', hσ'K, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ'
  rw [Finset.card_map] at hσk hσ'k
  exact (reflTransGen_facetAdj_vertexScheme_iff K k).1 (hK' σ hσK hσk σ' hσ'K hσ'k)

/-- **Adjacent top simplices lie in equal or adjacent top simplices.** Let `K` and `L` be
geometric simplicial complexes, and `t₁`, `t₂` two faces of `L` with `k + 1` vertices sharing a
face of `L` with `k` vertices. If the convex hulls of `t₁` and `t₂` lie in those of faces `σ` and
`σ'` of `K` with `k + 1` vertices, then `σ = σ'` or `σ` and `σ'` share a face of `K` with `k`
vertices. The complex `L` need not be a subdivision of `K`. -/
theorem eq_or_facetAdj_of_facetAdj (htt' : L.FacetAdj k t₁ t₂) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) (hσ' : σ' ∈ K.faces) (hσ'k : σ'.card = k + 1)
    (ht₁σ : convexHull ℝ (t₁ : Set E) ⊆ convexHull ℝ (σ : Set E))
    (ht₂σ' : convexHull ℝ (t₂ : Set E) ⊆ convexHull ℝ (σ' : Set E)) :
    σ = σ' ∨ K.FacetAdj k σ σ' := by
  classical
  obtain ⟨τ, hτ, hτk, ht₁τ, ht₂τ⟩ := PreAbstractSimplicialComplex.facetAdj_iff.1 htt'
  obtain ⟨-, -, hτt₁⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 ht₁τ
  obtain ⟨-, -, hτt₂⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 ht₂τ
  -- The convex hull of `τ` lies in those of `σ` and `σ'`, hence in that of `σ ∩ σ'`, so `σ ∩ σ'`
  -- has at least `k` vertices.
  have hτσσ' : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ ((σ ∩ σ' : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hσ hσ']
    exact subset_inter ((convexHull_mono (Finset.coe_subset.2 hτt₁)).trans ht₁σ)
      ((convexHull_mono (Finset.coe_subset.2 hτt₂)).trans ht₂σ')
  have hk : k ≤ (σ ∩ σ').card := hτk ▸ (L.indep hτ).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hτσσ'.trans (convexHull_subset_affineSpan _)))
  have hk0 : 0 < k := hτk ▸ (L.nonempty_of_mem_faces hτ).card_pos
  by_cases hcard : (σ ∩ σ').card = k
  · exact .inr (PreAbstractSimplicialComplex.facetAdj_of_card_inter_eq hσ hσ' hσk hσ'k
      (Finset.card_pos.1 (by omega)) hcard)
  · have h₁ : σ ∩ σ' = σ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h₂ : σ ∩ σ' = σ' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact .inl (h₁.symm.trans h₂)

/-- **The connectedness of the top simplices passes from a subdivision back to the complex.** Let
`L` be a locally finite subdivision, for instance a finite one, of a pure `k`-dimensional complex
`K`. If any two `k`-simplices of `L` are joined by a chain of `k`-simplices of `L`, any two
consecutive ones sharing a `(k - 1)`-simplex, then any two `k`-simplices of `K` are joined by such
a chain in `K`. This is the converse of `IsSubdivision.reflTransGen_facetAdj_of_forall`. -/
theorem IsSubdivision.reflTransGen_facetAdj_of_forall_subdivision (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hL' : ∀ t ∈ L.faces, t.card = k + 1 → ∀ t' ∈ L.faces, t'.card = k + 1 →
      Relation.ReflTransGen (L.FacetAdj k) t t')
    (hσ : σ ∈ K.faces) (hσk : σ.card = k + 1) (hσ' : σ' ∈ K.faces) (hσ'k : σ'.card = k + 1) :
    Relation.ReflTransGen (K.FacetAdj k) σ σ' := by
  -- Two `k`-simplices `t₁`, `t₂` of `L` inside the convex hulls of `σ` and `σ'`.
  have htop (s : Finset E) (hs : s ∈ K.faces) (hsk : s.card = k + 1) :
      ∃ t ∈ L.faces, t.card = k + 1 ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨t, ⟨ht, htk, hts⟩, -⟩ :=
      mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hs hsk (subset_convexHull ℝ _ hv))
    exact ⟨t, ht, htk, hts⟩
  obtain ⟨t₁, ht₁, ht₁k, ht₁σ⟩ := htop σ hσ hσk
  obtain ⟨t₂, ht₂, ht₂k, ht₂σ'⟩ := htop σ' hσ' hσ'k
  -- Follow a chain from `t₁` to `t₂` in `L`: every `k`-simplex of `K` whose convex hull contains
  -- that of a member of the chain is joined to `σ`.
  suffices H : ∀ t, Relation.ReflTransGen (L.FacetAdj k) t₁ t → ∀ s ∈ K.faces, s.card = k + 1 →
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) →
        Relation.ReflTransGen (K.FacetAdj k) σ s from
    H t₂ (hL' t₁ ht₁ ht₁k t₂ ht₂ ht₂k) σ' hσ' hσ'k ht₂σ'
  intro t hchain
  induction hchain with
  | refl =>
    intro s hs hsk ht₁s
    rw [eq_of_convexHull_subset_of_card_eq ht₁ hσ hs (ht₁k.trans hσk.symm) (ht₁k.trans hsk.symm)
      ht₁σ ht₁s]
  | @tail t t' _ htt' ih =>
    intro s' hs' hs'k ht's'
    obtain ⟨ρ, -, -, htρ, -⟩ := PreAbstractSimplicialComplex.facetAdj_iff.1 htt'
    obtain ⟨ht, -, -⟩ := PreAbstractSimplicialComplex.mem_cofacets.1 htρ
    obtain ⟨s, hs, hsk, hts⟩ := h.exists_convexHull_subset_card_eq hK ht
    obtain rfl | hss' := eq_or_facetAdj_of_facetAdj htt' hs hsk hs' hs'k hts ht's'
    · exact ih s hs hsk hts
    · exact (ih s hs hsk hts).tail hss'

/-- **The connectedness of the top simplices passes from a subdivision back to the complex, on the
vertex schemes.** Let `L` be a locally finite subdivision of a pure `k`-dimensional complex `K`. If
any two `k`-simplices of the vertex scheme of `L` are joined by a chain of adjacent `k`-simplices,
then so are any two `k`-simplices of the vertex scheme of `K`: the condition `facets_connected` of
`PreAbstractSimplicialComplex.IsPseudomanifold` passes from `L` to `K`. This is the converse of
`IsSubdivision.reflTransGen_facetAdj_vertexScheme`. -/
theorem IsSubdivision.reflTransGen_facetAdj_vertexScheme_of_forall_subdivision
    (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k)
    (hL' : ∀ τ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ.card = k + 1 →
      ∀ τ' ∈ L.vertexScheme.toPreAbstractSimplicialComplex, τ'.card = k + 1 →
        Relation.ReflTransGen (L.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) τ τ') :
    ∀ σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ.card = k + 1 →
      ∀ σ' ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ'.card = k + 1 →
        Relation.ReflTransGen (K.vertexScheme.toPreAbstractSimplicialComplex.FacetAdj k) σ σ' := by
  intro σ hσ hσk σ' hσ' hσ'k
  rw [reflTransGen_facetAdj_vertexScheme_iff]
  refine h.reflTransGen_facetAdj_of_forall_subdivision hL hK (fun t ht htk t' ht' ht'k => ?_)
    (mem_vertexScheme_iff.1 hσ) (by rw [Finset.card_map, hσk])
    (mem_vertexScheme_iff.1 hσ') (by rw [Finset.card_map, hσ'k])
  obtain ⟨t, htL, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 ht
  obtain ⟨t', ht'L, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 ht'
  rw [Finset.card_map] at htk ht'k
  exact (reflTransGen_facetAdj_vertexScheme_iff L k).1 (hL' t htL htk t' ht'L ht'k)

end Geometry.SimplicialComplex

end
