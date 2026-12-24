/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Basic facts about geometric simplicial complexes

Facts about Mathlib's `Geometry.SimplicialComplex` that Mathlib and Tau Ceti do not state.

## Main results

* `Geometry.SimplicialComplex.vertices_toPreAbstractSimplicialComplex`: the vertices of the
  precomplex of faces of a complex are the vertices of the complex.
* `Geometry.SimplicialComplex.finite_vertices`: a complex with finitely many simplices has
  finitely many vertices.
* `Geometry.SimplicialComplex.finite_faces_of_finite_vertices`: conversely, a complex with
  finitely many vertices has finitely many simplices.
* `Geometry.SimplicialComplex.locallyFinite_convexHull_of_le`: a subcomplex of a complex whose
  simplices form a locally finite family has the same property.
* `Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite`: the simplices of a complex with
  finitely many faces form a locally finite family.
* `Geometry.SimplicialComplex.maximal_mem_faces_iff_mem_facets`: the maximal faces of a complex,
  written with `Maximal`, are Mathlib's `Geometry.SimplicialComplex.facets`.
* `Geometry.SimplicialComplex.exists_maximal_mem_convexHull`: in a locally finite complex, each
  point of the space lies in the convex hull of a maximal face.
* `Geometry.SimplicialComplex.not_convexHull_subset_of_subset_of_card_eq`: if the convex hull of a
  nonempty finite set `τ` with `k` points lies in that of no face of a complex with `k` vertices,
  it lies in that of no subset of a face with as many points as `τ`.
* `Geometry.SimplicialComplex.card_le_card_of_convexHull_subset`: a face whose convex hull lies in
  that of a finite set `τ` has at most as many vertices as `τ` has points.
* `Geometry.SimplicialComplex.affineSpan_eq_of_convexHull_subset`: two faces of geometric
  complexes with as many vertices as each other, the convex hull of one inside that of the other,
  have the same affine span.
* `Geometry.SimplicialComplex.centroid_mem_intrinsicInterior_convexHull`: the centroid of a face
  lies in the intrinsic interior of the face's convex hull. This is
  `Finset.centroid_mem_intrinsicInterior_convexHull`, which rests on Tau Ceti's
  `AffineIndependent.centroid_mem_intrinsicInterior_convexHull`, read for a face of a complex.
* `Geometry.SimplicialComplex.subset_convexHull_of_mem_intrinsicInterior`: if a set `C` inside a
  face of a complex has a point of its intrinsic interior in the convex hull of a face `t`, then
  `C` lies in the convex hull of `t`.
* `Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_convexHull_subset`: if the
  convex hull of a face `s` of a complex lies in that of a face `t` of another, with as many
  vertices, a face of the second complex whose convex hull meets the open simplex of `s`
  contains `t`.
* `Geometry.SimplicialComplex.eq_of_convexHull_subset_of_card_eq`: the convex hull of a face `s`
  of a complex lies in that of at most one face of another complex with as many vertices.
* `Geometry.SimplicialComplex.biUnion_convexHull_mem_nhdsWithin_space`: near a point of
  the intrinsic interior of a face `t` of a locally finite complex, the space of the complex lies
  in the union of the faces containing `t`.
* `Geometry.SimplicialComplex.convexHull_mem_nhdsWithin_space_of_maximal`: near a point of the
  intrinsic interior of a maximal face of a locally finite complex, the space of the complex lies
  in that face.
-/

public section

open Set Filter Topology

namespace Geometry.SimplicialComplex

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E} {σ τ : Finset E} {k : ℕ} {x : E}

/-- The vertices of the precomplex of faces of a geometric simplicial complex `K` are the
vertices of `K`. -/
@[simp]
theorem vertices_toPreAbstractSimplicialComplex :
    K.toPreAbstractSimplicialComplex.vertices = K.vertices :=
  Set.ext fun _ => PreAbstractSimplicialComplex.mem_vertices.trans mem_vertices.symm

/-- A geometric simplicial complex with finitely many simplices has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun t _ => t.finite_toSet

/-- A geometric simplicial complex with finitely many vertices has finitely many simplices: each
simplex is a set of vertices. -/
theorem finite_faces_of_finite_vertices (hK : K.vertices.Finite) : K.faces.Finite :=
  (hK.finite_subsets.preimage Finset.coe_injective.injOn).subset fun _ hσ v hv => mem_vertices.2
    (K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))

/-- If the convex hulls of the faces of `L` form a locally finite family, so do those of the faces
of a subcomplex `K ≤ L`. -/
theorem locallyFinite_convexHull_of_le [TopologicalSpace E] (hKL : K ≤ L)
    (hL : LocallyFinite fun f : L.faces => convexHull 𝕜 (f : Set E)) :
    LocallyFinite fun f : K.faces => convexHull 𝕜 (f : Set E) :=
  hL.comp_injective (g := Set.inclusion hKL) (Set.inclusion_injective _)

/-- The convex hulls of the faces of a geometric complex with finitely many faces form a locally
finite family. -/
theorem locallyFinite_convexHull_of_finite [TopologicalSpace E] (hK : K.faces.Finite) :
    LocallyFinite fun f : K.faces => convexHull 𝕜 (f : Set E) :=
  haveI : Finite K.faces := hK.to_subtype
  locallyFinite_of_finite _

/-- A finite set is a maximal face of `K`, in the sense of `Maximal`, exactly when it is one of
Mathlib's facets of `K`. -/
theorem maximal_mem_faces_iff_mem_facets {s : Finset E} :
    Maximal (· ∈ K.faces) s ↔ s ∈ K.facets := by
  simp only [maximal_iff, mem_facets]

/-- In a locally finite geometric complex `L`, every point of the space of `L` lies in the convex
hull of a maximal face of `L`. -/
theorem exists_maximal_mem_convexHull [TopologicalSpace E]
    (hL : LocallyFinite fun f : L.faces => convexHull 𝕜 (f : Set E)) (hx : x ∈ L.space) :
    ∃ u, Maximal (· ∈ L.faces) u ∧ x ∈ convexHull 𝕜 (u : Set E) := by
  -- The faces of `L` whose convex hull contains `x` form a finite nonempty family.
  set S := {s | s ∈ L.faces ∧ x ∈ convexHull 𝕜 (s : Set E)}
  have hSfin : S.Finite := by
    refine ((hL.point_finite x).image Subtype.val).subset fun s ⟨hs, hxs⟩ => ?_
    exact ⟨⟨s, hs⟩, hxs, rfl⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  obtain ⟨u, -, hu⟩ := hSfin.exists_le_maximal (a := s) ⟨hs, hxs⟩
  -- A maximal member of that family is a maximal face of `L`.
  exact ⟨u, ⟨hu.prop.1, fun f hf huf =>
    hu.2 ⟨hf, convexHull_mono (Finset.coe_subset.2 huf) hu.prop.2⟩ huf⟩, hu.prop.2⟩

/-- Let `τ` be a nonempty finite set with `k` points whose convex hull lies in that of no face of
`K` with `k` vertices. Then its convex hull lies in that of no subset of a face `σ` of `K` with as
many points as `τ`. -/
theorem not_convexHull_subset_of_subset_of_card_eq (hσ : σ ∈ K.faces)
    (hτ : τ.Nonempty) (hτk : τ.card = k)
    (hρ : ∀ ρ ∈ K.faces, ρ.card = k → ¬convexHull 𝕜 (τ : Set E) ⊆ convexHull 𝕜 (ρ : Set E)) :
    ∀ ρ ⊆ σ, ρ.card = τ.card → ¬convexHull 𝕜 (τ : Set E) ⊆ convexHull 𝕜 (ρ : Set E) :=
  fun ρ hρσ hρτ =>
    hρ ρ (K.down_closed hσ hρσ (Finset.card_pos.1 (hρτ ▸ hτ.card_pos))) (hρτ.trans hτk)

/-- A face `σ` of a geometric complex whose convex hull lies in the convex hull of a finite set `τ`
has at most as many vertices as `τ` has points. -/
theorem card_le_card_of_convexHull_subset [StrongRankCondition 𝕜] (hσ : σ ∈ K.faces)
    (h : convexHull 𝕜 (σ : Set E) ⊆ convexHull 𝕜 (τ : Set E)) : σ.card ≤ τ.card :=
  (K.indep hσ).card_le_card_of_subset_affineSpan
    ((subset_convexHull 𝕜 _).trans (h.trans (convexHull_subset_affineSpan _)))

end Ring

section Field

/-- Let `s` be a face of `L` and `t` a face of `K`, for geometric complexes `K` and `L`, with as
many vertices as each other. If the convex hull of `s` lies in that of `t`, then `s` and `t` have
the same affine span. -/
theorem affineSpan_eq_of_convexHull_subset {𝕜 F : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [AddCommGroup F] [Module 𝕜 F] {K L : SimplicialComplex 𝕜 F} {s t : Finset F}
    (hs : s ∈ L.faces) (ht : t ∈ K.faces) (hst : s.card = t.card)
    (hconv : convexHull 𝕜 (s : Set F) ⊆ convexHull 𝕜 (t : Set F)) :
    affineSpan 𝕜 (s : Set F) = affineSpan 𝕜 (t : Set F) := by
  have := finite_direction_affineSpan_of_finite 𝕜 t.finite_toSet
  exact (L.indep hs).affineSpan_eq_of_subset_of_card_eq_finrank_add_one
    ((subset_convexHull 𝕜 _).trans (hconv.trans (convexHull_subset_affineSpan _)))
    (by rw [hst, finrank_direction_affineSpan_add_one ht])

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {s σ t t' : Finset E} {C : Set E} {x : E}

/-- The centroid of a face of a geometric simplicial complex lies in the intrinsic interior of the
face's convex hull. -/
theorem centroid_mem_intrinsicInterior_convexHull (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
  Finset.centroid_mem_intrinsicInterior_convexHull (K.nonempty_of_mem_faces hs) (K.indep hs)

/-- Let `C` be a subset of the convex hull of a face `σ` of a geometric simplicial complex, and `t`
a face. If a point of the intrinsic interior of `C` lies in the convex hull of `t`, then all of `C`
does. -/
theorem subset_convexHull_of_mem_intrinsicInterior (hσ : σ ∈ K.faces)
    (hCσ : C ⊆ convexHull ℝ (σ : Set E)) (ht : t ∈ K.faces) (hx : x ∈ intrinsicInterior ℝ C)
    (hxt : x ∈ convexHull ℝ (t : Set E)) : C ⊆ convexHull ℝ (t : Set E) := by
  -- `x` lies in the convex hull of `σ ∩ t`, an extreme subset of the convex hull of `σ`.
  have hxσt : x ∈ convexHull ℝ ((σ : Set E) ∩ t) := by
    rw [← K.convexHull_inter_convexHull hσ ht]
    exact ⟨hCσ (intrinsicInterior_subset hx), hxt⟩
  exact ((K.indep hσ).isExtreme_convexHull_inter (t : Set E)).subset_of_mem_intrinsicInterior hCσ
    hxσt hx |>.trans (convexHull_mono Set.inter_subset_right)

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

/-- **Near a point of an open face, a locally finite complex is covered by the faces through that
face.** If `L` is locally finite, `t` is a face of `L` and `x` lies in the intrinsic interior of
the convex hull of `t`, then every point of the space of `L` close enough to `x` lies in the
convex hull of a face of `L` containing `t`.

A face of `L` whose convex hull contains `x` contains `t`: this is
`subset_of_mem_intrinsicInterior_of_mem_convexHull`. -/
theorem biUnion_convexHull_mem_nhdsWithin_space
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (ht : t ∈ L.faces) (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) :
    (⋃ s ∈ L.faces, ⋃ (_ : t ⊆ s), convexHull ℝ (s : Set E)) ∈ 𝓝[L.space] x := by
  -- Close to `x`, a face whose convex hull contains the point also contains `x` in its hull, so
  -- it contains `t`.
  filter_upwards [nhdsWithin_le_nhds
      (hL.eventually_subset (fun f => f.val.finite_toSet.isClosed_convexHull ℝ) x),
    self_mem_nhdsWithin] with y hy hyL
  obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 hyL
  exact mem_iUnion₂.2 ⟨f, hf, mem_iUnion.2
    ⟨subset_of_mem_intrinsicInterior_of_mem_convexHull ht hf hx (hy (a := ⟨f, hf⟩) hyf), hyf⟩⟩

/-- If `s` is a maximal face of a locally finite complex `L` and `x` lies in the intrinsic
interior of the convex hull of `s`, then every point of the space of `L` close enough to `x` lies
in the convex hull of `s`. -/
theorem convexHull_mem_nhdsWithin_space_of_maximal
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hs : Maximal (· ∈ L.faces) s) (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    convexHull ℝ (s : Set E) ∈ 𝓝[L.space] x :=
  mem_of_superset (biUnion_convexHull_mem_nhdsWithin_space hL hs.prop hx) <|
    iUnion₂_subset fun f hf => iUnion_subset fun hsf => by rw [(hs.2 hf hsf).antisymm hsf]

end Real

end Geometry.SimplicialComplex

end
