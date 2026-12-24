/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Purity of subdivisions of geometric simplicial complexes

A geometric simplicial complex `K` is pure of dimension `k` when its faces, as an abstract
complex, are (`K.toPreAbstractSimplicialComplex.IsPure k`, written `K.IsPure k`): every face
lies in a face with `k + 1` vertices. This file shows that a locally finite subdivision `L` of
such a `K`, in particular a finite one, is pure of the same dimension, and conversely.

The bound on the number of vertices needs no finiteness: a face of `L` lies in the convex hull of
a face of `K`, hence in its affine span, and its vertices are affinely independent. For the
existence of the `k`-simplices, let `u` be a maximal face of `L`, inside a `k`-simplex `t` of `K`.
The centroid `x` of `u` lies in no face of `L` other than `u`. By local finiteness the faces of `L`
that miss `x` have closed union, so the points of the convex hull of `t` near `x` lie in the
convex hull of `u`. Moving from `x` towards each vertex of `t` then shows that `t` lies in the
affine span of `u`, so `u` has at least `k + 1` vertices.

Local finiteness cannot be dropped, even when `K` is finite: the segment `[0, 1]` is subdivided by
the point `0` together with the segments `[1 / (n + 1), 1 / n]`, and the vertex `0` of this
subdivision lies in no edge.

Conversely, purity passes from a locally finite subdivision `L` back to `K`. By local finiteness
only finitely many faces of `L` contain a given point, so one of them is maximal in `L`
(`exists_maximal_mem_convexHull`). Taking that point to be the centroid of a face `t` of `K`, the
face of `K` whose convex hull contains that maximal face contains `t`, so the maximal face has at
least as many vertices as `t` (`IsSubdivision.exists_maximal_card_le`); this bounds the number of
vertices of the faces of `K`. For a maximal face `σ` of `K`, the same face of `K` is `σ` itself,
so the convex hull of `σ` contains a maximal face of `L`, which has `k + 1` vertices. Here too
local finiteness is needed: the points of a triangle, each taken as a face, form a subdivision of
it that is pure of dimension `0`.

## Main results

* `PreAbstractSimplicialComplex.exists_subset_maximal_of_card_le`: in a complex with a bound on
  the number of vertices of its faces, every face lies in a maximal face.
* `PreAbstractSimplicialComplex.IsPure.maximal_of_card_eq`: in a pure complex of dimension `k`,
  a face with `k + 1` vertices is maximal.
* `Geometry.SimplicialComplex.IsSubdivision.exists_card_le`: every face of a subdivision has at
  most as many vertices as some face of the subdivided complex.
* `Geometry.SimplicialComplex.IsSubdivision.card_le`: a face of a subdivision of a pure
  `k`-dimensional complex has at most `k + 1` vertices.
* `Geometry.SimplicialComplex.IsSubdivision.exists_convexHull_subset_card_eq`: the convex hull
  of a face of such a subdivision lies in that of a `k`-simplex of the subdivided complex.
* `Geometry.SimplicialComplex.biUnion_convexHull_mem_nhdsWithin_space`: near a point of
  the intrinsic interior of a face `t` of a locally finite complex, the space of the complex lies
  in the union of the faces containing `t`.
* `Geometry.SimplicialComplex.convexHull_mem_nhdsWithin_space_of_maximal`: near a point of the
  intrinsic interior of a maximal face of a locally finite complex, the space of the complex lies
  in that face.
* `Geometry.SimplicialComplex.IsSubdivision.card_le_card_of_maximal`: a maximal face of a locally
  finite subdivision has at least as many vertices as any face of the subdivided complex
  containing it.
* `Geometry.SimplicialComplex.exists_maximal_mem_convexHull`: in a locally finite complex, each
  point of the space lies in the convex hull of a maximal face.
* `Geometry.SimplicialComplex.IsSubdivision.exists_maximal_convexHull_subset`: every face of the
  subdivided complex lies in a face whose convex hull contains a maximal face of a locally finite
  subdivision.
* `Geometry.SimplicialComplex.IsSubdivision.exists_maximal_card_le`: every face of the subdivided
  complex has at most as many vertices as some maximal face of a locally finite subdivision.
* `Geometry.SimplicialComplex.IsSubdivision.isPure`: a locally finite subdivision of a pure
  `k`-dimensional complex is pure of dimension `k`.
* `Geometry.SimplicialComplex.IsSubdivision.exists_mem_faces_card_eq`: it has a face with `k + 1`
  vertices if the subdivided complex has a face.
* `Geometry.SimplicialComplex.IsSubdivision.card_le_of_forall_card_le`: if the faces of a locally
  finite subdivision have at most `n` vertices, so do those of the subdivided complex.
* `Geometry.SimplicialComplex.IsSubdivision.isPure_iff`: a locally finite subdivision is pure of
  dimension `k` exactly when the subdivided complex is.
* `Geometry.SimplicialComplex.IsSubdivision.exists_mem_faces_card_eq_iff`: when the subdivided
  complex is pure of dimension `k`, a locally finite subdivision has a face with `k + 1` vertices
  exactly when the subdivided complex has.
* `Geometry.SimplicialComplex.IsSubdivision.exists_coface_of_convexHull_subset`: a face of the
  subdivision inside the convex hull of a `k`-simplex of the subdivided complex lies in a face
  with `k + 1` vertices inside it.
* `Geometry.SimplicialComplex.IsSubdivision.convexHull_subset_biUnion_card_eq`: the convex hull
  of such a `k`-simplex is covered by the faces of the subdivision with `k + 1` vertices inside it.
* `Geometry.SimplicialComplex.IsSubdivision.exists_card_eq_convexHull_subset`: in particular, one
  of these faces lies inside it.
* `Geometry.SimplicialComplex.IsSubdivision.finite_faces`: a complex with a finite subdivision is
  finite.
* `Geometry.SimplicialComplex.isPure_restrictConvexHull_convexHull`: the faces of a complex inside
  the convex hull of one of its `k`-simplices form a pure complex of dimension `k`.
* `Geometry.SimplicialComplex.map_val_vertexScheme`: relabeling the faces of the vertex scheme
  by their points gives back the complex.
* `Geometry.SimplicialComplex.isPure_vertexScheme_iff`,
  `Geometry.SimplicialComplex.exists_mem_vertexScheme_card_eq_iff`: purity and faces of a given
  size read on the vertex scheme.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7 (subdivisions of cells, in the proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)).
-/

public section

open Set Filter Topology

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {m : ℕ} {σ : Finset ι}

/-- In a complex whose faces have at most `m` vertices, every face lies in a maximal face. -/
theorem exists_subset_maximal_of_card_le (hK : ∀ τ ∈ K, τ.card ≤ m) (hσ : σ ∈ K) :
    ∃ τ, σ ⊆ τ ∧ Maximal (· ∈ K) τ := by
  induction hn : m - σ.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hm : Maximal (· ∈ K) σ
    · exact ⟨σ, subset_rfl, hm⟩
    · obtain ⟨τ, hτ, hστ, hτσ⟩ : ∃ τ ∈ K, σ ⊆ τ ∧ ¬τ ⊆ σ := by
        simpa [Maximal, hσ] using hm
      have hlt := Finset.card_lt_card ⟨hστ, hτσ⟩
      obtain ⟨ρ, hτρ, hρ⟩ := ih _ (by have := hK τ hτ; omega) hτ rfl
      exact ⟨ρ, hστ.trans hτρ, hρ⟩

/-- In a pure complex of dimension `m`, a face with `m + 1` vertices is maximal. -/
theorem IsPure.maximal_of_card_eq (hK : K.IsPure m) (hσ : σ ∈ K) (hσm : σ.card = m + 1) :
    Maximal (· ∈ K) σ :=
  ⟨hσ, fun _ hτ hστ => (Finset.eq_of_subset_of_card_le hστ (hσm ▸ hK.card_le hτ)).ge⟩

end PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} {n : ℕ}

variable (K) in
/-- Relabeling the faces of the vertex scheme of a geometric complex `K` by their points gives
back the faces of `K`. -/
theorem map_val_vertexScheme [DecidableEq E] :
    K.vertexScheme.toPreAbstractSimplicialComplex.map (Subtype.val : K.vertices → E) =
      K.toPreAbstractSimplicialComplex := by
  rw [vertexScheme_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.map_val_restrict fun _ hτ _ hx =>
    mem_vertices_of_mem_faces hτ hx

/-- The vertex scheme of a geometric complex is pure of dimension `n` exactly when the complex
is. -/
theorem isPure_vertexScheme_iff :
    K.vertexScheme.IsPure n ↔ K.IsPure n := by
  classical
  rw [← PreAbstractSimplicialComplex.isPure_map_iff Subtype.val Subtype.val_injective,
    map_val_vertexScheme]

/-- The vertex scheme of a geometric complex has a face with `n` vertices exactly when the
complex has. -/
theorem exists_mem_vertexScheme_card_eq_iff :
    (∃ σ ∈ K.vertexScheme, σ.card = n) ↔ ∃ s ∈ K.faces, s.card = n := by
  simp_rw [mem_faces_iff_exists_mem_vertexScheme]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, Finset.card_map _⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, (Finset.card_map _).symm⟩

end VertexScheme

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} {t : Finset E} {k : ℕ}

/-- The faces of `K` inside the convex hull of a face `t` with `k + 1` vertices form a pure
complex of dimension `k`: each of them is a subset of `t`. -/
theorem isPure_restrictConvexHull_convexHull (ht : t ∈ K.faces) (htk : t.card = k + 1) :
    (K.restrictConvexHull (convexHull 𝕜 (t : Set E))).IsPure k :=
  PreAbstractSimplicialComplex.isPure_iff.2 fun _ hs =>
    have hs := mem_restrictConvexHull_faces.1 hs
    ⟨t, mem_restrictConvexHull_faces.2 ⟨ht, subset_rfl⟩,
      (K.face_subset_face_iff hs.1 ht).1 hs.2, htk⟩

end Ring

section Field

variable {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E} {s : Finset E} {k : ℕ}

/-- Every face of a subdivision `L` of `K` has at most as many vertices as some face of `K`. -/
theorem IsSubdivision.exists_card_le (h : L.IsSubdivision K) (hs : s ∈ L.faces) :
    ∃ t ∈ K.faces, s.card ≤ t.card := by
  obtain ⟨t, ht, hst⟩ := h.exists_convexHull_subset hs
  exact ⟨t, ht, (L.indep hs).card_le_card_of_subset_affineSpan <|
    (subset_convexHull 𝕜 _).trans (hst.trans (convexHull_subset_affineSpan _))⟩

/-- A face of a subdivision of a pure `k`-dimensional complex has at most `k + 1` vertices. -/
theorem IsSubdivision.card_le (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hs : s ∈ L.faces) : s.card ≤ k + 1 := by
  obtain ⟨t, ht, hst⟩ := h.exists_card_le hs
  exact hst.trans (hK.card_le ht)

/-- In a subdivision `L` of a pure `k`-dimensional complex `K`, the convex hull of every face of
`L` lies in that of a face of `K` with `k + 1` vertices. -/
theorem IsSubdivision.exists_convexHull_subset_card_eq (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hs : s ∈ L.faces) :
    ∃ t ∈ K.faces, t.card = k + 1 ∧ convexHull 𝕜 (s : Set E) ⊆ convexHull 𝕜 (t : Set E) := by
  obtain ⟨t, ht, hst⟩ := h.exists_convexHull_subset hs
  obtain ⟨t', ht', htt', hcard⟩ := hK.exists_coface ht
  exact ⟨t', ht', hcard, hst.trans (convexHull_mono htt')⟩

end Field

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K L : SimplicialComplex 𝕜 E}

/-- A complex with a subdivision that has finitely many faces has finitely many faces: its
vertices are vertices of the subdivision. -/
theorem IsSubdivision.finite_faces (h : L.IsSubdivision K) (hL : L.faces.Finite) :
    K.faces.Finite :=
  (((finite_vertices hL).subset h.vertices_subset).finite_subsets.preimage
    Finset.coe_injective.injOn).subset fun _ hσ v hv => mem_vertices.2
      (K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))

end LinearOrderedField

section LocallyFinite

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {L : SimplicialComplex 𝕜 E} {x : E}

/-- In a locally finite geometric complex `L`, every point of the space of `L` lies in the convex
hull of a maximal face of `L`. -/
theorem exists_maximal_mem_convexHull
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

end LocallyFinite

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {s t σ : Finset E} {x : E} {k : ℕ}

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

/-- In a locally finite subdivision `L` of `K`, a maximal face `s` of `L` has at least as many
vertices as any face `t` of `K` whose convex hull contains that of `s`. -/
theorem IsSubdivision.card_le_card_of_maximal (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hs : Maximal (· ∈ L.faces) s) (ht : t ∈ K.faces)
    (hst : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) : t.card ≤ s.card := by
  set x := s.centroid ℝ id
  have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    L.centroid_mem_intrinsicInterior_convexHull hs.prop
  have hxs : x ∈ convexHull ℝ (s : Set E) := intrinsicInterior_subset hx
  have hloc := mem_nhdsWithin_iff_eventually.1
    (convexHull_mem_nhdsWithin_space_of_maximal hL hs hx)
  -- Every vertex of `t` lies in the affine span of `s`.
  refine (K.indep ht).card_le_card_of_subset_affineSpan fun v hv => ?_
  have hcont : Continuous fun ε : ℝ => x + ε • (v - x) := by fun_prop
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (x + ε • (v - x) ∈ L.space → x + ε • (v - x) ∈ convexHull ℝ (s : Set E)) ∧ ε ≤ 1 := by
    refine (Filter.Eventually.and ?_ (eventually_le_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds
    have h0 : Tendsto (fun ε : ℝ => x + ε • (v - x)) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    exact h0.eventually hloc
  obtain ⟨ε, ⟨hεs, hε1⟩, hε0⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hyt : x + ε • (v - x) ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem (hst hxs) (subset_convexHull ℝ _ hv) ⟨hε0.le, hε1⟩
  have hy : x + ε • (v - x) ∈ convexHull ℝ (s : Set E) :=
    hεs (h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, hyt⟩)
  set A := affineSpan ℝ (s : Set E)
  have hxA : x ∈ A := convexHull_subset_affineSpan _ hxs
  have hd : ε • (v - x) ∈ A.direction := by
    simpa using A.vsub_mem_direction (convexHull_subset_affineSpan _ hy) hxA
  have hd' : v - x ∈ A.direction := by
    simpa [smul_smul, inv_mul_cancel₀ hε0.ne'] using A.direction.smul_mem ε⁻¹ hd
  simpa using A.vadd_mem_of_mem_direction hd' hxA

/-- In a locally finite subdivision `L` of `K`, every face `t` of `K` lies in a face `t'` of `K`
whose convex hull contains that of some maximal face of `L`. -/
theorem IsSubdivision.exists_maximal_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (ht : t ∈ K.faces) :
    ∃ u, Maximal (· ∈ L.faces) u ∧ ∃ t' ∈ K.faces, t ⊆ t' ∧
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t' : Set E) := by
  have hx := K.centroid_mem_intrinsicInterior_convexHull ht
  have hxL : t.centroid ℝ id ∈ L.space :=
    h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, intrinsicInterior_subset hx⟩
  obtain ⟨u, hu, hxu⟩ := exists_maximal_mem_convexHull hL hxL
  obtain ⟨t', ht', hut'⟩ := h.exists_convexHull_subset hu.prop
  exact ⟨u, hu, t', ht', subset_of_mem_intrinsicInterior_of_mem_convexHull ht ht' hx (hut' hxu),
    hut'⟩

/-- In a locally finite subdivision `L` of `K`, every face `t` of `K` has at most as many
vertices as some maximal face of `L`. -/
theorem IsSubdivision.exists_maximal_card_le (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (ht : t ∈ K.faces) :
    ∃ u, Maximal (· ∈ L.faces) u ∧ t.card ≤ u.card := by
  obtain ⟨u, hu, t', ht', htt', hut'⟩ := h.exists_maximal_convexHull_subset hL ht
  exact ⟨u, hu, (Finset.card_le_card htt').trans (h.card_le_card_of_maximal hL hu ht' hut')⟩

/-- **A locally finite subdivision of a pure complex is pure of the same dimension.** If every
face of `K` lies in a face with `k + 1` vertices, and `L` is a locally finite subdivision of `K`,
for instance one with finitely many faces, then every face of `L` lies in a face of `L` with
`k + 1` vertices. -/
theorem IsSubdivision.isPure (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hK : K.IsPure k) :
    L.IsPure k := by
  refine PreAbstractSimplicialComplex.isPure_iff.2 fun s hs => ?_
  -- Every face of `L` lies in a maximal one, since the numbers of vertices are bounded.
  obtain ⟨u, hsu, hu⟩ :=
    PreAbstractSimplicialComplex.exists_subset_maximal_of_card_le (fun _ => h.card_le hK) hs
  obtain ⟨t', ht', hcard, hut'⟩ := h.exists_convexHull_subset_card_eq hK hu.prop
  have hle := h.card_le_card_of_maximal hL hu ht' hut'
  exact ⟨u, hu.prop, hsu, le_antisymm (h.card_le hK hu.prop) (hcard ▸ hle)⟩

/-- A locally finite subdivision of a nonempty pure `k`-dimensional complex has a face with
`k + 1` vertices. -/
theorem IsSubdivision.exists_mem_faces_card_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hK : K.IsPure k) (ht : t ∈ K.faces) :
    ∃ s ∈ L.faces, s.card = k + 1 := by
  obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ht
  have hxL : x ∈ L.space := h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, subset_convexHull ℝ _ hx⟩
  obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 hxL
  obtain ⟨u, hu, -, hcard⟩ := (h.isPure hL hK).exists_coface hs
  exact ⟨u, hu, hcard⟩

/-- In a locally finite subdivision `L` of `K` whose faces have at most `n` vertices, every face
of `K` has at most `n` vertices.

Local finiteness cannot be dropped: the points of a triangle, each taken as a face, form a
subdivision of the triangle whose faces have one vertex each. -/
theorem IsSubdivision.card_le_of_forall_card_le (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) {n : ℕ}
    (hLn : ∀ s ∈ L.faces, s.card ≤ n) (ht : t ∈ K.faces) : t.card ≤ n := by
  obtain ⟨u, hu, htu⟩ := h.exists_maximal_card_le hL ht
  exact htu.trans (hLn u hu.prop)

/-- **Purity passes from a locally finite subdivision back to the complex.** If `L` is a locally
finite subdivision of `K`, for instance one with finitely many faces, then `L` is pure of
dimension `k` exactly when `K` is.

Local finiteness cannot be dropped: the points of a triangle, each taken as a face, form a
subdivision of the triangle that is pure of dimension `0`. -/
theorem IsSubdivision.isPure_iff (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) :
    L.IsPure k ↔ K.IsPure k := by
  refine ⟨fun hLk => PreAbstractSimplicialComplex.isPure_iff.2 fun t ht => ?_, h.isPure hL⟩
  have hcard : ∀ t ∈ K.faces, t.card ≤ k + 1 := fun _ =>
    h.card_le_of_forall_card_le hL fun _ => hLk.card_le
  obtain ⟨σ, htσ, hσ⟩ := PreAbstractSimplicialComplex.exists_subset_maximal_of_card_le hcard ht
  refine ⟨σ, hσ.prop, htσ, (hcard σ hσ.prop).antisymm ?_⟩
  -- Some maximal face `u` of `L` lies in a face of `K` containing `σ`, which is `σ` by
  -- maximality, so its `k + 1` affinely independent vertices lie in the affine span of `σ`.
  obtain ⟨u, hu, τ, hτ, hστ, huτ⟩ := h.exists_maximal_convexHull_subset hL hσ.prop
  rw [(hσ.2 hτ hστ).antisymm hστ] at huτ
  exact hLk.card_eq_of_maximal hu ▸ (L.indep hu.prop).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (huτ.trans (convexHull_subset_affineSpan _)))

/-- In a locally finite subdivision `L` of a pure `k`-dimensional complex `K`, `L` has a face with
`k + 1` vertices exactly when `K` has. -/
theorem IsSubdivision.exists_mem_faces_card_eq_iff (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure k) :
    (∃ s ∈ L.faces, s.card = k + 1) ↔ ∃ t ∈ K.faces, t.card = k + 1 := by
  refine ⟨fun ⟨s, hs, _⟩ => ?_, fun ⟨t, ht, _⟩ => h.exists_mem_faces_card_eq hL hK ht⟩
  obtain ⟨t, ht, -⟩ := h.exists_convexHull_subset hs
  obtain ⟨τ, hτ, -, hτk⟩ := hK.exists_coface ht
  exact ⟨τ, hτ, hτk⟩

/-- **A face of a subdivision inside a `k`-simplex lies in a `k`-simplex inside it.** Let `L` be
a locally finite subdivision of `K`, and `σ` a face of `K` with `k + 1` vertices. Every face `s`
of `L` whose convex hull lies in that of `σ` is contained in a face of `L` with `k + 1` vertices
whose convex hull also lies in that of `σ`. -/
theorem IsSubdivision.exists_coface_of_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) (hs : s ∈ L.faces)
    (hsσ : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    ∃ t ∈ L.faces, s ⊆ t ∧ t.card = k + 1 ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  -- The faces of `L` inside the convex hull of `σ` subdivide the faces of `K` inside it, which
  -- form a pure complex of dimension `k`.
  set A := K.restrictConvexHull (convexHull ℝ (σ : Set E))
  have hσA : σ ∈ A.faces := mem_restrictConvexHull_faces.2 ⟨hσ, subset_rfl⟩
  have hA : A.space ⊆ convexHull ℝ (σ : Set E) :=
    space_restrictConvexHull_subset.trans inter_subset_right
  obtain ⟨t, ht, hst, htk⟩ :=
    ((h.restrictConvexHull restrictConvexHull_le).isPure
      (locallyFinite_convexHull_of_le restrictConvexHull_le hL)
      (isPure_restrictConvexHull_convexHull hσ hσk)).exists_coface
      (mem_restrictConvexHull_faces.2 ⟨hs, hsσ.trans (convexHull_subset_space hσA)⟩)
  obtain ⟨htL, htA⟩ := mem_restrictConvexHull_faces.1 ht
  exact ⟨t, htL, hst, htk, htA.trans hA⟩

/-- **The `k`-simplices of a subdivision cover a `k`-simplex.** Let `L` be a locally finite
subdivision of `K`, and `σ` a face of `K` with `k + 1` vertices. Every point of the convex hull of
`σ` lies in the convex hull of a face of `L` with `k + 1` vertices whose convex hull lies in that
of `σ`. -/
theorem IsSubdivision.convexHull_subset_biUnion_card_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) :
    convexHull ℝ (σ : Set E) ⊆ ⋃ t ∈ {t ∈ L.faces | t.card = k + 1 ∧
      convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E)}, convexHull ℝ (t : Set E) := by
  intro x hx
  -- The faces of `L` inside the convex hull of `σ` cover it.
  set A := K.restrictConvexHull (convexHull ℝ (σ : Set E))
  have hσA : σ ∈ A.faces := mem_restrictConvexHull_faces.2 ⟨hσ, subset_rfl⟩
  have hA : A.space ⊆ convexHull ℝ (σ : Set E) :=
    space_restrictConvexHull_subset.trans inter_subset_right
  have hxL : x ∈ (L.restrictConvexHull A.space).space := by
    rw [(h.restrictConvexHull (A := A) restrictConvexHull_le).space_eq]
    exact convexHull_subset_space hσA hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxL
  obtain ⟨hsL, hsA⟩ := mem_restrictConvexHull_faces.1 hs
  obtain ⟨t, htL, hst, htk, htσ⟩ :=
    h.exists_coface_of_convexHull_subset hL hσ hσk hsL (hsA.trans hA)
  exact mem_iUnion₂.2 ⟨t, ⟨htL, htk, htσ⟩, convexHull_mono (Finset.coe_subset.2 hst) hxs⟩

/-- **A `k`-simplex contains a `k`-simplex of a subdivision.** Let `L` be a locally finite
subdivision of `K`, and `σ` a face of `K` with `k + 1` vertices. Some face of `L` with `k + 1`
vertices has its convex hull inside that of `σ`. -/
theorem IsSubdivision.exists_card_eq_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hσ : σ ∈ K.faces)
    (hσk : σ.card = k + 1) :
    ∃ t ∈ L.faces, t.card = k + 1 ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hσ
  obtain ⟨t, ⟨ht, htk, htσ⟩, -⟩ :=
    mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hσ hσk (subset_convexHull ℝ _ hv))
  exact ⟨t, ht, htk, htσ⟩

end Real

end Geometry.SimplicialComplex

end
