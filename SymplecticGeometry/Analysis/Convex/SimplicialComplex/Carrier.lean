/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# The carrier of a point, and the carrier vertex map of a subdivision

Every point `x` of the underlying space of a geometric simplicial complex `K` lies in the open
simplex (the intrinsic interior of the convex hull) of exactly one face of `K`
(Tau Ceti's `Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior`). This file names
that face `K.carrier x`, and uses it to build the classical vertex map of a subdivision: each
vertex of `L` goes to a vertex of its carrier in `K`.

## Main definitions

* `Geometry.SimplicialComplex.carrier`: the face of `K` whose open simplex contains `x`, and `∅`
  for a point outside `|K|`.
* `Geometry.SimplicialComplex.carrierVertexMap`: for `|L| ⊆ |K|`, a map `L.vertices → K.vertices`
  sending each vertex `v` of `L` to a vertex of the carrier of `v` in `K`.
* `Geometry.SimplicialComplex.IsSubdivision.carrierSimplicialMap`: for a subdivision `L` of `K`,
  the carrier vertex map as a simplicial map from the vertex scheme of `L` to that of `K`.

## Main results

* `Geometry.SimplicialComplex.carrier_eq_iff`: the carrier of `x ∈ |K|` is the unique face of `K`
  whose open simplex contains `x`.
* `Geometry.SimplicialComplex.carrier_eq_of_le`: the carrier of a point of a subcomplex is its
  carrier in the larger complex.
* `Geometry.SimplicialComplex.carrier_subset_of_mem_convexHull`: the carrier of `x` is a subset of
  every face of `K` whose convex hull contains `x`.
* `Geometry.SimplicialComplex.carrier_eq_carrier_of_mem_intrinsicInterior`: all points of the
  intrinsic interior of a set lying in the convex hull of a face of `K` have the same carrier,
  whose convex hull contains the set (`convexHull_carrier_superset_of_mem_intrinsicInterior`).
* `Geometry.SimplicialComplex.intrinsicInterior_subset_intrinsicInterior_carrier`: the intrinsic
  interior of such a set lies in the open simplex of a single face of `K`; in particular
  (`IsSubdivision.intrinsicInterior_subset_intrinsicInterior_carrier`), so does the open simplex
  of a face of a subdivision.
* `Geometry.SimplicialComplex.carrierVertexMap_mem_carrier_of_mem_intrinsicInterior`: the carrier
  vertex map sends the vertices of a face `t` of `L` into the carrier of the open simplex of `t`,
  and `Geometry.SimplicialComplex.carrierVertexMap_mem_of_mem_convexHull` into every face of `K`
  whose convex hull contains them.
* `Geometry.SimplicialComplex.inclusion_carrierVertexMap`: the carrier vertex map commutes with
  the inclusions of subcomplexes.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (carriers and simplicial approximation).
* [J. R. Munkres, *Elements of Algebraic Topology*][Munkres1984], §§14–15.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : SimplicialComplex ℝ E} {s t u : Finset E} {C : Set E} {x y : E}

/-! ### The carrier of a point -/

open Classical in
/-- The *carrier* of a point `x` in a geometric simplicial complex `K`: the unique face of `K`
whose open simplex (the intrinsic interior of its convex hull) contains `x`, when `x ∈ |K|`, and
`∅` otherwise. -/
noncomputable def carrier (K : SimplicialComplex ℝ E) (x : E) : Finset E :=
  if hx : x ∈ K.space then (existsUnique_mem_intrinsicInterior hx).exists.choose else ∅

/-- The carrier of a point of `|K|` is a face of `K` whose open simplex contains the point. -/
theorem carrier_spec (hx : x ∈ K.space) :
    K.carrier x ∈ K.faces ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (K.carrier x : Set E)) := by
  simp only [carrier, hx, ↓reduceDIte]
  exact (existsUnique_mem_intrinsicInterior hx).exists.choose_spec

/-- The carrier of a point of `|K|` is a face of `K`. -/
theorem carrier_mem_faces (hx : x ∈ K.space) : K.carrier x ∈ K.faces :=
  (carrier_spec hx).1

/-- A point of `|K|` lies in the open simplex of its carrier. -/
theorem mem_intrinsicInterior_carrier (hx : x ∈ K.space) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (K.carrier x : Set E)) :=
  (carrier_spec hx).2

/-- A point of `|K|` lies in the convex hull of its carrier. -/
theorem mem_convexHull_carrier (hx : x ∈ K.space) :
    x ∈ convexHull ℝ (K.carrier x : Set E) :=
  intrinsicInterior_subset (mem_intrinsicInterior_carrier hx)

/-- The carrier of a point outside `|K|` is empty. -/
theorem carrier_of_notMem_space (hx : x ∉ K.space) : K.carrier x = ∅ := by
  simp only [carrier, hx, ↓reduceDIte]

/-- The carrier of a point of `|K|` is nonempty. -/
theorem carrier_nonempty (hx : x ∈ K.space) : (K.carrier x).Nonempty :=
  K.nonempty_of_mem_faces (carrier_mem_faces hx)

/-- The carrier of `x` is empty exactly when `x` lies outside `|K|`. -/
theorem carrier_eq_empty_iff : K.carrier x = ∅ ↔ x ∉ K.space :=
  ⟨fun h hx => (carrier_nonempty hx).ne_empty h, carrier_of_notMem_space⟩

/-- A face of `K` whose open simplex contains `x` is the carrier of `x`. -/
theorem carrier_eq_of_mem_intrinsicInterior (hs : s ∈ K.faces)
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) : K.carrier x = s :=
  have hx : x ∈ K.space := mem_space_iff.2 ⟨s, hs, intrinsicInterior_subset hxs⟩
  eq_of_mem_intrinsicInterior (carrier_mem_faces hx) hs (mem_intrinsicInterior_carrier hx) hxs

/-- **Characterization of the carrier.** The carrier of a point `x ∈ |K|` is the unique face of `K`
whose open simplex contains `x`. -/
theorem carrier_eq_iff (hx : x ∈ K.space) :
    K.carrier x = s ↔ s ∈ K.faces ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
  ⟨fun h => h ▸ carrier_spec hx, fun h => carrier_eq_of_mem_intrinsicInterior h.1 h.2⟩

/-- The carrier of a point of a subcomplex `A` of `K` is the same in `A` as in `K`. -/
theorem carrier_eq_of_le {A : SimplicialComplex ℝ E} (hAK : A ≤ K) (hx : x ∈ A.space) :
    A.carrier x = K.carrier x :=
  (carrier_eq_of_mem_intrinsicInterior (hAK (carrier_mem_faces hx))
    (mem_intrinsicInterior_carrier hx)).symm

/-- The carrier of a point `x` is a subset of every face of `K` whose convex hull contains `x`. -/
theorem carrier_subset_of_mem_convexHull (ht : t ∈ K.faces) (hxt : x ∈ convexHull ℝ (t : Set E)) :
    K.carrier x ⊆ t :=
  have hx : x ∈ K.space := mem_space_iff.2 ⟨t, ht, hxt⟩
  subset_of_mem_intrinsicInterior_of_mem_convexHull (carrier_mem_faces hx) ht
    (mem_intrinsicInterior_carrier hx) hxt

/-- The carrier of a vertex `x` of `K` is `{x}`. -/
theorem carrier_of_mem_vertices (hx : x ∈ K.vertices) : K.carrier x = {x} :=
  carrier_eq_of_mem_intrinsicInterior (mem_vertices.1 hx) (by simp)

/-- Let `C` be a subset of the convex hull of a face `u` of `K`. The convex hull of the carrier of a
point of the intrinsic interior of `C` contains `C`. -/
theorem convexHull_carrier_superset_of_mem_intrinsicInterior (hu : u ∈ K.faces)
    (hCu : C ⊆ convexHull ℝ (u : Set E)) (hx : x ∈ intrinsicInterior ℝ C) :
    C ⊆ convexHull ℝ (K.carrier x : Set E) :=
  have hxK : x ∈ K.space := mem_space_iff.2 ⟨u, hu, hCu (intrinsicInterior_subset hx)⟩
  subset_convexHull_of_mem_intrinsicInterior hu hCu (carrier_mem_faces hxK) hx
    (mem_convexHull_carrier hxK)

/-- Let `C` be a subset of the convex hull of a face `u` of `K`. All points of the intrinsic
interior of `C` have the same carrier in `K`. -/
theorem carrier_eq_carrier_of_mem_intrinsicInterior (hu : u ∈ K.faces)
    (hCu : C ⊆ convexHull ℝ (u : Set E)) (hx : x ∈ intrinsicInterior ℝ C)
    (hy : y ∈ intrinsicInterior ℝ C) : K.carrier x = K.carrier y := by
  have hxK : x ∈ K.space := mem_space_iff.2 ⟨u, hu, hCu (intrinsicInterior_subset hx)⟩
  have hyK : y ∈ K.space := mem_space_iff.2 ⟨u, hu, hCu (intrinsicInterior_subset hy)⟩
  exact (carrier_subset_of_mem_convexHull (carrier_mem_faces hyK)
    (convexHull_carrier_superset_of_mem_intrinsicInterior hu hCu hy
      (intrinsicInterior_subset hx))).antisymm
    (carrier_subset_of_mem_convexHull (carrier_mem_faces hxK)
      (convexHull_carrier_superset_of_mem_intrinsicInterior hu hCu hx
        (intrinsicInterior_subset hy)))

/-- Let `C` be a subset of the convex hull of a face `u` of `K`. The intrinsic interior of `C` lies
in the open simplex of the carrier in `K` of any of its points. -/
theorem intrinsicInterior_subset_intrinsicInterior_carrier (hu : u ∈ K.faces)
    (hCu : C ⊆ convexHull ℝ (u : Set E)) (hx : x ∈ intrinsicInterior ℝ C) :
    intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ (convexHull ℝ (K.carrier x : Set E)) := by
  intro y hy
  rw [carrier_eq_carrier_of_mem_intrinsicInterior hu hCu hx hy]
  exact mem_intrinsicInterior_carrier (mem_space_iff.2 ⟨u, hu, hCu (intrinsicInterior_subset hy)⟩)

/-- **The carrier of an open simplex of a subdivision.** If `L` subdivides `K`, the open simplex of
a face `t` of `L` lies in the open simplex of the carrier in `K` of any of its points. -/
theorem IsSubdivision.intrinsicInterior_subset_intrinsicInterior_carrier (h : L.IsSubdivision K)
    (ht : t ∈ L.faces) (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) :
    intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ⊆
      intrinsicInterior ℝ (convexHull ℝ (K.carrier x : Set E)) :=
  have ⟨_, hu, htu⟩ := h.exists_convexHull_subset ht
  SimplicialComplex.intrinsicInterior_subset_intrinsicInterior_carrier hu htu hx

/-! ### The carrier vertex map -/

/-- The *carrier vertex map* of complexes `L` and `K` with `|L| ⊆ |K|`: it sends each vertex `v`
of `L` to a chosen vertex of the carrier of `v` in `K`. -/
noncomputable def carrierVertexMap (h : L.space ⊆ K.space) (v : L.vertices) : K.vertices :=
  have hv : (v : E) ∈ K.space := h (L.vertices_subset_space v.property)
  ⟨(carrier_nonempty hv).choose,
    mem_vertices_of_mem_faces (carrier_mem_faces hv) (carrier_nonempty hv).choose_spec⟩

/-- The carrier vertex map sends a vertex `v` of `L` to the chosen point of the carrier of `v` in
`K`. -/
theorem coe_carrierVertexMap (h : L.space ⊆ K.space) (v : L.vertices) :
    (carrierVertexMap h v : E) =
      (carrier_nonempty (h (L.vertices_subset_space v.property))).choose :=
  (rfl)

/-- The carrier vertex map sends a vertex `v` of `L` into the carrier of `v` in `K`. -/
theorem carrierVertexMap_mem_carrier (h : L.space ⊆ K.space) (v : L.vertices) :
    (carrierVertexMap h v : E) ∈ K.carrier v :=
  coe_carrierVertexMap h v ▸
    (carrier_nonempty (h (L.vertices_subset_space v.property))).choose_spec

/-- The carrier vertex map commutes with the inclusions of subcomplexes: for subcomplexes
`A ≤ K` and `M ≤ L` with `|M| ⊆ |A|` and `|L| ⊆ |K|`, the carrier vertex map of `M` and `A`,
followed by the inclusion of the vertices of `A` into those of `K`, is the inclusion of the
vertices of `M` into those of `L` followed by the carrier vertex map of `L` and `K`. -/
theorem inclusion_carrierVertexMap {A M : SimplicialComplex ℝ E} (hAK : A ≤ K) (hML : M ≤ L)
    (h : L.space ⊆ K.space) (hMA : M.space ⊆ A.space) (v : M.vertices) :
    Set.inclusion (vertices_mono hAK) (carrierVertexMap hMA v) =
      carrierVertexMap h (Set.inclusion (vertices_mono hML) v) := by
  have hv : (v : E) ∈ A.space := hMA (M.vertices_subset_space v.property)
  -- `carrierVertexMap` picks a point of the carrier; equal carriers give equal choices.
  have key : ∀ (s t : Finset E) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      hs.choose = ht.choose
    | _, _, _, _, rfl => rfl
  ext
  rw [Set.coe_inclusion, coe_carrierVertexMap, coe_carrierVertexMap]
  exact key _ _ _ _ (carrier_eq_of_le hAK hv)

/-- The carrier vertex map fixes the vertices of `L` that are vertices of `K`. -/
theorem coe_carrierVertexMap_of_mem_vertices (h : L.space ⊆ K.space) {v : L.vertices}
    (hv : (v : E) ∈ K.vertices) : (carrierVertexMap h v : E) = v := by
  simpa [carrier_of_mem_vertices hv] using carrierVertexMap_mem_carrier h v

/-- The carrier vertex map sends a vertex `v` of `L` into every face of `K` whose convex hull
contains `v`. -/
theorem carrierVertexMap_mem_of_mem_convexHull (h : L.space ⊆ K.space) {v : L.vertices}
    (hu : u ∈ K.faces) (hv : (v : E) ∈ convexHull ℝ (u : Set E)) :
    (carrierVertexMap h v : E) ∈ u :=
  carrier_subset_of_mem_convexHull hu hv (carrierVertexMap_mem_carrier h v)

/-- Let `t` be a finite set of points whose convex hull lies in that of a face of `K`, such as a
face of a subdivision of `K`. The carrier vertex map sends each vertex of `L` in `t` into the
carrier in `K` of each point `x` of the open simplex of `t`. -/
theorem carrierVertexMap_mem_carrier_of_mem_intrinsicInterior (h : L.space ⊆ K.space)
    (hu : u ∈ K.faces) (htu : convexHull ℝ (t : Set E) ⊆ convexHull ℝ (u : Set E))
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) {v : L.vertices}
    (hvt : (v : E) ∈ t) : (carrierVertexMap h v : E) ∈ K.carrier x := by
  have hxK : x ∈ K.space := mem_space_iff.2 ⟨u, hu, htu (intrinsicInterior_subset hx)⟩
  exact carrierVertexMap_mem_of_mem_convexHull h (carrier_mem_faces hxK)
    (convexHull_carrier_superset_of_mem_intrinsicInterior hu htu hx (subset_convexHull ℝ _ hvt))

/-- The carrier vertex map of a subdivision sends the vertices of a face of `L` into the carrier in
`K` of each point of the open simplex of that face. -/
theorem IsSubdivision.carrierVertexMap_mem_carrier (h : L.IsSubdivision K) (ht : t ∈ L.faces)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) {v : L.vertices}
    (hvt : (v : E) ∈ t) : (carrierVertexMap h.space_eq.le v : E) ∈ K.carrier x :=
  have ⟨_, hu, htu⟩ := h.exists_convexHull_subset ht
  carrierVertexMap_mem_carrier_of_mem_intrinsicInterior _ hu htu hx hvt

/-- The carrier vertex map of a subdivision `L` of `K`, as a simplicial map from the vertex scheme
of `L` to that of `K`. -/
noncomputable def IsSubdivision.carrierSimplicialMap [DecidableEq K.vertices]
    (h : L.IsSubdivision K) :
    PreAbstractSimplicialComplex.SimplicialMap L.vertexScheme.toPreAbstractSimplicialComplex
      K.vertexScheme.toPreAbstractSimplicialComplex where
  toFun := carrierVertexMap h.space_eq.le
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_vertexScheme_iff] at hσ ⊢
    obtain ⟨u, hu, htu⟩ := h.exists_convexHull_subset hσ
    refine K.down_closed hu (fun y hy => ?_) (Finset.map_nonempty.2 (Finset.image_nonempty.2
      (Finset.map_nonempty.1 (L.nonempty_of_mem_faces hσ))))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact carrierVertexMap_mem_of_mem_convexHull h.space_eq.le hu
      (htu (subset_convexHull ℝ _ (Finset.mem_map_of_mem _ hv)))

/-- The simplicial map of a subdivision is the carrier vertex map. -/
@[simp]
theorem IsSubdivision.coe_carrierSimplicialMap [DecidableEq K.vertices] (h : L.IsSubdivision K) :
    ⇑h.carrierSimplicialMap = carrierVertexMap h.space_eq.le :=
  (rfl)

/-- The carrier vertex map of a subdivision `L` of `K` sends the faces of the vertex scheme of
`L` to faces of the vertex scheme of `K`. -/
theorem IsSubdivision.map_carrierVertexMap_le [DecidableEq K.vertices] (h : L.IsSubdivision K) :
    L.vertexScheme.toPreAbstractSimplicialComplex.map (carrierVertexMap h.space_eq.le) ≤
      K.vertexScheme.toPreAbstractSimplicialComplex :=
  h.coe_carrierSimplicialMap ▸ h.carrierSimplicialMap.map_le

end Geometry.SimplicialComplex

end
