/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Gluing subdivisions of subcomplexes

Let `L i` be subdivisions of subcomplexes `A i` of a geometric simplicial complex `K`, and suppose
that they agree where they overlap: every simplex of `L i` whose closed simplex lies in `|L j|` is
a simplex of `L j`. Then the simplices of `L i` and `L j` meet properly
(`Geometry.SimplicialComplex.IsSubdivision.space_inter_subset_space_inf`), so the `L i` glue, by
Tau Ceti's `Geometry.SimplicialComplex.glue`, to a single complex. It subdivides the glued
subcomplexes (`Geometry.SimplicialComplex.isSubdivision_glue`), its simplices whose closed
simplices lie in `|L j|` are those of `L j`
(`Geometry.SimplicialComplex.restrictConvexHull_space_glue`), and it is finite when the family is
(`Geometry.SimplicialComplex.finite_faces_glue`). This merges subdivisions of finitely many
subcomplexes into one subdivision of their union, to which an extension theorem for a single
subcomplex then applies.

The overlap condition uses Tau Ceti's `Geometry.SimplicialComplex.restrictConvexHull`, not
`Geometry.SimplicialComplex.restrict`, which keeps the simplices whose vertices lie in the set.
When `|L j|` is not convex, a simplex of `L i` can have its vertices in `|L j|` without lying in
it, and then the vertex form asks more than agreement on the overlap.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.space_inter_subset_space_inf`: subdivisions of two
  subcomplexes that agree on their overlap meet in the space of their common subcomplex.
* `Geometry.SimplicialComplex.isSubdivision_glue`: glued subdivisions subdivide the glued
  complexes.
* `Geometry.SimplicialComplex.restrictConvexHull_space_glue`: gluing complexes that agree on their
  overlaps keeps each of them as the set of simplices whose closed simplices lie in its space.
* `Geometry.SimplicialComplex.finite_faces_glue`: gluing finitely many finite complexes gives a
  finite complex.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set

namespace Geometry.SimplicialComplex

section OrderedRing

variable {𝕜 E ι : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {A L : ι → SimplicialComplex 𝕜 E}
  (hA : ∀ i j, ∀ ⦃s t : Finset E⦄, s ∈ (A i).faces → t ∈ (A j).faces →
    convexHull 𝕜 ↑s ∩ convexHull 𝕜 ↑t ⊆ convexHull 𝕜 (s ∩ t : Set E))
  (hL : ∀ i j, ∀ ⦃s t : Finset E⦄, s ∈ (L i).faces → t ∈ (L j).faces →
    convexHull 𝕜 ↑s ∩ convexHull 𝕜 ↑t ⊆ convexHull 𝕜 (s ∩ t : Set E))

/-- If each `L i` subdivides `A i`, the complex glued from the `L i` subdivides the complex glued
from the `A i`. -/
theorem isSubdivision_glue (hLA : ∀ i, (L i).IsSubdivision (A i)) :
    (glue L hL).IsSubdivision (glue A hA) := by
  refine ⟨by simp only [space_glue, fun i => (hLA i).space_eq], fun t ht => ?_⟩
  obtain ⟨i, ht⟩ := (mem_glue_faces hL).1 ht
  obtain ⟨u, hu, htu⟩ := (hLA i).exists_convexHull_subset ht
  exact ⟨u, le_glue hA i hu, htu⟩

/-- If every simplex of `L i` whose closed simplex lies in `|L j|` is a simplex of `L j`, the
simplices of the complex glued from the `L i` whose closed simplices lie in `|L j|` are those of
`L j`. -/
theorem restrictConvexHull_space_glue (hLL : ∀ i j, (L i).restrictConvexHull (L j).space ≤ L j)
    (j : ι) : (glue L hL).restrictConvexHull (L j).space = L j := by
  ext t
  simp only [mem_restrictConvexHull_faces, mem_glue_faces]
  exact ⟨fun ⟨⟨i, ht⟩, htL⟩ => hLL i j (mem_restrictConvexHull_faces.2 ⟨ht, htL⟩), fun ht =>
    ⟨⟨j, ht⟩, convexHull_subset_space ht⟩⟩

/-- The complex glued from finitely many complexes with finitely many simplices has finitely many
simplices. -/
theorem finite_faces_glue [Finite ι] (hfin : ∀ i, (L i).faces.Finite) :
    (glue L hL).faces.Finite :=
  (finite_iUnion hfin).subset fun _ ht => mem_iUnion.2 ((mem_glue_faces hL).1 ht)

end OrderedRing

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K A B L M : SimplicialComplex 𝕜 E}

/-- Let `L` and `M` subdivide subcomplexes `A` and `B` of `K`, and let every simplex of `L` whose
closed simplex lies in `|B|` be a simplex of `M`. Then every point of `|L| ∩ |M|` lies in a
simplex of both, so the simplices of `L` and `M` meet properly
(`Geometry.SimplicialComplex.inter_convexHull_subset_convexHull_of_space_inter_subset`). -/
theorem IsSubdivision.space_inter_subset_space_inf (hL : L.IsSubdivision A)
    (hM : M.IsSubdivision B) (hA : A ≤ K) (hB : B ≤ K) (hLM : L.restrictConvexHull B.space ≤ M) :
    L.space ∩ M.space ⊆ (L ⊓ M).space := by
  rintro x ⟨hxL, hxM⟩
  obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 (hM.space_eq ▸ hxM)
  have hx : x ∈ (L.restrict (convexHull 𝕜 (σ : Set E))).space := by
    rw [hL.space_restrict_of_le hA (hB hσ)]
    exact ⟨hxL, hxσ⟩
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  obtain ⟨htL, htσ⟩ := mem_restrict_faces.1 ht
  exact mem_space_iff.2 ⟨t, ⟨htL, hLM (mem_restrictConvexHull_faces.2
    ⟨htL, (convexHull_min htσ (convex_convexHull 𝕜 _)).trans (convexHull_subset_space hσ)⟩)⟩,
    hxt⟩

end LinearOrderedField

end Geometry.SimplicialComplex
