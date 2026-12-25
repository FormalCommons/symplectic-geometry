/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Restrictions of geometric simplicial complexes to subcomplexes and images

Facts about Tau Ceti's `Geometry.SimplicialComplex.restrictConvexHull`, the simplices of a
geometric complex whose closed simplices lie in a given set, and its
`Geometry.SimplicialComplex.restrict`, the simplices whose vertices lie in a given set, that
Mathlib and Tau Ceti do not state.

## Main results

* `Geometry.SimplicialComplex.restrictConvexHull_map`: the image of a complex under a map that is
  affine on each closed simplex and injective on its underlying space and on a set `B`,
  restricted to the image of `B`, is the image of the restriction to `B`.
* `Geometry.SimplicialComplex.restrictConvexHull_space_of_le`: restricting a complex to the
  underlying space of a subcomplex gives that subcomplex back.
* `Geometry.SimplicialComplex.space_restrictConvexHull_of_isExtreme`: restricting a complex to an
  extreme subset of its underlying space covers that subset.
* `Geometry.SimplicialComplex.restrict_eq_restrict_of_space_inter_subset`: a complex that
  restricts to `L` on `|L|` restricts as `L` does on every set whose points in the complex
  lie in `|L|`.
* `Geometry.SimplicialComplex.exists_convexHull_subset_of_subset_biUnion_space`: a closed simplex
  of `K` lying in a union of underlying spaces of restrictions of `K` lies in one of the sets
  restricted to.
* `Geometry.SimplicialComplex.exists_mem_restrictConvexHull_faces_iff_convexHull_subset`: a face of
  `K` is a face of one of these restrictions exactly when its closed simplex lies in the union of
  their underlying spaces.
* `Geometry.SimplicialComplex.IsSubdivision.convexHull_subset_of_forall`: if every closed simplex
  of a subdivision `L` of `K` that lies in `X` lies in `Y`, then so does every closed simplex
  of `K`.
-/

public section

open Set

namespace Geometry.SimplicialComplex

section Restrict

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E} {B : Set E}

/-- If `K` restricts to `L` on `|L|`, then on every set `B` with `|K| ∩ B ⊆ |L|` it restricts
as `L` does. -/
theorem restrict_eq_restrict_of_space_inter_subset (hKL : K.restrict L.space = L)
    (hB : K.space ∩ B ⊆ L.space) : K.restrict B = L.restrict B := by
  ext s
  simp only [mem_restrict_faces]
  refine ⟨fun ⟨hs, hsB⟩ => ⟨?_, hsB⟩, fun ⟨hs, hsB⟩ => ⟨?_, hsB⟩⟩
  · rw [← hKL]
    exact mem_restrict_faces.2 ⟨hs, fun x hx => hB ⟨K.subset_space hs hx, hsB hx⟩⟩
  · rw [← hKL] at hs
    exact (mem_restrict_faces.1 hs).1

end Restrict

section Map

variable {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] {K : SimplicialComplex 𝕜 E} {B : Set E}

/-- Let `f` be a map that is injective on `|K| ∪ B` and agrees with an affine map on each closed
simplex of `K`. The simplices of the image of `K` under `f` whose closed simplices lie in `f '' B`
are the images of the simplices of `K` whose closed simplices lie in `B`. -/
theorem restrictConvexHull_map (f : E → F) (hf : InjOn f (K.space ∪ B))
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, EqOn f g (convexHull 𝕜 (s : Set E))) :
    (K.map f (hf.mono subset_union_left) haff).restrictConvexHull (f '' B) =
      (K.restrictConvexHull B).map f
        (hf.mono (space_restrictConvexHull_subset.trans (inter_subset_left.trans
          subset_union_left)))
        fun s hs => haff s (mem_restrictConvexHull_faces.1 hs).1 := by
  ext t
  simp only [mem_restrictConvexHull_faces, mem_map_faces]
  constructor
  · rintro ⟨⟨s, hs, hst⟩, hsB⟩
    refine ⟨s, ⟨hs, ?_⟩, hst⟩
    obtain ⟨g, hg⟩ := haff s hs
    rw [← hst, ← hg.image_convexHull] at hsB
    exact (hf.image_subset_image_iff ((convexHull_subset_space hs).trans subset_union_left)
      subset_union_right).1 hsB
  · rintro ⟨s, ⟨hs, hsB⟩, hst⟩
    refine ⟨⟨s, hs, hst⟩, ?_⟩
    obtain ⟨g, hg⟩ := haff s hs
    rw [← hst, ← hg.image_convexHull]
    exact image_mono hsB

end Map

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K A : SimplicialComplex ℝ E}

/-- The simplices of `K` whose closed simplices lie in the underlying space of a subcomplex `A`
are the simplices of `A`. -/
theorem restrictConvexHull_space_of_le (hAK : A ≤ K) : K.restrictConvexHull A.space = A := by
  refine le_antisymm (fun s hsK => ?_) (le_restrictConvexHull_iff.2 ⟨hAK, subset_rfl⟩)
  obtain ⟨hs, hsA⟩ := mem_restrictConvexHull_faces.1 hsK
  by_contra hs'
  have hc := K.centroid_mem_intrinsicInterior_convexHull hs
  exact disjoint_left.1 (disjoint_intrinsicInterior_space_of_not_mem hAK hs hs') hc
    (hsA (intrinsicInterior_subset hc))

/-- The simplices of `K` whose closed simplices lie in an extreme subset `B` of `|K|` cover `B`:
a closed simplex whose open simplex meets `B` lies in `B`. Unlike Tau Ceti's
`space_restrict_of_isExtreme`, `B` need not be convex. -/
theorem space_restrictConvexHull_of_isExtreme {B : Set E} (hB : IsExtreme ℝ K.space B) :
    (K.restrictConvexHull B).space = B := by
  rw [space_restrictConvexHull fun σ hσ ⟨x, hxσ, hx⟩ =>
    hB.subset_of_mem_intrinsicInterior (convexHull_subset_space hσ) hx hxσ]
  exact inter_eq_right.2 hB.subset

/-- If the closed simplex of a face `σ` of `K` lies in the union of the underlying spaces of the
restrictions of `K` to the sets `B i` with `p i`, it lies in one of these sets: the closed simplex
of `K` containing the centroid of `σ` contains the closed simplex of `σ`. -/
theorem exists_convexHull_subset_of_subset_biUnion_space {ι : Type*} {p : ι → Prop}
    {B : ι → Set E} {σ : Finset E} (hσ : σ ∈ K.faces)
    (h : convexHull ℝ (σ : Set E) ⊆ ⋃ (i) (_ : p i), (K.restrictConvexHull (B i)).space) :
    ∃ i, p i ∧ convexHull ℝ (σ : Set E) ⊆ B i := by
  have hx := K.centroid_mem_intrinsicInterior_convexHull hσ
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h (intrinsicInterior_subset hx))
  obtain ⟨τ, hτ, hxτ⟩ := mem_space_iff.1 hxi
  obtain ⟨hτK, hτB⟩ := mem_restrictConvexHull_faces.1 hτ
  exact ⟨i, hi, (subset_convexHull_of_mem_intrinsicInterior hσ subset_rfl hτK hx hxτ).trans hτB⟩

/-- A face `σ` of `K` is a face of one of the restrictions of `K` to the sets `B i` with `p i`
exactly when its closed simplex lies in the union of their underlying spaces. -/
theorem exists_mem_restrictConvexHull_faces_iff_convexHull_subset {ι : Type*} {p : ι → Prop}
    {B : ι → Set E} {σ : Finset E} (hσ : σ ∈ K.faces) :
    (∃ i, p i ∧ σ ∈ (K.restrictConvexHull (B i)).faces) ↔
      convexHull ℝ (σ : Set E) ⊆ ⋃ (i) (_ : p i), (K.restrictConvexHull (B i)).space := by
  refine ⟨fun ⟨i, hi, hσi⟩ => ?_, fun h => ?_⟩
  · exact (convexHull_subset_space hσi).trans (subset_iUnion₂_of_subset i hi subset_rfl)
  · obtain ⟨i, hi, hσi⟩ := exists_convexHull_subset_of_subset_biUnion_space hσ h
    exact ⟨i, hi, mem_restrictConvexHull_faces.2 ⟨hσ, hσi⟩⟩

/-- Let `L` subdivide `K`. If the closed simplex of every simplex of `L` that lies in a set `X`
lies in a set `Y`, then the closed simplex of every simplex of `K` that lies in `X` lies in `Y`,
since it is a union of closed simplices of `L`. -/
theorem IsSubdivision.convexHull_subset_of_forall {L : SimplicialComplex ℝ E}
    (h : L.IsSubdivision K) {X Y : Set E}
    (hXY : ∀ t ∈ L.faces, convexHull ℝ (t : Set E) ⊆ X → convexHull ℝ (t : Set E) ⊆ Y)
    {s : Finset E} (hs : s ∈ K.faces) (hsX : convexHull ℝ (s : Set E) ⊆ X) :
    convexHull ℝ (s : Set E) ⊆ Y := by
  intro x hx
  rw [← h.space_restrict hs] at hx
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  obtain ⟨htL, hts⟩ := mem_restrict_faces.1 ht
  exact hXY t htL ((convexHull_min hts (convex_convexHull ℝ _)).trans hsX) hxt

end Real

end Geometry.SimplicialComplex

end
