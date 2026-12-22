/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Restrictions of geometric simplicial complexes to subcomplexes and images

Facts about Tau Ceti's `Geometry.SimplicialComplex.restrictConvexHull`, the simplices of a
geometric complex whose closed simplices lie in a given set, that Mathlib and Tau Ceti do not
state.

## Main results

* `Geometry.SimplicialComplex.restrictConvexHull_restrict_of_subset`: restricting by vertices to
  a set `C` first does not change the restriction by closed simplices to a subset of `C`.
* `Geometry.SimplicialComplex.restrictConvexHull_map`: the image of a complex under a map that is
  affine on each closed simplex and injective on its underlying space and on a set `B`,
  restricted to the image of `B`, is the image of the restriction to `B`.
* `Geometry.SimplicialComplex.restrictConvexHull_space_of_le`: restricting a complex to the
  underlying space of a subcomplex gives that subcomplex back.
-/

public section

open Set

namespace Geometry.SimplicialComplex

section Restrict

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} {B C : Set E}

/-- If `B ⊆ C`, the simplices of `K` whose vertices lie in `C` and whose closed simplices lie in
`B` are the simplices of `K` whose closed simplices lie in `B`. -/
theorem restrictConvexHull_restrict_of_subset (hBC : B ⊆ C) :
    (K.restrict C).restrictConvexHull B = K.restrictConvexHull B := by
  ext s
  simp only [mem_restrictConvexHull_faces, mem_restrict_faces]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, (subset_convexHull 𝕜 _).trans (h.2.trans hBC)⟩, h.2⟩⟩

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
  have : Nonempty s := (K.nonempty_of_mem_faces hs).coe_sort
  have hc := (K.indep hs).centroid_mem_intrinsicInterior_convexHull
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hc
  exact disjoint_left.1 (disjoint_intrinsicInterior_space_of_not_mem hAK hs hs') hc
    (hsA (intrinsicInterior_subset hc))

end Real

end Geometry.SimplicialComplex

end
