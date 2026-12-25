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
import SymplecticGeometry.Analysis.Convex.Intrinsic
import SymplecticGeometry.Analysis.Convex.OpenSimplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.Polyhedron.Simplex
import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map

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
* `Geometry.SimplicialComplex.IsSubdivision.simplexwise_affine_invFunOn_of_le_map`: for a
  subdivision `N` of a subcomplex of the image of `K` under a map `f` that is injective on `|K|`
  and affine on each closed simplex, the inverse of `f` on `|K|` is affine on each closed simplex
  of `N`.
* `Geometry.SimplicialComplex.IsSubdivision.isSubdivision_map_invFunOn_restrictConvexHull`: for
  `A ⊆ |K|`, the inverse of `f` on `|K|` carries a subdivision of the image of `K` restricted to
  `f '' A` to a subdivision of `K` restricted to `A`. These two follow the steps of the proof of
  Tau Ceti's `Geometry.SimplicialComplex.IsSubdivision.existsUnique_isSubdivision_map_eq`, for a
  subdivision of a subcomplex of the image rather than of the image itself.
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
* `Geometry.SimplicialComplex.isSubdivision_restrictConvexHull_space`: if every simplex of `L`
  lies in each closed simplex of `M` that its open simplex meets, and `|M| ⊆ |L|`, then the
  simplices of `L` lying in `|M|` subdivide `M`.
* `Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_space_subset`: a finite
  complex `K` has a finite subdivision with that property for any finite complex `M` with
  `|M| ⊆ |K|`. It applies Tau Ceti's
  `Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty` to the
  closed simplices of `M`. This cut, and the proof that the simplices lying in `|M|` subdivide
  `M`, follow the first steps of the proof of Tau Ceti's
  `Geometry.SimplicialComplex.exists_space_eq_union`, which does them inline.
* `Geometry.SimplicialComplex.space_restrictConvexHull_of_isClosed`: for such `L` and `M`, a
  subcomplex `A ≤ M` and a closed set `Q` containing `|L| \ |M|` and `|A|` and meeting `|M|`
  only in `|A|`, the simplices of `L` lying in `Q` triangulate `|L| ∩ Q`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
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

variable {f : E → F} {hf : InjOn f K.space}
  {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, EqOn f g (convexHull 𝕜 (s : Set E))}
  {L N : SimplicialComplex 𝕜 F}

/-- Let `N` subdivide a subcomplex `L` of the image of `K` under a map `f` that is injective on
`|K|` and affine on each closed simplex of `K`. The inverse of `f` on `|K|` agrees with an affine
map on each closed simplex of `N`. -/
theorem IsSubdivision.simplexwise_affine_invFunOn_of_le_map (hN : N.IsSubdivision L)
    (hL : L ≤ K.map f hf haff) :
    ∀ s ∈ N.faces, ∃ g : F →ᵃ[𝕜] E,
      EqOn (Function.invFunOn f K.space) g (convexHull 𝕜 (s : Set F)) :=
  simplexwise_affine_of_convexHull_subset hN.exists_convexHull_subset fun t ht =>
    simplexwise_affine_of_leftInvOn hf.leftInvOn_invFunOn t (hL ht)

/-- Let `f` be injective on `|K|` and affine on each closed simplex of `K`, let `A ⊆ |K|`, and let
`N` subdivide the simplices of the image of `K` under `f` whose closed simplices lie in `f '' A`.
The inverse of `f` on `|K|` carries `N` to a subdivision of the simplices of `K` whose closed
simplices lie in `A`. -/
theorem IsSubdivision.isSubdivision_map_invFunOn_restrictConvexHull {A : Set E}
    (hA : A ⊆ K.space) (hN : N.IsSubdivision ((K.map f hf haff).restrictConvexHull (f '' A))) :
    (N.map (Function.invFunOn f K.space)
      ((Function.invFunOn_injOn_image f K.space).mono (hN.space_eq.trans_subset
        ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))
      (hN.simplexwise_affine_invFunOn_of_le_map restrictConvexHull_le)).IsSubdivision
      (K.restrictConvexHull A) := by
  -- The inverse of `f` carries the restriction of the image to `f '' A` back to that of `K`.
  -- It is stated for every complex equal to that restriction, so that `simp_rw` can rewrite
  -- the restriction while the proofs that mention it stay abstract.
  have hK : ∀ (L : SimplicialComplex 𝕜 F)
      (_ : L = (K.map f hf haff).restrictConvexHull (f '' A)) hL haffL,
      L.map (Function.invFunOn f K.space) hL haffL = K.restrictConvexHull A := by
    rintro _ rfl hL haffL
    simp_rw [restrictConvexHull_map f (by rwa [union_eq_left.2 hA]) haff]
    exact map_map_of_leftInvOn (hf.leftInvOn_invFunOn.mono
      (space_restrictConvexHull_subset.trans inter_subset_left))
  -- Images of subdivisions under the inverse of `f` are subdivisions.
  have hM := hN.map (f := Function.invFunOn f K.space)
    (hf := (Function.invFunOn_injOn_image f K.space).mono
      ((space_mono restrictConvexHull_le).trans (space_map ..).subset))
    (haff := fun t ht => simplexwise_affine_of_leftInvOn hf.leftInvOn_invFunOn t
      (mem_restrictConvexHull_faces.1 ht).1)
  rwa [hK _ rfl] at hM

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


/-- Let every simplex of `L` whose open simplex meets a closed simplex of `M` lie in that closed
simplex, and let `|M| ⊆ |L|`. Then the simplices of `L` lying in `|M|` subdivide `M`. -/
theorem isSubdivision_restrictConvexHull_space {L M : SimplicialComplex ℝ E}
    (hLM : ∀ s ∈ L.faces, ∀ u ∈ M.faces,
      (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ convexHull ℝ (u : Set E)).Nonempty →
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E))
    (hML : M.space ⊆ L.space) : (L.restrictConvexHull M.space).IsSubdivision M := by
  refine ⟨by rw [space_restrictConvexHull_space hLM, inter_eq_right.2 hML], fun s hs => ?_⟩
  obtain ⟨hsL, hsM⟩ := mem_restrictConvexHull_faces.1 hs
  have hx := L.centroid_mem_intrinsicInterior_convexHull hsL
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 (hsM (intrinsicInterior_subset hx))
  exact ⟨u, hu, hLM s hsL u hu ⟨_, hx, hxu⟩⟩

/-- **The closure of the complement of a subcomplex.** Let every simplex of `L` whose open
simplex meets a closed simplex of `M` lie in that closed simplex, let `A ≤ M`, and let `Q` be a
closed set that contains `|L| \ |M|` and `|A|` and meets `|M|` only in `|A|`. Then the simplices
of `L` lying in `Q` triangulate `|L| ∩ Q`. -/
theorem space_restrictConvexHull_of_isClosed {L M : SimplicialComplex ℝ E} {Q : Set E}
    (hLM : ∀ s ∈ L.faces, ∀ u ∈ M.faces,
      (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ convexHull ℝ (u : Set E)).Nonempty →
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E))
    (hAM : A ≤ M) (hQ : IsClosed Q) (hLMQ : L.space \ M.space ⊆ Q) (hAQ : A.space ⊆ Q)
    (hQMA : Q ∩ M.space ⊆ A.space) :
    (L.restrictConvexHull Q).space = L.space ∩ Q := by
  refine space_restrictConvexHull fun s hs ⟨x, hxs, hxQ⟩ => ?_
  by_cases hM : (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ M.space).Nonempty
  · -- the open simplex meets `|M|`, so the simplex lies in a simplex of `M`, which contains `x`;
    -- as `x ∈ Q ∩ |M| ⊆ |A|`, the simplex lies in a simplex of `A`
    obtain ⟨y, hys, hyM⟩ := hM
    obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hyM
    have hxM := convexHull_subset_space hu (hLM s hs u hu ⟨y, hys, hyu⟩
      (intrinsicInterior_subset hxs))
    obtain ⟨v, hv, hxv⟩ := mem_space_iff.1 (hQMA ⟨hxQ, hxM⟩)
    exact (hLM s hs v (hAM hv) ⟨x, hxs, hxv⟩).trans ((convexHull_subset_space hv).trans hAQ)
  · -- otherwise the open simplex lies in `|L| \ |M| ⊆ Q`, and so does its closure
    have hsub : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ Q := fun z hz =>
      hLMQ ⟨convexHull_subset_space hs (intrinsicInterior_subset hz), fun hzM => hM ⟨z, hz, hzM⟩⟩
    have hcl := closure_minimal hsub hQ
    rwa [(convex_convexHull ℝ _).closure_intrinsicInterior_eq_closure_of_nonempty_intrinsicInterior
      ⟨_, L.centroid_mem_intrinsicInterior_convexHull hs⟩,
      (s.finite_toSet.isClosed_convexHull ℝ).closure_eq] at hcl

/-- **Subdividing a finite complex along a subcomplex of its space.** For finite complexes `K`
and `M` with `|M| ⊆ |K|`, there is a finite subdivision `L` of `K` each of whose simplices lies in
every closed simplex of `M` that its open simplex meets; the simplices of `L` lying in `|M|` then
subdivide `M`. -/
theorem exists_isSubdivision_convexHull_subset_of_space_subset [FiniteDimensional ℝ E]
    {K M : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hM : M.faces.Finite)
    (hMK : M.space ⊆ K.space) :
    ∃ L : SimplicialComplex ℝ E, L.IsSubdivision K ∧ L.faces.Finite ∧
      (∀ s ∈ L.faces, ∀ u ∈ M.faces,
        (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ convexHull ℝ (u : Set E)).Nonempty →
          convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E)) ∧
      (L.restrictConvexHull M.space).IsSubdivision M := by
  have := hM.to_subtype
  obtain ⟨L, hLK, hLf, hL⟩ := exists_isSubdivision_convexHull_subset_of_inter_nonempty hK
    (C := fun u : M.faces => convexHull ℝ ((u : Finset E) : Set E))
    fun u => (M.indep u.property).isConvexPolyhedron_convexHull
  have hLM : ∀ s ∈ L.faces, ∀ u ∈ M.faces,
      (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ convexHull ℝ (u : Set E)).Nonempty →
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E) :=
    fun s hs u hu => hL s hs ⟨u, hu⟩
  exact ⟨L, hLK, hLf, hLM, isSubdivision_restrictConvexHull_space hLM (hLK.space_eq ▸ hMK)⟩

end Real

end Geometry.SimplicialComplex

end
