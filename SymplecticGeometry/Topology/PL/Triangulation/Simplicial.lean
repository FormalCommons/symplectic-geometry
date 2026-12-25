/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Retriangulation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Convex
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import TauCeti.Logic.Equiv.Set
import TauCeti.Topology.PL.Simplicial

/-!
# Piecewise-linear homeomorphisms are simplicial after retriangulation

Let `f` be a piecewise-linear homeomorphism between spaces with ordered triangulations `s` and
`t` (`SymplecticGeometry.OrderedTriangulation.PLHomeomorph`). This file shows that `f` becomes
simplicial once both sides are retriangulated: there are retriangulations `r` of `s` and `r'` of
`t` (`SymplecticGeometry.OrderedTriangulation.Retriangulation`) and a bijection of their vertices
that maps the simplices of `r` onto those of `r'`, such that `f` is the piecewise-linear
homeomorphism that this bijection induces
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofVertexEquiv`).

The proof works in barycentric coordinates. There `f` is a map `F` which is piecewise linear on
the polyhedron of the coordinate complex of `s`, so it is affine on each simplex of some finite
subdivision `K` of that complex (Tau Ceti's `TauCeti.IsPLOn.exists_isSubdivision_eqOn`). Being
injective, `F` carries `K` to a geometric complex `K.map F` (Tau Ceti's
`Geometry.SimplicialComplex.map`) whose underlying space is the set of coordinate vectors of the
image of `f`. This first step needs only that `f` is piecewise linear and injective
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isSubdivision_map_space_eq`); for a
homeomorphism that space is the polyhedron of the coordinate complex of `t`. A finite
common subdivision `L` of `K.map F` and of the coordinate complex of `t` (Tau Ceti's
`Geometry.SimplicialComplex.exists_finite_isSubdivision_isSubdivision`) is the image
under `F` of a subdivision `K'` of `K`
(`Geometry.SimplicialComplex.IsSubdivision.existsUnique_isSubdivision_map_eq`). Then `K'` and `L`
are the two retriangulations, and `F` maps the vertices of one onto those of the other. On each
closed simplex `F` is affine, so it takes a point with given barycentric coordinates in `K'` to
the point with the same coordinates in `L` (`AbstractSimplicialComplex.apply_linearExtension`).

## Main results

* `SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isSubdivision_map_space_eq`: an
  injective piecewise-linear map is affine on the simplices of a finite subdivision of the
  coordinate complex of its source, with an image complex on the coordinates of its image.
* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.exists_retriangulation_ofVertexEquiv_eq`:
  a piecewise-linear homeomorphism is induced by a bijection of the vertices of suitable
  retriangulations of both sides.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {s : OrderedTriangulation M} {t : OrderedTriangulation N}

namespace Retriangulation

variable {r : s.Retriangulation} {r' : t.Retriangulation} {F : (s.ι → ℝ) → (t.ι → ℝ)}
  {hF : InjOn F r.complex.space}
  {haff : ∀ σ ∈ r.complex.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] (t.ι → ℝ),
    EqOn F g (convexHull ℝ (σ : Set (s.ι → ℝ)))}

/-- Let `G` be a map on the coordinate space of `s` that is affine on each simplex of a
retriangulation `r`. Then `G` takes the barycentric coordinate vector of a point `x` in `s` to
the linear extension, over the realization of `r.toOrderedTriangulation`, of the images of the
vertices of `r`, evaluated at the barycentric coordinates of `x` in `r.toOrderedTriangulation`.
For `G = id` this expresses the coordinates of `x` in `s` through those in
`r.toOrderedTriangulation`. -/
theorem apply_coe_e_symm_val {E : Type*} [AddCommGroup E] [Module ℝ E] (r : s.Retriangulation)
    {G : (s.ι → ℝ) → E}
    (hG : ∀ σ ∈ r.complex.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] E,
      EqOn G g (convexHull ℝ (σ : Set (s.ι → ℝ)))) (x : M) :
    G (s.e.symm x).val =
      r.toOrderedTriangulation.K.linearExtension (fun v : Vertex r.complex => G v.val)
        (r.toOrderedTriangulation.e.symm x) := by
  classical
  have h := coe_e_symm_homeomorph_apply r (r.homeomorph.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  have hG' : ∀ σ ∈ r.complex.vertexScheme, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] E,
      EqOn G g (convexHull ℝ (Subtype.val '' (σ : Set r.complex.vertices))) := fun σ hσ => by
    simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using
      hG _ (Geometry.SimplicialComplex.mem_vertexScheme_iff.1 hσ)
  rw [h, Geometry.SimplicialComplex.realizationToAmbient_apply, ← linearExtension_apply,
    apply_linearExtension hG',
    ← realizationHomeomorph_toOrderedTriangulation_e_symm]
  -- The complex of `r.toOrderedTriangulation` is `Vertex.vertexScheme r.complex` by definition,
  -- which `rw` does not see, so the relabelling is applied by terms.
  exact (congrArg _ (Vertex.realizationHomeomorph_apply r.complex _)).trans
    ((linearExtension_realizationMap _ _ _).trans (congrArg (linearExtension _ · _) (funext fun v =>
      congrArg G (by rw [Vertex.coe_toVertexScheme, Vertex.coe_equivVertices_apply]))))

/-- A map of coordinate spaces that is injective on a retriangulation `r` and affine on its
simplices, and carries `r` onto a retriangulation `r'`, maps the vertices of `r` bijectively onto
those of `r'`. These are the vertex types of `r.toOrderedTriangulation` and
`r'.toOrderedTriangulation`. -/
def vertexEquivOfMapEq (h : r.complex.map F hF haff = r'.complex) :
    Vertex r.complex ≃ Vertex r'.complex :=
  (Vertex.equivVertices _).trans <| (BijOn.equiv F (by
    rw [← h, Geometry.SimplicialComplex.vertices_map]
    exact (hF.mono r.complex.vertices_subset_space).bijOn_image)).trans
      (Vertex.equivVertices _).symm

@[simp]
theorem vertexEquivOfMapEq_apply_val (h : r.complex.map F hF haff = r'.complex)
    (v : Vertex r.complex) :
    (vertexEquivOfMapEq h v).val = F v.val := by
  simp [vertexEquivOfMapEq]

/-- The bijection of vertices `vertexEquivOfMapEq h` carries the simplices of `r` onto those of
`r'`. -/
theorem map_vertexEquivOfMapEq (h : r.complex.map F hF haff = r'.complex) :
    r.toOrderedTriangulation.K.toPreAbstractSimplicialComplex.map
        (vertexEquivOfMapEq h).toEmbedding =
      r'.toOrderedTriangulation.K.toPreAbstractSimplicialComplex := by
  classical
  -- The points of the image of a set of vertices are the images of their points.
  have himage (σ : Finset (Vertex r.complex)) :
      ((σ.image (vertexEquivOfMapEq h)).map ⟨Vertex.val, Vertex.val_injective⟩ :
        Set (t.ι → ℝ)) = F '' (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (s.ι → ℝ)) := by
    simp only [Finset.coe_map, Finset.coe_image, Function.Embedding.coeFn_mk, image_image,
      vertexEquivOfMapEq_apply_val]
  -- The complexes of `r.toOrderedTriangulation` and `r'.toOrderedTriangulation` are the vertex
  -- schemes on `Vertex r.complex` and `Vertex r'.complex` by definition, so the claim is the
  -- following statement on faces.
  suffices H : ∀ τ : Finset (Vertex r'.complex),
      (∃ σ ∈ Vertex.vertexScheme r.complex, σ.image (vertexEquivOfMapEq h) = τ) ↔
        τ ∈ Vertex.vertexScheme r'.complex from
    PreAbstractSimplicialComplex.ext (Set.ext H)
  intro τ
  simp only [Vertex.mem_vertexScheme_iff, ← h, Geometry.SimplicialComplex.mem_map_faces]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, hσ, (himage σ).symm⟩
  · rintro ⟨σ', hσ', hτ⟩
    have hτ' : τ = (τ.image (vertexEquivOfMapEq h).symm).image (vertexEquivOfMapEq h) := by
      simp [Finset.image_image]
    refine ⟨τ.image (vertexEquivOfMapEq h).symm, ?_, hτ'.symm⟩
    have hsub (σ : Finset (Vertex r.complex)) :
        (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (s.ι → ℝ)) ⊆ r.complex.space := by
      intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hx
      exact r.complex.vertices_subset_space v.property
    have heq : (τ.image (vertexEquivOfMapEq h).symm).map ⟨Vertex.val, Vertex.val_injective⟩ =
        σ' := by
      rw [← Finset.coe_inj, ← hF.image_eq_image_iff (hsub _) ((r.complex.subset_space hσ')),
        ← himage, ← hτ', hτ]
    rwa [heq]

/-- Let `F` be a map of coordinate spaces that is injective on a retriangulation `r` of `s`,
affine on its simplices, and carries `r` onto a retriangulation `r'` of `t`. A map `f : M → N`
that `F` reads in barycentric coordinates is the piecewise-linear homeomorphism induced by the
bijection of vertices `vertexEquivOfMapEq h`. -/
theorem coe_ofVertexEquiv_vertexEquivOfMapEq {f : M → N}
    (h : r.complex.map F hF haff = r'.complex)
    (hf : ∀ x, F (s.e.symm x).val = (t.e.symm (f x)).val) :
    ⇑(PLHomeomorph.ofVertexEquiv (s := r.toOrderedTriangulation) (t := r'.toOrderedTriangulation)
      (vertexEquivOfMapEq h) (map_vertexEquivOfMapEq h)) = f := by
  funext x
  refine t.e.symm.injective (Subtype.ext (DFunLike.coe_injective ?_))
  have hid : ∀ σ ∈ r'.complex.faces, ∃ g : (t.ι → ℝ) →ᵃ[ℝ] (t.ι → ℝ),
      EqOn id g (convexHull ℝ (σ : Set (t.ι → ℝ))) := fun _ _ =>
    ⟨AffineMap.id ℝ _, fun _ _ => by rw [AffineMap.coe_id]⟩
  have hv := PLHomeomorph.e_symm_ofVertexEquiv_apply_val (s := r.toOrderedTriangulation)
    (t := r'.toOrderedTriangulation) (vertexEquivOfMapEq h) (map_vertexEquivOfMapEq h) x
  refine (apply_coe_e_symm_val r' hid _).trans ((linearExtension_apply _ _).trans ?_)
  rw [← hf, apply_coe_e_symm_val r haff, hv]
  -- As in `apply_coe_e_symm_val`, the vertex types are those of the retriangulations only by
  -- definition, so the right side and the push-forward are rewritten by terms.
  refine .trans ?_ (linearExtension_apply _ _).symm
  exact (Finsupp.linearCombination_mapDomain _ _ _).trans
    (congrArg (fun φ => Finsupp.linearCombination ℝ φ _)
      (funext fun v => vertexEquivOfMapEq_apply_val h v))

end Retriangulation

namespace IsPLMap

/-- **An injective piecewise-linear map is affine on the simplices of a finite subdivision, with
an image complex.** Let `f` be an injective map that is piecewise linear from `(M, s)` to
`(N, t)`. There are a finite subdivision `K` of the coordinate complex of `s` and a map `F` of
coordinate spaces that reads `f` in barycentric coordinates, is injective on the polyhedron of `K`
and affine on each of its simplices, such that the space of the image complex `K.map F` is the set
of coordinate vectors of the points of `range f`. -/
theorem exists_isSubdivision_map_space_eq {f : M → N} (hf : s.IsPLMap t f)
    (hinj : Function.Injective f) :
    ∃ (K : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (F : (s.ι → ℝ) → (t.ι → ℝ))
      (hF : InjOn F K.space) (haff : ∀ σ ∈ K.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] (t.ι → ℝ),
        EqOn F g (convexHull ℝ (σ : Set (s.ι → ℝ)))),
      K.IsSubdivision s.K.coordComplex ∧ K.faces.Finite ∧
        (∀ x, F (s.e.symm x).val = (t.e.symm (f x)).val) ∧
        (K.map F hF haff).space = range fun x => ((t.e.symm (f x)).val : t.ι → ℝ) := by
  have := Fintype.ofFinite s.ι
  obtain ⟨F, hF, hFf⟩ := isPLMap_iff.1 hf
  rw [← space_coordComplex] at hF
  -- `F` is affine on each simplex of a finite subdivision `K` of the coordinate complex of `s`.
  obtain ⟨K, hK, hKfin, hA⟩ := hF.exists_isSubdivision_eqOn s.K.finite_faces_coordComplex
  have haff : ∀ σ ∈ K.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] (t.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set (s.ι → ℝ))) := fun σ hσ => by
    obtain ⟨A, hA⟩ := hA σ hσ
    exact ⟨A.toAffineMap, hA⟩
  -- `F` is injective on the polyhedron of `s`, since `f` and barycentric coordinates are.
  have hFinj : InjOn F K.space := by
    rw [hK.space_eq, space_coordComplex]
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hFf, hFf] at h
    obtain rfl : y = y' :=
      s.e.injective (hinj (t.e.symm.injective (Subtype.ext (DFunLike.coe_injective h))))
    rfl
  refine ⟨K, F, hFinj, haff, hK, hKfin, fun x => by simpa using hFf (s.e.symm x), ?_⟩
  rw [Geometry.SimplicialComplex.space_map, hK.space_eq, space_coordComplex, ← range_comp,
    ← s.e.symm.surjective.range_comp]
  exact congrArg range (funext fun x => by simp [hFf])

end IsPLMap

namespace PLHomeomorph

/-- **A piecewise-linear homeomorphism is simplicial after retriangulation.** For a
piecewise-linear homeomorphism `f` from `(M, s)` to `(N, t)` there are retriangulations `r` of
`s` and `r'` of `t` and a bijection `g` of their vertices that carries the simplices of `r` onto
those of `r'`, such that `f` is the piecewise-linear homeomorphism that `g` induces: read through
`r` and `r'`, it pushes barycentric coordinates forward along `g`. -/
theorem exists_retriangulation_ofVertexEquiv_eq (f : PLHomeomorph s t) :
    ∃ (r : s.Retriangulation) (r' : t.Retriangulation)
      (g : r.toOrderedTriangulation.ι ≃ r'.toOrderedTriangulation.ι)
      (hg : r.toOrderedTriangulation.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
        r'.toOrderedTriangulation.K.toPreAbstractSimplicialComplex),
      ⇑(ofVertexEquiv g hg) = ⇑f := by
  have := Fintype.ofFinite t.ι
  obtain ⟨K, F, hinj, haff, hK, hKfin, hFf, hrange⟩ :=
    f.isPLMap_coe.exists_isSubdivision_map_space_eq (EquivLike.injective f)
  -- `F` carries the polyhedron of `s` onto that of `t`, since `f` is surjective.
  have hspace : (K.map F hinj haff).space = t.K.coordComplex.space := by
    rw [hrange, space_coordComplex, ← (f.toHomeomorph.trans t.e.symm).surjective.range_comp
      fun y : Realization t.K => (y.val : t.ι → ℝ)]
    exact congrArg range (funext fun y => by simp)
  obtain ⟨L, hLK, hLt, hLfin⟩ :=
    Geometry.SimplicialComplex.exists_finite_isSubdivision_isSubdivision
      (Geometry.SimplicialComplex.finite_faces_map_iff.2 hKfin) t.K.finite_faces_coordComplex hspace
  obtain ⟨K', ⟨hK'K, hK'L⟩, -⟩ := hLK.existsUnique_isSubdivision_map_eq
  have hK'fin : K'.faces.Finite :=
    Geometry.SimplicialComplex.finite_faces_map_iff.1 (hK'L ▸ hLfin)
  obtain ⟨r, rfl⟩ : ∃ r : s.Retriangulation, r.complex = K' :=
    ⟨Retriangulation.ofIsSubdivision K' hK'fin (hK'K.trans hK), by simp⟩
  obtain ⟨r', rfl⟩ : ∃ r' : t.Retriangulation, r'.complex = L :=
    ⟨Retriangulation.ofIsSubdivision L hLfin hLt, by simp⟩
  exact ⟨r, r', _, _, Retriangulation.coe_ofVertexEquiv_vertexEquivOfMapEq hK'L hFf⟩

end PLHomeomorph

end OrderedTriangulation

end SymplecticGeometry

end
