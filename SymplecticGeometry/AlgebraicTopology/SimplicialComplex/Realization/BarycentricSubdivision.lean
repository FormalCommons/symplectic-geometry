/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Vertex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.Order.Chain

/-!
# The barycentric subdivision of the coordinate complex

For an abstract simplicial complex `K` on `ι`, send each face `σ` of `K` to the barycenter of the
standard basis vectors `Pi.single v 1`, `v ∈ σ`, in `ι → ℝ`. Its linear extension over the
realization of Tau Ceti's barycentric subdivision of `K` is injective, so the image complex of
these barycenters is a geometric simplicial complex in `ι → ℝ`, the **barycentric subdivision of
the coordinate complex**, `AbstractSimplicialComplex.coordBarycentricSubdivision K`. It
subdivides the coordinate complex `K.coordComplex`, its vertices correspond to the faces of `K`,
and a set of vertices spans a simplex exactly when the faces it corresponds to form a chain under
inclusion.

## Main definitions

* `AbstractSimplicialComplex.coordFaceBarycenter`: the barycenter in `ι → ℝ` of the standard basis
  vectors of the vertices of a face.
* `AbstractSimplicialComplex.coordBarycentricSubdivision`: the image complex of these barycenters
  on the barycentric subdivision of `K`.
* `AbstractSimplicialComplex.coordBarycentricSubdivisionVerticesEquiv`: the bijection
  `σ ↦ coordFaceBarycenter K σ` from the faces of `K` onto the vertices of the subdivision.
* `AbstractSimplicialComplex.coordBarycentricSubdivisionVertexEquiv`: the same bijection, onto
  the vertices as a type of their own (`Geometry.SimplicialComplex.Vertex`).

## Main results

* `AbstractSimplicialComplex.isSubdivision_coordBarycentricSubdivision`: it is a subdivision of
  the coordinate complex.
* `AbstractSimplicialComplex.finite_faces_coordBarycentricSubdivision`: for a finite vertex type
  it has finitely many simplices.
* `AbstractSimplicialComplex.image_mem_coordBarycentricSubdivision_faces_iff`: the barycenters of
  a finite set of faces span a simplex exactly when the set is a nonempty chain.
* `AbstractSimplicialComplex.mem_vertexScheme_coordBarycentricSubdivision_iff`: the same for a
  finite set of vertices, on the vertex scheme on `Geometry.SimplicialComplex.Vertex`.
* `AbstractSimplicialComplex.convexHull_image_coordFaceBarycenter_subset_space_coordSubcomplex_iff`:
  the simplex spanned by the barycenters of a chain of faces lies in the coordinate subcomplex
  spanned by `M` exactly when every face of the chain is a face of `M`.
* `AbstractSimplicialComplex.injOn_card_of_image_mem_coordBarycentricSubdivision_faces`: the faces
  of the vertices of one simplex have pairwise distinct cardinalities, so the vertices of a simplex
  have pairwise distinct ranks.
* `AbstractSimplicialComplex.mapAffineEquiv_funCongrLeft_coordBarycentricSubdivision`: the linear
  map of coordinates along an equivalence of vertices that carries `K` onto `L` carries the
  subdivision of `K` onto that of `L`, and the barycenter of each face onto that of its image
  (`AbstractSimplicialComplex.funCongrLeft_coordFaceBarycenter`).

## Implementation notes

The injectivity of the linear extension, and the equality of underlying spaces, come from the
bijectivity of Tau Ceti's `AbstractSimplicialComplex.barycentricSubdivisionRealizationMap`, the
map of realizations behind `AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`:
the linear extension of `coordFaceBarycenter K` is that map followed by reading off barycentric
coordinates.

`mapAffineEquiv_funCongrLeft_coordBarycentricSubdivision` is a case of the naturality of image
complexes, `AbstractSimplicialComplex.mapAffineEquiv_imageComplex_of_map_eq`: Tau Ceti's
barycentric subdivision is the order complex of the face poset, and the order isomorphism of faces
that the equivalence of vertices induces carries the order complex of the faces of `K` onto that
of the faces of `L` (`TauCeti.AbstractSimplicialComplex.map_orderIso_orderComplex`).

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set Function TauCeti.SetLike
open Geometry.SimplicialComplex (Vertex)

namespace AbstractSimplicialComplex

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The barycenter in `ι → ℝ` of the standard basis vectors `Pi.single v 1` of the vertices `v`
of a face `σ` of `K`: Tau Ceti's `faceBarycenter`, read as a function. Its coordinates are the
inverse of the cardinality of `σ` on the vertices of `σ`, and `0` elsewhere
(`AbstractSimplicialComplex.coordFaceBarycenter_apply`). -/
def coordFaceBarycenter (σ : Face K) : ι → ℝ :=
  ⇑(faceBarycenter K σ)

theorem coordFaceBarycenter_def (σ : Face K) :
    K.coordFaceBarycenter σ = ⇑(faceBarycenter K σ) :=
  (rfl)

/-- The coordinates of the barycenter of a face are the inverse of its cardinality on its vertices
and vanish elsewhere. -/
@[simp]
theorem coordFaceBarycenter_apply [DecidableEq ι] (σ : Face K) (v : ι) :
    K.coordFaceBarycenter σ v = if v ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0 := by
  rw [coordFaceBarycenter_def, faceBarycenter_apply]
  congr

/-- The barycenter of a face is the centroid of the standard basis vectors `Pi.single v 1` of its
vertices. -/
theorem coordFaceBarycenter_eq_centroid [DecidableEq ι] [DecidableEq (ι → ℝ)] (σ : Face K) :
    K.coordFaceBarycenter σ = (σ.val.image fun v => Pi.single v (1 : ℝ)).centroid ℝ id := by
  have hinj : Injective fun v : ι => Pi.single v (1 : ℝ) := Pi.single_left_injective one_ne_zero
  have hne := (K.isRelLowerSet_faces.prop_of_mem σ.property).image fun v => Pi.single v (1 : ℝ)
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne)]
  ext w
  simp [Finset.sum_image hinj.injOn, Finset.card_image_of_injective _ hinj, Pi.single_apply,
    Finset.centroidWeights_apply]

/-- A face is determined by its barycenter, since the support of Tau Ceti's `faceBarycenter` is
the face (`AbstractSimplicialComplex.support_faceBarycenter`). -/
theorem coordFaceBarycenter_injective : Injective K.coordFaceBarycenter := fun σ τ h => by
  rw [coordFaceBarycenter_def, coordFaceBarycenter_def] at h
  rw [Subtype.ext_iff, ← support_faceBarycenter K σ, ← support_faceBarycenter K τ,
    DFunLike.coe_injective h]

variable {K} in
/-- Restricting coordinates along an embedding of vertices `f : κ ↪ ι` sends the barycenter of a
face `σ` of `K` that is the image of a face `τ` of `L` to the barycenter of `τ`. -/
theorem coordFaceBarycenter_comp_of_val_eq_map {κ : Type*} {L : AbstractSimplicialComplex κ}
    (f : κ ↪ ι) {σ : Face K} {τ : Face L} (h : σ.val = τ.val.map f) :
    K.coordFaceBarycenter σ ∘ f = L.coordFaceBarycenter τ := by
  classical
  ext w
  simp [coordFaceBarycenter_apply, h]

/-- The barycenter of a face lies in the simplex of the coordinate complex spanned by the face. -/
theorem coordFaceBarycenter_mem_convexHull [DecidableEq ι] (σ : Face K) :
    K.coordFaceBarycenter σ ∈
      convexHull ℝ ((fun v => Pi.single v (1 : ℝ)) '' (σ.val : Set ι)) := by
  have h := mem_image_of_mem (Finsupp.lcoeFun (α := ι) (M := ℝ) (R := ℝ)) (faceBarycenter_mem K σ)
  rw [LinearMap.image_convexHull] at h
  simp only [Finset.coe_image, image_image, Finsupp.lcoeFun_apply, Finsupp.coe_single] at h
  exact h

variable {K} in
/-- The barycenters of a set `ρ` of faces of `K` that all lie in a face `τ` span a set inside the
simplex of the coordinate complex spanned by `τ`. -/
theorem convexHull_image_coordFaceBarycenter_subset [DecidableEq ι] {ρ : Set (Face K)}
    {τ : Face K} (hτ : τ ∈ upperBounds ρ) :
    convexHull ℝ (K.coordFaceBarycenter '' ρ) ⊆
      convexHull ℝ ((fun v => Pi.single v (1 : ℝ)) '' (τ.val : Set ι)) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨σ, hσ, rfl⟩
  exact convexHull_mono (image_mono (Finset.coe_subset.mpr (face_le_iff.mp (hτ hσ))))
    (K.coordFaceBarycenter_mem_convexHull σ)

variable {K} in
/-- The barycenter of a face `σ` of `K` lies in the coordinate subcomplex spanned by a precomplex
`M` exactly when `σ` is a face of `M`, since the support of the barycenter is `σ`. -/
theorem coordFaceBarycenter_mem_space_coordSubcomplex_iff [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} (σ : Face K) :
    K.coordFaceBarycenter σ ∈ (K.coordSubcomplex M).space ↔ σ.val ∈ M :=
  (coe_mem_space_coordSubcomplex_iff
    ⟨faceBarycenter K σ, mem_realization_iff.2 ⟨σ.val, σ.property, faceBarycenter_mem K σ⟩⟩).trans
    (by rw [mem_realizationPolyhedron, support_faceBarycenter])

variable {K} in
/-- The simplex spanned by the barycenters of a chain `ρ` of faces of `K` lies in the coordinate
subcomplex spanned by a precomplex `M` exactly when every face of `ρ` is a face of `M`. -/
theorem convexHull_image_coordFaceBarycenter_subset_space_coordSubcomplex_iff
    [DecidableEq ι] {M : PreAbstractSimplicialComplex ι} {ρ : Finset (Face K)}
    (hρ : IsChain (· ≤ ·) (ρ : Set (Face K))) :
    convexHull ℝ (K.coordFaceBarycenter '' (ρ : Set (Face K))) ⊆ (K.coordSubcomplex M).space ↔
      ∀ σ ∈ ρ, σ.val ∈ M := by
  classical
  refine ⟨fun h σ hσ => (coordFaceBarycenter_mem_space_coordSubcomplex_iff σ).mp
    (h (subset_convexHull ℝ _ ⟨σ, hσ, rfl⟩)), fun h => ?_⟩
  rcases ρ.eq_empty_or_nonempty with rfl | hne
  · simp
  -- The faces of `ρ` lie in its greatest face `τ`.
  obtain ⟨τ, hτ, hle⟩ := hρ.exists_isGreatest ρ.finite_toSet (Finset.coe_nonempty.mpr hne)
  refine (convexHull_image_coordFaceBarycenter_subset hle).trans ?_
  rw [← Finset.coe_image]
  exact Geometry.SimplicialComplex.convexHull_subset_space
    (mem_coordSubcomplex_faces.mpr ⟨τ.val, h τ hτ, τ.property, Finset.coe_image.symm⟩)

/-- The linear extension of the face barycenters over the realization of the barycentric
subdivision is Tau Ceti's map of realizations followed by reading off barycentric coordinates. -/
theorem linearExtension_coordFaceBarycenter (y : Realization
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    linearExtension _ K.coordFaceBarycenter y =
      ⇑(barycentricSubdivisionRealizationMap K y).val := by
  rw [barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination,
    linearExtension_apply]
  exact (Finsupp.apply_linearCombination ℝ (Finsupp.lcoeFun (M := ℝ)) (faceBarycenter K)
    y.val).symm

/-- The linear extension of the face barycenters over the realization of the barycentric
subdivision of `K` is injective. -/
theorem injective_linearExtension_coordFaceBarycenter :
    Injective (linearExtension
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex) K.coordFaceBarycenter) := by
  intro x y h
  rw [linearExtension_coordFaceBarycenter, linearExtension_coordFaceBarycenter] at h
  exact (barycentricSubdivisionRealizationMap_bijective K).injective
    (Subtype.ext (DFunLike.coe_injective h))

/-- The **barycentric subdivision of the coordinate complex** of `K`: the geometric simplicial
complex in `ι → ℝ` whose simplices are spanned by the barycenters
`AbstractSimplicialComplex.coordFaceBarycenter K σ` of the faces `σ` of a chain of faces of `K`.
It subdivides `K.coordComplex`
(`AbstractSimplicialComplex.isSubdivision_coordBarycentricSubdivision`). -/
def coordBarycentricSubdivision : Geometry.SimplicialComplex ℝ (ι → ℝ) :=
  (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex).imageComplex K.coordFaceBarycenter
    K.injective_linearExtension_coordFaceBarycenter

theorem coordBarycentricSubdivision_def :
    K.coordBarycentricSubdivision =
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).imageComplex K.coordFaceBarycenter
        K.injective_linearExtension_coordFaceBarycenter :=
  (rfl)

variable {K} in
/-- The simplices of the barycentric subdivision of the coordinate complex are the sets of
barycenters of the faces of nonempty chains of faces of `K`. -/
theorem mem_coordBarycentricSubdivision_faces {t : Finset (ι → ℝ)} :
    t ∈ K.coordBarycentricSubdivision.faces ↔
      ∃ ρ : Finset (Face K), ρ.Nonempty ∧ IsChain (· ≤ ·) (ρ : Set (Face K)) ∧
        K.coordFaceBarycenter '' (ρ : Set (Face K)) = t := by
  rw [coordBarycentricSubdivision_def, mem_imageComplex_faces]
  simp only [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff, and_assoc]
  -- `Face K` and Tau Ceti's faces of `K.toPreAbstractSimplicialComplex` are the same subtype.
  exact Iff.rfl

variable {K} in
/-- The barycenters of a finite set of faces of `K` span a simplex of the barycentric subdivision
of the coordinate complex exactly when the set is nonempty and a chain under inclusion. -/
theorem image_mem_coordBarycentricSubdivision_faces_iff [DecidableEq (ι → ℝ)]
    {ρ : Finset (Face K)} :
    ρ.image K.coordFaceBarycenter ∈ K.coordBarycentricSubdivision.faces ↔
      ρ.Nonempty ∧ IsChain (· ≤ ·) (ρ : Set (Face K)) := by
  rw [mem_coordBarycentricSubdivision_faces]
  constructor
  · rintro ⟨ρ', hne, hch, h⟩
    rw [Finset.coe_image] at h
    obtain rfl : ρ' = ρ := Finset.coe_injective
      ((K.coordFaceBarycenter_injective.image_injective) h)
    exact ⟨hne, hch⟩
  · rintro ⟨hne, hch⟩
    exact ⟨ρ, hne, hch, (Finset.coe_image).symm⟩

/-- The vertices of the barycentric subdivision of the coordinate complex are the barycenters of
the faces of `K`. -/
@[simp]
theorem vertices_coordBarycentricSubdivision :
    K.coordBarycentricSubdivision.vertices = range K.coordFaceBarycenter := by
  rw [coordBarycentricSubdivision_def, vertices_imageComplex]

/-- The bijection `σ ↦ coordFaceBarycenter K σ` from the faces of `K` onto the vertices of the
barycentric subdivision of the coordinate complex. -/
def coordBarycentricSubdivisionVerticesEquiv :
    Face K ≃ K.coordBarycentricSubdivision.vertices :=
  (Equiv.ofInjective _ K.coordFaceBarycenter_injective).trans
    (Set.equivOfEq K.vertices_coordBarycentricSubdivision.symm)

@[simp]
theorem coe_coordBarycentricSubdivisionVerticesEquiv_apply (σ : Face K) :
    (K.coordBarycentricSubdivisionVerticesEquiv σ : ι → ℝ) = K.coordFaceBarycenter σ := by
  simp [coordBarycentricSubdivisionVerticesEquiv]

/-- The inverse of `coordBarycentricSubdivisionVerticesEquiv` sends the barycenter of a face back
to the face. -/
@[simp]
theorem coordBarycentricSubdivisionVerticesEquiv_symm_mk_coordFaceBarycenter (σ : Face K)
    (h : K.coordFaceBarycenter σ ∈ K.coordBarycentricSubdivision.vertices) :
    K.coordBarycentricSubdivisionVerticesEquiv.symm ⟨K.coordFaceBarycenter σ, h⟩ = σ :=
  K.coordBarycentricSubdivisionVerticesEquiv.symm_apply_eq.mpr <|
    Subtype.ext (K.coe_coordBarycentricSubdivisionVerticesEquiv_apply σ).symm

/-- The bijection `σ ↦ coordFaceBarycenter K σ` from the faces of `K` onto the vertices of the
barycentric subdivision of the coordinate complex, as a type of their own. -/
def coordBarycentricSubdivisionVertexEquiv : Face K ≃ Vertex K.coordBarycentricSubdivision :=
  K.coordBarycentricSubdivisionVerticesEquiv.trans (Vertex.equivVertices _).symm

/-- The vertex of the barycentric subdivision given by a face is the barycenter of the face. -/
@[simp]
theorem coordBarycentricSubdivisionVertexEquiv_apply_val (σ : Face K) :
    (K.coordBarycentricSubdivisionVertexEquiv σ).val = K.coordFaceBarycenter σ := by
  rw [coordBarycentricSubdivisionVertexEquiv, Equiv.trans_apply,
    Vertex.equivVertices_symm_apply_val, coe_coordBarycentricSubdivisionVerticesEquiv_apply]

/-- A vertex of the barycentric subdivision is the barycenter of the face that it corresponds
to. -/
@[simp]
theorem coordFaceBarycenter_coordBarycentricSubdivisionVertexEquiv_symm
    (v : Vertex K.coordBarycentricSubdivision) :
    K.coordFaceBarycenter (K.coordBarycentricSubdivisionVertexEquiv.symm v) = v.val := by
  rw [← coordBarycentricSubdivisionVertexEquiv_apply_val, Equiv.apply_symm_apply]

variable {K} in
/-- A finite set of vertices of the barycentric subdivision of the coordinate complex is a face
of its vertex scheme exactly when it is nonempty and the faces of `K` that its vertices
correspond to form a chain under inclusion. -/
theorem mem_vertexScheme_coordBarycentricSubdivision_iff
    {τ : Finset (Vertex K.coordBarycentricSubdivision)} :
    τ ∈ Vertex.vertexScheme K.coordBarycentricSubdivision ↔
      τ.Nonempty ∧ IsChain (· ≤ ·) (K.coordBarycentricSubdivisionVertexEquiv.symm '' τ) := by
  classical
  have h : τ.map ⟨Vertex.val, Vertex.val_injective⟩ =
      (τ.image K.coordBarycentricSubdivisionVertexEquiv.symm).image K.coordFaceBarycenter := by
    rw [Finset.image_image, Finset.map_eq_image]
    exact Finset.image_congr fun v _ =>
      (K.coordFaceBarycenter_coordBarycentricSubdivisionVertexEquiv_symm v).symm
  rw [Vertex.mem_vertexScheme_iff, h, image_mem_coordBarycentricSubdivision_faces_iff,
    Finset.image_nonempty, Finset.coe_image]

variable {K} in
/-- The vertices of the barycentric subdivision given by a finite set of faces of `K` form a face
of its vertex scheme exactly when the set is nonempty and a chain under inclusion. -/
theorem map_mem_vertexScheme_coordBarycentricSubdivision_iff {ρ : Finset (Face K)} :
    ρ.map K.coordBarycentricSubdivisionVertexEquiv.toEmbedding ∈
        Vertex.vertexScheme K.coordBarycentricSubdivision ↔
      ρ.Nonempty ∧ IsChain (· ≤ ·) (ρ : Set (Face K)) := by
  rw [mem_vertexScheme_coordBarycentricSubdivision_iff, Finset.map_nonempty, Finset.coe_map,
    Equiv.coe_toEmbedding, Equiv.symm_image_image]

/-- For a finite vertex type, the barycentric subdivision of the coordinate complex has finitely
many simplices. -/
theorem finite_faces_coordBarycentricSubdivision [Finite ι] :
    K.coordBarycentricSubdivision.faces.Finite := by
  rw [coordBarycentricSubdivision_def, finite_faces_imageComplex_iff]
  exact (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.finite_faces

section DecidableEq

variable [DecidableEq ι]

/-- The underlying space of the barycentric subdivision of the coordinate complex is that of the
coordinate complex. -/
@[simp]
theorem space_coordBarycentricSubdivision :
    K.coordBarycentricSubdivision.space = K.coordComplex.space := by
  rw [coordBarycentricSubdivision_def, space_imageComplex, space_coordComplex,
    funext K.linearExtension_coordFaceBarycenter]
  exact (barycentricSubdivisionRealizationMap_bijective K).surjective.range_comp
    fun y : Realization K => ⇑y.val

/-- The barycentric subdivision of the coordinate complex is a subdivision of the coordinate
complex: each of its simplices, spanned by the barycenters of a chain of faces, lies in the simplex
of the largest face of the chain. -/
theorem isSubdivision_coordBarycentricSubdivision :
    K.coordBarycentricSubdivision.IsSubdivision K.coordComplex := by
  classical
  refine ⟨K.space_coordBarycentricSubdivision, fun t ht => ?_⟩
  obtain ⟨ρ, hne, hch, hρ⟩ := mem_coordBarycentricSubdivision_faces.mp ht
  obtain ⟨σ, -, hle⟩ := hch.exists_isGreatest ρ.finite_toSet (Finset.coe_nonempty.mpr hne)
  refine ⟨σ.val.image fun v => Pi.single v (1 : ℝ),
    mem_coordComplex_faces.mpr ⟨σ.val, σ.property, Finset.coe_image.symm⟩, ?_⟩
  rw [← hρ, Finset.coe_image]
  exact convexHull_image_coordFaceBarycenter_subset hle

end DecidableEq

variable {K} in
/-- The faces of `K` whose barycenters span one simplex of the barycentric subdivision of the
coordinate complex have pairwise distinct cardinalities: the vertices of one simplex have pairwise
distinct ranks. -/
theorem injOn_card_of_image_mem_coordBarycentricSubdivision_faces [DecidableEq (ι → ℝ)]
    {ρ : Finset (Face K)}
    (h : ρ.image K.coordFaceBarycenter ∈ K.coordBarycentricSubdivision.faces) :
    InjOn (fun σ : Face K => σ.val.card) ρ := by
  intro σ hσ τ hτ hcard
  rcases eq_or_ne σ τ with h' | h'
  · exact h'
  rcases (image_mem_coordBarycentricSubdivision_faces_iff.mp h).2 hσ hτ h' with hle | hle
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.ge)
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.le).symm

section Relabel

variable {K} {κ : Type*} [DecidableEq κ] {L : AbstractSimplicialComplex κ} {e : ι ≃ κ}

/-- The linear map of coordinates along an equivalence of vertices `e` that maps the faces of `K`
onto those of `L` sends the barycenter of a face of `K` to the barycenter of its image. -/
theorem funCongrLeft_coordFaceBarycenter
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex)
    (σ : Face K) :
    LinearEquiv.funCongrLeft ℝ ℝ e.symm (K.coordFaceBarycenter σ) =
      L.coordFaceBarycenter (faceOrderIsoOfMapEq h σ) := by
  classical
  ext w
  simp [LinearEquiv.funCongrLeft_apply, Finset.mem_map_equiv]

/-- The linear map of coordinates along an equivalence of vertices `e` that maps the faces of `K`
onto those of `L` carries the barycentric subdivision of the coordinate complex of `K` onto that
of `L`. -/
theorem mapAffineEquiv_funCongrLeft_coordBarycentricSubdivision
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex) :
    K.coordBarycentricSubdivision.mapAffineEquiv
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv =
      L.coordBarycentricSubdivision := by
  rw [coordBarycentricSubdivision_def, coordBarycentricSubdivision_def]
  refine mapAffineEquiv_imageComplex_of_map_eq ?_ _ (funext (funCongrLeft_coordFaceBarycenter h))
  rw [TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex,
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex]
  exact TauCeti.AbstractSimplicialComplex.map_orderIso_orderComplex (faceOrderIsoOfMapEq h)

end Relabel

end AbstractSimplicialComplex

end
