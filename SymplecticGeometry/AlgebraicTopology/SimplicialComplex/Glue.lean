/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices

/-!
# Gluing two abstract simplicial complexes along isomorphic subcomplexes

Let `K` be an abstract simplicial complex on `ι` and `L` one on `κ`, with precomplexes `P` on
`ι` and `Q` on `κ`, and let `φ : P.vertices ≃ Q.vertices` be an equivalence of their vertices.
The glued vertex type `GlueVertex ι Q` is `ι ⊕ {v : κ // v ∉ Q.vertices}`: the vertices of `ι`,
and those of `κ` that are not vertices of `Q`. The vertices of `ι` enter by `GlueVertex.inl`,
and those of `κ` by `GlueVertex.inr φ`, which sends a vertex `v` of `Q` to the vertex
`φ.symm v` of `ι`. Both maps are injective, their ranges cover the glued vertices, they agree
along `φ`, and their ranges meet in the image of the vertices of `P`. The glued vertex type is
an abbreviation, so it is finite when `ι` and `κ` are, and a `Fintype` when they are and
membership in the vertices of `Q` is decidable.

The glued complex `AbstractSimplicialComplex.glue K L φ` has as faces the images of the faces of
`K` under `inl` and of the faces of `L` under `inr φ`: it is the union of the two pieces
`K.map inl` and `L.map (inr φ)`. When `P ≤ K`, `Q ≤ L`, `φ` sends the faces of `P` to faces of
`Q`, and `P` is full in `K` (a face of `K` whose vertices are vertices of `P` is a face of
`P`), the two pieces meet exactly in the image of `P`. Fullness cannot be dropped: glue two
edges along their two endpoints, with `P` and `Q` the two endpoints and no edge; then both
pieces have the edge on the two glued vertices, which is not a face of the image of `P`.

Each piece is a copy of the complex it comes from: since `inl` and `inr φ` are injective,
`AbstractSimplicialComplex.mapEquiv_equivVerticesMap`, in
`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Realization/ComplexOnVertices.lean`,
identifies `K` and `L` with the two pieces made complexes on their own vertices.

## Main definitions

* `AbstractSimplicialComplex.GlueVertex`: the glued vertex type, with the maps
  `GlueVertex.inl` and `GlueVertex.inr`.
* `AbstractSimplicialComplex.glue`: the glued complex.

## Main results

* `AbstractSimplicialComplex.GlueVertex.inr_coe_apply`, `GlueVertex.range_inl_union_range_inr`,
  `GlueVertex.range_inl_inter_range_inr`: the gluing of the vertices.
* `AbstractSimplicialComplex.mem_glue_iff`: the faces of the glued complex.
* `AbstractSimplicialComplex.map_inl_inf_map_inr`: the two pieces meet in the image of `P`.
* `AbstractSimplicialComplex.isFull_map_inl_glue`: a precomplex full in `K` with no vertex of `P`
  has a full image in the glued complex.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

/-! ### The glued vertex type -/

/-- The vertex type of the complex glued from complexes on `ι` and `κ` along a precomplex `Q` on
`κ`: the elements of `ι`, and the elements of `κ` that are not vertices of `Q`. -/
abbrev GlueVertex (ι : Type*) {κ : Type*} (Q : PreAbstractSimplicialComplex κ) : Type _ :=
  ι ⊕ {v : κ // v ∉ Q.vertices}

namespace GlueVertex

variable {ι κ : Type*} {P : PreAbstractSimplicialComplex ι} {Q : PreAbstractSimplicialComplex κ}
  (φ : P.vertices ≃ Q.vertices)

/-- The vertices of `ι` in the glued vertex type. -/
def inl : ι → GlueVertex ι Q :=
  Sum.inl

open scoped Classical in
/-- The vertices of `κ` in the glued vertex type: a vertex `v` of `Q` is the vertex `φ.symm v` of
`ι`, and any other element of `κ` is itself. -/
noncomputable def inr : κ → GlueVertex ι Q := fun v ↦
  if h : v ∈ Q.vertices then Sum.inl (φ.symm ⟨v, h⟩ : ι) else Sum.inr ⟨v, h⟩

/-- `inl` is the left inclusion into the sum. -/
theorem inl_def (v : ι) : (inl v : GlueVertex ι Q) = Sum.inl v :=
  (rfl)

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl : ι → GlueVertex ι Q) :=
  Sum.inl_injective

@[simp]
theorem inl_inj {u v : ι} : (inl u : GlueVertex ι Q) = inl v ↔ u = v :=
  inl_injective.eq_iff

/-- A vertex of `ι` is not one of the elements of `κ` outside the vertices of `Q`. -/
@[simp]
theorem inl_ne_sum_inr (u : ι) (w : {v : κ // v ∉ Q.vertices}) :
    (inl u : GlueVertex ι Q) ≠ Sum.inr w :=
  Sum.inl_ne_inr

/-- An element of `κ` outside the vertices of `Q` is not a vertex of `ι`. -/
@[simp]
theorem sum_inr_ne_inl (u : ι) (w : {v : κ // v ∉ Q.vertices}) :
    (Sum.inr w : GlueVertex ι Q) ≠ inl u :=
  Sum.inr_ne_inl

/-- `inr φ` sends a vertex `v` of `Q` to the vertex `φ.symm v` of `ι`. -/
@[simp]
theorem inr_of_mem {v : κ} (h : v ∈ Q.vertices) : inr φ v = inl (φ.symm ⟨v, h⟩ : ι) := by
  simp [inr, inl, h]

/-- `inr φ` sends an element of `κ` that is not a vertex of `Q` to itself. -/
@[simp]
theorem inr_of_notMem {v : κ} (h : v ∉ Q.vertices) :
    inr φ v = (Sum.inr ⟨v, h⟩ : ι ⊕ {v : κ // v ∉ Q.vertices}) := by
  simp [inr, h]

/-- The two maps into the glued vertex type agree along `φ`: `inr φ` sends the image under `φ`
of a vertex `v` of `P` to `inl v`. -/
theorem inr_coe_apply (v : P.vertices) : inr φ (φ v : κ) = inl (v : ι) := by
  rw [inr_of_mem φ (φ v).property, Subtype.coe_eta, Equiv.symm_apply_apply]

/-- `inr φ` is injective. -/
theorem inr_injective : Function.Injective (inr φ) := by
  intro v w h
  by_cases hv : v ∈ Q.vertices <;> by_cases hw : w ∈ Q.vertices
  · rw [inr_of_mem φ hv, inr_of_mem φ hw] at h
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext (inl_injective h)))
  · rw [inr_of_mem φ hv, inr_of_notMem φ hw] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [inr_of_notMem φ hv, inr_of_mem φ hw] at h
    exact (Sum.inr_ne_inl h).elim
  · rw [inr_of_notMem φ hv, inr_of_notMem φ hw] at h
    exact congrArg Subtype.val (Sum.inr_injective h)

@[simp]
theorem inr_inj {u v : κ} : inr φ u = inr φ v ↔ u = v :=
  (inr_injective φ).eq_iff

/-- A vertex `u` of `ι` and an element `v` of `κ` are the same glued vertex exactly when `v` is a
vertex of `Q` and `u` is `φ.symm v`. -/
theorem inl_eq_inr_iff {u : ι} {v : κ} :
    inl u = inr φ v ↔ ∃ h : v ∈ Q.vertices, u = φ.symm ⟨v, h⟩ := by
  by_cases h : v ∈ Q.vertices
  · rw [inr_of_mem φ h, inl_inj]
    exact ⟨fun huv ↦ ⟨h, huv⟩, fun ⟨_, huv⟩ ↦ huv⟩
  · rw [inr_of_notMem φ h]
    exact ⟨fun huv ↦ (inl_ne_sum_inr _ _ huv).elim, fun ⟨h', _⟩ ↦ (h h').elim⟩

/-- Every glued vertex comes from `ι` or from `κ`. -/
theorem range_inl_union_range_inr : Set.range inl ∪ Set.range (inr φ) = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  rcases w with v | ⟨v, hv⟩
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, inr_of_notMem φ hv⟩

/-- The glued vertices that come from both `ι` and `κ` are the images of the vertices of `P`. -/
theorem range_inl_inter_range_inr :
    Set.range inl ∩ Set.range (inr φ) = inl '' P.vertices := by
  ext w
  constructor
  · rintro ⟨⟨u, rfl⟩, v, hv⟩
    by_cases h : v ∈ Q.vertices
    · rw [inr_of_mem φ h] at hv
      exact ⟨_, (φ.symm ⟨v, h⟩).property, hv⟩
    · rw [inr_of_notMem φ h] at hv
      exact (Sum.inr_ne_inl hv).elim
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, _, inr_coe_apply φ ⟨u, hu⟩⟩

end GlueVertex

/-! ### The glued complex -/

section Glue

open GlueVertex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (K : AbstractSimplicialComplex ι)
  (L : AbstractSimplicialComplex κ) {P : PreAbstractSimplicialComplex ι}
  {Q : PreAbstractSimplicialComplex κ} (φ : P.vertices ≃ Q.vertices)

/-- The complex glued from `K` on `ι` and `L` on `κ` along `φ : P.vertices ≃ Q.vertices`: its
faces are the images of the faces of `K` under `inl` and of the faces of `L` under `inr φ`. -/
noncomputable def glue : AbstractSimplicialComplex (GlueVertex ι Q) :=
  toAbstractSimplicialComplex _
    (K.toPreAbstractSimplicialComplex.map inl ⊔ L.toPreAbstractSimplicialComplex.map (inr φ))
    fun w ↦ by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := (Set.mem_union _ _ _).mp
      ((range_inl_union_range_inr φ).symm ▸ Set.mem_univ w)
    · exact Or.inl (mem_map_iff.mpr ⟨{v}, K.singleton_mem v, Finset.image_singleton _ _⟩)
    · exact Or.inr (mem_map_iff.mpr ⟨{v}, L.singleton_mem v, Finset.image_singleton _ _⟩)

/-- The glued complex is the union of its two pieces, the images of `K` and of `L`. -/
theorem toPreAbstractSimplicialComplex_glue :
    (glue K L φ).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map inl ⊔ L.toPreAbstractSimplicialComplex.map (inr φ) :=
  (rfl)

/-- A face of the glued complex is the image of a face of `K` under `inl` or the image of a face
of `L` under `inr φ`. -/
theorem mem_glue_iff {σ : Finset (GlueVertex ι Q)} :
    σ ∈ glue K L φ ↔ (∃ τ ∈ K, τ.image inl = σ) ∨ ∃ τ ∈ L, τ.image (inr φ) = σ := by
  rw [← mem_toPreAbstractSimplicialComplex, toPreAbstractSimplicialComplex_glue, mem_sup,
    mem_map_iff, mem_map_iff]
  simp only [mem_toPreAbstractSimplicialComplex]

/-- The image of `K` lies in the glued complex. -/
theorem map_inl_le_glue :
    K.toPreAbstractSimplicialComplex.map inl ≤ (glue K L φ).toPreAbstractSimplicialComplex :=
  toPreAbstractSimplicialComplex_glue K L φ ▸ le_sup_left

/-- The image of `L` lies in the glued complex. -/
theorem map_inr_le_glue :
    L.toPreAbstractSimplicialComplex.map (inr φ) ≤ (glue K L φ).toPreAbstractSimplicialComplex :=
  toPreAbstractSimplicialComplex_glue K L φ ▸ le_sup_right

variable {K L}

/-- For `P ≤ K`, `Q ≤ L` and `φ` sending faces of `P` to faces of `Q`, the image of `P` lies in
both pieces of the glued complex. -/
theorem map_inl_le_map_inl_inf_map_inr (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex) :
    P.map inl ≤
      K.toPreAbstractSimplicialComplex.map inl ⊓ L.toPreAbstractSimplicialComplex.map (inr φ) := by
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
  obtain ⟨τ', hτ', rfl⟩ := exists_mem_toComplexOnVertices_map_eq hτ
  have hφτ : τ'.image φ ∈ Q.toComplexOnVertices := hφ (mem_map_iff.mpr ⟨τ', hτ', rfl⟩)
  rw [mem_toComplexOnVertices_iff_image_mem] at hφτ
  refine ⟨mem_map_iff.mpr ⟨_, hP hτ, rfl⟩, mem_map_iff.mpr ⟨_, hQ hφτ, ?_⟩⟩
  rw [Finset.map_eq_image, Finset.image_image, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun u _ ↦ inr_coe_apply φ u

/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, and `P` full in `K` (a face
of `K` whose vertices are vertices of `P` is a face of `P`), the two pieces of the glued complex
meet exactly in the image of `P`. -/
theorem map_inl_inf_map_inr (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex)
    (hfull : P.IsFull K.toPreAbstractSimplicialComplex) :
    K.toPreAbstractSimplicialComplex.map inl ⊓ L.toPreAbstractSimplicialComplex.map (inr φ) =
      P.map inl := by
  refine le_antisymm (fun σ hσ ↦ ?_) (map_inl_le_map_inl_inf_map_inr φ hP hQ hφ)
  obtain ⟨⟨τ, hτ, rfl⟩, ρ, -, hρ⟩ := mem_inf.mp hσ
  refine mem_map_iff.mpr ⟨τ, hfull.mem hτ fun u hu ↦ ?_, rfl⟩
  have hu : inl u ∈ ρ.image (inr φ) := by
    rw [show ρ.image (inr φ) = τ.image inl from hρ]
    exact Finset.mem_image_of_mem inl hu
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hu
  obtain ⟨u', hu', hu'u⟩ := (range_inl_inter_range_inr φ).subset ⟨⟨u, rfl⟩, v, hv⟩
  exact inl_injective hu'u ▸ hu'

/-- A precomplex `P'` on `ι` that is full in `K` and has no vertex in common with `P` has a full
image in the glued complex: the only glued vertices that also come from `κ` are the images of the
vertices of `P`, so a face of the glued complex on vertices of the image of `P'` is the image of a
face of `K`. -/
theorem isFull_map_inl_glue {P' : PreAbstractSimplicialComplex ι}
    (hfull : P'.IsFull K.toPreAbstractSimplicialComplex) (hP' : Disjoint P'.vertices P.vertices) :
    (P'.map inl).IsFull (glue K L φ).toPreAbstractSimplicialComplex := by
  refine isFull_def.mpr fun σ hσ hσP' ↦ ?_
  rw [PreAbstractSimplicialComplex.vertices_map] at hσP'
  rcases (mem_glue_iff K L φ).mp hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · refine mem_map_iff.mpr ⟨τ, hfull.mem hτ fun u hu ↦ ?_, rfl⟩
    obtain ⟨u', hu', hu'u⟩ := hσP' (Finset.mem_image_of_mem inl hu)
    exact inl_injective hu'u ▸ hu'
  · obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hτ).1
    obtain ⟨u, hu, huv⟩ := hσP' (Finset.mem_image_of_mem (inr φ) hv)
    obtain ⟨h, rfl⟩ := (inl_eq_inr_iff φ).mp huv
    exact (Set.disjoint_left.mp hP' hu (φ.symm ⟨v, h⟩).property).elim

end Glue

end AbstractSimplicialComplex

end
