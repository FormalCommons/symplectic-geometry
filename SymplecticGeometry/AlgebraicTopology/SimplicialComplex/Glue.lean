/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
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
`K` under `inl` and of the faces of `L` under `inr φ`: it is the join of the two pieces
`K.map inl` and `L.map (inr φ)`. When `P ≤ K`, `Q ≤ L`, `φ` sends the faces of `P` to faces of
`Q`, and `P` is full in `K` (a face of `K` whose vertices are vertices of `P` is a face of
`P`), the two pieces meet exactly in the image of `P`. Fullness cannot be dropped: glue two
edges along their two endpoints, with `P` and `Q` the two endpoints and no edge; then both
pieces have the edge on the two glued vertices, which is not a face of the image of `P`.

Each piece is a copy of the complex it comes from: for an injective `f : ι → V`, the map `f` is
an equivalence `AbstractSimplicialComplex.equivVerticesMap` from `ι` onto the vertices of
`K.map f`, and relabelling `K` along it gives `K.map f` as a complex on its own vertices
(`AbstractSimplicialComplex.mapEquiv_equivVerticesMap`). Applied to `inl` and `inr φ`, it
identifies `K` and `L` with the two pieces.

## Main definitions

* `AbstractSimplicialComplex.GlueVertex`: the glued vertex type, with the maps
  `GlueVertex.inl` and `GlueVertex.inr`.
* `AbstractSimplicialComplex.glue`: the glued complex.
* `AbstractSimplicialComplex.equivVerticesMap`: an injective map, as an equivalence onto the
  vertices of the image of a complex.

## Main results

* `AbstractSimplicialComplex.GlueVertex.inl_coe`, `GlueVertex.range_inl_union_range_inr`,
  `GlueVertex.range_inl_inter_range_inr`: the gluing of the vertices.
* `AbstractSimplicialComplex.mem_glue_iff`: the faces of the glued complex.
* `AbstractSimplicialComplex.map_inl_inf_map_inr`: the two pieces meet in the image of `P`.
* `AbstractSimplicialComplex.mapEquiv_equivVerticesMap`: each piece is a copy of the complex it
  comes from.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

/-! ### The image of a complex under an injective map, on its own vertices -/

section EquivVerticesMap

variable {ι V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex ι) {f : ι → V}

/-- The vertices of the image of a complex `K` on `ι` under `f` are the range of `f`, since every
element of `ι` is a vertex of `K`. -/
theorem vertices_map (f : ι → V) : (K.toPreAbstractSimplicialComplex.map f).vertices =
    Set.range f := by
  rw [PreAbstractSimplicialComplex.vertices_map, ← Set.image_univ]
  exact congrArg _ (Set.eq_univ_of_forall fun v ↦ mem_vertices.mpr (K.singleton_mem v))

/-- For an injective `f : ι → V` and a complex `K` on `ι`, the map `f` as an equivalence from
`ι` onto the vertices of the image `K.map f`. -/
noncomputable def equivVerticesMap (hf : Function.Injective f) :
    ι ≃ (K.toPreAbstractSimplicialComplex.map f).vertices :=
  (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [K.vertices_map f])

@[simp]
theorem coe_equivVerticesMap_apply (hf : Function.Injective f) (v : ι) :
    (K.equivVerticesMap hf v : V) = f v :=
  (rfl)

/-- Followed by the inclusion of the vertices of `K.map f`, `equivVerticesMap` is `f`. -/
theorem val_comp_equivVerticesMap (hf : Function.Injective f) :
    Subtype.val ∘ K.equivVerticesMap hf = f :=
  funext (K.coe_equivVerticesMap_apply hf)

/-- Relabelling `K` along `equivVerticesMap` gives the image `K.map f` as a complex on its own
vertices. This is the form, on precomplexes, of the hypothesis of
`OrderedTriangulation.PLHomeomorph.ofVertexEquiv`, up to `Equiv.coe_toEmbedding`. -/
theorem map_equivVerticesMap (hf : Function.Injective f) :
    K.toPreAbstractSimplicialComplex.map (K.equivVerticesMap hf) =
      (K.toPreAbstractSimplicialComplex.map f).toComplexOnVertices.toPreAbstractSimplicialComplex
    := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_toComplexOnVertices_iff_image_mem, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, by rw [Finset.image_image, val_comp_equivVerticesMap]⟩
  · rintro ⟨τ, hτ, hτσ⟩
    refine ⟨τ, hτ, Finset.image_injective Subtype.val_injective ?_⟩
    rw [Finset.image_image, val_comp_equivVerticesMap, hτσ]

/-- Relabelling `K` along `equivVerticesMap` gives the image `K.map f` as a complex on its own
vertices. -/
theorem mapEquiv_equivVerticesMap [DecidableEq (K.toPreAbstractSimplicialComplex.map f).vertices]
    (hf : Function.Injective f) :
    K.mapEquiv (K.equivVerticesMap hf) =
      (K.toPreAbstractSimplicialComplex.map f).toComplexOnVertices :=
  toPreAbstractSimplicialComplex_injective <| by
    rw [toPreAbstractSimplicialComplex_mapEquiv]
    convert K.map_equivVerticesMap hf

end EquivVerticesMap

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

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl : ι → GlueVertex ι Q) :=
  Sum.inl_injective

/-- `inr φ` sends a vertex `v` of `Q` to the vertex `φ.symm v` of `ι`. -/
theorem inr_of_mem {v : κ} (h : v ∈ Q.vertices) : inr φ v = inl (φ.symm ⟨v, h⟩ : ι) := by
  simp [inr, inl, h]

/-- `inr φ` sends an element of `κ` that is not a vertex of `Q` to itself. -/
theorem inr_of_notMem {v : κ} (h : v ∉ Q.vertices) :
    inr φ v = (Sum.inr ⟨v, h⟩ : ι ⊕ {v : κ // v ∉ Q.vertices}) := by
  simp [inr, h]

/-- The two maps into the glued vertex type agree along `φ`. -/
theorem inl_coe (v : P.vertices) : inl (v : ι) = inr φ (φ v : κ) := by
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
    exact ⟨⟨u, rfl⟩, _, (inl_coe φ ⟨u, hu⟩).symm⟩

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

/-- The glued complex is the join of its two pieces, the images of `K` and of `L`. -/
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
  exact Finset.image_congr fun u _ ↦ (inl_coe φ u).symm

/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, and `P` full in `K` (a face
of `K` whose vertices are vertices of `P` is a face of `P`), the two pieces of the glued complex
meet exactly in the image of `P`. -/
theorem map_inl_inf_map_inr (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex)
    (hfull : ∀ τ ∈ K, (τ : Set ι) ⊆ P.vertices → τ ∈ P) :
    K.toPreAbstractSimplicialComplex.map inl ⊓ L.toPreAbstractSimplicialComplex.map (inr φ) =
      P.map inl := by
  refine le_antisymm (fun σ hσ ↦ ?_) (map_inl_le_map_inl_inf_map_inr φ hP hQ hφ)
  obtain ⟨⟨τ, hτ, rfl⟩, ρ, -, hρ⟩ := mem_inf.mp hσ
  refine mem_map_iff.mpr ⟨τ, hfull τ hτ fun u hu ↦ ?_, rfl⟩
  have hu : inl u ∈ ρ.image (inr φ) := by
    rw [show ρ.image (inr φ) = τ.image inl from hρ]
    exact Finset.mem_image_of_mem inl hu
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hu
  obtain ⟨u', hu', hu'u⟩ := (range_inl_inter_range_inr φ).subset ⟨⟨u, rfl⟩, v, hv⟩
  exact inl_injective hu'u ▸ hu'

end Glue

end AbstractSimplicialComplex

end
