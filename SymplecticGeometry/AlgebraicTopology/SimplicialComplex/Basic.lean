/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
import TauCeti.Data.Finset.Sort

/-!
# Abstract simplicial complexes

Supplementary API for Mathlib's abstract simplicial complexes.

## Main definitions

* `PreAbstractSimplicialComplex.vertices`: the vertices of a precomplex, the `v` with `{v}` a
  face.

## Main results

* `PreAbstractSimplicialComplex.coe_faceUnion`: for a precomplex with finitely many faces, Tau
  Ceti's finite vertex set `faceUnion` is `vertices`.
* `PreAbstractSimplicialComplex.map_val_restrict_of_vertices_subset`: Tau Ceti's
  `map_val_restrict`, for a set that contains the vertices.
* `PreAbstractSimplicialComplex.mem_addSingletons`: the faces of
  `PreAbstractSimplicialComplex.addSingletons ι K` are the faces of `K` and the singletons.
* `PreAbstractSimplicialComplex.mem_of_mem_addSingletons_of_one_lt_card`: a face of
  `addSingletons ι K` with at least two vertices is a face of `K`.
* `PreAbstractSimplicialComplex.addSingletonsCell`: a face of `K` with `k + 1` vertices, as a
  `k`-cell of `addSingletons ι K`.
* `PreAbstractSimplicialComplex.addSingletons_le_iff`: `addSingletons ι K` lies in an abstract
  simplicial complex exactly when `K` does.
* `PreAbstractSimplicialComplex.restrict_map_val`: relabeling a precomplex on a set `S` into the
  ambient type and restricting back to `S` gives it back; Tau Ceti's
  `PreAbstractSimplicialComplex.map_val_restrict` is the other composite.
* `AbstractSimplicialComplex.RealizationCell.val_val_map`,
  `AbstractSimplicialComplex.RealizationCell.map_injective`: the vertices of the image of a cell
  under a simplicial map are the images of its vertices, and an injective simplicial map is
  injective on cells. The second is the argument that Tau Ceti gives inline, for the inclusion of
  a subcomplex, in `TauCeti.orderedSimplicialChainComplexMap_inclusion_f_injective`.
* `AbstractSimplicialComplex.RealizationCell.val_val_injective`: a cell is determined by its
  vertex set; this is Tau Ceti's `RealizationCell.ext` stated as injectivity.
* `AbstractSimplicialComplex.RealizationCell.coe_vertexEmbedding`,
  `AbstractSimplicialComplex.RealizationCell.card_filter_lt_vertexEmbedding`: the vertex
  enumeration of a cell is the increasing enumeration `Finset.orderEmbOfFin` of its vertex set,
  so its `j`-th vertex has exactly `j` smaller vertices in the cell.
* `PreAbstractSimplicialComplex.addSingletonsMap`: a vertex map `f` as a simplicial map from
  `addSingletons ι K` to `addSingletons κ (K.map f)`.
* `PreAbstractSimplicialComplex.addSingletonsCellMap`: for injective `f`, its injective map on
  cells, which is onto in positive degree.
-/

public section

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {n : ℕ}

/-- The vertices of the image cell are the images of the vertices of the cell. This is not a
`simp` lemma: `simp` proves it from `map_face` and `coe_faceOrderHom_apply`. -/
theorem val_val_map (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α)) :
    (c.map f hf).val.val = c.val.val.image f := by
  rw [map_face, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

/-- An injective simplicial map is injective on cells. -/
theorem map_injective
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : Function.Injective f) :
    Function.Injective fun c : RealizationCell K n ↦ c.map f hf.injOn :=
  fun c d (h : c.map f hf.injOn = d.map f hf.injOn) ↦
  RealizationCell.ext (Finset.image_injective hf (by
    rw [← val_val_map c f hf.injOn, ← val_val_map d f hf.injOn, h]))

/-- A cell of an abstract simplicial complex is determined by its vertex set. -/
theorem val_val_injective : Function.Injective fun c : RealizationCell K n ↦ c.val.val :=
  fun _ _ ↦ RealizationCell.ext

section LinearOrder

variable [LinearOrder α]

/-- The vertex enumeration of a cell is the increasing enumeration of its vertex set. -/
theorem coe_vertexEmbedding (c : RealizationCell K n) :
    ⇑c.vertexEmbedding = c.val.val.orderEmbOfFin c.property :=
  Finset.orderEmbOfFin_unique _ c.vertexEmbedding_mem c.strictMono_vertexEmbedding

/-- The `j`-th vertex of a cell has exactly `j` smaller vertices in the cell. -/
theorem card_filter_lt_vertexEmbedding (c : RealizationCell K n) (j : Fin (n + 1)) :
    (c.val.val.filter (· < c.vertexEmbedding j)).card = j := by
  rw [coe_vertexEmbedding, Finset.card_filter_lt_orderEmbOfFin]

end LinearOrder

end AbstractSimplicialComplex.RealizationCell

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-! ### Vertices -/

/-- The vertices of a precomplex: the `v` whose singleton is a face. -/
def vertices (P : PreAbstractSimplicialComplex ι) : Set ι :=
  {v | ({v} : Finset ι) ∈ P}

/-- A vertex of a precomplex is a `v` whose singleton is a face. -/
@[simp]
theorem mem_vertices {P : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ P.vertices ↔ ({v} : Finset ι) ∈ P :=
  Iff.rfl

/-- A precomplex with fewer faces has fewer vertices. -/
theorem vertices_mono {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    P.vertices ⊆ Q.vertices :=
  fun _ hv ↦ h hv

/-- Every vertex of a face of `P` is a vertex of `P`. -/
theorem coe_subset_vertices {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ P) :
    (σ : Set ι) ⊆ P.vertices :=
  fun _ hv ↦ singleton_mem_of_mem hσ hv

/-- For a precomplex with finitely many faces, Tau Ceti's finite vertex set `faceUnion` is the
set of its vertices. -/
@[simp]
theorem coe_faceUnion [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) : (faceUnion hP : Set ι) = P.vertices :=
  Set.ext fun _ ↦ by simp

/-- If `s` contains every vertex of `K`, relabeling `K.restrict s` into the ambient type gives
back `K`. This is Tau Ceti's `map_val_restrict` with its hypothesis on the faces of `K` replaced
by one on its vertices. -/
theorem map_val_restrict_of_vertices_subset [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {s : Set ι} (hs : K.vertices ⊆ s) : (K.restrict s).map (Subtype.val : s → ι) = K :=
  map_val_restrict fun _ hτ ↦ (coe_subset_vertices hτ).trans hs

/-- A finite set is a face of `addSingletons ι K` exactly when it is a face of `K` or a
singleton. -/
@[simp]
theorem mem_addSingletons (K : PreAbstractSimplicialComplex ι) {t : Finset ι} :
    t ∈ addSingletons ι K ↔ t ∈ K ∨ ∃ v, t = {v} :=
  Iff.rfl

/-- A face of `addSingletons ι K` with at least two vertices is a face of `K`: the faces that
`addSingletons` adds are singletons. -/
theorem mem_of_mem_addSingletons_of_one_lt_card {K : PreAbstractSimplicialComplex ι}
    {t : Finset ι} (ht : t ∈ addSingletons ι K) (h : 1 < t.card) : t ∈ K := by
  rcases (mem_addSingletons K).mp ht with ht | ⟨v, rfl⟩
  · exact ht
  · rw [Finset.card_singleton] at h
    exact (lt_irrefl 1 h).elim

/-- The vertex set of a positive-dimensional cell of `addSingletons ι K` is a face of `K`. -/
theorem val_val_mem_of_realizationCell_addSingletons {K : PreAbstractSimplicialComplex ι}
    {n : ℕ} (c : AbstractSimplicialComplex.RealizationCell (addSingletons ι K) (n + 1)) :
    c.val.val ∈ K :=
  mem_of_mem_addSingletons_of_one_lt_card c.val.property (by rw [c.property]; omega)

/-- A face `σ` of `K` with `k + 1` vertices, as a `k`-cell of `addSingletons ι K`. -/
def addSingletonsCell {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {k : ℕ} (hσ : σ ∈ K)
    (hσc : σ.card = k + 1) : AbstractSimplicialComplex.RealizationCell (addSingletons ι K) k :=
  ⟨⟨σ, (mem_addSingletons K).mpr (Or.inl hσ)⟩, hσc⟩

@[simp]
theorem addSingletonsCell_val_val {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {k : ℕ}
    (hσ : σ ∈ K) (hσc : σ.card = k + 1) : (addSingletonsCell hσ hσc).val.val = σ :=
  (rfl)

/-- `addSingletons ι K` lies in an abstract simplicial complex `A` exactly when `K` does, since `A`
has every singleton. -/
theorem addSingletons_le_iff {K : PreAbstractSimplicialComplex ι}
    {A : AbstractSimplicialComplex ι} :
    (addSingletons ι K).toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex ↔
      K ≤ A.toPreAbstractSimplicialComplex := by
  refine ⟨fun h σ hσ ↦ h ((mem_addSingletons K).mpr (Or.inl hσ)), fun h σ hσ ↦ ?_⟩
  rcases (mem_addSingletons K).mp hσ with hσ | ⟨v, rfl⟩
  · exact h hσ
  · exact A.singleton_mem v

/-- Relabeling a precomplex on `S` into `ι` and restricting back to `S` gives it back. -/
@[simp]
theorem restrict_map_val [DecidableEq ι] {S : Set ι} (L : PreAbstractSimplicialComplex S) :
    (L.map Subtype.val).restrict S = L :=
  SetLike.ext fun σ => by rw [mem_restrict_iff, image_mem_map_iff Subtype.val_injective]

section AddSingletonsMap

variable {κ : Type*} [DecidableEq κ]

/-- The image of `addSingletons ι K` under a vertex map `f` lies in
`addSingletons κ (K.map f)`. -/
theorem map_addSingletons_le (K : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    (addSingletons ι K).toPreAbstractSimplicialComplex.map f ≤
      (addSingletons κ (K.map f)).toPreAbstractSimplicialComplex := by
  rintro _ ⟨σ, hσ, rfl⟩
  rcases (mem_addSingletons K).mp hσ with h | ⟨v, rfl⟩
  · exact (mem_addSingletons _).mpr (Or.inl ⟨σ, h, rfl⟩)
  · exact (mem_addSingletons _).mpr (Or.inr ⟨f v, Finset.image_singleton f v⟩)

/-- A vertex map `f`, as a simplicial map from `addSingletons ι K` to
`addSingletons κ (K.map f)`. -/
def addSingletonsMap (K : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    SimplicialMap (addSingletons ι K).toPreAbstractSimplicialComplex
      (addSingletons κ (K.map f)).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE f (map_addSingletons_le K f)

@[simp]
theorem coe_addSingletonsMap (K : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    ⇑(addSingletonsMap K f) = f :=
  SimplicialMap.coe_ofMapLE f _

variable {K : PreAbstractSimplicialComplex ι} {f : ι → κ}

/-- For an injective vertex map `f`, the simplicial map `addSingletonsMap K f` is injective. -/
theorem addSingletonsMap_injective (hf : Function.Injective f) :
    Function.Injective (addSingletonsMap K f) := by
  rwa [coe_addSingletonsMap]

open AbstractSimplicialComplex

/-- The image of an `m`-cell of `addSingletons ι K` under an injective vertex map `f`, as an
`m`-cell of `addSingletons κ (K.map f)`. -/
def addSingletonsCellMap (hf : Function.Injective f) (m : ℕ) :
    RealizationCell (addSingletons ι K) m → RealizationCell (addSingletons κ (K.map f)) m :=
  fun c => c.map (addSingletonsMap K f) (addSingletonsMap_injective hf).injOn

theorem addSingletonsCellMap_apply (hf : Function.Injective f) (m : ℕ)
    (c : RealizationCell (addSingletons ι K) m) :
    addSingletonsCellMap hf m c =
      c.map (addSingletonsMap K f) (addSingletonsMap_injective hf).injOn :=
  (rfl)

/-- The vertices of the image cell are the images of the vertices of the cell. -/
@[simp]
theorem val_val_addSingletonsCellMap (hf : Function.Injective f) (m : ℕ)
    (c : RealizationCell (addSingletons ι K) m) :
    (addSingletonsCellMap hf m c).val.val = c.val.val.image f := by
  rw [addSingletonsCellMap_apply, RealizationCell.val_val_map, coe_addSingletonsMap]

theorem addSingletonsCellMap_injective (hf : Function.Injective f) (m : ℕ) :
    Function.Injective (addSingletonsCellMap (K := K) hf m) :=
  RealizationCell.map_injective (addSingletonsMap_injective hf)

/-- In positive degree, every cell of `addSingletons κ (K.map f)` is the image of a cell of
`addSingletons ι K`: the singletons that `addSingletons` adds are `0`-cells. -/
theorem addSingletonsCellMap_surjective (hf : Function.Injective f) (n : ℕ) :
    Function.Surjective (addSingletonsCellMap (K := K) hf (n + 1)) := by
  intro d
  obtain ⟨σ, hσ, he⟩ := mem_map_iff.mp (val_val_mem_of_realizationCell_addSingletons d)
  have hσc : σ.card = n + 1 + 1 := by rw [← Finset.card_image_of_injective σ hf, he, d.property]
  refine ⟨addSingletonsCell hσ hσc, RealizationCell.ext ?_⟩
  rw [val_val_addSingletonsCellMap, addSingletonsCell_val_val, he]

end AddSingletonsMap

end PreAbstractSimplicialComplex

end
