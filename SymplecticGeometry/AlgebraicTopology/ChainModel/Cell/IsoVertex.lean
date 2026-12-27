/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv

/-!
# Isomorphisms of cells realized by a map of vertices

An isomorphism of cells `e : X ⟶ Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism that keeps the strata; it need not be simplicial for the triangulations. This file
treats the case where a map of vertices `φ : X.triangulation.ι ↪ Y.triangulation.ι` realizes `e`
through the triangulations: the barycentric coordinates of `e x` are those of `x` pushed forward
along `φ`. Then the barycentric support of `e x` is the image under `φ` of that of `x`
(`SymplecticGeometry.OrderedTriangulation.Realizes.support_e_symm_val`), so `φ` is onto, a finite
set of vertices of `X` is a face of the triangulating complex of `X` exactly when its image is a
face of that of `Y`, and a finite set of vertices lies in the subcomplex of a
stratum `s`, or in its boundary subcomplex, exactly when its image lies in that of `e.idxIso s`.
So the simplicial map of `φ` (`SymplecticGeometry.OrderedTriangulation.Realizes.simplicialMap`)
maps these subcomplexes into each other
(`SymplecticGeometry.PLCell.Iso.map_subcomplex_le_subcomplex`,
`SymplecticGeometry.PLCell.Iso.map_pseudomanifoldBoundary_le_pseudomanifoldBoundary`). It is the
only map of vertices that realizes `e`
(`SymplecticGeometry.PLCell.Iso.vertexMap_unique`), since the point at a vertex `v` goes to the
point at `φ v`.

When the map of vertices is an equivalence `e'`, its inverse realizes the inverse of `e`, the
composite of two such equivalences realizes the composite of the isomorphisms, and `σ ↦ e' '' σ`
is an order isomorphism of the faces of the triangulating complexes
(`SymplecticGeometry.PLCell.Iso.faceOrderIso`). Restricted to the vertices of the face of `X` at
a stratum `s`, `e'` is a bijection onto those of the face of `Y` at `e.idxIso s`
(`SymplecticGeometry.PLCell.Iso.faceVertexEquiv`), and it realizes the face of `e` at `s`
(`SymplecticGeometry.PLCell.Iso.realizes_face`). The inclusion of the vertices of a face of a face
of a cell into those of the face of the cell realizes `SymplecticGeometry.PLCell.faceFaceIso`, so
it is a bijection (`SymplecticGeometry.PLCell.faceFaceVertexEquiv`); so is the inclusion of the
vertices of the face at `⊤`, which realizes `SymplecticGeometry.PLCell.faceTopIso`
(`SymplecticGeometry.PLCell.faceTopVertexEquiv`).

Conversely, an equivalence of vertices `g` and an order isomorphism of strata `h` such that `g`
maps a finite set of vertices into the subcomplex of `h s` exactly when the set lies in the
subcomplex of `s` give an isomorphism of cells (`SymplecticGeometry.PLCell.Iso.ofVertexEquiv`),
which `g` realizes. Its piecewise-linear homeomorphism is
`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofVertexEquiv`. Every isomorphism of cells
that an equivalence of vertices realizes is of this form
(`SymplecticGeometry.PLCell.Iso.eq_ofVertexEquiv`).

That an isomorphism of cells `f : X ⟶ Y` is realized by some equivalence of vertices, for given
ordered triangulations of `X` and `Y` that need not be those of the cells, is the predicate
`SymplecticGeometry.PLCell.Iso.IsVertexRealized`. It holds for identities and for the casts
`eqToHom` between cells of a family at equal indices, and it is kept by composites and inverses.

These facts concern only the cells and their triangulations, not orientations or homology.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.IsVertexRealized`: an isomorphism of cells is realized by an
  equivalence of the vertices of given triangulations.
* `SymplecticGeometry.PLCell.Iso.faceOrderIso`: the order isomorphism of the faces of the
  triangulating complexes given by an equivalence of vertices that realizes an isomorphism of
  cells.
* `SymplecticGeometry.PLCell.Iso.faceVertexEquiv`: the restriction of such an equivalence of
  vertices to the vertices of a face.
* `SymplecticGeometry.PLCell.faceFaceVertexEquiv`: the bijection of the vertices of a face of
  a face of a cell with those of the face of the cell at the same stratum.
* `SymplecticGeometry.PLCell.faceTopVertexEquiv`: the bijection of the vertices of the face of a
  cell at `⊤` with those of the cell.
* `SymplecticGeometry.PLCell.Iso.ofVertexEquiv`: the isomorphism of cells given by an
  equivalence of vertices and an order isomorphism of strata that match the subcomplexes.

## Main results

* `SymplecticGeometry.PLCell.Iso.vertexMap_surjective`,
  `SymplecticGeometry.PLCell.Iso.vertexMap_unique`: `φ` is onto, and it is the only map of
  vertices that realizes `e`.
* `SymplecticGeometry.PLCell.Iso.map_mem_triangulation_K_iff`: `φ` matches the faces of the
  triangulating complexes.
* `SymplecticGeometry.PLCell.Iso.map_mem_subcomplex_iff`,
  `SymplecticGeometry.PLCell.Iso.map_mem_pseudomanifoldBoundary_iff`: `φ` matches the
  subcomplexes of the strata, and their boundary subcomplexes.
* `SymplecticGeometry.PLCell.Iso.realizes_face`: the restriction of an equivalence of vertices
  that realizes an isomorphism of cells to the vertices of a face realizes its face.
* `SymplecticGeometry.PLCell.Iso.realizes_ofVertexEquiv`: the equivalence of vertices realizes
  `ofVertexEquiv`.
* `SymplecticGeometry.PLCell.Iso.eq_ofVertexEquiv`: an isomorphism of cells that an equivalence
  of vertices realizes is `ofVertexEquiv`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

universe u

open TauCeti.SetLike CategoryTheory

namespace SymplecticGeometry

namespace PLCell

variable {X Y Z : PLCell.{u}}

namespace Iso

section VertexMap

open PreAbstractSimplicialComplex AbstractSimplicialComplex

variable (e : X ⟶ Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : X.triangulation.Realizes Y.triangulation φ e)

include hφ

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` to a face
of the triangulating complex of `Y` exactly when `σ` is a face of that of `X`. -/
theorem map_mem_triangulation_K_iff {σ : Finset X.triangulation.ι} :
    σ.map φ ∈ Y.triangulation.K.toPreAbstractSimplicialComplex ↔
      σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex := by
  rw [Finset.map_eq_image, ← hφ.map_eq fun y => ⟨inv e y, IsIso.inv_hom_id_apply e y⟩]
  exact image_mem_map_iff φ.injective

/-- A map of vertices `φ` that realizes `e` is onto. -/
theorem vertexMap_surjective : Function.Surjective φ := by
  intro y
  obtain ⟨p, hp, -⟩ := Y.exists_support_eq (Y.triangulation.K.singleton_mem y)
  have hmap := hφ.support_e_symm_val (inv e p)
  rw [IsIso.inv_hom_id_apply, hp] at hmap
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (hmap ▸ Finset.mem_singleton_self y)
  exact ⟨v, hv⟩

/-- A map of vertices that realizes `e` is unique: it sends a vertex `v` to the vertex at which
`e` puts the point at `v`. -/
theorem vertexMap_unique {ψ : X.triangulation.ι ↪ Y.triangulation.ι}
    (hψ : X.triangulation.Realizes Y.triangulation ψ e) : φ = ψ :=
  Function.Embedding.ext fun v => by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq (X.triangulation.K.singleton_mem v)
    have h := (hφ.support_e_symm_val x).symm.trans (hψ.support_e_symm_val x)
    rw [hx, Finset.image_singleton, Finset.image_singleton] at h
    exact Finset.singleton_injective h

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` into the
subcomplex of `t = e.idxIso s` exactly when `σ` lies in the subcomplex of `s`. -/
theorem map_mem_subcomplex_iff {σ : Finset X.triangulation.ι} {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) :
    σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
  have key (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) :
      σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, Finset.map_eq_image, ← hφ.support_e_symm_val,
      ← Y.stratum_le_iff_support_mem, ← X.stratum_le_iff_support_mem,
      stratum_apply, ← h, OrderIso.le_iff_le]
  exact ⟨fun hm ↦ (key ((map_mem_triangulation_K_iff e hφ).mp (Y.subcomplex_le t hm))).mp hm,
    fun hm ↦ (key (X.subcomplex_le s hm)).mpr hm⟩

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` into the
boundary subcomplex of the subcomplex of `t = e.idxIso s` exactly when `σ` lies in the boundary
subcomplex of the subcomplex of `s`. -/
theorem map_mem_pseudomanifoldBoundary_iff {σ : Finset X.triangulation.ι} {s : X.Idx}
    {t : Y.Idx} (h : e.idxIso s = t) :
    σ.map φ ∈ (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t) ↔
      σ ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
  rw [Y.mem_pseudomanifoldBoundary_iff, X.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨u, hu, hσ⟩
    refine ⟨e.idxIso.symm u, ?_,
      (map_mem_subcomplex_iff e hφ (e.idxIso.apply_symm_apply u)).mp hσ⟩
    rwa [OrderIso.symm_apply_lt, h]
  · rintro ⟨u, hu, hσ⟩
    exact ⟨e.idxIso u, h ▸ e.idxIso.lt_iff_lt.mpr hu, (map_mem_subcomplex_iff e hφ rfl).mpr hσ⟩

/-- The simplicial map `hφ.simplicialMap` of a map of vertices `φ` that realizes `e` maps the
subcomplex of `s` into the subcomplex of `t = e.idxIso s`. -/
theorem map_subcomplex_le_subcomplex {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (X.subcomplex s).map hφ.simplicialMap ≤ Y.subcomplex t := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [OrderedTriangulation.Realizes.coe_simplicialMap, ← Finset.map_eq_image]
  exact (map_mem_subcomplex_iff e hφ h).mpr hσ

/-- The simplicial map `hφ.simplicialMap` of a map of vertices `φ` that realizes `e` maps the
boundary subcomplex of the subcomplex of `s` into that of `t = e.idxIso s`, both taken in a
degree `n` equal to the dimensions of the strata. -/
theorem map_pseudomanifoldBoundary_le_pseudomanifoldBoundary {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) {n : ℕ} (hs : X.dim s = n) (ht : Y.dim t = n) :
    ((X.subcomplex s).pseudomanifoldBoundary n).map hφ.simplicialMap ≤
      (Y.subcomplex t).pseudomanifoldBoundary n := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [OrderedTriangulation.Realizes.coe_simplicialMap, ← Finset.map_eq_image]
  have hiff := map_mem_pseudomanifoldBoundary_iff e hφ (σ := σ) h
  rw [hs, ht] at hiff
  exact hiff.mpr hσ

end VertexMap

open AbstractSimplicialComplex

section FaceOrderIso

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : X.triangulation.Realizes Y.triangulation e f)

include he

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, its inverse realizes
the inverse of `f`. -/
theorem realizes_inv : Y.triangulation.Realizes X.triangulation e.symm (inv f) :=
  he.symm fun y => IsIso.inv_hom_id_apply f y

/-- If equivalences of vertices `e` and `e'` realize isomorphisms of cells `f` and `g`, their
composite realizes the composite `f ≫ g`. -/
theorem realizes_comp (g : Y ⟶ Z) (e' : Y.triangulation.ι ≃ Z.triangulation.ι)
    (he' : Y.triangulation.Realizes Z.triangulation e' g) :
    X.triangulation.Realizes Z.triangulation (e.trans e') (f ≫ g) := by
  rw [Equiv.coe_trans, ConcreteCategory.coe_comp]
  exact he'.comp he

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, it maps the faces of
the triangulating complex of `X` onto those of `Y`. -/
theorem map_triangulation_K_eq :
    X.triangulation.K.toPreAbstractSimplicialComplex.map e.toEmbedding =
      Y.triangulation.K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.map_eq_iff_forall_map_mem_iff.mpr fun _ =>
    map_mem_triangulation_K_iff (φ := e.toEmbedding) f he

/-- The order isomorphism `σ ↦ e '' σ` of the faces of the triangulating complexes of `X` and
`Y`, for an equivalence of vertices `e` that realizes an isomorphism of cells `f`: the order
isomorphism `AbstractSimplicialComplex.faceOrderIsoOfMapEq` of `map_triangulation_K_eq`. -/
def faceOrderIso : Face X.triangulation.K ≃o Face Y.triangulation.K :=
  faceOrderIsoOfMapEq (map_triangulation_K_eq f e he)

theorem faceOrderIso_def :
    faceOrderIso f e he = faceOrderIsoOfMapEq (map_triangulation_K_eq f e he) :=
  (rfl)

@[simp]
theorem faceOrderIso_apply_val (σ : Face X.triangulation.K) :
    (faceOrderIso f e he σ).val = σ.val.map e.toEmbedding :=
  faceOrderIsoOfMapEq_apply_val _ σ

@[simp]
theorem faceOrderIso_symm_apply_val (τ : Face Y.triangulation.K) :
    ((faceOrderIso f e he).symm τ).val = τ.val.map e.symm.toEmbedding :=
  faceOrderIsoOfMapEq_symm_apply_val _ τ

/-- The order isomorphism of faces given by `e` preserves the number of vertices of a face. -/
theorem card_faceOrderIso_apply_val (σ : Face X.triangulation.K) :
    (faceOrderIso f e he σ).val.card = σ.val.card := by
  rw [faceOrderIso_apply_val, Finset.card_map]

/-- The order isomorphism of faces given by `e` maps a face of the triangulating complex of `X`
into the subcomplex of `f.idxIso s` exactly when the face lies in the subcomplex of `s`. -/
theorem faceOrderIso_mem_subcomplex_iff (σ : Face X.triangulation.K) (s : X.Idx) :
    (faceOrderIso f e he σ).val ∈ Y.subcomplex (f.idxIso s) ↔ σ.val ∈ X.subcomplex s := by
  rw [faceOrderIso_apply_val]
  exact map_mem_subcomplex_iff (φ := e.toEmbedding) f he rfl

/-- The order isomorphism of faces given by `e` sends the carrier of the barycentric coordinates
of a point `x` to the carrier of those of `f x`. -/
theorem faceOrderIso_carrier (x : X) :
    faceOrderIso f e he (AbstractSimplicialComplex.carrier _ (X.triangulation.e.symm x)) =
      AbstractSimplicialComplex.carrier _ (Y.triangulation.e.symm (f x)) := by
  rw [Subtype.ext_iff, faceOrderIso_apply_val, carrier_val, carrier_val, Finset.map_eq_image,
    Equiv.coe_toEmbedding, he.support_e_symm_val]

end FaceOrderIso

section Face

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : X.triangulation.Realizes Y.triangulation e f) (s : X.Idx)

include he in
/-- An equivalence of vertices `e` that realizes `f` maps a vertex of `X` to a vertex of the
subcomplex of `f.idxIso s` exactly when the vertex is one of the subcomplex of `s`. -/
theorem apply_mem_vertices_subcomplex_iff {v : X.triangulation.ι} :
    e v ∈ (Y.subcomplex (Iso.idxIso f s)).vertices ↔ v ∈ (X.subcomplex s).vertices := by
  rw [PreAbstractSimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_vertices,
    ← map_mem_subcomplex_iff (φ := e.toEmbedding) f he rfl, Finset.map_singleton,
    Equiv.coe_toEmbedding]

/-- The bijection of the vertices of the face of `X` at `s` with those of the face of `Y` at
`f.idxIso s` given by an equivalence of vertices `e` that realizes `f`: the restriction of `e`.
It realizes the face of `f` at `s` (`realizes_face`). -/
def faceVertexEquiv :
    (X.face s).triangulation.ι ≃ (Y.face (Iso.idxIso f s)).triangulation.ι :=
  e.subtypeEquiv fun _ => (apply_mem_vertices_subcomplex_iff f e he s).symm

/-- The bijection `faceVertexEquiv f e he s` sends a vertex `v` to `e v`, as vertices of `X`
and `Y`. -/
@[simp]
theorem coe_faceVertexEquiv_apply (v : (X.face s).triangulation.ι) :
    (faceVertexEquiv f e he s v).val = e v.val :=
  (rfl)

/-- The inverse of `faceVertexEquiv f e he s` sends a vertex `w` to `e.symm w`, as vertices of
`Y` and `X`. -/
@[simp]
theorem coe_faceVertexEquiv_symm_apply (w : (Y.face (Iso.idxIso f s)).triangulation.ι) :
    ((faceVertexEquiv f e he s).symm w).val = e.symm w.val :=
  (rfl)

/-- If an equivalence of vertices `e` realizes `f`, its restriction `faceVertexEquiv f e he s`
to the vertices of the face of `X` at `s` realizes the face `Iso.face f s` of `f`. -/
theorem realizes_face :
    (X.face s).triangulation.Realizes (Y.face (Iso.idxIso f s)).triangulation
      (faceVertexEquiv f e he s) (Iso.face f s) := by
  refine OrderedTriangulation.realizes_iff.mpr fun x => ?_
  apply Finsupp.mapDomain_injective (Y.faceVertexEmb (Iso.idxIso f s)).injective
  rw [face_e_symm_val, face_apply_coe, OrderedTriangulation.realizes_iff.mp he x.val,
    ← face_e_symm_val x, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  simp

end Face

section OfVertexEquiv

/-- If an equivalence of vertices `g` maps a finite set of vertices into the subcomplex of the
greatest stratum of `Y` exactly when the set lies in that of `X`, it maps the triangulating
complex of `X` onto that of `Y`. -/
theorem map_triangulation_K_eq_of_vertexEquiv (g : X.triangulation.ι ≃ Y.triangulation.ι)
    (hg : ∀ σ, σ.map g.toEmbedding ∈ Y.subcomplex ⊤ ↔ σ ∈ X.subcomplex ⊤) :
    X.triangulation.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      Y.triangulation.K.toPreAbstractSimplicialComplex := by
  rw [← X.subcomplex_top, ← Y.subcomplex_top]
  exact PreAbstractSimplicialComplex.map_eq_iff_forall_map_mem_iff.mpr hg

variable (g : X.triangulation.ι ≃ Y.triangulation.ι) (h : X.Idx ≃o Y.Idx)
  (hg : ∀ s σ, σ.map g.toEmbedding ∈ Y.subcomplex (h s) ↔ σ ∈ X.subcomplex s)

/-- The isomorphism of cells given by an equivalence of vertices `g` and an order isomorphism
of strata `h` such that `g` maps a finite set of vertices into the subcomplex of `h s` exactly
when the set lies in the subcomplex of `s`: in barycentric coordinates it pushes the weights
forward along `g` (`SymplecticGeometry.PLCell.Iso.e_symm_ofVertexEquiv_apply_val`). -/
noncomputable def ofVertexEquiv : X ⟶ Y where
  toPLHomeomorph := OrderedTriangulation.PLHomeomorph.ofVertexEquiv g
    (map_triangulation_K_eq_of_vertexEquiv g fun σ => by rw [← h.map_top]; exact hg ⊤ σ)
  idxIso := h
  stratum_apply' x := by
    refine eq_of_forall_ge_iff fun t => ?_
    obtain ⟨s, rfl⟩ := h.surjective t
    rw [h.le_iff_le, Y.stratum_le_iff_support_mem, X.stratum_le_iff_support_mem, ← hg s,
      (OrderedTriangulation.PLHomeomorph.realizes_ofVertexEquiv g _).support_e_symm_val,
      Finset.map_eq_image, Equiv.coe_toEmbedding]

/-- The piecewise-linear homeomorphism of `ofVertexEquiv g h hg` is the one given by `g`. -/
@[simp]
theorem ofVertexEquiv_toPLHomeomorph :
    (ofVertexEquiv g h hg).toPLHomeomorph = OrderedTriangulation.PLHomeomorph.ofVertexEquiv g
      (map_triangulation_K_eq_of_vertexEquiv g fun σ => by rw [← h.map_top]; exact hg ⊤ σ) :=
  (rfl)

/-- The isomorphism of cells `ofVertexEquiv g h hg` pushes barycentric coordinates forward
along `g`. -/
theorem e_symm_ofVertexEquiv_apply_val (x : X) :
    (Y.triangulation.e.symm (ofVertexEquiv g h hg x)).val =
      Finsupp.mapDomain g (X.triangulation.e.symm x).val := by
  rw [← coe_toPLHomeomorph, ofVertexEquiv_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val]

/-- The equivalence of vertices `g` realizes the isomorphism of cells `ofVertexEquiv g h hg`. -/
theorem realizes_ofVertexEquiv :
    X.triangulation.Realizes Y.triangulation g (ofVertexEquiv g h hg) :=
  OrderedTriangulation.realizes_iff.mpr (e_symm_ofVertexEquiv_apply_val g h hg)

/-- The order isomorphism of strata of `ofVertexEquiv g h hg` is `h`. -/
@[simp]
theorem ofVertexEquiv_idxIso : Iso.idxIso (ofVertexEquiv g h hg) = h :=
  (rfl)

/-- An isomorphism of cells `f` that an equivalence of vertices `g` realizes is the isomorphism
`ofVertexEquiv g h hg`, for every order isomorphism of strata `h` with the compatibility `hg`. -/
theorem eq_ofVertexEquiv (f : X ⟶ Y) (hf : X.triangulation.Realizes Y.triangulation g f) :
    f = ofVertexEquiv g h hg :=
  ConcreteCategory.hom_ext _ _ <| congrFun <| hf.eq (realizes_ofVertexEquiv g h hg)

end OfVertexEquiv

section IsVertexRealized

/-- An isomorphism of cells `f : X ⟶ Y` **is realized by an equivalence of vertices** for ordered
triangulations `s` of `X` and `t` of `Y` when some equivalence `e : s.ι ≃ t.ι` realizes `f` in
barycentric coordinates (`OrderedTriangulation.Realizes`): the barycentric coordinates of `f x`
for `t` are those of `x` for `s`, carried along `e`. The triangulations need not be those of the
cells, so that the predicate applies to PL triangulations of them. -/
def IsVertexRealized (s : OrderedTriangulation X) (t : OrderedTriangulation Y) (f : X ⟶ Y) :
    Prop :=
  ∃ e : s.ι ≃ t.ι, s.Realizes t e f

/-- The condition `PLCell.Iso.IsVertexRealized`, written out. -/
theorem isVertexRealized_def {s : OrderedTriangulation X} {t : OrderedTriangulation Y}
    {f : X ⟶ Y} : IsVertexRealized s t f ↔ ∃ e : s.ι ≃ t.ι, s.Realizes t e f :=
  Iff.rfl

/-- An isomorphism of cells that an equivalence of vertices realizes is realized by an
equivalence of vertices. -/
theorem IsVertexRealized.of_realizes {s : OrderedTriangulation X} {t : OrderedTriangulation Y}
    {f : X ⟶ Y} (e : s.ι ≃ t.ι) (he : s.Realizes t e f) : IsVertexRealized s t f :=
  ⟨e, he⟩

/-- The identity of a cell is realized by the identity of the vertices of any triangulation. -/
theorem IsVertexRealized.id (s : OrderedTriangulation X) : IsVertexRealized s s (𝟙 X) :=
  ⟨Equiv.refl _, by
    rw [Equiv.coe_refl, hom_id]
    exact OrderedTriangulation.realizes_id s⟩

/-- If `f : X ⟶ Y` is realized from `s` to `t` and `g : Y ⟶ Z` from `t` to `u` by equivalences of
vertices, then `f ≫ g` is realized from `s` to `u`, by their composite. -/
theorem IsVertexRealized.comp {s : OrderedTriangulation X} {t : OrderedTriangulation Y}
    {u : OrderedTriangulation Z} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsVertexRealized s t f)
    (hg : IsVertexRealized t u g) : IsVertexRealized s u (f ≫ g) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hg
  refine ⟨e.trans e', ?_⟩
  rw [Equiv.coe_trans, ConcreteCategory.coe_comp]
  exact he'.comp he

/-- If `f` is realized from `s` to `t` by an equivalence of vertices, its inverse is realized
from `t` to `s`, by the inverse equivalence. -/
theorem IsVertexRealized.inv {s : OrderedTriangulation X} {t : OrderedTriangulation Y}
    {f : X ⟶ Y} (hf : IsVertexRealized s t f) : IsVertexRealized t s (inv f) := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e.symm, he.symm fun y => IsIso.inv_hom_id_apply f y⟩

/-- The inverse of `f` is realized from `t` to `s` by an equivalence of vertices exactly when `f`
is realized from `s` to `t`. -/
@[simp]
theorem isVertexRealized_inv_iff {s : OrderedTriangulation X} {t : OrderedTriangulation Y}
    {f : X ⟶ Y} : IsVertexRealized t s (inv f) ↔ IsVertexRealized s t f :=
  ⟨fun h => by simpa using h.inv, IsVertexRealized.inv⟩

/-- For a family of cells `F` with an ordered triangulation `P a` of each, the cast
`eqToHom` between the cells at equal indices `a = b`, which is the identity of points, is realized
by an equivalence of vertices from `P a` to `P b`. -/
theorem isVertexRealized_eqToHom {α : Sort*} (F : α → PLCell.{u})
    (P : (a : α) → OrderedTriangulation (F a)) {a b : α} (h : a = b) :
    IsVertexRealized (P a) (P b) (eqToHom (congrArg F h)) := by
  subst h
  rw [eqToHom_refl]
  exact IsVertexRealized.id _

end IsVertexRealized

end Iso

/-- The bijection of the vertices of the face at `t` of the face of `X` at `s` with those of the
face of `X` at `t.val`: the inclusion `faceFaceVertexEmb`, which realizes `faceFaceIso`
(`realizes_faceFaceIso`) and is therefore onto. -/
noncomputable def faceFaceVertexEquiv (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ((X.face s).face t).triangulation.ι ≃ (X.face t.val).triangulation.ι :=
  Equiv.ofBijective _ ⟨(X.faceFaceVertexEmb s t).injective,
    Iso.vertexMap_surjective _ (X.realizes_faceFaceIso s t)⟩

@[simp]
theorem coe_faceFaceVertexEquiv (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ⇑(X.faceFaceVertexEquiv s t) = X.faceFaceVertexEmb s t :=
  (rfl)

/-- The inclusion of vertices `faceVertexEmb ⊤` realizes the isomorphism `faceTopIso` from the
face of `X` at `⊤` to `X`: the barycentric coordinates of a point of the face, pushed forward
along it, are those of the point in `X`. -/
theorem realizes_faceTopIso (X : PLCell.{u}) :
    (X.face ⊤).triangulation.Realizes X.triangulation (X.faceVertexEmb ⊤) X.faceTopIso :=
  X.coe_faceTopIso ▸ realizes_faceVertexEmb

/-- The bijection of the vertices of the face of `X` at `⊤` with those of `X`: the inclusion
`faceVertexEmb ⊤`, which realizes `faceTopIso` (`realizes_faceTopIso`) and is therefore onto. -/
noncomputable def faceTopVertexEquiv (X : PLCell.{u}) :
    (X.face ⊤).triangulation.ι ≃ X.triangulation.ι :=
  Equiv.ofBijective _ ⟨(X.faceVertexEmb ⊤).injective,
    Iso.vertexMap_surjective _ X.realizes_faceTopIso⟩

@[simp]
theorem coe_faceTopVertexEquiv (X : PLCell.{u}) : ⇑X.faceTopVertexEquiv = X.faceVertexEmb ⊤ :=
  (rfl)

/-- The bijection `faceTopVertexEquiv` realizes the isomorphism `faceTopIso` from the face of `X`
at `⊤` to `X`. -/
theorem realizes_faceTopVertexEquiv (X : PLCell.{u}) :
    (X.face ⊤).triangulation.Realizes X.triangulation X.faceTopVertexEquiv X.faceTopIso := by
  rw [coe_faceTopVertexEquiv]
  exact X.realizes_faceTopIso

end PLCell

end SymplecticGeometry

end
