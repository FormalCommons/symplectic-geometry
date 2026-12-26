/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv

/-!
# Isomorphisms of cells realized by a map of vertices

An isomorphism of cells `e : X ⟶ Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism that keeps the strata; it need not be simplicial for the triangulations. This file
treats the case where a map of vertices `φ : X.triangulation.ι ↪ Y.triangulation.ι` realizes `e`
through the triangulations: the barycentric coordinates of `e x` are those of `x` pushed forward
along `φ`. Then the barycentric support of `e x` is the image under `φ` of that of `x`, so `φ`
is onto, a finite set of vertices of `X` is a face of the triangulating complex of `X` exactly
when its image is a face of that of `Y`, and a finite set of vertices lies in the subcomplex of a
stratum `s`, or in its boundary subcomplex, exactly when its image lies in that of `e.idxIso s`.
So `φ` is a simplicial map (`SymplecticGeometry.PLCell.Iso.vertexSimplicialMap`) that maps these
subcomplexes into each other. It is the only map of vertices that realizes `e`
(`SymplecticGeometry.PLCell.Iso.vertexMap_unique`), since the point at a vertex `v` goes to the
point at `φ v`.

When the map of vertices is an equivalence `e'`, its inverse realizes the inverse of `e`, the
composite of two such equivalences realizes the composite of the isomorphisms, and `σ ↦ e' '' σ`
is an order isomorphism of the faces of the triangulating complexes
(`SymplecticGeometry.PLCell.Iso.faceOrderIso`). The restriction of such an equivalence to the
vertices of a face realizes the restriction of the isomorphism to that face
(`SymplecticGeometry.PLCell.Iso.exists_vertexEquiv_face`). The inclusion of the vertices of a
face of a face of a cell into those of the face of the cell realizes
`SymplecticGeometry.PLCell.faceFaceIso`, so it is a bijection
(`SymplecticGeometry.PLCell.faceFaceVertexEquiv`).

Conversely, an equivalence of vertices `g` and an order isomorphism of strata `h` such that `g`
maps a finite set of vertices into the subcomplex of `h s` exactly when the set lies in the
subcomplex of `s` give an isomorphism of cells (`SymplecticGeometry.PLCell.Iso.ofVertexEquiv`),
which `g` realizes. Its piecewise-linear homeomorphism is
`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofVertexEquiv`. Every isomorphism of cells
that an equivalence of vertices realizes is of this form
(`SymplecticGeometry.PLCell.Iso.eq_ofVertexEquiv`).

These facts concern only the cells and their triangulations, not orientations or homology.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.vertexSimplicialMap`: a map of vertices that realizes an
  isomorphism of cells, as a simplicial map of the triangulating complexes.
* `SymplecticGeometry.PLCell.Iso.faceOrderIso`: the order isomorphism of the faces of the
  triangulating complexes given by an equivalence of vertices that realizes an isomorphism of
  cells.
* `SymplecticGeometry.PLCell.faceFaceVertexEquiv`: the bijection of the vertices of a face of
  a face of a cell with those of the face of the cell at the same stratum.
* `SymplecticGeometry.PLCell.Iso.ofVertexEquiv`: the isomorphism of cells given by an
  equivalence of vertices and an order isomorphism of strata that match the subcomplexes.

## Main results

* `SymplecticGeometry.PLCell.Iso.support_e_symm_apply_eq_map`: the barycentric support of `e x`
  is the image under `φ` of that of `x`.
* `SymplecticGeometry.PLCell.Iso.vertexMap_surjective`,
  `SymplecticGeometry.PLCell.Iso.vertexMap_unique`: `φ` is onto, and it is the only map of
  vertices that realizes `e`.
* `SymplecticGeometry.PLCell.Iso.map_mem_triangulation_K_iff`: `φ` matches the faces of the
  triangulating complexes.
* `SymplecticGeometry.PLCell.Iso.map_mem_subcomplex_iff`,
  `SymplecticGeometry.PLCell.Iso.map_mem_pseudomanifoldBoundary_iff`: `φ` matches the
  subcomplexes of the strata, and their boundary subcomplexes.
* `SymplecticGeometry.PLCell.Iso.eq_ofVertexEquiv`: an isomorphism of cells that an equivalence
  of vertices realizes is `ofVertexEquiv`.
* `SymplecticGeometry.PLCell.Iso.exists_vertexEquiv_face`: an equivalence of vertices that
  realizes an isomorphism of cells restricts to one that realizes its restriction to a face.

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
  (hφ : ∀ x, (Y.triangulation.e.symm (e x)).val =
    Finsupp.mapDomain φ (X.triangulation.e.symm x).val)

include hφ

/-- If a map of vertices `φ` realizes `e`, the barycentric support of `e x` is the image under
`φ` of the barycentric support of `x`. -/
theorem support_e_symm_apply_eq_map (x : X) :
    (Y.triangulation.e.symm (e x)).val.support =
      (X.triangulation.e.symm x).val.support.map φ := by
  rw [hφ, Finsupp.mapDomain_support_of_injective φ.injective, Finset.map_eq_image]

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` to a face
of the triangulating complex of `Y` exactly when `σ` is a face of that of `X`. -/
theorem map_mem_triangulation_K_iff {σ : Finset X.triangulation.ι} :
    σ.map φ ∈ Y.triangulation.K.toPreAbstractSimplicialComplex ↔
      σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex := by
  constructor
  · intro hσ
    obtain ⟨y, hy, -⟩ := Y.exists_support_eq hσ
    have hmap := support_e_symm_apply_eq_map e hφ (inv e y)
    rw [IsIso.inv_hom_id_apply, hy, Finset.map_inj] at hmap
    rw [hmap]
    exact support_mem _ _
  · intro hσ
    rw [Finset.map_eq_image]
    exact (SimplicialMap.map_le_iff _).mp
      (OrderedTriangulation.map_le_of_e_symm_apply_val φ.injective hφ) hσ

/-- If a map of vertices `φ` realizes `e`, a finite set of vertices `σ` of `X` is a face of the
triangulating complex of `X` when its image `σ.map φ` is a face of that of `Y`. -/
theorem mem_of_map_mem {σ : Finset X.triangulation.ι}
    (hσ : σ.map φ ∈ Y.triangulation.K.toPreAbstractSimplicialComplex) :
    σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex :=
  (map_mem_triangulation_K_iff e hφ).mp hσ

/-- A map of vertices `φ` that realizes `e` is onto. -/
theorem vertexMap_surjective : Function.Surjective φ := by
  intro y
  obtain ⟨p, hp, -⟩ := Y.exists_support_eq (Y.triangulation.K.singleton_mem y)
  have hmap := support_e_symm_apply_eq_map e hφ (inv e p)
  rw [IsIso.inv_hom_id_apply, hp] at hmap
  obtain ⟨v, -, hv⟩ := Finset.mem_map.mp (hmap ▸ Finset.mem_singleton_self y)
  exact ⟨v, hv⟩

/-- A map of vertices that realizes `e` is unique: it sends a vertex `v` to the vertex at which
`e` puts the point at `v`. -/
theorem vertexMap_unique {ψ : X.triangulation.ι ↪ Y.triangulation.ι}
    (hψ : ∀ x, (Y.triangulation.e.symm (e x)).val =
      Finsupp.mapDomain ψ (X.triangulation.e.symm x).val) : φ = ψ :=
  Function.Embedding.ext fun v => by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq (X.triangulation.K.singleton_mem v)
    have h := (support_e_symm_apply_eq_map e hφ x).symm.trans (support_e_symm_apply_eq_map e hψ x)
    rw [hx, Finset.map_singleton, Finset.map_singleton] at h
    exact Finset.singleton_injective h

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` into the
subcomplex of `t = e.idxIso s` exactly when `σ` lies in the subcomplex of `s`. -/
theorem map_mem_subcomplex_iff {σ : Finset X.triangulation.ι} {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) :
    σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
  have key (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) :
      σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, ← support_e_symm_apply_eq_map e hφ,
      ← Y.stratum_le_iff_support_mem, ← X.stratum_le_iff_support_mem,
      stratum_apply, ← h, OrderIso.le_iff_le]
  exact ⟨fun hm ↦ (key (mem_of_map_mem e hφ (Y.subcomplex_le t hm))).mp hm,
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

/-- A map of vertices that realizes `e`, as a simplicial map of the triangulating complexes. -/
def vertexSimplicialMap :
    SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE φ (OrderedTriangulation.map_le_of_e_symm_apply_val φ.injective hφ)

/-- The simplicial map `vertexSimplicialMap e hφ` acts on vertices as `φ`. -/
@[simp]
theorem coe_vertexSimplicialMap : ⇑(vertexSimplicialMap e hφ) = φ :=
  SimplicialMap.coe_ofMapLE _ _

/-- The simplicial map of a map of vertices that realizes `e` maps the subcomplex of `s` into the
subcomplex of `t = e.idxIso s`. -/
theorem map_subcomplex_le_subcomplex {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (X.subcomplex s).map (vertexSimplicialMap e hφ) ≤ Y.subcomplex t := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [coe_vertexSimplicialMap, ← Finset.map_eq_image]
  exact (map_mem_subcomplex_iff e hφ h).mpr hσ

/-- The simplicial map of a map of vertices that realizes `e` maps the boundary subcomplex of the
subcomplex of `s` into that of `t = e.idxIso s`, both taken in a degree `n` equal to the
dimensions of the strata. -/
theorem map_pseudomanifoldBoundary_le_pseudomanifoldBoundary {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) {n : ℕ} (hs : X.dim s = n) (ht : Y.dim t = n) :
    ((X.subcomplex s).pseudomanifoldBoundary n).map (vertexSimplicialMap e hφ) ≤
      (Y.subcomplex t).pseudomanifoldBoundary n := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [coe_vertexSimplicialMap, ← Finset.map_eq_image]
  have hiff := map_mem_pseudomanifoldBoundary_iff e hφ (σ := σ) h
  rw [hs, ht] at hiff
  exact hiff.mpr hσ

end VertexMap

open AbstractSimplicialComplex

section FaceOrderIso

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : ∀ x, (Y.triangulation.e.symm (f x)).val =
    Finsupp.mapDomain e (X.triangulation.e.symm x).val)

include he

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, its inverse realizes
the inverse of `f`. -/
theorem e_symm_inv_apply_val (y : Y) :
    (X.triangulation.e.symm (inv f y)).val =
      Finsupp.mapDomain e.symm (Y.triangulation.e.symm y).val := by
  conv_rhs => rw [← IsIso.inv_hom_id_apply f y, he, ← Finsupp.mapDomain_comp, e.symm_comp_self,
    Finsupp.mapDomain_id]

/-- If equivalences of vertices `e` and `e'` realize isomorphisms of cells `f` and `g`, their
composite realizes the composite `f ≫ g`. -/
theorem e_symm_comp_apply_val (g : Y ⟶ Z) (e' : Y.triangulation.ι ≃ Z.triangulation.ι)
    (he' : ∀ y, (Z.triangulation.e.symm (g y)).val =
      Finsupp.mapDomain e' (Y.triangulation.e.symm y).val) (x : X) :
    (Z.triangulation.e.symm ((f ≫ g) x)).val =
      Finsupp.mapDomain (e.trans e') (X.triangulation.e.symm x).val := by
  rw [ConcreteCategory.comp_apply, he', he, ← Finsupp.mapDomain_comp, Equiv.coe_trans]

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
  rw [Subtype.ext_iff, faceOrderIso_apply_val, carrier_val, carrier_val]
  exact (support_e_symm_apply_eq_map (φ := e.toEmbedding) f he x).symm

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, then for
`f.idxIso s = t` some equivalence of the vertices of the faces at `s` and at `t` realizes the
restriction of `f` to these faces: the barycentric coordinates in the face at `t` of a point `y`
with `y = f x` are those of `x` in the face at `s`, pushed forward along it. It is the restriction
of `e`, which maps the vertices of the subcomplex of `s` onto those of the subcomplex of `t`. -/
theorem exists_vertexEquiv_face {s : X.Idx} {t : Y.Idx} (h : Iso.idxIso f s = t) :
    ∃ e' : (X.face s).triangulation.ι ≃ (Y.face t).triangulation.ι,
      ∀ (x : X.face s) (y : Y.face t), y.val = f x.val →
        ((Y.face t).triangulation.e.symm y).val =
          Finsupp.mapDomain e' ((X.face s).triangulation.e.symm x).val := by
  have hv : ∀ v, v ∈ (X.subcomplex s).vertices ↔ e v ∈ (Y.subcomplex t).vertices := fun v => by
    simpa [PreAbstractSimplicialComplex.mem_vertices] using
      (map_mem_subcomplex_iff f (φ := e.toEmbedding) he h (σ := {v})).symm
  refine ⟨e.subtypeEquiv hv, fun x y hy => ?_⟩
  apply Finsupp.mapDomain_injective (Y.faceVertexEmb t).injective
  rw [face_e_symm_val, hy, he, ← face_e_symm_val, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  refine congrArg (Finsupp.mapDomain · _) (funext fun v => ?_)
  rw [Function.comp_apply, Function.comp_apply, faceVertexEmb_apply, faceVertexEmb_apply]
  -- The restriction `e.subtypeEquiv hv` maps `v` to `e v` (`Equiv.subtypeEquiv_apply`), which
  -- `rw` cannot use, as the vertices of the face are a subtype only up to unfolding.
  rfl

end FaceOrderIso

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
      OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val,
      Finsupp.mapDomain_support_of_injective g.injective, Finset.map_eq_image,
      Equiv.coe_toEmbedding]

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

/-- The order isomorphism of strata of `ofVertexEquiv g h hg` is `h`. -/
@[simp]
theorem ofVertexEquiv_idxIso : Iso.idxIso (ofVertexEquiv g h hg) = h :=
  (rfl)

/-- An isomorphism of cells `f` that an equivalence of vertices `g` realizes is the isomorphism
`ofVertexEquiv g h hg`, for every order isomorphism of strata `h` with the compatibility `hg`. -/
theorem eq_ofVertexEquiv (f : X ⟶ Y)
    (hf : ∀ x, (Y.triangulation.e.symm (f x)).val =
      Finsupp.mapDomain g (X.triangulation.e.symm x).val) :
    f = ofVertexEquiv g h hg :=
  ConcreteCategory.hom_ext _ _ fun x => Y.triangulation.e.symm.injective <| Subtype.ext <| by
    rw [hf, e_symm_ofVertexEquiv_apply_val]

end OfVertexEquiv

end Iso

/-- The bijection of the vertices of the face at `t` of the face of `X` at `s` with those of the
face of `X` at `t.val`: the inclusion `faceFaceVertexEmb`, which realizes `faceFaceIso`
(`face_e_symm_faceFaceIso_val`) and is therefore onto. -/
noncomputable def faceFaceVertexEquiv (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ((X.face s).face t).triangulation.ι ≃ (X.face t.val).triangulation.ι :=
  Equiv.ofBijective _ ⟨(X.faceFaceVertexEmb s t).injective,
    Iso.vertexMap_surjective _ (X.face_e_symm_faceFaceIso_val s t)⟩

@[simp]
theorem coe_faceFaceVertexEquiv (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ⇑(X.faceFaceVertexEquiv s t) = X.faceFaceVertexEmb s t :=
  (rfl)

end PLCell

end SymplecticGeometry

end
