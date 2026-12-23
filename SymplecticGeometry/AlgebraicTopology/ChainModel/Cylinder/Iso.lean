/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic

/-!
# The cylinder of an isomorphism of cells

An isomorphism of cells `f : X ⟶ Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism that keeps the strata. The map `(x, t) ↦ (f x, t)` of cylinders is again a
piecewise-linear homeomorphism, but it need not keep the strata of the cylinders: those at the
end `1` are indexed by the faces of the triangulating complexes, and `f` need not map the open
simplices of the triangulation of `X` onto those of `Y`. It does when `f` is realized by an
equivalence `e` of the vertex types of the two triangulations, that is, when the barycentric
coordinates of `f x` are those of `x`, pushed forward along `e`. Then `σ ↦ e '' σ` is an order
isomorphism of the faces of the triangulating complexes
(`SymplecticGeometry.PLCell.Iso.faceOrderIso`), and the barycentric support of `f x` is the image
of that of `x` (`SymplecticGeometry.PLCell.Iso.support_e_symm_apply_eq_map`), so
`(x, t) ↦ (f x, t)` is an isomorphism of cylinders,
`SymplecticGeometry.PLCell.Iso.cylinder f e he`. Its map of indices sends `interval s` to
`interval (f.idxIso s)`, `atZero s` to `atZero (f.idxIso s)` and `atOne σ` to `atOne (e '' σ)`
(`SymplecticGeometry.PLCell.CylinderIdx.congr`).

The cylinder of an isomorphism is compatible with identities, composites and inverses. The
isomorphism `SymplecticGeometry.PLCell.faceFaceIso X s t`, from a face of a face of `X` to the
face of `X`, is realized by the bijection `SymplecticGeometry.PLCell.faceFaceVertexEquiv X s t`
of vertices, so it has a cylinder, `SymplecticGeometry.PLCell.cylinderFaceFaceIso X s t`.

Neither the order of the vertices nor the product triangulation of the cylinder enters: the map of
points is piecewise linear as a product of piecewise-linear maps
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.prod`), and the strata of the cylinder
depend only on the barycentric supports.

## Main definitions

* `SymplecticGeometry.PLCell.CylinderIdx.congr`: the order isomorphism of the indices of the
  strata of two cylinders given by order isomorphisms of the indices of the cells and of the faces
  of their triangulating complexes that match the subcomplexes.
* `SymplecticGeometry.PLCell.Iso.faceOrderIso`: the order isomorphism of the faces of the
  triangulating complexes given by an equivalence of vertices that realizes an isomorphism of
  cells.
* `SymplecticGeometry.PLCell.Iso.cylinder`: the cylinder of an isomorphism of cells realized by
  an equivalence of vertices.
* `SymplecticGeometry.PLCell.faceFaceVertexEquiv`: the bijection of vertices that realizes
  `SymplecticGeometry.PLCell.faceFaceIso`.
* `SymplecticGeometry.PLCell.cylinderFaceFaceIso`: the cylinder of `faceFaceIso`.

## Main results

* `SymplecticGeometry.PLCell.Iso.cylinder_id`, `SymplecticGeometry.PLCell.Iso.cylinder_comp`,
  `SymplecticGeometry.PLCell.Iso.inv_cylinder`: the cylinder of the identity is the identity,
  that of a composite is the composite of the cylinders, and that of an inverse is the inverse.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

universe u

open TauCeti.SetLike CategoryTheory

namespace SymplecticGeometry

namespace PLCell

variable {X Y Z : PLCell.{u}}

namespace CylinderIdx

/-- The order isomorphism of the indices of the strata of the cylinders of `X` and `Y` given by
an order isomorphism `φ` of the indices of the strata of `X` and `Y` and an order isomorphism `ψ`
of the faces of their triangulating complexes that matches the subcomplexes of the strata: it
sends `interval s` to `interval (φ s)`, `atZero s` to `atZero (φ s)` and `atOne σ` to
`atOne (ψ σ)`. -/
def congr (φ : X.Idx ≃o Y.Idx) (ψ : Face X.triangulation.K ≃o Face Y.triangulation.K)
    (h : ∀ σ s, (ψ σ).val ∈ Y.subcomplex (φ s) ↔ σ.val ∈ X.subcomplex s) :
    X.CylinderIdx ≃o Y.CylinderIdx where
  toFun
    | interval s => interval (φ s)
    | atZero s => atZero (φ s)
    | atOne σ => atOne (ψ σ)
  invFun
    | interval s => interval (φ.symm s)
    | atZero s => atZero (φ.symm s)
    | atOne σ => atOne (ψ.symm σ)
  left_inv a := by cases a <;> simp
  right_inv a := by cases a <;> simp
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [h]

variable (φ : X.Idx ≃o Y.Idx) (ψ : Face X.triangulation.K ≃o Face Y.triangulation.K)
  (h : ∀ σ s, (ψ σ).val ∈ Y.subcomplex (φ s) ↔ σ.val ∈ X.subcomplex s)

@[simp]
theorem congr_interval (s : X.Idx) : congr φ ψ h (interval s) = interval (φ s) :=
  (rfl)

@[simp]
theorem congr_atZero (s : X.Idx) : congr φ ψ h (atZero s) = atZero (φ s) :=
  (rfl)

@[simp]
theorem congr_atOne (σ : Face X.triangulation.K) : congr φ ψ h (atOne σ) = atOne (ψ σ) :=
  (rfl)

/-- The inverse of `congr φ ψ h` is given by the inverses of `φ` and `ψ`. -/
theorem congr_symm :
    (congr φ ψ h).symm = congr φ.symm ψ.symm fun σ s => by
      rw [← h, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] :=
  (rfl)

@[simp]
theorem congr_symm_interval (s : Y.Idx) :
    (congr φ ψ h).symm (interval s) = interval (φ.symm s) :=
  (rfl)

@[simp]
theorem congr_symm_atZero (s : Y.Idx) : (congr φ ψ h).symm (atZero s) = atZero (φ.symm s) :=
  (rfl)

@[simp]
theorem congr_symm_atOne (σ : Face Y.triangulation.K) :
    (congr φ ψ h).symm (atOne σ) = atOne (ψ.symm σ) :=
  (rfl)

end CylinderIdx

namespace Iso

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

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, it maps a finite set
of vertices of `X` to a face of the triangulating complex of `Y` exactly when the set is a face of
that of `X`. -/
theorem map_mem_triangulation_K_iff {σ : Finset X.triangulation.ι} :
    σ.map e.toEmbedding ∈ Y.triangulation.K.toPreAbstractSimplicialComplex ↔
      σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex := by
  rw [← X.subcomplex_top, ← Y.subcomplex_top]
  exact map_mem_subcomplex_iff (φ := e.toEmbedding) f he (map_top _)

/-- The order isomorphism `σ ↦ e '' σ` of the faces of the triangulating complexes of `X` and
`Y`, for an equivalence of vertices `e` that realizes an isomorphism of cells `f`. -/
def faceOrderIso : Face X.triangulation.K ≃o Face Y.triangulation.K where
  toFun σ := ⟨σ.val.map e.toEmbedding, (map_mem_triangulation_K_iff f e he).mpr σ.property⟩
  invFun τ := ⟨τ.val.map e.symm.toEmbedding,
    (map_mem_triangulation_K_iff (inv f) e.symm (e_symm_inv_apply_val f e he)).mpr τ.property⟩
  left_inv σ := Subtype.ext (by simp [Finset.map_eq_image, Finset.image_image])
  right_inv τ := Subtype.ext (by simp [Finset.map_eq_image, Finset.image_image])
  map_rel_iff' {σ τ} := by
    rw [face_le_iff, face_le_iff]
    exact Finset.map_subset_map

@[simp]
theorem faceOrderIso_apply_val (σ : Face X.triangulation.K) :
    (faceOrderIso f e he σ).val = σ.val.map e.toEmbedding :=
  (rfl)

@[simp]
theorem faceOrderIso_symm_apply_val (τ : Face Y.triangulation.K) :
    ((faceOrderIso f e he).symm τ).val = τ.val.map e.symm.toEmbedding :=
  (rfl)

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

end FaceOrderIso

section Cylinder

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : ∀ x, (Y.triangulation.e.symm (f x)).val =
    Finsupp.mapDomain e (X.triangulation.e.symm x).val)

/-- The **cylinder** of an isomorphism of cells `f : X ⟶ Y` realized by an equivalence `e` of
the vertices of the triangulations: the isomorphism `(x, t) ↦ (f x, t)` from the cylinder of `X`
to that of `Y`. Its map of indices sends `interval s` to `interval (f.idxIso s)`, `atZero s` to
`atZero (f.idxIso s)` and `atOne σ` to `atOne (e '' σ)`. -/
noncomputable def cylinder : X.cylinder ⟶ Y.cylinder where
  toPLHomeomorph := f.toPLHomeomorph.prod (OrderedTriangulation.PLHomeomorph.refl _)
  idxIso := CylinderIdx.congr f.idxIso (faceOrderIso f e he)
    (faceOrderIso_mem_subcomplex_iff f e he)
  stratum_apply' p := by
    obtain ⟨x, t⟩ := p
    simp only [OrderedTriangulation.PLHomeomorph.coe_prod, coe_toPLHomeomorph,
      OrderedTriangulation.PLHomeomorph.coe_refl, Prod.map_apply, id_eq]
    have hst : Y.stratum (f x) = f.idxIso (X.stratum x) := Iso.stratum_apply f x
    obtain hc | hc | hc : (∃ s, X.cylinderStratum (x, t) = .interval s) ∨
        (∃ s, X.cylinderStratum (x, t) = .atZero s) ∨
        ∃ σ, X.cylinderStratum (x, t) = .atOne σ := by
      cases X.cylinderStratum (x, t) <;> simp
    · obtain ⟨s, hs⟩ := hc
      obtain ⟨h0, h1, rfl⟩ := cylinderStratum_eq_interval_iff.mp hs
      rw [hs, CylinderIdx.congr_interval]
      exact cylinderStratum_eq_interval_iff.mpr ⟨h0, h1, hst⟩
    · obtain ⟨s, hs⟩ := hc
      obtain ⟨h1, rfl⟩ := cylinderStratum_eq_atZero_iff.mp hs
      rw [hs, CylinderIdx.congr_atZero]
      exact cylinderStratum_eq_atZero_iff.mpr ⟨h1, hst⟩
    · obtain ⟨σ, hσ⟩ := hc
      obtain ⟨h0, hsupp⟩ := cylinderStratum_eq_atOne_iff.mp hσ
      rw [hσ, CylinderIdx.congr_atOne]
      refine cylinderStratum_eq_atOne_iff.mpr ⟨h0, ?_⟩
      rw [faceOrderIso_apply_val, ← hsupp]
      exact support_e_symm_apply_eq_map (φ := e.toEmbedding) f he x

/-- The piecewise-linear homeomorphism of the cylinder of `f` is the product of that of `f` with
the identity of `Δ¹`. -/
theorem cylinder_toPLHomeomorph :
    (cylinder f e he).toPLHomeomorph =
      f.toPLHomeomorph.prod (OrderedTriangulation.PLHomeomorph.refl _) :=
  (rfl)

/-- The cylinder of `f` sends `(x, t)` to `(f x, t)`. -/
theorem cylinder_apply (p : X.cylinder) : cylinder f e he p = (f p.1, p.2) := by
  rw [hom_def, ← coe_toPLHomeomorph, cylinder_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.coe_prod, OrderedTriangulation.PLHomeomorph.coe_refl,
    coe_toPLHomeomorph, hom_def]
  -- `Prod.map f id p` is `(f p.1, p.2)` by the definition of `Prod.map`.
  rfl

@[simp]
theorem fst_cylinder_apply (p : X.cylinder) : (cylinder f e he p).1 = f p.1 := by
  rw [cylinder_apply]

@[simp]
theorem snd_cylinder_apply (p : X.cylinder) : (cylinder f e he p).2 = p.2 := by
  rw [cylinder_apply]

/-- The map of indices of the cylinder of `f` is `CylinderIdx.congr` of the map of indices of `f`
and of the order isomorphism of faces given by `e`. -/
theorem cylinder_idxIso :
    (cylinder f e he).idxIso =
      CylinderIdx.congr f.idxIso (faceOrderIso f e he) (faceOrderIso_mem_subcomplex_iff f e he) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_interval (s : X.Idx) :
    (cylinder f e he).idxIso (CylinderIdx.interval s) = CylinderIdx.interval (f.idxIso s) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_atZero (s : X.Idx) :
    (cylinder f e he).idxIso (CylinderIdx.atZero s) = CylinderIdx.atZero (f.idxIso s) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_atOne (σ : Face X.triangulation.K) :
    (cylinder f e he).idxIso (CylinderIdx.atOne σ) =
      CylinderIdx.atOne (faceOrderIso f e he σ) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_symm_interval (s : Y.Idx) :
    (cylinder f e he).idxIso.symm (CylinderIdx.interval s) =
      CylinderIdx.interval (f.idxIso.symm s) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_symm_atZero (s : Y.Idx) :
    (cylinder f e he).idxIso.symm (CylinderIdx.atZero s) =
      CylinderIdx.atZero (f.idxIso.symm s) :=
  (rfl)

@[simp]
theorem cylinder_idxIso_symm_atOne (σ : Face Y.triangulation.K) :
    (cylinder f e he).idxIso.symm (CylinderIdx.atOne σ) =
      CylinderIdx.atOne ((faceOrderIso f e he).symm σ) :=
  (rfl)

/-- The inverse of the cylinder of `f` sends `(y, t)` to `(f⁻¹ y, t)`. -/
theorem inv_cylinder_apply (p : Y.cylinder) : inv (cylinder f e he) p = (inv f p.1, p.2) := by
  have h : cylinder f e he (inv f p.1, p.2) = p := by
    rw [cylinder_apply, IsIso.inv_hom_id_apply]
  exact (congrArg (inv (cylinder f e he)) h).symm.trans (IsIso.hom_inv_id_apply _ _)

@[simp]
theorem fst_inv_cylinder_apply (p : Y.cylinder) : (inv (cylinder f e he) p).1 = inv f p.1 := by
  rw [inv_cylinder_apply]

@[simp]
theorem snd_inv_cylinder_apply (p : Y.cylinder) : (inv (cylinder f e he) p).2 = p.2 := by
  rw [inv_cylinder_apply]

/-- The inverse of the cylinder of `f` is the cylinder of the inverse of `f`, realized by the
inverse of `e`. -/
theorem inv_cylinder :
    inv (cylinder f e he) = cylinder (inv f) e.symm (e_symm_inv_apply_val f e he) :=
  ConcreteCategory.hom_ext _ _ fun p => by rw [inv_cylinder_apply, cylinder_apply]

/-- The cylinder of the identity of a cell, realized by the identity of its vertices, is the
identity of its cylinder. -/
@[simp]
theorem cylinder_id (X : PLCell.{u}) :
    cylinder (𝟙 X) (Equiv.refl _) (fun x => by simp) = 𝟙 X.cylinder :=
  ConcreteCategory.hom_ext _ _ fun p => by rw [cylinder_apply]; simp

/-- The cylinder of a composite of isomorphisms of cells, realized by the composite of the
equivalences of vertices, is the composite of their cylinders. -/
theorem cylinder_comp (g : Y ⟶ Z) (e' : Y.triangulation.ι ≃ Z.triangulation.ι)
    (he' : ∀ y, (Z.triangulation.e.symm (g y)).val =
      Finsupp.mapDomain e' (Y.triangulation.e.symm y).val)
    (hfg : ∀ x, (Z.triangulation.e.symm ((f ≫ g) x)).val =
      Finsupp.mapDomain (e.trans e') (X.triangulation.e.symm x).val) :
    cylinder (f ≫ g) (e.trans e') hfg = cylinder f e he ≫ cylinder g e' he' :=
  ConcreteCategory.hom_ext _ _ fun p => by
    rw [cylinder_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, cylinder_apply,
      cylinder_apply]

end Cylinder

end Iso

/-! ### The cylinder of `faceFaceIso` -/

section FaceFace

variable (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)

/-- The inclusion `faceFaceVertexEmb` of the vertices of the face at `t` of the face of `X` at
`s` into those of the face of `X` at `t.val` is onto. -/
theorem faceFaceVertexEmb_surjective : Function.Surjective (X.faceFaceVertexEmb s t) := by
  rintro ⟨w, hw⟩
  have hv : {w} ∈ X.subcomplex t.val := PreAbstractSimplicialComplex.mem_vertices.mp hw
  obtain ⟨v, rfl⟩ : ∃ v : (X.face s).triangulation.ι, v.val = w :=
    ⟨⟨w, PreAbstractSimplicialComplex.mem_vertices.mpr (X.subcomplex_mono t.property hv)⟩, rfl⟩
  have hvt : v ∈ ((X.face s).subcomplex t).vertices := by
    rw [PreAbstractSimplicialComplex.mem_vertices, mem_face_subcomplex_iff, Finset.map_singleton,
      faceVertexEmb_apply]
    exact hv
  exact ⟨⟨v, hvt⟩, Subtype.ext (X.faceFaceVertexEmb_apply_coe s t _)⟩

/-- The bijection of the vertices of the face at `t` of the face of `X` at `s` with those of the
face of `X` at `t.val`: the inclusion `faceFaceVertexEmb`, which realizes `faceFaceIso`
(`face_e_symm_faceFaceIso_val`). -/
noncomputable def faceFaceVertexEquiv :
    ((X.face s).face t).triangulation.ι ≃ (X.face t.val).triangulation.ι :=
  Equiv.ofBijective _ ⟨(X.faceFaceVertexEmb s t).injective, X.faceFaceVertexEmb_surjective s t⟩

@[simp]
theorem coe_faceFaceVertexEquiv : ⇑(X.faceFaceVertexEquiv s t) = X.faceFaceVertexEmb s t :=
  (rfl)

/-- The isomorphism `faceFaceIso` is realized by the bijection of vertices
`faceFaceVertexEquiv`: the form of `face_e_symm_faceFaceIso_val` that `Iso.cylinder` takes. -/
theorem face_e_symm_faceFaceIso_val_eq_mapDomain_faceFaceVertexEquiv
    (x : (X.face s).face t) :
    ((X.face t.val).triangulation.e.symm (X.faceFaceIso s t x)).val =
      Finsupp.mapDomain (X.faceFaceVertexEquiv s t)
        (((X.face s).face t).triangulation.e.symm x).val := by
  rw [coe_faceFaceVertexEquiv]
  exact X.face_e_symm_faceFaceIso_val s t x

/-- The cylinder of the isomorphism `faceFaceIso` from the face at `t` of the face of `X` at `s`
to the face of `X` at `t.val`, realized by the bijection of vertices `faceFaceVertexEquiv`: it
sends `(x, t)` to `(x, t)`. -/
noncomputable def cylinderFaceFaceIso :
    ((X.face s).face t).cylinder ⟶ (X.face t.val).cylinder :=
  Iso.cylinder (X.faceFaceIso s t) (X.faceFaceVertexEquiv s t)
    (X.face_e_symm_faceFaceIso_val_eq_mapDomain_faceFaceVertexEquiv s t)

/-- `cylinderFaceFaceIso` is the cylinder of `faceFaceIso`. -/
theorem cylinderFaceFaceIso_def :
    X.cylinderFaceFaceIso s t =
      Iso.cylinder (X.faceFaceIso s t) (X.faceFaceVertexEquiv s t)
        (X.face_e_symm_faceFaceIso_val_eq_mapDomain_faceFaceVertexEquiv s t) :=
  (rfl)

@[simp]
theorem fst_cylinderFaceFaceIso_apply_coe (p : ((X.face s).face t).cylinder) :
    (X.cylinderFaceFaceIso s t p).1.val = p.1.val.val := by
  rw [cylinderFaceFaceIso_def, Iso.fst_cylinder_apply]
  exact X.faceFaceIso_apply_coe s t p.1

@[simp]
theorem snd_cylinderFaceFaceIso_apply (p : ((X.face s).face t).cylinder) :
    (X.cylinderFaceFaceIso s t p).2 = p.2 := by
  rw [cylinderFaceFaceIso_def, Iso.snd_cylinder_apply]

end FaceFace

end PLCell

end SymplecticGeometry

end
