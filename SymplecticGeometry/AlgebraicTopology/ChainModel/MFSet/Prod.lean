/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet

/-!
# The product of MF-sets

The product of MF-sets `SymplecticGeometry.MFSet.prod Y Z` has the pairs of indices as indices,
the product cells `(Y.cell i).prod (Z.cell j)` as cells, and the pairs of face indices as face
indices. The face of a product cell at a stratum `(s, t)` is identified with the product of the
faces by `PLCell.faceProdIso`, and then with the cell of its index by the product of the face
identifications of `Y` and `Z` (`PLCell.Iso.prod`); the two axioms follow from those of the
factors through the identities of `PLCell.faceProdIso` with `PLCell.faceTopIso`, with
`PLCell.faceFaceIso` and with products of isomorphisms. Morphisms `f : Y ⟶ Y'` and
`g : Z ⟶ Z'` have the product `SymplecticGeometry.MFSet.prodMap f g`, which acts by
`Prod.map` on indices and by products of isomorphisms on cells; it preserves identities and
composition. The symmetry `SymplecticGeometry.MFSet.prodComm Y Z : Y.prod Z ≅ Z.prod Y` acts by
`Prod.swap` on indices and by `PLCell.prodComm` on cells; its compatibility with the face
identifications comes from `PLCell.prodComm_face_comp_faceProdIso`, and its square, its inverse
and its naturality from the corresponding identities of `PLCell.prodComm`. The associator
`SymplecticGeometry.MFSet.prodAssoc Y Z W : (Y.prod Z).prod W ≅ Y.prod (Z.prod W)` acts by the
reassociation of triples (`Equiv.prodAssoc`) on indices and by `PLCell.prodAssoc` on cells, and
its inverse by the inverses of both; their compatibility with the face identifications comes from
`PLCell.prodAssoc_face_comp_faceProdIso` and `PLCell.inv_prodAssoc_face_comp_faceProdIso`. The
naturality of the associator, the pentagon identity and the two hexagon identities with the
symmetry are checked index by index with `MFSet.hom_ext`, from the corresponding identities of
`PLCell.prodAssoc` and `PLCell.prodComm`. This is the product of MF-sets of Pardon
[Pardon2016, §8.7.1], with its symmetry and its associator.

## Main definitions

* `SymplecticGeometry.MFSet.prod`: the product of MF-sets.
* `SymplecticGeometry.MFSet.prodMap`: the product of morphisms of MF-sets.
* `SymplecticGeometry.MFSet.prodComm`: the symmetry of the product of MF-sets.
* `SymplecticGeometry.MFSet.prodAssoc`: the associator of the product of MF-sets.

## Main results

* `SymplecticGeometry.MFSet.prod_faceIso`: the face identifications of the product.
* `SymplecticGeometry.MFSet.prodMap_id`, `SymplecticGeometry.MFSet.prodMap_comp`: the product
  of morphisms preserves identities and composition.
* `SymplecticGeometry.MFSet.prodComm_hom_comp_prodComm_hom`: the square of the symmetry is the
  identity.
* `SymplecticGeometry.MFSet.prodMap_comp_prodComm_hom`: naturality of the symmetry.
* `SymplecticGeometry.MFSet.prodMap_prodMap_comp_prodAssoc_hom`: naturality of the associator.
* `SymplecticGeometry.MFSet.prodAssoc_pentagon`: the pentagon identity.
* `SymplecticGeometry.MFSet.prodComm_hexagon_forward`,
  `SymplecticGeometry.MFSet.prodComm_hexagon_reverse`: the two hexagon identities.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

variable (Y Z : MFSet.{u})

/-! ### The product of MF-sets -/

/-- The face identification of the product of MF-sets: `PLCell.faceProdIso`, followed by the
product of the face identifications of the factors. -/
private def prodFaceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
      (Y.cell (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1)).prod
        (Z.cell (Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2)) :=
  PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
    (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2)

/-- The definition of `prodFaceIso`. -/
private theorem prodFaceIso_def (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    prodFaceIso Y Z p s = PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
      (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :=
  (rfl)

/-- `prodFaceIso` at a stratum written as a pair. -/
private theorem prodFaceIso_mk (p : Y.ι × Z.ι) (s : (Y.cell p.1).Idx) (t : (Z.cell p.2).Idx) :
    prodFaceIso Y Z p (s, t) = PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s t ≫
      (Y.faceIso p.1 s).prod (Z.faceIso p.2 t) :=
  (rfl)

/-- The first axiom of an MF-set for the product: at the greatest stratum, the face
identification is `PLCell.faceTopIso`, followed by the cast along the equality of indices. -/
private theorem prodFaceIso_top (p : Y.ι × Z.ι) :
    prodFaceIso Y Z p ⊤ = ((Y.cell p.1).prod (Z.cell p.2)).faceTopIso ≫
      eqToHom (congrArg₂ PLCell.prod (congrArg Y.cell (Y.faceIdx_top p.1).symm)
        (congrArg Z.cell (Z.faceIdx_top p.2).symm)) := by
  refine (prodFaceIso_mk Y Z p ⊤ ⊤).trans ?_
  rw [Y.faceIso_top, Z.faceIso_top, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom,
      PLCell.faceProdIso_comp_prod_faceTopIso_assoc]
  simp
  -- The faces of the product cell at `⊤` and at `(⊤, ⊤)` are equal by definition
  -- (`PLCell.prod_top`), but not syntactically, so the two sides differ only by that.
  rfl

/-- The face index of a face of a face of the product is the face index of the face. -/
private theorem prodFaceIdx_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    (Y.faceIdx (Y.faceIdx p.1 s.1) ((prodFaceIso Y Z p s).idxIso t).1,
        Z.faceIdx (Z.faceIdx p.2 s.2) ((prodFaceIso Y Z p s).idxIso t).2) =
      (Y.faceIdx p.1 (t.val : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
        Z.faceIdx p.2 (t.val : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2) := by
  rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply]
  exact Prod.ext
    ((congrArg (Y.faceIdx _) (PLCell.Iso.fst_prod_idxIso_apply _ _ _)).trans
      ((Y.faceIdx_faceIdx p.1 s.1 _).trans
        (congrArg (Y.faceIdx p.1) (PLCell.faceProdIso_idxIso_apply_fst_coe t))))
    ((congrArg (Z.faceIdx _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _)).trans
      ((Z.faceIdx_faceIdx p.2 s.2 _).trans
        (congrArg (Z.faceIdx p.2) (PLCell.faceProdIso_idxIso_apply_snd_coe t))))

/-- The face of the face identification of the product, through `PLCell.Iso.face_comp`. -/
private theorem face_prodFaceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    PLCell.Iso.face (prodFaceIso Y Z p s) t =
      PLCell.Iso.face (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2) t ≫
        PLCell.Iso.face ((Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2))
          ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t) ≫
        eqToHom (congrArg _ (by rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply])) :=
  PLCell.Iso.face_comp _ _ t

/-- The second axiom of an MF-set for the product, the strict transitivity of its face
identifications: it follows from that of `Y` and of `Z`, through the identities of
`PLCell.faceProdIso` with faces of faces and with faces of products of isomorphisms. -/
private theorem prodFaceIso_faceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    PLCell.Iso.face (prodFaceIso Y Z p s) t ≫
        prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2) ((prodFaceIso Y Z p s).idxIso t) ≫
        eqToHom (congrArg (fun q : Y.ι × Z.ι => (Y.cell q.1).prod (Z.cell q.2))
          (prodFaceIdx_faceIdx Y Z p s t)) =
      ((Y.cell p.1).prod (Z.cell p.2)).faceFaceIso s t ≫ prodFaceIso Y Z p t.val := by
  rw [face_prodFaceIso, Category.assoc, Category.assoc,
    ← eqToHom_naturality_assoc (prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2))
      (by rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply]),
    dcongr_arg (prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2))
      (Prod.ext (PLCell.Iso.fst_prod_idxIso_apply _ _ _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _) :
        _ = (((Y.faceIso p.1 s.1).idxIso
          ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1,
          (Z.faceIso p.2 s.2).idxIso
            ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2) :
          ((Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2))).Idx)),
    prodFaceIso_mk]
  simp only [Category.assoc]
  -- `erw`: the lemma is stated at a stratum `(a, b)`, and the face of the product of the face
  -- identifications is taken here at `w = (faceProdIso _ _ s.1 s.2).idxIso t`, which is
  -- `(w.1, w.2)` only up to eta for pairs.
  erw [PLCell.Iso.prod_face_comp_faceProdIso_assoc (Y.faceIso p.1 s.1) (Z.faceIso p.2 s.2)
    ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1
    ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2]
  rw [PLCell.Iso.prod_comp_assoc, Y.faceIso_comp_faceIso, Z.faceIso_comp_faceIso,
    PLCell.Iso.prod_comp, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom]
  simp only [Category.assoc]
  rw [PLCell.faceProdIso_face_comp_faceProdIso_assoc]
  rw [dcongr_arg (prodFaceIso Y Z p)
    (Prod.ext (PLCell.faceProdIso_idxIso_apply_fst_coe t).symm
      (PLCell.faceProdIso_idxIso_apply_snd_coe t).symm :
      t.val = (((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1.val,
        ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2.val)),
    prodFaceIso_mk]
  simp
  -- The two sides differ by the faces of the product cell at `s` and at `(s.1, s.2)`, equal by
  -- eta for pairs.
  rfl

/-- The **product of MF-sets** `Y` and `Z`: its indices are the pairs `(i, j)` of indices of `Y`
and of `Z`, the cell of `(i, j)` is the product cell `(Y.cell i).prod (Z.cell j)`, the face of
that cell at a stratum `(s, t)` has the index `(Y.faceIdx i s, Z.faceIdx j t)`, and it is
identified with the cell of that index by `PLCell.faceProdIso`, from the face of the product to
the product of the faces, followed by the product of the face identifications of `Y` and of
`Z`.

As for `SymplecticGeometry.MFSet.simplicial`, the body is exposed and `implicit_reducible`, so
that a pair of indices is accepted as an index of the product and its cell unfolds to the product
cell when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prod : MFSet.{u} where
  ι := Y.ι × Z.ι
  cell p := (Y.cell p.1).prod (Z.cell p.2)
  faceIdx p s := (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
    Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2)
  faceIso p s := (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
    (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :
      ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
        (Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2)))
  faceIdx_top p := Prod.ext (Y.faceIdx_top p.1) (Z.faceIdx_top p.2)
  faceIso_top := by exact prodFaceIso_top Y Z
  faceIdx_faceIdx := by exact prodFaceIdx_faceIdx Y Z
  faceIso_faceIso := by exact prodFaceIso_faceIso Y Z

/-- The indices of the product of MF-sets are the pairs of indices. -/
@[simp]
theorem prod_ι : (Y.prod Z).ι = (Y.ι × Z.ι) :=
  (rfl)

/-- The cell of `p` in the product of MF-sets is the product of the cells of `p.1` and `p.2`. -/
@[simp]
theorem prod_cell (p : Y.ι × Z.ι) : (Y.prod Z).cell p = (Y.cell p.1).prod (Z.cell p.2) :=
  (rfl)

/-- In the product of MF-sets, the face of the cell of `p` at the stratum `s` has the pair of the
face indices of `p.1` at `s.1` and of `p.2` at `s.2`. -/
@[simp]
theorem prod_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y.prod Z).faceIdx p s = (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
      Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2) :=
  (rfl)

/-- In the product of MF-sets, the face of the cell of `p` at the stratum `s` is identified with
the cell of its index by `PLCell.faceProdIso`, followed by the product of the face
identifications of `Y` at `s.1` and of `Z` at `s.2`. -/
@[simp]
theorem prod_faceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y.prod Z).faceIso p s =
      (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
        (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :
        ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
          (Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2))) :=
  (rfl)

/-! ### The product of morphisms -/

variable {Y Z} {Y' Z' Y'' Z'' : MFSet.{u}}

/-- The product of morphisms of MF-sets sends face indices to face indices. -/
private theorem prodMap_map_faceIdx (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι)
    (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    Prod.map f.map g.map ((Y.prod Z).faceIdx p s) =
      (Y'.prod Z').faceIdx (Prod.map f.map g.map p) (((f.iso p.1).prod (g.iso p.2)).idxIso s) :=
  Prod.ext ((f.map_faceIdx _ _).trans (congrArg _ (PLCell.Iso.fst_prod_idxIso_apply _ _ _).symm))
    ((g.map_faceIdx _ _).trans (congrArg _ (PLCell.Iso.snd_prod_idxIso_apply _ _ _).symm))

/-- The product of morphisms of MF-sets is compatible with the face identifications, by the
naturality of `PLCell.faceProdIso` (`PLCell.Iso.prod_face_comp_faceProdIso`). -/
private theorem prodMap_faceIso_comp_iso (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι)
    (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    prodFaceIso Y Z p s ≫ (f.iso (Y.faceIdx p.1 s.1)).prod (g.iso (Z.faceIdx p.2 s.2)) =
      PLCell.Iso.face ((f.iso p.1).prod (g.iso p.2)) s ≫
        prodFaceIso Y' Z' (Prod.map f.map g.map p) (((f.iso p.1).prod (g.iso p.2)).idxIso s) ≫
        eqToHom (congrArg (fun q : Y'.ι × Z'.ι => (Y'.cell q.1).prod (Z'.cell q.2))
          (prodMap_map_faceIdx f g p s).symm) := by
  obtain ⟨s₁, s₂⟩ := s
  rw [prodFaceIso_def, Category.assoc, ← PLCell.Iso.prod_comp, f.faceIso_comp_iso,
    g.faceIso_comp_iso, PLCell.Iso.prod_comp, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom]
  rw [← PLCell.Iso.prod_face_comp_faceProdIso_assoc]
  rw [dcongr_arg (prodFaceIso Y' Z' (Prod.map f.map g.map p))
    (Prod.ext (PLCell.Iso.fst_prod_idxIso_apply _ _ _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _) :
      _ = (((f.iso p.1).idxIso s₁, (g.iso p.2).idxIso s₂) :
        ((Y'.cell (f.map p.1)).prod (Z'.cell (g.map p.2))).Idx)), prodFaceIso_mk]
  simp only [Prod.map_fst, Prod.map_snd, Category.assoc]
  rw [eqToHom_trans]

/-- The **product of morphisms of MF-sets** `f : Y ⟶ Y'` and `g : Z ⟶ Z'`: the product
`Prod.map f.map g.map` of the maps of indices, with the products `(f.iso p.1).prod (g.iso p.2)`
of the isomorphisms of cells. -/
@[expose]
def prodMap (f : Y ⟶ Y') (g : Z ⟶ Z') : Y.prod Z ⟶ Y'.prod Z' where
  map := Prod.map f.map g.map
  iso p := (f.iso p.1).prod (g.iso p.2)
  map_faceIdx := by exact prodMap_map_faceIdx f g
  faceIso_comp_iso := by exact prodMap_faceIso_comp_iso f g

/-- The product of morphisms of MF-sets acts on indices by `f.map` and `g.map`. -/
@[simp]
theorem prodMap_map (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (prodMap f g).map p = (f.map p.1, g.map p.2) :=
  (rfl)

/-- The isomorphism of cells of the product of morphisms of MF-sets at `p` is the product of
those of `f` at `p.1` and of `g` at `p.2`. -/
@[simp]
theorem prodMap_iso (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (prodMap f g).iso p = (f.iso p.1).prod (g.iso p.2) :=
  (rfl)

/-- The product of the identities of two MF-sets is the identity of their product. -/
@[simp]
theorem prodMap_id (Y Z : MFSet.{u}) : prodMap (𝟙 Y) (𝟙 Z) = 𝟙 (Y.prod Z) :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    rw [prodMap_iso _ _ p, id_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity: the cells of `(𝟙 Y).map p.1` and of `p.1`
    -- agree by definition, and so do those of `p` in `Y.prod Z` and of the pair.
    erw [PLCell.Iso.prod_id]
    exact Category.comp_id _

/-- The product of morphisms of MF-sets preserves composition. -/
@[simp]
theorem prodMap_comp (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (g : Z ⟶ Z') (g' : Z' ⟶ Z'') :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    rw [prodMap_iso _ _ p, comp_iso, comp_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the maps of indices of
    -- `prodMap (f ≫ f') (g ≫ g')` and of the composite agree by definition.
    erw [PLCell.Iso.prod_comp]
    exact Category.comp_id _

/-! ### The symmetry of the product -/

variable (Y Z) in
/-- The symmetry of the product of MF-sets sends face indices to face indices. -/
private theorem prodComm_map_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    Prod.swap ((Y.prod Z).faceIdx p s) =
      (Z.prod Y).faceIdx p.swap ((PLCell.prodComm (Y.cell p.1) (Z.cell p.2)).idxIso s) :=
  Prod.ext (congrArg (Z.faceIdx p.2) (PLCell.fst_prodComm_idxIso_apply _ _ s).symm)
    (congrArg (Y.faceIdx p.1) (PLCell.snd_prodComm_idxIso_apply _ _ s).symm)

variable (Y Z) in
/-- The symmetry of the product of MF-sets is compatible with the face identifications, by the
identity of the faces of `PLCell.prodComm` with `PLCell.faceProdIso`
(`PLCell.prodComm_face_comp_faceProdIso`) and the naturality of `PLCell.prodComm`. -/
private theorem prodComm_faceIso_comp_iso (p : Y.ι × Z.ι)
    (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    prodFaceIso Y Z p s ≫
        PLCell.prodComm (Y.cell (Y.faceIdx p.1 s.1)) (Z.cell (Z.faceIdx p.2 s.2)) =
      PLCell.Iso.face (PLCell.prodComm (Y.cell p.1) (Z.cell p.2)) s ≫
        prodFaceIso Z Y p.swap ((PLCell.prodComm (Y.cell p.1) (Z.cell p.2)).idxIso s) ≫
        eqToHom (congrArg (fun q : Z.ι × Y.ι => (Z.cell q.1).prod (Y.cell q.2))
          (prodComm_map_faceIdx Y Z p s).symm) := by
  obtain ⟨s₁, s₂⟩ := s
  rw [prodFaceIso_def, Category.assoc, PLCell.prod_comp_prodComm,
    ← PLCell.prodComm_face_comp_faceProdIso_assoc]
  rw [dcongr_arg (prodFaceIso Z Y p.swap)
    (PLCell.prodComm_idxIso_apply_mk s₁ s₂ :
      _ = ((s₂, s₁) : ((Z.cell p.2).prod (Y.cell p.1)).Idx)), prodFaceIso_mk]
  simp

variable (Y Z) in
/-- The **symmetry of the product of MF-sets**, `Y.prod Z ≅ Z.prod Y`: its morphism acts by
`Prod.swap` on indices and by the symmetries `PLCell.prodComm` of the product cells, and its
inverse is the symmetry in the other order.

As for `SymplecticGeometry.MFSet.prod`, the body is exposed and `implicit_reducible`, so that the
isomorphism of cells at an index unfolds to `PLCell.prodComm` when implicit arguments are unified,
and `simp` can rewrite with `prodComm_hom_iso` and `prodComm_inv_iso` in other files. -/
@[expose, implicit_reducible]
def prodComm : Y.prod Z ≅ Z.prod Y where
  hom :=
    { map := Prod.swap
      iso p := PLCell.prodComm (Y.cell p.1) (Z.cell p.2)
      map_faceIdx := by exact prodComm_map_faceIdx Y Z
      faceIso_comp_iso := by exact prodComm_faceIso_comp_iso Y Z }
  inv :=
    { map := Prod.swap
      iso q := PLCell.prodComm (Z.cell q.1) (Y.cell q.2)
      map_faceIdx := by exact prodComm_map_faceIdx Z Y
      faceIso_comp_iso := by exact prodComm_faceIso_comp_iso Z Y }
  hom_inv_id := hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the cells of
    -- `p.swap.swap` and of `p` agree by definition.
    rw [comp_iso]
    erw [PLCell.prodComm_comp_prodComm]
    exact Category.comp_id _
  inv_hom_id := hom_ext (fun _ => rfl) fun (q : Z.ι × Y.ι) => by
    rw [comp_iso]
    erw [PLCell.prodComm_comp_prodComm]
    exact Category.comp_id _

variable (Y Z) in
/-- The symmetry of the product of MF-sets acts on indices by `Prod.swap`. -/
@[simp]
theorem prodComm_hom_map (p : Y.ι × Z.ι) : (prodComm Y Z).hom.map p = p.swap :=
  (rfl)

variable (Y Z) in
/-- The isomorphism of cells of the symmetry of the product of MF-sets at `p` is the symmetry
`PLCell.prodComm` of the cells of `p.1` and `p.2`. -/
@[simp]
theorem prodComm_hom_iso (p : Y.ι × Z.ι) :
    (prodComm Y Z).hom.iso p = PLCell.prodComm (Y.cell p.1) (Z.cell p.2) :=
  (rfl)

variable (Y Z) in
/-- The inverse of the symmetry of the product of MF-sets is the symmetry in the other order. -/
@[simp]
theorem prodComm_inv : (prodComm Y Z).inv = (prodComm Z Y).hom :=
  (rfl)

variable (Y Z) in
/-- The inverse of the symmetry of the product of MF-sets acts on indices by `Prod.swap`. It is not
`@[simp]`, since `simp` proves it by `prodComm_inv` and `prodComm_hom_map`. -/
theorem prodComm_inv_map (q : Z.ι × Y.ι) : (prodComm Y Z).inv.map q = q.swap :=
  (rfl)

variable (Y Z) in
/-- The isomorphism of cells of the inverse of the symmetry of the product of MF-sets at `q` is
the symmetry `PLCell.prodComm` of the cells of `q.1` and `q.2`. -/
@[simp]
theorem prodComm_inv_iso (q : Z.ι × Y.ι) :
    (prodComm Y Z).inv.iso q = PLCell.prodComm (Z.cell q.1) (Y.cell q.2) :=
  (rfl)

variable (Y Z) in
/-- The symmetry of the product of MF-sets is its own inverse: its square is the identity. -/
@[reassoc (attr := simp)]
theorem prodComm_hom_comp_prodComm_hom :
    (prodComm Y Z).hom ≫ (prodComm Z Y).hom = 𝟙 (Y.prod Z) := by
  rw [← prodComm_inv Y Z, Iso.hom_inv_id]

variable (Y Z) in
/-- The symmetry of the product of MF-sets in one order is the inverse of that in the other. -/
@[simp]
theorem prodComm_symm : (prodComm Y Z).symm = prodComm Z Y :=
  Iso.ext (rfl)

/-- **Naturality of the symmetry** of the product of MF-sets: for `f : Y ⟶ Y'` and
`g : Z ⟶ Z'`, `(f × g) ≫ β = β ≫ (g × f)`. -/
@[reassoc]
theorem prodMap_comp_prodComm_hom (f : Y ⟶ Y') (g : Z ⟶ Z') :
    prodMap f g ≫ (prodComm Y' Z').hom = (prodComm Y Z).hom ≫ prodMap g f :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    rw [comp_iso, comp_iso, prodMap_iso _ _ p, prodComm_hom_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the cells of the indices
    -- of the two sides agree by definition.
    erw [PLCell.prod_comp_prodComm]
    exact Category.comp_id _


/-! ### The associator of the product -/

variable (Y Z) (W : MFSet.{u})

/-- The associator of the product of MF-sets sends face indices to face indices. -/
private theorem prodAssoc_map_faceIdx (p : (Y.ι × Z.ι) × W.ι)
    (s : (((Y.cell p.1.1).prod (Z.cell p.1.2)).prod (W.cell p.2)).Idx) :
    ((((Y.prod Z).prod W).faceIdx p s).1.1,
        ((((Y.prod Z).prod W).faceIdx p s).1.2, (((Y.prod Z).prod W).faceIdx p s).2)) =
      (Y.prod (Z.prod W)).faceIdx (p.1.1, (p.1.2, p.2))
        ((PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2)).idxIso s) :=
  Prod.ext (congrArg (Y.faceIdx p.1.1) (PLCell.fst_prodAssoc_idxIso_apply _ _ _ s).symm)
    (Prod.ext
      (congrArg (Z.faceIdx p.1.2)
        (congrArg Prod.fst (PLCell.snd_prodAssoc_idxIso_apply _ _ _ s)).symm)
      (congrArg (W.faceIdx p.2)
        (congrArg Prod.snd (PLCell.snd_prodAssoc_idxIso_apply _ _ _ s)).symm))

/-- The associator of the product of MF-sets is compatible with the face identifications, by the
identity of the faces of `PLCell.prodAssoc` with `PLCell.faceProdIso`
(`PLCell.prodAssoc_face_comp_faceProdIso`) and the naturality of `PLCell.prodAssoc`. -/
private theorem prodAssoc_faceIso_comp_iso (p : (Y.ι × Z.ι) × W.ι)
    (s : (((Y.cell p.1.1).prod (Z.cell p.1.2)).prod (W.cell p.2)).Idx) :
    ((Y.prod Z).prod W).faceIso p s ≫
        PLCell.prodAssoc (Y.cell (Y.faceIdx p.1.1 s.1.1)) (Z.cell (Z.faceIdx p.1.2 s.1.2))
          (W.cell (W.faceIdx p.2 s.2)) =
      PLCell.Iso.face (PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2)) s ≫
        (Y.prod (Z.prod W)).faceIso (p.1.1, (p.1.2, p.2))
          ((PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2)).idxIso s) ≫
        eqToHom (congrArg (Y.prod (Z.prod W)).cell (prodAssoc_map_faceIdx Y Z W p s).symm) := by
  obtain ⟨⟨s₁, s₂⟩, s₃⟩ := s
  rw [dcongr_arg ((Y.prod (Z.prod W)).faceIso (p.1.1, (p.1.2, p.2)))
    (PLCell.prodAssoc_idxIso_apply_mk s₁ s₂ s₃ :
      _ = ((s₁, ((s₂, s₃) : ((Z.cell p.1.2).prod (W.cell p.2)).Idx)) :
        ((Y.cell p.1.1).prod ((Z.cell p.1.2).prod (W.cell p.2))).Idx))]
  simp only [prod_faceIso, Category.assoc]
  rw [← Category.id_comp (W.faceIso p.2 s₃), ← Category.id_comp (Y.faceIso p.1.1 s₁)]
  simp only [PLCell.Iso.prod_comp, Category.assoc]
  simp only [Category.id_comp]
  erw [PLCell.prod_prod_comp_prodAssoc,
    ← PLCell.prodAssoc_face_comp_faceProdIso_assoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2)
      s₁ s₂ s₃]
  simp
  -- The two sides differ only by the cell of `(p.1.2, p.2)` in `Z.prod W`, which is the product of
  -- the cells by definition (`prod_cell`), but not syntactically.
  rfl

/-- The inverse of the associator of the product of MF-sets sends face indices to face indices. -/
private theorem prodAssoc_symm_map_faceIdx (q : Y.ι × (Z.ι × W.ι))
    (s : ((Y.cell q.1).prod ((Z.cell q.2.1).prod (W.cell q.2.2))).Idx) :
    ((((Y.prod (Z.prod W)).faceIdx q s).1, ((Y.prod (Z.prod W)).faceIdx q s).2.1),
        ((Y.prod (Z.prod W)).faceIdx q s).2.2) =
      ((Y.prod Z).prod W).faceIdx ((q.1, q.2.1), q.2.2)
        ((inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2))).idxIso s) := by
  rw [PLCell.inv_idxIso]
  exact Prod.ext
    (Prod.ext
      (congrArg (Y.faceIdx q.1)
        (congrArg Prod.fst (PLCell.fst_prodAssoc_idxIso_symm_apply _ _ _ s)).symm)
      (congrArg (Z.faceIdx q.2.1)
        (congrArg Prod.snd (PLCell.fst_prodAssoc_idxIso_symm_apply _ _ _ s)).symm))
    (congrArg (W.faceIdx q.2.2) (PLCell.snd_prodAssoc_idxIso_symm_apply _ _ _ s).symm)

/-- The inverse of the associator of the product of MF-sets is compatible with the face
identifications, by `PLCell.inv_prodAssoc_face_comp_faceProdIso` and the naturality of the
inverse of `PLCell.prodAssoc`. -/
private theorem prodAssoc_symm_faceIso_comp_iso (q : Y.ι × (Z.ι × W.ι))
    (s : ((Y.cell q.1).prod ((Z.cell q.2.1).prod (W.cell q.2.2))).Idx) :
    (Y.prod (Z.prod W)).faceIso q s ≫
        inv (PLCell.prodAssoc (Y.cell (Y.faceIdx q.1 s.1)) (Z.cell (Z.faceIdx q.2.1 s.2.1))
          (W.cell (W.faceIdx q.2.2 s.2.2))) =
      PLCell.Iso.face (inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2))) s ≫
        ((Y.prod Z).prod W).faceIso ((q.1, q.2.1), q.2.2)
          ((inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2))).idxIso s) ≫
        eqToHom (congrArg ((Y.prod Z).prod W).cell
          (prodAssoc_symm_map_faceIdx Y Z W q s).symm) := by
  obtain ⟨s₁, ⟨s₂, s₃⟩⟩ := s
  rw [dcongr_arg (((Y.prod Z).prod W).faceIso ((q.1, q.2.1), q.2.2))
    ((DFunLike.congr_fun (PLCell.inv_idxIso _) _).trans
        (PLCell.prodAssoc_idxIso_symm_apply_mk s₁ s₂ s₃) :
      _ = ((((s₁, s₂) : ((Y.cell q.1).prod (Z.cell q.2.1)).Idx), s₃) :
        (((Y.cell q.1).prod (Z.cell q.2.1)).prod (W.cell q.2.2)).Idx))]
  simp only [prod_faceIso, Category.assoc]
  rw [← Category.id_comp (W.faceIso q.2.2 s₃), ← Category.id_comp (Y.faceIso q.1 s₁)]
  simp only [PLCell.Iso.prod_comp, Category.assoc]
  simp only [Category.id_comp]
  erw [PLCell.prod_prod_comp_inv_prodAssoc,
    ← PLCell.inv_prodAssoc_face_comp_faceProdIso_assoc (Y.cell q.1) (Z.cell q.2.1)
      (W.cell q.2.2) s₁ s₂ s₃]
  simp
  -- The two sides differ only by the cell of `(q.1, q.2.1)` in `Y.prod Z`, which is the product of
  -- the cells by definition (`prod_cell`), but not syntactically.
  rfl

/-- The **associator of the product of MF-sets**, `(Y.prod Z).prod W ≅ Y.prod (Z.prod W)`: its
morphism acts by `Equiv.prodAssoc` on indices and by the associators `PLCell.prodAssoc` of the
product cells, and its inverse acts by the inverse of `Equiv.prodAssoc` and by the inverses of
the associators of cells.

As for `SymplecticGeometry.MFSet.prodComm`, the body is exposed and `implicit_reducible`, so that
the isomorphisms of cells at an index unfold to `PLCell.prodAssoc` and its inverse when implicit
arguments are unified. -/
@[expose, implicit_reducible]
def prodAssoc : (Y.prod Z).prod W ≅ Y.prod (Z.prod W) where
  hom :=
    { map p := (p.1.1, (p.1.2, p.2))
      iso p := PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2)
      map_faceIdx := by exact prodAssoc_map_faceIdx Y Z W
      faceIso_comp_iso := by exact prodAssoc_faceIso_comp_iso Y Z W }
  inv :=
    { map q := ((q.1, q.2.1), q.2.2)
      iso q := inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2))
      map_faceIdx := by exact prodAssoc_symm_map_faceIdx Y Z W
      faceIso_comp_iso := by exact prodAssoc_symm_faceIso_comp_iso Y Z W }
  hom_inv_id := hom_ext (fun _ => rfl) fun (p : (Y.ι × Z.ι) × W.ι) => by
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the index reached from `p`
    -- and back is `((p.1.1, p.1.2), p.2)`, whose cell agrees with that of `p` by definition.
    rw [comp_iso]
    erw [IsIso.hom_inv_id (PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2))]
    exact Category.comp_id _
  inv_hom_id := hom_ext (fun _ => rfl) fun (q : Y.ι × (Z.ι × W.ι)) => by
    rw [comp_iso]
    erw [IsIso.inv_hom_id (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2))]
    exact Category.comp_id _

/-- The associator of the product of MF-sets acts on indices by `Equiv.prodAssoc`. -/
@[simp]
theorem prodAssoc_hom_map (p : (Y.ι × Z.ι) × W.ι) :
    (prodAssoc Y Z W).hom.map p = (p.1.1, (p.1.2, p.2)) :=
  (rfl)

/-- The isomorphism of cells of the associator of the product of MF-sets at `p` is the
associator `PLCell.prodAssoc` of the cells of `p.1.1`, `p.1.2` and `p.2`. -/
@[simp]
theorem prodAssoc_hom_iso (p : (Y.ι × Z.ι) × W.ι) :
    (prodAssoc Y Z W).hom.iso p = PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2) :=
  (rfl)

/-- The inverse of the associator of the product of MF-sets acts on indices by the inverse of
`Equiv.prodAssoc`. -/
@[simp]
theorem prodAssoc_inv_map (q : Y.ι × (Z.ι × W.ι)) :
    (prodAssoc Y Z W).inv.map q = ((q.1, q.2.1), q.2.2) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the associator of the product of MF-sets at `q` is
the inverse of the associator `PLCell.prodAssoc` of the cells of `q.1`, `q.2.1` and `q.2.2`. -/
@[simp]
theorem prodAssoc_inv_iso (q : Y.ι × (Z.ι × W.ι)) :
    (prodAssoc Y Z W).inv.iso q =
      inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2)) :=
  (rfl)

variable {Y Z W} {W' : MFSet.{u}}

/-- **Naturality of the associator** of the product of MF-sets: for `f : Y ⟶ Y'`, `g : Z ⟶ Z'`
and `h : W ⟶ W'`, `((f × g) × h) ≫ α = α ≫ (f × (g × h))`. -/
@[reassoc]
theorem prodMap_prodMap_comp_prodAssoc_hom (f : Y ⟶ Y') (g : Z ⟶ Z') (h : W ⟶ W') :
    prodMap (prodMap f g) h ≫ (prodAssoc Y' Z' W').hom =
      (prodAssoc Y Z W).hom ≫ prodMap f (prodMap g h) :=
  hom_ext (fun _ => rfl) fun (p : (Y.ι × Z.ι) × W.ι) => by
    simp only [comp_iso, prodMap_iso, prodAssoc_hom_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the cells of the indices
    -- of the two sides agree by definition.
    erw [PLCell.prod_prod_comp_prodAssoc]
    exact Category.comp_id _

variable (Y Z W) (V : MFSet.{u})

/-- **The pentagon identity** for the associator of the product of MF-sets: the two ways of
reassociating `((Y × Z) × W) × V` to `Y × (Z × (W × V))` agree. -/
@[reassoc]
theorem prodAssoc_pentagon :
    prodMap (prodAssoc Y Z W).hom (𝟙 V) ≫ (prodAssoc Y (Z.prod W) V).hom ≫
        prodMap (𝟙 Y) (prodAssoc Z W V).hom =
      (prodAssoc (Y.prod Z) W V).hom ≫ (prodAssoc Y Z (W.prod V)).hom :=
  hom_ext (fun _ => rfl) fun (p : ((Y.ι × Z.ι) × W.ι) × V.ι) => by
    simp only [comp_iso, prodMap_iso, prodAssoc_hom_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`.
    erw [PLCell.prodAssoc_pentagon]
    exact Category.comp_id _

/-- **The first hexagon identity** for the symmetry and the associator of the product of MF-sets,
as `CategoryTheory.BraidedCategory.hexagon_forward` with `MFSet.prodMap` in place of the
whiskerings: from `(Y × Z) × W` to `Z × (W × Y)`. -/
@[reassoc]
theorem prodComm_hexagon_forward :
    (prodAssoc Y Z W).hom ≫ (prodComm Y (Z.prod W)).hom ≫ (prodAssoc Z W Y).hom =
      prodMap (prodComm Y Z).hom (𝟙 W) ≫ (prodAssoc Z Y W).hom ≫
        prodMap (𝟙 Z) (prodComm Y W).hom :=
  hom_ext (fun _ => rfl) fun (p : (Y.ι × Z.ι) × W.ι) => by
    simp only [comp_iso, prodMap_iso, prodAssoc_hom_iso, prodComm_hom_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`.
    erw [PLCell.prodComm_hexagon_forward]
    exact Category.comp_id _

/-- **The second hexagon identity** for the symmetry and the associator of the product of
MF-sets, as `CategoryTheory.BraidedCategory.hexagon_reverse` with `MFSet.prodMap` in place of the
whiskerings: from `Y × (Z × W)` to `(W × Y) × Z`. -/
@[reassoc]
theorem prodComm_hexagon_reverse :
    (prodAssoc Y Z W).inv ≫ (prodComm (Y.prod Z) W).hom ≫ (prodAssoc W Y Z).inv =
      prodMap (𝟙 Y) (prodComm Z W).hom ≫ (prodAssoc Y W Z).inv ≫
        prodMap (prodComm Y W).hom (𝟙 Z) :=
  hom_ext (fun _ => rfl) fun (q : Y.ι × (Z.ι × W.ι)) => by
    simp only [comp_iso, prodMap_iso, prodAssoc_inv_iso, prodComm_hom_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`.
    erw [PLCell.prodComm_hexagon_reverse]
    exact Category.comp_id _

end MFSet

end SymplecticGeometry

end
