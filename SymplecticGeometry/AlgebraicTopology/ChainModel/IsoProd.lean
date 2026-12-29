/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Prod

/-!
# Products of isomorphisms of cells

Given morphisms `f : X ⟶ X'` and `g : Y ⟶ Y'` of the groupoid of cells, that is, isomorphisms of
cells (`SymplecticGeometry.PLCell.Iso`), their product `SymplecticGeometry.PLCell.Iso.prod f g`
is the morphism from the product cell `X.prod Y` to `X'.prod Y'`. Its piecewise-linear
homeomorphism is the product of those of `f` and `g`
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.prod`), and its map of the indices of
the strata is `OrderIso.prodCongr`, so it sends the stratum of `(s, t)` to that of
`(f s, g t)`. The product is compatible with identities, inverses and composition, and the
simp lemmas give the image of a point as a pair and the coordinates of the image of an index.

The isomorphisms `SymplecticGeometry.PLCell.faceProdIso` between faces of products and products
of faces are compatible with the identifications of faces of cells, with products of
isomorphisms, and with the symmetry and the associator. Each identity is stated in the groupoid
of cells (`SymplecticGeometry.PLCell.instGroupoid`), with the isomorphisms `eqToHom` between faces
at strata that agree only propositionally, and proved by
`CategoryTheory.ConcreteCategory.hom_ext` from the maps of points. These are the
identities that the product of MF-sets needs [Pardon2016, §8.7.1].

The symmetry `SymplecticGeometry.PLCell.prodComm` and the associator
`SymplecticGeometry.PLCell.prodAssoc` are natural in isomorphisms of cells and satisfy the
identities of a symmetric monoidal category: the symmetry squares to the identity, and the
pentagon and both hexagons hold. They too are proved from the maps of points, which
`SymplecticGeometry.PLCell.Iso.hom_prod_apply` gives for products of morphisms. With the unit
identities of `Cell/Prod/Unit.lean`, these are what the symmetric monoidal structure of MF-sets
needs [Pardon2016, §8.7.1].

## Main definitions

* `SymplecticGeometry.PLCell.Iso.prod`: the product of two isomorphisms of cells.
* `SymplecticGeometry.PLCell.prodRightComm`: the interchange of the last two factors of a product
  of three cells.
* `SymplecticGeometry.PLCell.prodProdProdComm`: the interchange of the middle factors of a
  product of four cells.

## Main results

* `SymplecticGeometry.PLCell.Iso.prod_id`, `SymplecticGeometry.PLCell.Iso.prod_comp`,
  `SymplecticGeometry.PLCell.Iso.prod_eqToHom`: the product of isomorphisms of cells, in the
  groupoid of cells, preserves identities, composition and the isomorphisms `eqToHom`.
* `SymplecticGeometry.PLCell.faceProdIso_comp_prod_faceTopIso`: `faceProdIso` at the greatest
  strata, read through the isomorphisms `faceTopIso`.
* `SymplecticGeometry.PLCell.faceProdIso_face_comp_faceProdIso`: faces of `faceProdIso`, read
  through the isomorphisms `faceFaceIso`.
* `SymplecticGeometry.PLCell.Iso.prod_face_comp_faceProdIso`: naturality of `faceProdIso` in
  isomorphisms of cells.
* `SymplecticGeometry.PLCell.prodComm_face_comp_faceProdIso`,
  `SymplecticGeometry.PLCell.prodAssoc_face_comp_faceProdIso`,
  `SymplecticGeometry.PLCell.inv_prodAssoc_face_comp_faceProdIso`,
  `SymplecticGeometry.PLCell.prodRightComm_face_comp_faceProdIso`,
  `SymplecticGeometry.PLCell.prodProdProdComm_face_comp_faceProdIso`: faces of the symmetry, of
  the associator, of its inverse and of the two interchanges, read through `faceProdIso`, are the
  symmetry, the associator, its inverse and the interchanges on the faces.
* `SymplecticGeometry.PLCell.prod_prod_comp_prodAssoc`,
  `SymplecticGeometry.PLCell.prod_prod_comp_inv_prodAssoc`,
  `SymplecticGeometry.PLCell.prod_comp_prodComm`,
  `SymplecticGeometry.PLCell.prod_prod_comp_prodRightComm`: naturality of the associator, of its
  inverse, of the symmetry and of the interchange in isomorphisms of cells.
* `SymplecticGeometry.PLCell.prodComm_comp_prodComm`: the symmetry is its own inverse.
* `SymplecticGeometry.PLCell.prodAssoc_pentagon`,
  `SymplecticGeometry.PLCell.prodComm_hexagon_forward`,
  `SymplecticGeometry.PLCell.prodComm_hexagon_reverse`: the pentagon identity and the two hexagon
  identities, as in `CategoryTheory.MonoidalCategory.pentagon` and
  `CategoryTheory.BraidedCategory.hexagon_forward` and `hexagon_reverse`, with `Iso.prod` in place
  of the tensor product of morphisms and of the whiskerings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

namespace SymplecticGeometry

universe u

namespace PLCell

open CategoryTheory

namespace Iso

variable {X X' X'' Y Y' Y'' : PLCell.{u}}

/-- The product of isomorphisms of cells `f : X ⟶ X'` and `g : Y ⟶ Y'`, an isomorphism from
`X.prod Y` to `X'.prod Y'`: the product of the piecewise-linear homeomorphisms
(`OrderedTriangulation.PLHomeomorph.prod`) and of the order isomorphisms of the indices
(`OrderIso.prodCongr`). -/
protected def prod (f : X ⟶ X') (g : Y ⟶ Y') : X.prod Y ⟶ X'.prod Y' where
  toPLHomeomorph := f.toPLHomeomorph.prod g.toPLHomeomorph
  idxIso := f.idxIso.prodCongr g.idxIso
  stratum_apply' p :=
    (congrArg (X'.prod Y').stratum
      (congrFun (OrderedTriangulation.PLHomeomorph.coe_prod f.toPLHomeomorph g.toPLHomeomorph)
        p)).trans
      (Prod.ext (f.stratum_apply' p.1) (g.stratum_apply' p.2))

@[simp]
theorem prod_toPLHomeomorph (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.prod g).toPLHomeomorph = f.toPLHomeomorph.prod g.toPLHomeomorph :=
  (rfl)

-- `prod_idxIso` is not `@[simp]`: after it, Mathlib's simp lemmas on `OrderIso.prodCongr` do not
-- apply at `(X.prod Y).Idx`, as for `prodComm_idxIso` in `Cell/Prod/Basic.lean`. `coe_prod` is not
-- `@[simp]` either: `simp` rewrites the inner `f.prod g p` first, and the outer map is then left
-- facing `Prod.map f g p`, so `IsIso.hom_inv_id_apply` no longer applies. The `@[simp]` lemma
-- `hom_prod_apply` gives the image of a point instead, and `inv_prod`, `prod_comp` and `prod_id`
-- bring inverses, composites and identities of products to products of inverses, of composites and
-- of identities. With `hom_prod_apply`, `simp` proves `prod_apply_mk`, `fst_prod_apply`,
-- `snd_prod_apply`, and the round trips `prod_inv_apply_prod_apply` and
-- `prod_apply_prod_inv_apply` through a product and the product of the inverses, so these are not
-- `@[simp]`; they stay for use by name. The `∘` forms of the round trips are `@[simp]`.

theorem prod_idxIso (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.prod g).idxIso = f.idxIso.prodCongr g.idxIso :=
  (rfl)

theorem coe_prod (f : X ⟶ X') (g : Y ⟶ Y') : ⇑(f.prod g) = Prod.map f g := by
  rw [← coe_toPLHomeomorph, prod_toPLHomeomorph, OrderedTriangulation.PLHomeomorph.coe_prod,
    coe_toPLHomeomorph, coe_toPLHomeomorph]

/-- The product of isomorphisms of cells at a pair: `f.prod g (x, y) = (f x, g y)`, the analogue of
`Equiv.prodCongr_apply`. -/
theorem prod_apply_mk (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    f.prod g (x, y) = (f x, g y) := by
  rw [coe_prod]
  exact Prod.map_apply f g x y

theorem fst_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) : (f.prod g p).1 = f p.1 := by
  rw [coe_prod]
  exact Prod.map_fst f g p

theorem snd_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) : (f.prod g p).2 = g p.2 := by
  rw [coe_prod]
  exact Prod.map_snd f g p

/-- The product of isomorphisms of cells `f : X ⟶ X'` and `g : Y ⟶ Y'` sends `p` to
`(f p.1, g p.2)`, the analogue of `ContinuousAffineEquiv.prodCongr_apply`. -/
@[simp]
theorem hom_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) :
    f.prod g p = (f p.1, g p.2) :=
  Prod.ext (fst_prod_apply f g p) (snd_prod_apply f g p)

@[simp]
theorem fst_prod_idxIso_apply (f : X ⟶ X') (g : Y ⟶ Y') (s : (X.prod Y).Idx) :
    ((f.prod g).idxIso s : X'.Idx × Y'.Idx).1 = f.idxIso (s : X.Idx × Y.Idx).1 := by
  rw [prod_idxIso]
  exact congrArg Prod.fst (OrderIso.prodCongr_apply f.idxIso g.idxIso s)

@[simp]
theorem snd_prod_idxIso_apply (f : X ⟶ X') (g : Y ⟶ Y') (s : (X.prod Y).Idx) :
    ((f.prod g).idxIso s : X'.Idx × Y'.Idx).2 = g.idxIso (s : X.Idx × Y.Idx).2 := by
  rw [prod_idxIso]
  exact congrArg Prod.snd (OrderIso.prodCongr_apply f.idxIso g.idxIso s)

/-- The product of isomorphisms of cells `f.prod g` sends the index `(s, t)` to
`(f.idxIso s, g.idxIso t)`. -/
@[simp]
theorem prod_idxIso_apply_mk (f : X ⟶ X') (g : Y ⟶ Y') (s : X.Idx) (t : Y.Idx) :
    (f.prod g).idxIso ((s, t) : (X.prod Y).Idx) = ((f.idxIso s, g.idxIso t) : (X'.prod Y').Idx) :=
  Prod.ext (fst_prod_idxIso_apply f g _) (snd_prod_idxIso_apply f g _)

/-- The inverse of a product of isomorphisms of cells is the product of the inverses. -/
@[simp]
theorem inv_prod (f : X ⟶ X') (g : Y ⟶ Y') :
    inv (f.prod g) = Iso.prod (inv f) (inv g) := by
  apply toPLHomeomorph_injective
  rw [inv_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.prod_symm, inv_toPLHomeomorph, inv_toPLHomeomorph]

/-- The product of the inverses `Iso.prod (inv f) (inv g)` maps the image of `p` under
`Iso.prod f g` back to `p`. -/
theorem prod_inv_apply_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) :
    Iso.prod (inv f) (inv g) (Iso.prod f g p) = p := by
  simp only [hom_prod_apply, IsIso.hom_inv_id_apply, Prod.mk.eta]

/-- The product `Iso.prod f g` maps the image of `q` under the product of the inverses
`Iso.prod (inv f) (inv g)` back to `q`. -/
theorem prod_apply_prod_inv_apply (f : X ⟶ X') (g : Y ⟶ Y') (q : X'.prod Y') :
    Iso.prod f g (Iso.prod (inv f) (inv g) q) = q := by
  simp only [hom_prod_apply, IsIso.inv_hom_id_apply, Prod.mk.eta]

/-- The product of the inverses `Iso.prod (inv f) (inv g)` after `Iso.prod f g` is the identity
map of points. -/
@[simp]
theorem coe_prod_inv_comp_coe_prod (f : X ⟶ X') (g : Y ⟶ Y') :
    ⇑(Iso.prod (inv f) (inv g)) ∘ ⇑(Iso.prod f g) = id :=
  funext (prod_inv_apply_prod_apply f g)

/-- The product `Iso.prod f g` after the product of the inverses `Iso.prod (inv f) (inv g)` is the
identity map of points. -/
@[simp]
theorem coe_prod_comp_coe_prod_inv (f : X ⟶ X') (g : Y ⟶ Y') :
    ⇑(Iso.prod f g) ∘ ⇑(Iso.prod (inv f) (inv g)) = id :=
  funext (prod_apply_prod_inv_apply f g)

/-- The product of isomorphisms of cells preserves composition in the groupoid of cells. -/
@[simp]
theorem prod_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    Iso.prod (f ≫ f') (g ≫ g') = f.prod g ≫ f'.prod g' := by
  apply toPLHomeomorph_injective
  rw [comp_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.prod_trans, comp_toPLHomeomorph, comp_toPLHomeomorph]

/-- The product of the identities of two cells is the identity of the product cell. -/
@[simp]
theorem prod_id (X Y : PLCell.{u}) :
    Iso.prod (𝟙 X) (𝟙 Y) = 𝟙 (X.prod Y) :=
  toPLHomeomorph_injective <|
    (congrArg₂ OrderedTriangulation.PLHomeomorph.prod (id_toPLHomeomorph X)
      (id_toPLHomeomorph Y)).trans
      ((OrderedTriangulation.PLHomeomorph.refl_prod_refl _ _).trans
        (id_toPLHomeomorph (X.prod Y)).symm)

/-- `PLCell.Iso.prod_comp`, composed on the right with a morphism `h`. -/
theorem prod_comp_assoc (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
    {W : PLCell.{u}} (h : X''.prod Y'' ⟶ W) :
    Iso.prod f g ≫ Iso.prod f' g' ≫ h = Iso.prod (f ≫ f') (g ≫ g') ≫ h := by
  rw [prod_comp, Category.assoc]

/-- The product of a composite `f ≫ f'` with `g` is the product of `f` with the identity of `Y`,
followed by the product of `f'` with `g`. -/
@[reassoc]
theorem prod_comp_left (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    Iso.prod (f ≫ f') g = f.prod (𝟙 Y) ≫ f'.prod g := by
  rw [← prod_comp, Category.id_comp]

/-- The product of `f` with a composite `g ≫ g'` is the product of the identity of `X` with `g`,
followed by the product of `f` with `g'`. -/
@[reassoc]
theorem prod_comp_right (f : X ⟶ X') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Iso.prod f (g ≫ g') = Iso.prod (𝟙 X) g ≫ f.prod g' := by
  rw [← prod_comp, Category.id_comp]

/-- The product of a composite with the identity of `Y` is the composite of the products with the
identity of `Y`, as in `CategoryTheory.MonoidalCategory.comp_whiskerRight`. -/
@[reassoc]
theorem comp_prod_id (f : X ⟶ X') (f' : X' ⟶ X'') (Y : PLCell.{u}) :
    Iso.prod (f ≫ f') (𝟙 Y) = f.prod (𝟙 Y) ≫ f'.prod (𝟙 Y) :=
  prod_comp_left f f' (𝟙 Y)

/-- Isomorphisms of cells on the two factors of a product commute, as in
`CategoryTheory.MonoidalCategory.whisker_exchange`: both sides are `f.prod g`. -/
@[reassoc]
theorem id_prod_comp_prod_id (f : X ⟶ X') (g : Y ⟶ Y') :
    Iso.prod (𝟙 X) g ≫ Iso.prod f (𝟙 Y') = Iso.prod f (𝟙 Y) ≫ Iso.prod (𝟙 X') g := by
  rw [← prod_comp, ← prod_comp, Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]

/-- The product of the isomorphisms `eqToHom` along equalities of cells is the isomorphism
`eqToHom` along the equality of the product cells. -/
@[simp]
theorem prod_eqToHom (h : X = X') (h' : Y = Y') :
    Iso.prod (eqToHom h) (eqToHom h') =
      eqToHom (congrArg₂ PLCell.prod h h') := by
  subst h h'
  exact prod_id X Y

end Iso

/-! ### Faces of products through `faceProdIso` -/

section FaceProd

open CategoryTheory

variable (X Y Z : PLCell.{u})

/-- At the greatest strata, the isomorphism `faceProdIso` from the face of `X.prod Y` to the
product of the faces, followed by the product of the isomorphisms `faceTopIso` of the factors, is
the isomorphism `faceTopIso` of `X.prod Y`, after the isomorphism `eqToHom` between the faces of
`X.prod Y` at `(⊤, ⊤)` and at `⊤`. -/
@[reassoc]
theorem faceProdIso_comp_prod_faceTopIso :
    faceProdIso X Y ⊤ ⊤ ≫ X.faceTopIso.prod Y.faceTopIso =
      eqToHom (congrArg (X.prod Y).face prod_top.symm) ≫ (X.prod Y).faceTopIso := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_ <;>
    simp [eqToHom_face_apply_coe (X := X.prod Y) prod_top.symm]

/-- Faces of faces of products: for a stratum `u` of the face of `X.prod Y` at `(s, t)`, with
image `(u₁, u₂)` under the map of indices of `faceProdIso X Y s t`, the face of `faceProdIso` at
`u`, followed by `faceProdIso` of the faces and by the product of the isomorphisms `faceFaceIso`,
is the isomorphism `faceFaceIso` of `X.prod Y`, followed by `faceProdIso X Y u₁.val u₂.val`
(after the isomorphism `eqToHom` between the faces of `X.prod Y` at `u.val` and at
`(u₁.val, u₂.val)`). -/
@[reassoc]
theorem faceProdIso_face_comp_faceProdIso {s : X.Idx} {t : Y.Idx}
    (u : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).Idx) :
    (faceProdIso X Y s t).face u ≫
        faceProdIso (X.face s) (Y.face t) ((faceProdIso X Y s t).idxIso u).1
          ((faceProdIso X Y s t).idxIso u).2 ≫
        (X.faceFaceIso s ((faceProdIso X Y s t).idxIso u).1).prod
          (Y.faceFaceIso t ((faceProdIso X Y s t).idxIso u).2) =
      (X.prod Y).faceFaceIso ((s, t) : (X.prod Y).Idx) u ≫
        eqToHom (congrArg (X.prod Y).face
          (Prod.ext (faceProdIso_idxIso_apply_fst_coe u).symm
            (faceProdIso_idxIso_apply_snd_coe u).symm)) ≫
        faceProdIso X Y ((faceProdIso X Y s t).idxIso u).1.val
          ((faceProdIso X Y s t).idxIso u).2.val := by
  -- `simp` does not match the face of the product of the faces at `(faceProdIso X Y s t).idxIso u`
  -- with the face at the pair of its coordinates, in the statement of `faceProdIso_apply_fst_coe`,
  -- unless the coordinates are given.
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [faceProdIso_apply_fst_coe (s := ((faceProdIso X Y s t).idxIso u).1)
      (t := ((faceProdIso X Y s t).idxIso u).2)]
  · simp [faceProdIso_apply_snd_coe (s := ((faceProdIso X Y s t).idxIso u).1)
      (t := ((faceProdIso X Y s t).idxIso u).2)]

variable {X Y} {X' Y' : PLCell.{u}}

/-- Naturality of `faceProdIso` in isomorphisms of cells: for `f : X ⟶ X'` and `g : Y ⟶ Y'`,
the face of `f.prod g` at `(s, t)`, followed by `faceProdIso` at `(f.idxIso s, g.idxIso t)`, is
`faceProdIso X Y s t` followed by the product of the faces of `f` and `g` (after the isomorphism
`eqToHom` between the faces of `X'.prod Y'` at `(f.prod g).idxIso (s, t)` and at
`(f.idxIso s, g.idxIso t)`). -/
@[reassoc]
theorem Iso.prod_face_comp_faceProdIso (f : X ⟶ X') (g : Y ⟶ Y') (s : X.Idx) (t : Y.Idx) :
    (f.prod g).face ((s, t) : (X.prod Y).Idx) ≫
        eqToHom (congrArg (X'.prod Y').face (Iso.prod_idxIso_apply_mk f g s t)) ≫
        faceProdIso X' Y' (f.idxIso s) (g.idxIso t) =
      faceProdIso X Y s t ≫ (f.face s).prod (g.face t) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp [eqToHom_face_apply_coe (Iso.prod_idxIso_apply_mk f g s t)]

variable (X Y)

/-- The face of the symmetry `prodComm X Y` at `(s, t)`, read through `faceProdIso` on both sides
(and the isomorphism `eqToHom` between the faces of `Y.prod X` at `(prodComm X Y).idxIso (s, t)`
and at `(t, s)`), is the symmetry of the faces. -/
@[reassoc]
theorem prodComm_face_comp_faceProdIso (s : X.Idx) (t : Y.Idx) :
    (prodComm X Y).face ((s, t) : (X.prod Y).Idx) ≫
        eqToHom (congrArg (Y.prod X).face (prodComm_idxIso_apply_mk s t)) ≫
        faceProdIso Y X t s =
      faceProdIso X Y s t ≫ prodComm (X.face s) (Y.face t) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp

/-- The face of the associator `prodAssoc X Y Z` at `((s, t), r)`, read through `faceProdIso`
twice on both sides (and the isomorphism `eqToHom` between the faces of `X.prod (Y.prod Z)` at
`(prodAssoc X Y Z).idxIso ((s, t), r)` and at `(s, (t, r))`), is the associator of the faces. -/
@[reassoc]
theorem prodAssoc_face_comp_faceProdIso (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (prodAssoc X Y Z).face (((s, t), r) : ((X.prod Y).prod Z).Idx) ≫
        eqToHom (congrArg (X.prod (Y.prod Z)).face (prodAssoc_idxIso_apply_mk s t r)) ≫
        faceProdIso X (Y.prod Z) s ((t, r) : (Y.prod Z).Idx) ≫
        Iso.prod (𝟙 (X.face s)) (faceProdIso Y Z t r) =
      faceProdIso (X.prod Y) Z ((s, t) : (X.prod Y).Idx) r ≫
        Iso.prod (faceProdIso X Y s t) (𝟙 (Z.face r)) ≫
        prodAssoc (X.face s) (Y.face t) (Z.face r) := by
  refine ConcreteCategory.hom_ext _ _ fun p =>
    Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  all_goals simp

/-- The face of the inverse of the associator `prodAssoc X Y Z` at `(s, (t, r))`, read through
`faceProdIso` twice on both sides (and the isomorphism `eqToHom` between the faces of
`(X.prod Y).prod Z` at `(inv (prodAssoc X Y Z)).idxIso (s, (t, r))` and at `((s, t), r)`), is the
inverse of the associator of the faces. -/
@[reassoc]
theorem inv_prodAssoc_face_comp_faceProdIso (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (inv (prodAssoc X Y Z)).face ((s, ((t, r) : (Y.prod Z).Idx)) : (X.prod (Y.prod Z)).Idx) ≫
        eqToHom (congrArg ((X.prod Y).prod Z).face
          ((DFunLike.congr_fun (inv_idxIso (prodAssoc X Y Z)) _).trans
            (prodAssoc_idxIso_symm_apply_mk s t r))) ≫
        faceProdIso (X.prod Y) Z ((s, t) : (X.prod Y).Idx) r ≫
        Iso.prod (faceProdIso X Y s t) (𝟙 (Z.face r)) =
      faceProdIso X (Y.prod Z) s ((t, r) : (Y.prod Z).Idx) ≫
        Iso.prod (𝟙 (X.face s)) (faceProdIso Y Z t r) ≫
        inv (prodAssoc (X.face s) (Y.face t) (Z.face r)) := by
  refine ConcreteCategory.hom_ext _ _ fun p =>
    Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
  all_goals simp [eqToHom_face_apply_coe
    ((DFunLike.congr_fun (inv_idxIso (prodAssoc X Y Z)) _).trans
      (prodAssoc_idxIso_symm_apply_mk s t r))]

end FaceProd

/-! ### Naturality, pentagon and hexagons of the symmetry and the associator -/

section ProdNaturality

open CategoryTheory

variable {X X' Y Y' Z Z' : PLCell.{u}}

/-- **Naturality of the associator** of cells in isomorphisms of cells: for `f : X ⟶ X'`,
`g : Y ⟶ Y'` and `h : Z ⟶ Z'`, `((f × g) × h) ≫ α = α ≫ (f × (g × h))`. -/
@[reassoc]
theorem prod_prod_comp_prodAssoc (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Iso.prod (Iso.prod f g) h ≫ prodAssoc X' Y' Z' =
      prodAssoc X Y Z ≫ Iso.prod f (Iso.prod g h) :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

/-- Naturality of the inverse of the associator of cells in isomorphisms of cells: for
`f : X ⟶ X'`, `g : Y ⟶ Y'` and `h : Z ⟶ Z'`, `(f × (g × h)) ≫ α⁻¹ = α⁻¹ ≫ ((f × g) × h)`. -/
@[reassoc]
theorem prod_prod_comp_inv_prodAssoc (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Iso.prod f (Iso.prod g h) ≫ inv (prodAssoc X' Y' Z') =
      inv (prodAssoc X Y Z) ≫ Iso.prod (Iso.prod f g) h :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

/-- **Naturality of the symmetry** of cells in isomorphisms of cells: for `f : X ⟶ X'` and
`g : Y ⟶ Y'`, `(f × g) ≫ β = β ≫ (g × f)`. -/
@[reassoc]
theorem prod_comp_prodComm (f : X ⟶ X') (g : Y ⟶ Y') :
    Iso.prod f g ≫ prodComm X' Y' = prodComm X Y ≫ Iso.prod g f :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

end ProdNaturality

section Coherence

open CategoryTheory

variable (W X Y Z : PLCell.{u})

/-- The symmetry of the product of cells is its own inverse: `prodComm X Y` followed by
`prodComm Y X` is the identity of `X.prod Y`. -/
@[reassoc (attr := simp)]
theorem prodComm_comp_prodComm : prodComm X Y ≫ prodComm Y X = 𝟙 (X.prod Y) := by
  simpa using IsIso.hom_inv_id (prodComm X Y)

/-- **The pentagon identity** for the associator of cells: the two ways of reassociating
`((W × X) × Y) × Z` to `W × (X × (Y × Z))` agree. -/
@[reassoc]
theorem prodAssoc_pentagon :
    Iso.prod (prodAssoc W X Y) (𝟙 Z) ≫ prodAssoc W (X.prod Y) Z ≫
        Iso.prod (𝟙 W) (prodAssoc X Y Z) =
      prodAssoc (W.prod X) Y Z ≫ prodAssoc W X (Y.prod Z) :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

/-- **The first hexagon identity** for the symmetry and the associator of cells, as
`CategoryTheory.BraidedCategory.hexagon_forward` with `Iso.prod` in place of the whiskerings:
from `(X × Y) × Z` to `Y × (Z × X)`. -/
@[reassoc]
theorem prodComm_hexagon_forward :
    prodAssoc X Y Z ≫ prodComm X (Y.prod Z) ≫ prodAssoc Y Z X =
      Iso.prod (prodComm X Y) (𝟙 Z) ≫ prodAssoc Y X Z ≫ Iso.prod (𝟙 Y) (prodComm X Z) :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

/-- **The second hexagon identity** for the symmetry and the associator of cells, as
`CategoryTheory.BraidedCategory.hexagon_reverse` with `Iso.prod` in place of the whiskerings:
from `X × (Y × Z)` to `(Z × X) × Y`. -/
@[reassoc]
theorem prodComm_hexagon_reverse :
    inv (prodAssoc X Y Z) ≫ prodComm (X.prod Y) Z ≫ inv (prodAssoc Z X Y) =
      Iso.prod (𝟙 X) (prodComm Y Z) ≫ inv (prodAssoc X Z Y) ≫
        Iso.prod (prodComm X Z) (𝟙 Y) :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

end Coherence

section Interchange

open CategoryTheory

variable (W X Y Z : PLCell.{u})

/-- The **interchange** of the last two factors of a product of three cells,
`(X × Y) × Z ≃ (X × Z) × Y`, as an isomorphism of cells, built from the associator and the
symmetry. -/
noncomputable def prodRightComm : (X.prod Y).prod Z ⟶ (X.prod Z).prod Y :=
  prodAssoc X Y Z ≫ Iso.prod (𝟙 X) (prodComm Y Z) ≫ inv (prodAssoc X Z Y)

/-- The interchange `prodRightComm X Y Z` is the associator, followed by the symmetry of `Y` and
`Z` inside the second factor, followed by the inverse of the associator. -/
theorem prodRightComm_def :
    prodRightComm X Y Z =
      prodAssoc X Y Z ≫ Iso.prod (𝟙 X) (prodComm Y Z) ≫ inv (prodAssoc X Z Y) :=
  (rfl)

@[simp]
theorem prodRightComm_apply (p : (X.prod Y).prod Z) :
    prodRightComm X Y Z p = ((p.1.1, p.2), p.1.2) := by
  simp [prodRightComm]

/-- The inverse of the interchange `prodRightComm X Y Z` is `prodRightComm X Z Y`. -/
@[simp]
theorem inv_prodRightComm : inv (prodRightComm X Y Z) = prodRightComm X Z Y :=
  IsIso.inv_eq_of_hom_inv_id (ConcreteCategory.hom_ext _ _ fun p => by simp)

variable {X Y Z} in
/-- The order isomorphism of the indices of `prodRightComm X Y Z` maps the stratum `((s, t), r)`
of `(X.prod Y).prod Z` to the stratum `((s, r), t)` of `(X.prod Z).prod Y`. -/
@[simp]
theorem prodRightComm_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (prodRightComm X Y Z).idxIso ((((s, t) : (X.prod Y).Idx), r) : ((X.prod Y).prod Z).Idx) =
      ((((s, r) : (X.prod Z).Idx), t) : ((X.prod Z).prod Y).Idx) := by
  simp [prodRightComm, comp_idxIso, inv_idxIso, Iso.prod_idxIso_apply_mk]

/-- The face of the interchange `prodRightComm X Y Z` at `((s, t), r)`, read through
`faceProdIso` twice on both sides (and the isomorphism `eqToHom` between the faces of
`(X.prod Z).prod Y` at `(prodRightComm X Y Z).idxIso ((s, t), r)` and at `((s, r), t)`), is the
interchange of the faces. -/
@[reassoc]
theorem prodRightComm_face_comp_faceProdIso (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (prodRightComm X Y Z).face (((s, t), r) : ((X.prod Y).prod Z).Idx) ≫
        eqToHom (congrArg ((X.prod Z).prod Y).face (prodRightComm_idxIso_apply_mk s t r)) ≫
        faceProdIso (X.prod Z) Y ((s, r) : (X.prod Z).Idx) t ≫
        Iso.prod (faceProdIso X Z s r) (𝟙 (Y.face t)) =
      faceProdIso (X.prod Y) Z ((s, t) : (X.prod Y).Idx) r ≫
        Iso.prod (faceProdIso X Y s t) (𝟙 (Z.face r)) ≫
        prodRightComm (X.face s) (Y.face t) (Z.face r) := by
  refine ConcreteCategory.hom_ext _ _ fun p =>
    Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
  all_goals simp [eqToHom_face_apply_coe (prodRightComm_idxIso_apply_mk s t r)]

variable {X Y Z} in
/-- **Naturality of the interchange** of the last two factors in isomorphisms of cells: for
`f : X ⟶ X'`, `g : Y ⟶ Y'` and `h : Z ⟶ Z'`, `((f × g) × h) ≫ σ = σ ≫ ((f × h) × g)`. -/
@[reassoc]
theorem prod_prod_comp_prodRightComm {X' Y' Z' : PLCell.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    Iso.prod (Iso.prod f g) h ≫ prodRightComm X' Y' Z' =
      prodRightComm X Y Z ≫ Iso.prod (Iso.prod f h) g :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

/-- The **interchange** of the middle factors of a product of four cells,
`(W × X) × (Y × Z) ≃ (W × Y) × (X × Z)`, as an isomorphism of cells, built from the associator
and the symmetry. On points it is `Equiv.prodProdProdComm` (`PLCell.coe_prodProdProdComm`). -/
noncomputable def prodProdProdComm : (W.prod X).prod (Y.prod Z) ⟶ (W.prod Y).prod (X.prod Z) :=
  prodAssoc W X (Y.prod Z) ≫
    Iso.prod (𝟙 W) (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫ prodAssoc Y X Z) ≫
    inv (prodAssoc W Y (X.prod Z))

/-- The interchange `prodProdProdComm W X Y Z` is the associator, followed in the second factor
by the symmetry of `X` and `Y` between associators, followed by the inverse of the associator. -/
theorem prodProdProdComm_def :
    prodProdProdComm W X Y Z =
      prodAssoc W X (Y.prod Z) ≫
        Iso.prod (𝟙 W) (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫ prodAssoc Y X Z) ≫
        inv (prodAssoc W Y (X.prod Z)) :=
  (rfl)

@[simp]
theorem coe_prodProdProdComm :
    ⇑(prodProdProdComm W X Y Z) = Equiv.prodProdProdComm W X Y Z :=
  funext fun p => by simp [prodProdProdComm]

variable {W X Y Z} in
/-- The order isomorphism of the indices of `prodProdProdComm W X Y Z` maps the stratum
`((a, b), (c, d))` of `(W.prod X).prod (Y.prod Z)` to the stratum `((a, c), (b, d))` of
`(W.prod Y).prod (X.prod Z)`. -/
@[simp]
theorem prodProdProdComm_idxIso_apply_mk (a : W.Idx) (b : X.Idx) (c : Y.Idx) (d : Z.Idx) :
    (prodProdProdComm W X Y Z).idxIso
        ((((a, b) : (W.prod X).Idx), ((c, d) : (Y.prod Z).Idx)) :
          ((W.prod X).prod (Y.prod Z)).Idx) =
      ((((a, c) : (W.prod Y).Idx), ((b, d) : (X.prod Z).Idx)) :
        ((W.prod Y).prod (X.prod Z)).Idx) := by
  simp [prodProdProdComm, comp_idxIso, inv_idxIso, Iso.prod_idxIso_apply_mk]

/-- The face of the interchange `prodProdProdComm W X Y Z` at `((a, b), (c, d))`, read through
`faceProdIso` twice on both sides (and the isomorphism `eqToHom` between the faces of
`(W.prod Y).prod (X.prod Z)` at `(prodProdProdComm W X Y Z).idxIso ((a, b), (c, d))` and at
`((a, c), (b, d))`), is the interchange of the faces. -/
@[reassoc]
theorem prodProdProdComm_face_comp_faceProdIso (a : W.Idx) (b : X.Idx) (c : Y.Idx)
    (d : Z.Idx) :
    (prodProdProdComm W X Y Z).face
          ((((a, b) : (W.prod X).Idx), ((c, d) : (Y.prod Z).Idx)) :
            ((W.prod X).prod (Y.prod Z)).Idx) ≫
        eqToHom (congrArg ((W.prod Y).prod (X.prod Z)).face
          (prodProdProdComm_idxIso_apply_mk a b c d)) ≫
        faceProdIso (W.prod Y) (X.prod Z) ((a, c) : (W.prod Y).Idx) ((b, d) : (X.prod Z).Idx) ≫
        Iso.prod (faceProdIso W Y a c) (faceProdIso X Z b d) =
      faceProdIso (W.prod X) (Y.prod Z) ((a, b) : (W.prod X).Idx) ((c, d) : (Y.prod Z).Idx) ≫
        Iso.prod (faceProdIso W X a b) (faceProdIso Y Z c d) ≫
        prodProdProdComm (W.face a) (X.face b) (Y.face c) (Z.face d) := by
  refine ConcreteCategory.hom_ext _ _ fun p =>
    Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  all_goals simp [eqToHom_face_apply_coe (prodProdProdComm_idxIso_apply_mk a b c d)]

end Interchange

end PLCell

end SymplecticGeometry

end
