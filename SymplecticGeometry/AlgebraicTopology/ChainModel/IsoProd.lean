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

Given isomorphisms of cells `f : X ≅ X'` and `g : Y ≅ Y'`
(`SymplecticGeometry.PLCell.Iso`), their product `SymplecticGeometry.PLCell.Iso.prod f g` is
an isomorphism from the product cell `X.prod Y` to `X'.prod Y'`. Its piecewise-linear
homeomorphism is the product of those of `f` and `g`
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.prod`), and its map of the indices of
the strata is `OrderIso.prodCongr`, so it sends the stratum of `(s, t)` to that of
`(f s, g t)`. The product is compatible with identities, inverses and composition, and the
simp lemmas give the coordinates of the image of a point and of an index.

The isomorphisms `SymplecticGeometry.PLCell.faceProdIso` between faces of products and products
of faces are compatible with the identifications of faces of cells, with products of
isomorphisms, and with the symmetry and the associator. Each identity is stated in the groupoid
of cells (`SymplecticGeometry.PLCell.instGroupoid`), with the isomorphisms `eqToHom` between faces
at strata that agree only propositionally, and proved by
`CategoryTheory.ConcreteCategory.hom_ext` from the maps of points. Since `Iso.prod` is not yet
stated for morphisms, the proofs read it as an isomorphism of cells by
`SymplecticGeometry.PLCell.hom_def`, and read its factors back as morphisms. These are the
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
  `SymplecticGeometry.PLCell.prodAssoc_face_comp_faceProdIso`: faces of the symmetry and of the
  associator, read through `faceProdIso`, are the symmetry and the associator of the faces.
* `SymplecticGeometry.PLCell.prod_prod_comp_prodAssoc`,
  `SymplecticGeometry.PLCell.prod_comp_prodComm`: naturality of the associator and of the
  symmetry in isomorphisms of cells.
* `SymplecticGeometry.PLCell.prodComm_comp_prodComm`: the symmetry is its own inverse.
* `SymplecticGeometry.PLCell.prodAssoc_pentagon`,
  `SymplecticGeometry.PLCell.prodComm_hexagon_forward`,
  `SymplecticGeometry.PLCell.prodComm_hexagon_reverse`: the pentagon identity and the two hexagon
  identities, as in `CategoryTheory.MonoidalCategory.pentagon` and
  `CategoryTheory.BraidedCategory.hexagon_forward` and `hexagon_reverse`, with `Iso.prod` in place
  of the tensor product of morphisms and of the whiskerings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

namespace SymplecticGeometry

universe u

namespace PLCell

open CategoryTheory

namespace Iso

variable {X X' X'' Y Y' Y'' : PLCell.{u}}

/-- The product of isomorphisms of cells `f : Iso X X'` and `g : Iso Y Y'`, an isomorphism from
`X.prod Y` to `X'.prod Y'`: the product of the piecewise-linear homeomorphisms
(`OrderedTriangulation.PLHomeomorph.prod`) and of the order isomorphisms of the indices
(`OrderIso.prodCongr`). -/
protected def prod (f : Iso X X') (g : Iso Y Y') : Iso (X.prod Y) (X'.prod Y') where
  toPLHomeomorph := f.toPLHomeomorph.prod g.toPLHomeomorph
  idxIso := f.idxIso.prodCongr g.idxIso
  stratum_apply' p :=
    (congrArg (X'.prod Y').stratum
      (congrFun (OrderedTriangulation.PLHomeomorph.coe_prod f.toPLHomeomorph g.toPLHomeomorph)
        p)).trans
      (Prod.ext (f.stratum_apply' p.1) (g.stratum_apply' p.2))

@[simp]
theorem prod_toPLHomeomorph (f : Iso X X') (g : Iso Y Y') :
    (f.prod g).toPLHomeomorph = f.toPLHomeomorph.prod g.toPLHomeomorph :=
  (rfl)

-- `prod_idxIso` is not `@[simp]`: after it, Mathlib's simp lemmas on `OrderIso.prodCongr` do not
-- apply at `(X.prod Y).Idx`, as for `prodComm_idxIso` in `Cell/Prod/Basic.lean`. `coe_prod` is not
-- `@[simp]` either: `simp` rewrites the inner `f.prod g p` first, and the outer map is then left
-- facing `Prod.map f g p`, so `Iso.inv_apply_apply` no longer applies. The `@[simp]` lemmas below
-- give the coordinates of the images instead, and `inv_prod`, `prod_comp` and `prod_id` bring
-- inverses, composites and identities of products to products of inverses, of composites and of
-- identities. Since `inv_prod` fires before `Iso.inv_apply_apply` can, the round trips through a
-- product and its inverse close by `prod_inv_apply_prod_apply`, `prod_apply_prod_inv_apply` and
-- their `∘` forms, stated with the product of the inverses.

theorem prod_idxIso (f : Iso X X') (g : Iso Y Y') :
    (f.prod g).idxIso = f.idxIso.prodCongr g.idxIso :=
  (rfl)

theorem coe_prod (f : Iso X X') (g : Iso Y Y') : ⇑(f.prod g) = Prod.map f g := by
  rw [← coe_toPLHomeomorph, prod_toPLHomeomorph, OrderedTriangulation.PLHomeomorph.coe_prod]
  rw [coe_toPLHomeomorph, coe_toPLHomeomorph]

/-- The product of isomorphisms of cells at a pair: `f.prod g (x, y) = (f x, g y)`, the analogue of
`Equiv.prodCongr_apply`. -/
@[simp]
theorem prod_apply_mk (f : Iso X X') (g : Iso Y Y') (x : X) (y : Y) :
    f.prod g (x, y) = (f x, g y) := by
  rw [coe_prod]
  exact Prod.map_apply f g x y

@[simp]
theorem fst_prod_apply (f : Iso X X') (g : Iso Y Y') (p : X.prod Y) : (f.prod g p).1 = f p.1 := by
  rw [coe_prod]
  exact Prod.map_fst f g p

@[simp]
theorem snd_prod_apply (f : Iso X X') (g : Iso Y Y') (p : X.prod Y) : (f.prod g p).2 = g p.2 := by
  rw [coe_prod]
  exact Prod.map_snd f g p

@[simp]
theorem fst_prod_idxIso_apply (f : Iso X X') (g : Iso Y Y') (s : (X.prod Y).Idx) :
    ((f.prod g).idxIso s : X'.Idx × Y'.Idx).1 = f.idxIso (s : X.Idx × Y.Idx).1 := by
  rw [prod_idxIso]
  exact congrArg Prod.fst (OrderIso.prodCongr_apply f.idxIso g.idxIso s)

@[simp]
theorem snd_prod_idxIso_apply (f : Iso X X') (g : Iso Y Y') (s : (X.prod Y).Idx) :
    ((f.prod g).idxIso s : X'.Idx × Y'.Idx).2 = g.idxIso (s : X.Idx × Y.Idx).2 := by
  rw [prod_idxIso]
  exact congrArg Prod.snd (OrderIso.prodCongr_apply f.idxIso g.idxIso s)

/-- The product of isomorphisms of cells `f.prod g` sends the index `(s, t)` to
`(f.idxIso s, g.idxIso t)`. -/
@[simp]
theorem prod_idxIso_apply_mk (f : Iso X X') (g : Iso Y Y') (s : X.Idx) (t : Y.Idx) :
    (f.prod g).idxIso ((s, t) : (X.prod Y).Idx) = ((f.idxIso s, g.idxIso t) : (X'.prod Y').Idx) :=
  Prod.ext (fst_prod_idxIso_apply f g _) (snd_prod_idxIso_apply f g _)

/-- The inverse of a product of isomorphisms of cells is the product of the inverses. -/
@[simp]
theorem inv_prod (f : X ⟶ X') (g : Y ⟶ Y') :
    Eq (α := X'.prod Y' ⟶ X.prod Y) (inv (Iso.prod f g : X.prod Y ⟶ X'.prod Y'))
      (Iso.prod (inv f) (inv g)) := by
  apply toPLHomeomorph_injective
  rw [inv_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.prod_symm, inv_toPLHomeomorph, inv_toPLHomeomorph]

/-- The product of the inverses `Iso.prod (inv f) (inv g)` maps the image of `p` under
`Iso.prod f g` back to `p`. -/
@[simp]
theorem prod_inv_apply_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) :
    Iso.prod (inv f) (inv g) (Iso.prod f g p) = p :=
  Prod.ext ((fst_prod_apply _ _ _).trans <| (congrArg _ (fst_prod_apply f g p)).trans <|
    inv_apply_apply f p.1)
    ((snd_prod_apply _ _ _).trans <| (congrArg _ (snd_prod_apply f g p)).trans <|
      inv_apply_apply g p.2)

/-- The product `Iso.prod f g` maps the image of `q` under the product of the inverses
`Iso.prod (inv f) (inv g)` back to `q`. -/
@[simp]
theorem prod_apply_prod_inv_apply (f : X ⟶ X') (g : Y ⟶ Y') (q : X'.prod Y') :
    Iso.prod f g (Iso.prod (inv f) (inv g) q) = q :=
  Prod.ext ((fst_prod_apply _ _ _).trans <| (congrArg _ (fst_prod_apply _ _ q)).trans <|
    apply_inv_apply f q.1)
    ((snd_prod_apply _ _ _).trans <| (congrArg _ (snd_prod_apply _ _ q)).trans <|
      apply_inv_apply g q.2)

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
    Eq (α := X.prod Y ⟶ X''.prod Y'') (Iso.prod (f ≫ f') (g ≫ g'))
      (Iso.prod f g ≫ Iso.prod f' g') := by
  apply toPLHomeomorph_injective
  rw [comp_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.prod_trans, comp_toPLHomeomorph, comp_toPLHomeomorph]

/-- The product of the identities of two cells is the identity of the product cell. -/
@[simp]
theorem prod_id (X Y : PLCell.{u}) :
    (Iso.prod (𝟙 X) (𝟙 Y) : X.prod Y ⟶ X.prod Y) = 𝟙 (X.prod Y) :=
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

/-- The product of the isomorphisms `eqToHom` along equalities of cells is the isomorphism
`eqToHom` along the equality of the product cells. -/
@[simp]
theorem prod_eqToHom (h : X = X') (h' : Y = Y') :
    (Iso.prod (eqToHom h) (eqToHom h') : X.prod Y ⟶ X'.prod Y') =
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
    simp only [comp_apply, hom_def (X.faceTopIso.prod Y.faceTopIso), Iso.fst_prod_apply,
      Iso.snd_prod_apply]
  -- `hom_def` read the product as an isomorphism of cells, whose coordinates are the factors
  -- applied as isomorphisms of cells; `coe_faceTopIso` is stated for them as morphisms.
  · rw [← hom_def X.faceTopIso]
    simp [eqToHom_face_apply_coe (X := X.prod Y) prod_top.symm]
  · rw [← hom_def Y.faceTopIso]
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
  -- As in `faceProdIso_comp_prod_faceTopIso`, the factors of the product are read back as
  -- morphisms after `hom_def`.
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp only [comp_apply, hom_def (Iso.prod _ _), Iso.fst_prod_apply, Iso.snd_prod_apply]
  · rw [← hom_def (X.faceFaceIso s _)]
    simp [faceProdIso_apply_fst_coe (s := ((faceProdIso X Y s t).idxIso u).1)
      (t := ((faceProdIso X Y s t).idxIso u).2)]
  · rw [← hom_def (Y.faceFaceIso t _)]
    simp [faceProdIso_apply_snd_coe (s := ((faceProdIso X Y s t).idxIso u).1)
      (t := ((faceProdIso X Y s t).idxIso u).2)]

variable {X Y} {X' Y' : PLCell.{u}}

/-- Naturality of `faceProdIso` in isomorphisms of cells: for `f : Iso X X'` and `g : Iso Y Y'`,
the face of `f.prod g` at `(s, t)`, followed by `faceProdIso` at `(f.idxIso s, g.idxIso t)`, is
`faceProdIso X Y s t` followed by the product of the faces of `f` and `g` (after the isomorphism
`eqToHom` between the faces of `X'.prod Y'` at `(f.prod g).idxIso (s, t)` and at
`(f.idxIso s, g.idxIso t)`). -/
@[reassoc]
theorem Iso.prod_face_comp_faceProdIso (f : Iso X X') (g : Iso Y Y') (s : X.Idx) (t : Y.Idx) :
    (f.prod g).face ((s, t) : (X.prod Y).Idx) ≫
        eqToHom (congrArg (X'.prod Y').face (Iso.prod_idxIso_apply_mk f g s t)) ≫
        faceProdIso X' Y' (f.idxIso s) (g.idxIso t) =
      faceProdIso X Y s t ≫ (f.face s).prod (g.face t) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp only [comp_apply, hom_def (Iso.prod _ _)] <;>
    -- `hom_def` read the product of the faces as an isomorphism of cells; the faces themselves
    -- are morphisms, whose points `Iso.face_apply_coe` gives.
    rw [← hom_def (f.face s), ← hom_def (g.face t)] <;>
    simp [hom_def (f.prod g), hom_def f, hom_def g,
      eqToHom_face_apply_coe (Iso.prod_idxIso_apply_mk f g s t)]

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
  -- As in `faceProdIso_comp_prod_faceTopIso`, the factors of the products are read back as
  -- morphisms after `hom_def`.
  all_goals
    simp only [comp_apply, hom_def (Iso.prod _ _), Iso.fst_prod_apply, Iso.snd_prod_apply]
    rw [← hom_def (faceProdIso X Y s t)]
    try rw [← hom_def (faceProdIso Y Z t r)]
    simp

end FaceProd

/-! ### Naturality, pentagon and hexagons of the symmetry and the associator -/

section ProdNaturality

open CategoryTheory

variable {X X' Y Y' Z Z' : PLCell.{u}}

/-- The product of isomorphisms of cells `f : X ⟶ X'` and `g : Y ⟶ Y'`, as a morphism of the
groupoid of cells, sends `p` to `(f p.1, g p.2)`. This is `Iso.fst_prod_apply` and
`Iso.snd_prod_apply` with the points of the product and of its factors read through
`ConcreteCategory.hom`, so that `simp` can compute the points of composites of products in the
groupoid. -/
theorem Iso.hom_prod_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : X.prod Y) :
    ConcreteCategory.hom (C := PLCell) (X := X.prod Y) (Y := X'.prod Y') (Iso.prod f g) p =
      (f p.1, g p.2) := by
  rw [hom_def, hom_def f, hom_def g]
  exact Prod.ext (Iso.fst_prod_apply f g p) (Iso.snd_prod_apply f g p)

/-- **Naturality of the associator** of cells in isomorphisms of cells: for `f : X ⟶ X'`,
`g : Y ⟶ Y'` and `h : Z ⟶ Z'`, `((f × g) × h) ≫ α = α ≫ (f × (g × h))`. -/
@[reassoc]
theorem prod_prod_comp_prodAssoc (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Iso.prod (Iso.prod f g) h ≫ prodAssoc X' Y' Z' =
      prodAssoc X Y Z ≫ Iso.prod f (Iso.prod g h) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [Iso.hom_prod_apply]

/-- **Naturality of the symmetry** of cells in isomorphisms of cells: for `f : X ⟶ X'` and
`g : Y ⟶ Y'`, `(f × g) ≫ β = β ≫ (g × f)`. -/
@[reassoc]
theorem prod_comp_prodComm (f : X ⟶ X') (g : Y ⟶ Y') :
    Iso.prod f g ≫ prodComm X' Y' = prodComm X Y ≫ Iso.prod g f := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [Iso.hom_prod_apply]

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
      prodAssoc (W.prod X) Y Z ≫ prodAssoc W X (Y.prod Z) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [Iso.hom_prod_apply]

/-- **The first hexagon identity** for the symmetry and the associator of cells, as
`CategoryTheory.BraidedCategory.hexagon_forward` with `Iso.prod` in place of the whiskerings:
from `(X × Y) × Z` to `Y × (Z × X)`. -/
@[reassoc]
theorem prodComm_hexagon_forward :
    prodAssoc X Y Z ≫ prodComm X (Y.prod Z) ≫ prodAssoc Y Z X =
      Iso.prod (prodComm X Y) (𝟙 Z) ≫ prodAssoc Y X Z ≫ Iso.prod (𝟙 Y) (prodComm X Z) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [Iso.hom_prod_apply]

/-- **The second hexagon identity** for the symmetry and the associator of cells, as
`CategoryTheory.BraidedCategory.hexagon_reverse` with `Iso.prod` in place of the whiskerings:
from `X × (Y × Z)` to `(Z × X) × Y`. -/
@[reassoc]
theorem prodComm_hexagon_reverse :
    inv (prodAssoc X Y Z) ≫ prodComm (X.prod Y) Z ≫ inv (prodAssoc Z X Y) =
      Iso.prod (𝟙 X) (prodComm Y Z) ≫ inv (prodAssoc X Z Y) ≫
        Iso.prod (prodComm X Z) (𝟙 Y) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [Iso.hom_prod_apply]

end Coherence

end PLCell

end SymplecticGeometry

end
