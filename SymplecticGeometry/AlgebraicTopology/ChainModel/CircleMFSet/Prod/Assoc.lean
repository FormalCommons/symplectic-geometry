/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Base

/-!
# The associator of the product of circle MF-sets

For circle MF-sets `Y`, `Y'` and `Y''`, `SymplecticGeometry.CircleMFSet.prodAssoc Y Y' Y''` is
the isomorphism `(Y.prod Y').prod Y'' ≅ Y.prod (Y'.prod Y'')` of circle MF-sets. Its map of spaces
is the associator `Homeomorph.prodAssoc` of the spaces, which commutes with the diagonal actions;
its morphism of MF-sets of bases is `SymplecticGeometry.CircleMFSet.prodBaseAssoc`, and its shift
is `0`. At each index it is the associator `SymplecticGeometry.CircleCell.prodAssoc` of the circle
cells of the three coordinates (`SymplecticGeometry.CircleMFSet.prodAssoc_hom_cellHom`), so it
reassociates the cells of the bases and changes the circle coordinates by the shear
`(u, v) ↦ (u + v, v)`.

The associator is natural in the three factors
(`SymplecticGeometry.CircleMFSet.prodMap_prodMap_comp_prodAssoc_hom`): on spaces this is the
naturality of `Homeomorph.prodAssoc`, and on the MF-sets of bases it is the naturality of
`SymplecticGeometry.CircleMFSet.prodBaseAssoc`
(`SymplecticGeometry.CircleMFSet.prodBaseMap_prodMap_comp_prodBaseAssoc_hom`).

The forgetful functor carries the associator to the associator `MFSet.prodAssoc` of MF-sets,
through the comparisons `SymplecticGeometry.CircleMFSet.forgetProdIso`
(`SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodAssoc_hom`): at each index this is
`SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`.

The associator satisfies the pentagon identity
(`SymplecticGeometry.CircleMFSet.prodAssoc_pentagon`). On spaces this is the pentagon of
`Homeomorph.prodAssoc`, which holds by definition. On the MF-sets of bases
(`SymplecticGeometry.CircleMFSet.prodBaseAssoc_pentagon`) it is checked on points of cells: both
composites reassociate the points of the cells of the four bases in the same way, and turn the
three circle coordinates `u`, `v`, `w` into `w`, `w + v` and `w + v + u`, since the associators
and the identities have shift `0`.

This is the associativity of the product of $S^1$-MF-sets of Pardon [Pardon2016, §8.7], for the
circle MF-sets of `CircleMFSet/Basic.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodAssoc`: the associator of three circle MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.prodAssoc_hom_cellHom`: at each index, the associator is the
  associator of circle cells.
* `SymplecticGeometry.CircleMFSet.totalIso_cellHom_prodAssoc_hom_apply`: at each index, the
  isomorphism of total cells of the associator on points.
* `SymplecticGeometry.CircleMFSet.prodTotalIso_comp_prod_comp_prodAssoc`: at each index, the
  isomorphism of total cells of the associator is compatible with the isomorphisms
  `SymplecticGeometry.CircleCell.prodTotalIso`.
* `SymplecticGeometry.CircleMFSet.prodMap_prodMap_comp_prodAssoc_hom`: naturality of the
  associator.
* `SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodAssoc_hom`: the comparison with the
  forgetful functor respects the associators.
* `SymplecticGeometry.CircleMFSet.prodAssoc_pentagon`: the pentagon identity for the associator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v v' v''

section Assoc

variable (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'}) (Y'' : CircleMFSet.{v''})

/-- The **associator of the product of circle MF-sets**,
`(Y.prod Y').prod Y'' ≅ Y.prod (Y'.prod Y'')`. The morphism has the map of spaces
`Homeomorph.prodAssoc`, the morphism of MF-sets of bases `(prodBaseAssoc Y Y' Y'').hom` and shift
`0`; the inverse has the inverse homeomorphism, `(prodBaseAssoc Y Y' Y'').inv` and shift `0`. -/
-- Exposed so that, at an index, its map of spaces and its morphism of bases unfold to those of
-- `CircleCell.prodAssoc`, as `prodAssoc_hom_cellHom` states.
@[expose]
def prodAssoc : (Y.prod Y').prod Y'' ≅ Y.prod (Y'.prod Y'') :=
  isoOfBaseIso (Homeomorph.prodAssoc Y.space Y'.space Y''.space) (fun _ _ => rfl)
    (prodBaseAssoc Y Y' Y'') fun p n => by
      -- At `p`, this is the compatibility of the associator of the circle cells of the three
      -- coordinates of `p` with the maps to the spaces.
      have h := (CircleCell.prodAssoc (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
        (Y''.circleCell p.2)).map_baseIso_of_shift_eq_zero (n := n)
        (CircleCell.prodAssoc_shift_apply ..)
      rw [CircleCell.prodAssoc_baseIso] at h
      -- The circle cells of the products are the products of circle cells by definition
      -- (`prod_circleCell`).
      exact h

-- The morphisms are `isoOfBaseIso …`, whose lemmas do not apply here: the spaces and bases given
-- to it do not have the types of the products up to reducible unfolding. These are `rfl`, except
-- the shifts of the inverse, which are `-0` and given by `isoOfBaseIso_inv_shift_apply` as a term.
@[simp]
theorem prodAssoc_hom_spaceMap :
    Hom.spaceMap (prodAssoc Y Y' Y'').hom =
      (Homeomorph.prodAssoc Y.space Y'.space Y''.space).toContinuousMap :=
  (rfl)

@[simp]
theorem prodAssoc_hom_base : Hom.base (prodAssoc Y Y' Y'').hom = (prodBaseAssoc Y Y' Y'').hom :=
  (rfl)

@[simp]
theorem prodAssoc_hom_shift_apply (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι)
    (n : ((Y.prod Y').prodBase Y'').cell p) :
    Hom.shift (prodAssoc Y Y' Y'').hom p n = 0 :=
  (rfl)

-- Stated on points, since `prodAssoc_hom_base` cannot rewrite inside the dependently typed
-- isomorphisms of cells; a pre-lemma, as `prodMFSetAssoc_hom_base_iso_apply` in
-- `CircleMFSet/Prod/MFSet.lean`.
-- The equation is at the type of the right side: at the cell of the image of `p` under the
-- morphism of bases, which is that type only by unfolding, `simp` would rewrite the left side but
-- not close `a = a`.
@[simp↓]
theorem prodAssoc_hom_base_iso_apply (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι)
    (x : ((Y.prod Y').prodBase Y'').cell p) :
    @Eq ((Y.prodBase (Y'.prod Y'')).cell ((prodBaseAssoc Y Y' Y'').hom.map p))
      ((Hom.base (prodAssoc Y Y' Y'').hom).iso p x) ((prodBaseAssoc Y Y' Y'').hom.iso p x) :=
  (rfl)

@[simp]
theorem prodAssoc_inv_spaceMap :
    Hom.spaceMap (prodAssoc Y Y' Y'').inv =
      (Homeomorph.prodAssoc Y.space Y'.space Y''.space).symm.toContinuousMap :=
  (rfl)

@[simp]
theorem prodAssoc_inv_base : Hom.base (prodAssoc Y Y' Y'').inv = (prodBaseAssoc Y Y' Y'').inv :=
  (rfl)

@[simp]
theorem prodAssoc_inv_shift_apply (q : Y.base.ι × (Y'.base.ι × Y''.base.ι))
    (n : (Y.prodBase (Y'.prod Y'')).cell q) :
    Hom.shift (prodAssoc Y Y' Y'').inv q n = 0 :=
  isoOfBaseIso_inv_shift_apply ..

/-- At the index `p`, the associator of circle MF-sets is the associator
`CircleCell.prodAssoc` of the circle cells of the three coordinates of `p`. -/
theorem prodAssoc_hom_cellHom (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι) :
    Hom.cellHom (prodAssoc Y Y' Y'').hom p =
      CircleCell.prodAssoc (Y.circleCell p.1.1) (Y'.circleCell p.1.2) (Y''.circleCell p.2) :=
  CircleCell.hom_ext
    (by
      -- `(prodAssoc Y Y' Y'').hom` has the morphism of bases `prodBaseAssoc` by definition
      -- (`prodAssoc_hom_base`); the isomorphism of cells depends on it, so `rw` cannot replace it.
      rw [Hom.cellHom_baseIso, CircleCell.prodAssoc_baseIso]
      exact prodBaseAssoc_hom_iso Y Y' Y'' p)
    (funext fun n => by
      rw [Hom.cellHom_shift, CircleCell.prodAssoc_shift_apply, prodAssoc_hom_shift_apply])

/-- At the index `((i, j), k)`, the isomorphism of total cells of the associator sends the point
`(a, b, u, c, v, w)` to `(a, ((b, c), v), v + u, w)`: its isomorphism of bases reassociates the
points of the cells and adds the circle coordinate `v` to `u`, and its shift is `0`. -/
theorem totalIso_cellHom_prodAssoc_hom_apply (i : Y.base.ι) (j : Y'.base.ι) (k : Y''.base.ι)
    (a : Y.base.cell i) (b : Y'.base.cell j) (u : AddCircle (1 : ℝ)) (c : Y''.base.cell k)
    (v w : AddCircle (1 : ℝ)) :
    CircleCell.Hom.totalIso (Hom.cellHom (prodAssoc Y Y' Y'').hom ((i, j), k))
        ((((((a, b), u), c), v), w) : (((Y.prod Y').prod Y'').circleCell ((i, j), k)).total) =
      ((((a, ((b, c), v)), HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) v u), w) :
        ((Y.prod (Y'.prod Y'')).circleCell (i, (j, k))).total) := by
  rw [Hom.totalIso_cellHom_apply, prodAssoc_hom_shift_apply, prodAssoc_hom_base_iso_apply,
    prodBaseAssoc_hom_iso_apply]
  simp only [zero_add]
  -- The two sides differ only in the index of the cell that types them,
  -- `(prodBaseAssoc Y Y' Y'').hom.map ((i, j), k)` against `(i, (j, k))`, which agree by
  -- definition (`prodBaseAssoc_hom_map`).
  rfl

variable {Y Y' Y''} {Z : CircleMFSet.{v}} {Z' : CircleMFSet.{v'}} {Z'' : CircleMFSet.{v''}}

/-- **Naturality of the associator** of circle MF-sets: for `f : Y ⟶ Z`, `f' : Y' ⟶ Z'` and
`f'' : Y'' ⟶ Z''`, `((f × f') × f'') ≫ α = α ≫ (f × (f' × f''))`. -/
@[reassoc]
theorem prodMap_prodMap_comp_prodAssoc_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z') (f'' : Y'' ⟶ Z'') :
    prodMap (prodMap f f') f'' ≫ (prodAssoc Z Z' Z'').hom =
      (prodAssoc Y Y' Y'').hom ≫ prodMap f (prodMap f' f'') :=
  hom_ext
    -- On spaces, both ways send `((y, y'), y'')` to `(f y, (f' y', f'' y''))` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodAssoc_hom_base]
      exact prodBaseMap_prodMap_comp_prodBaseAssoc_hom f f' f'')

variable (Y Y' Y'')

/-- At an index `p`, the isomorphism of total cells of the associator `prodAssoc Y Y' Y''` is
compatible with the isomorphisms `CircleCell.prodTotalIso` and the associator of products of cells:
this is `CircleCell.prodAssoc_totalIso_comp_prodTotalIso` through `prodAssoc_hom_cellHom`. -/
theorem prodTotalIso_comp_prod_comp_prodAssoc (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι) :
    ((Y.prod Y').circleCell p.1).prodTotalIso (Y''.circleCell p.2) ≫
        ((Y.circleCell p.1.1).prodTotalIso (Y'.circleCell p.1.2)).prod
          (𝟙 (Y''.circleCell p.2).total) ≫
          PLCell.prodAssoc (Y.circleCell p.1.1).total (Y'.circleCell p.1.2).total
            (Y''.circleCell p.2).total =
      CircleCell.Hom.totalIso (Hom.cellHom (prodAssoc Y Y' Y'').hom p) ≫
        (Y.circleCell p.1.1).prodTotalIso ((Y'.prod Y'').circleCell (p.1.2, p.2)) ≫
          PLCell.Iso.prod (𝟙 (Y.circleCell p.1.1).total)
            ((Y'.circleCell p.1.2).prodTotalIso (Y''.circleCell p.2)) := by
  rw [prodAssoc_hom_cellHom]
  exact (CircleCell.prodAssoc_totalIso_comp_prodTotalIso (Y.circleCell p.1.1)
    (Y'.circleCell p.1.2) (Y''.circleCell p.2)).symm

/-- **The comparison with the forgetful functor respects the associators**: for circle MF-sets
`Y`, `Y'` and `Y''`, the comparison `forgetProdIso` for `(Y × Y') × Y''`, followed by the
comparison for `Y × Y'` on the first factor and the associator `MFSet.prodAssoc` of MF-sets, is
the forgetful image of the associator `prodAssoc Y Y' Y''`, followed by the comparison for
`Y × (Y' × Y'')` and the comparison for `Y' × Y''` on the second factor. -/
@[reassoc]
theorem forgetProdIso_hom_comp_prodAssoc_hom :
    (forgetProdIso (Y.prod Y') Y'').hom ≫ MFSet.prodMap (forgetProdIso Y Y').hom (𝟙 _) ≫
        (MFSet.prodAssoc (forget.obj Y) (forget.obj Y') (forget.obj Y'')).hom =
      forget.map (prodAssoc Y Y' Y'').hom ≫ (forgetProdIso Y (Y'.prod Y'')).hom ≫
        MFSet.prodMap (𝟙 _) (forgetProdIso Y' Y'').hom :=
  -- The two sides agree with those of the step up to the definitions of the isomorphisms of
  -- cells of the morphisms involved.
  MFSet.hom_hext (fun _ => rfl) fun p =>
    heq_of_eq (prodTotalIso_comp_prod_comp_prodAssoc Y Y' Y'' p)

end Assoc

section Pentagon

universe v'''

variable (Y₁ : CircleMFSet.{v}) (Y₂ : CircleMFSet.{v'}) (Y₃ : CircleMFSet.{v''})
  (Y₄ : CircleMFSet.{v'''})

/-- **The pentagon identity on the MF-sets of bases** of the associator of circle MF-sets: the two
ways from `(((Y₁ × Y₂) × Y₃) × Y₄)` to `Y₁ × (Y₂ × (Y₃ × Y₄))` on the MF-sets of bases agree. Both
send a point `(((n₁, n₂, u), n₃, v), n₄, w)` of a cell to
`((n₁, (n₂, (n₃, n₄, w), w + v)), w + v + u)`, since the shifts of the associators and of the
identities are `0`. -/
@[reassoc]
theorem prodBaseAssoc_pentagon :
    prodBaseMap (prodAssoc Y₁ Y₂ Y₃).hom (𝟙 Y₄) ≫ (prodBaseAssoc Y₁ (Y₂.prod Y₃) Y₄).hom ≫
        prodBaseMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom =
      (prodBaseAssoc (Y₁.prod Y₂) Y₃ Y₄).hom ≫ (prodBaseAssoc Y₁ Y₂ (Y₃.prod Y₄)).hom := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext_apply (fun _ => rfl) fun p x => heq_of_eq ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms, as in
  -- `prodBaseMap_prodMap_comp_prodBaseAssoc_hom`: their target cells are those of the composites
  -- only up to definitional equality, so `rw` fails.
  refine (MFSet.comp_iso_apply (prodBaseMap (prodAssoc Y₁ Y₂ Y₃).hom (𝟙 Y₄))
    ((prodBaseAssoc Y₁ (Y₂.prod Y₃) Y₄).hom ≫ prodBaseMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom) p
    x).trans ?_
  refine (MFSet.comp_iso_apply (prodBaseAssoc Y₁ (Y₂.prod Y₃) Y₄).hom
    (prodBaseMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom) _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseAssoc (Y₁.prod Y₂) Y₃ Y₄).hom
    (prodBaseAssoc Y₁ Y₂ (Y₃.prod Y₄)).hom p x).symm
  refine (congrArg (fun y => (prodBaseMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom).iso _
    ((prodBaseAssoc Y₁ (Y₂.prod Y₃) Y₄).hom.iso _ y))
    (prodBaseMap_iso_apply (prodAssoc Y₁ Y₂ Y₃).hom (𝟙 Y₄) p x)).trans ?_
  refine (congrArg ((prodBaseMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom).iso _)
    (prodBaseAssoc_hom_iso_apply _ _ _ _ _)).trans ?_
  refine (prodBaseMap_iso_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg ((prodBaseAssoc Y₁ Y₂ (Y₃.prod Y₄)).hom.iso _)
    (prodBaseAssoc_hom_iso_apply _ _ _ p x)).trans (prodBaseAssoc_hom_iso_apply _ _ _ _ _)).symm
  simp only [id_shift_apply, prodAssoc_hom_shift_apply, sub_zero, zero_add]
  -- The morphisms of bases of `prodAssoc` and of `𝟙` are `prodBaseAssoc` and `𝟙` by definition
  -- (`prodAssoc_hom_base`, `id_base`); the isomorphisms of cells depend on them, so these are
  -- stated at the morphisms of bases of the goal.
  have hα : (Hom.base (prodAssoc Y₁ Y₂ Y₃).hom).iso p.1 x.1.1 = _ :=
    prodBaseAssoc_hom_iso_apply Y₁ Y₂ Y₃ p.1 x.1.1
  have hid : (Hom.base (𝟙 Y₄)).iso p.2 x.1.2 = x.1.2 := MFSet.id_iso_apply Y₄.base p.2 x.1.2
  rw [hα, hid]
  refine Prod.ext (Prod.ext (MFSet.id_iso_apply Y₁.base _ _)
    (prodBaseAssoc_hom_iso_apply Y₂ Y₃ Y₄ _ _)) ?_
  -- The circle coordinates: `w + (v + u)` against `w + v + u`.
  exact (add_assoc (G := AddCircle (1 : ℝ)) _ _ _).symm

/-- **The pentagon identity** for the associator of circle MF-sets: the two ways of reassociating
`((Y₁ × Y₂) × Y₃) × Y₄` to `Y₁ × (Y₂ × (Y₃ × Y₄))` agree. On spaces this is the pentagon of
`Homeomorph.prodAssoc`, and on the MF-sets of bases it is `prodBaseAssoc_pentagon`. -/
@[reassoc]
theorem prodAssoc_pentagon :
    prodMap (prodAssoc Y₁ Y₂ Y₃).hom (𝟙 Y₄) ≫ (prodAssoc Y₁ (Y₂.prod Y₃) Y₄).hom ≫
        prodMap (𝟙 Y₁) (prodAssoc Y₂ Y₃ Y₄).hom =
      (prodAssoc (Y₁.prod Y₂) Y₃ Y₄).hom ≫ (prodAssoc Y₁ Y₂ (Y₃.prod Y₄)).hom :=
  hom_ext
    -- On spaces, both ways send `(((y₁, y₂), y₃), y₄)` to `(y₁, (y₂, (y₃, y₄)))` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodAssoc_hom_base]
      exact prodBaseAssoc_pentagon Y₁ Y₂ Y₃ Y₄)

end Pentagon

end CircleMFSet

end SymplecticGeometry

end
