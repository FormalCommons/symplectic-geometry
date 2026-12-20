/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell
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

## Main definitions

* `SymplecticGeometry.PLCell.Iso.prod`: the product of two isomorphisms of cells.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

namespace SymplecticGeometry

universe u

namespace PLCell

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
-- apply at the type `(X.prod Y).Idx`, as for `prodComm_idxIso` in `Cell.lean`. `coe_prod` is not
-- `@[simp]` either: `simp` rewrites the inner `f.prod g p` first, and the outer map is then left
-- facing `Prod.map f g p`, so `Iso.symm_apply_apply` no longer applies. The `@[simp]` lemmas below
-- give the coordinates of the images instead, and `symm_prod_symm_apply_prod_apply`,
-- `prod_apply_symm_prod_symm_apply` and, for a factor that is itself an inverse,
-- `symm_prod_apply_prod_symm_apply` and `prod_symm_apply_symm_prod_apply` close the round trips in
-- the forms that `prod_symm` and `symm_symm` leave.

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

@[simp]
theorem prod_symm (f : Iso X X') (g : Iso Y Y') : (f.prod g).symm = f.symm.prod g.symm := by
  apply toPLHomeomorph_injective
  rw [symm_toPLHomeomorph, prod_toPLHomeomorph, prod_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.prod_symm, symm_toPLHomeomorph, symm_toPLHomeomorph]

/-- The inverse of a product of isomorphisms of cells undoes it: the form that the `@[simp]`
lemma `prod_symm` gives to `(f.prod g).symm (f.prod g p) = p`. -/
@[simp]
theorem symm_prod_symm_apply_prod_apply (f : Iso X X') (g : Iso Y Y') (p : X.prod Y) :
    f.symm.prod g.symm (f.prod g p) = p := by
  rw [← prod_symm, symm_apply_apply]

/-- A product of isomorphisms of cells undoes its inverse: the form that the `@[simp]` lemma
`prod_symm` gives to `f.prod g ((f.prod g).symm p) = p`. -/
@[simp]
theorem prod_apply_symm_prod_symm_apply (f : Iso X X') (g : Iso Y Y') (p : X'.prod Y') :
    f.prod g (f.symm.prod g.symm p) = p := by
  rw [← prod_symm, apply_symm_apply]

/-- The round trip through a product of isomorphisms of cells whose second factor is inverted:
the form that `prod_symm` and `symm_symm` give to `(f.prod g.symm).symm (f.prod g.symm p) = p`
and to `f.symm.prod g ((f.symm.prod g).symm p) = p`. -/
@[simp]
theorem symm_prod_apply_prod_symm_apply (f : Iso X X') (g : Iso Y Y') (p : X.prod Y') :
    f.symm.prod g (f.prod g.symm p) = p := by
  simpa only [prod_symm, symm_symm] using symm_prod_symm_apply_prod_apply f g.symm p

/-- The round trip through a product of isomorphisms of cells whose first factor is inverted:
the form that `prod_symm` and `symm_symm` give to `(f.symm.prod g).symm (f.symm.prod g p) = p`
and to `f.prod g.symm ((f.prod g.symm).symm p) = p`. -/
@[simp]
theorem prod_symm_apply_symm_prod_apply (f : Iso X X') (g : Iso Y Y') (p : X'.prod Y) :
    f.prod g.symm (f.symm.prod g p) = p := by
  simpa only [prod_symm, symm_symm] using symm_prod_symm_apply_prod_apply f.symm g p

@[simp]
theorem refl_prod_refl (X Y : PLCell.{u}) :
    (Iso.refl X).prod (Iso.refl Y) = Iso.refl (X.prod Y) :=
  toPLHomeomorph_injective <|
    (congrArg₂ OrderedTriangulation.PLHomeomorph.prod (refl_toPLHomeomorph X)
      (refl_toPLHomeomorph Y)).trans
      ((OrderedTriangulation.PLHomeomorph.refl_prod_refl _ _).trans
        (refl_toPLHomeomorph (X.prod Y)).symm)

@[simp]
theorem prod_trans (f : Iso X X') (g : Iso Y Y') (f' : Iso X' X'') (g' : Iso Y' Y'') :
    (f.prod g).trans (f'.prod g') = (f.trans f').prod (g.trans g') :=
  toPLHomeomorph_injective <| (trans_toPLHomeomorph _ _).trans <|
    (OrderedTriangulation.PLHomeomorph.prod_trans _ _ _ _).trans
      (congrArg₂ OrderedTriangulation.PLHomeomorph.prod (trans_toPLHomeomorph f f')
        (trans_toPLHomeomorph g g')).symm

end Iso

end PLCell

end SymplecticGeometry

end
