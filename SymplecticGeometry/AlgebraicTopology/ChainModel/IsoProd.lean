/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod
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
-- apply at `(X.prod Y).Idx`, as for `prodComm_idxIso` in `Cell/Prod.lean`. `coe_prod` is not
-- `@[simp]` either: `simp` rewrites the inner `f.prod g p` first, and the outer map is then left
-- facing `Prod.map f g p`, so `Iso.symm_apply_apply` no longer applies. The `@[simp]` lemmas below
-- give the coordinates of the images instead, and `prod_apply_prod_apply` and `prod_comp_prod`
-- compose two products applied in turn and as functions; with `self_trans_symm`, `symm_trans_self`
-- and `refl_prod_refl` they close the round trips in the forms that `prod_symm` and `symm_symm`
-- leave, such as `⇑(f.prod g).symm ∘ ⇑(f.prod g) = id`, and with the `*_cancel_right`
-- lemmas the nested ones, such as `(f'.prod g').symm (f'.prod g' (f.prod g p)) = f.prod g p`.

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

/-- Applying two products of isomorphisms of cells in turn is applying the product of the
composites. -/
@[simp]
theorem prod_apply_prod_apply (f : Iso X X') (g : Iso Y Y') (f' : Iso X' X'') (g' : Iso Y' Y'')
    (p : X.prod Y) : f'.prod g' (f.prod g p) = (f.trans f').prod (g.trans g') p := by
  rw [← trans_apply, prod_trans]

/-- The composite of two products of isomorphisms of cells, as functions, is the product of the
composites. -/
@[simp]
theorem prod_comp_prod (f : Iso X X') (g : Iso Y Y') (f' : Iso X' X'') (g' : Iso Y' Y'') :
    ⇑(f'.prod g') ∘ ⇑(f.prod g) = ⇑((f.trans f').prod (g.trans g')) := by
  rw [← prod_trans, coe_trans]

end Iso

end PLCell

end SymplecticGeometry

end
