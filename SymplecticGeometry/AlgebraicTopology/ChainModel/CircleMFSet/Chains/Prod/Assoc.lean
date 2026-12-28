/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Assoc

/-!
# Associativity of the product of generators of equivariant chains

Let `Y`, `Y'` and `Y''` be circle MF-sets and `X`, `X'`, `X''` spaces with actions of `Circle`.
A generator `g` of the equivariant chains of `Y` on `X`, a generator `g'` of those of `Y'` on `X'`
and a generator `g''` of those of `Y''` on `X''` can be multiplied in two ways by
`SymplecticGeometry.CircleMFSet.EquivariantFamily.prod`: as `(g × g') × g''`, a generator of
`(Y.prod Y').prod Y''` on `(X × X') × X''`, and as `g × (g' × g'')`, a generator of
`Y.prod (Y'.prod Y'')` on `X × (X' × X'')`. Both have degree `p + q + r + 2` for generators of
degrees `p`, `q` and `r`, since each product adds a circle coordinate to the base cell.

The two agree once the first is pushed forward along the associator
`SymplecticGeometry.CircleMFSet.prodAssoc` of circle MF-sets and along the associator
`Homeomorph.prodAssoc` of the spaces
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`). At the index
of the generators the associator is the associator `SymplecticGeometry.CircleCell.prodAssoc` of
circle cells (`SymplecticGeometry.CircleMFSet.prodAssoc_hom_cellHom`), which is compatible with the
isomorphisms `SymplecticGeometry.CircleCell.prodTotalIso` that define the maps of products of
generators (`SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`): on a point
`(n, n', u, n'', v, w)` of the total cell, both products evaluate `g`, `g'` and `g''` at
`(n, u + v + w)`, `(n', v + w)` and `(n'', w)`.

This is the step on generators of the associativity of the product of equivariant chains of
Pardon [Pardon2016, §8.7]. The proof follows that of
`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetAssoc_prodMFSet`, the
same statement for a circle MF-set and two MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`: the image of
  the iterated product of generators `(g × g') × g''` under the associators is `g × (g' × g'')`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v v' v'' w w' w''

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {Y'' : CircleMFSet.{v''}}
  {X : Type w} [TopologicalSpace X] [MulAction Circle X] {X' : Type w'} [TopologicalSpace X']
  [MulAction Circle X'] {X'' : Type w''} [TopologicalSpace X''] [MulAction Circle X'']

namespace EquivariantFamily

/-- The image of the iterated product of generators
`EquivariantFamily.prod (EquivariantFamily.prod g g') g''` under the associator
`prodAssoc Y Y' Y''` of circle MF-sets and the associator `Homeomorph.prodAssoc` of spaces is the
product `EquivariantFamily.prod g (EquivariantFamily.prod g' g'')`, for generators `g`, `g'`, `g''`
of degrees `p`, `q`, `r`; both have degree `p + q + r + 2`. -/
theorem map_pushforward_prodAssoc_prod {p q r m k n : ℕ} (hm : p + q + 1 = m)
    (hn : m + r + 1 = n) (hk : q + r + 1 = k) (hn' : p + k + 1 = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (g'' : (Y''.equivariantFamily X'').Generator r) :
    (pushforward (prodAssoc Y Y' Y'').hom ((prod ((prod g g').cast hm) g'').cast hn)).map
      ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) =
      (prod g ((prod g' g'').cast hk)).cast hn' := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point is the image of a point `y` of the source under the isomorphism of total cells of
  -- the associator, at which the pushforward is the original generator.
  obtain ⟨y, rfl⟩ : ∃ y : (((Y.prod Y').prod Y'').circleCell ((g.idx, g'.idx), g''.idx)).total,
      CircleCell.Hom.totalIso (Hom.cellHom (prodAssoc Y Y' Y'').hom
      ((g.idx, g'.idx), g''.idx)) y = x := ⟨_, IsIso.inv_hom_id_apply _ x⟩
  refine (congrArg (fun z => ((Homeomorph.prodAssoc X X' X'') z.1, z.2))
    (pushforward_val_map_totalIso_apply (prodAssoc Y Y' Y'').hom
      ((prod ((prod g g').cast hm) g'').cast hn) y)).trans ?_
  simp only [prodAssoc_hom_spaceMap, Prod.mk.eta, MFSet.Family.Generator.cast_val, prod_val]
  rw [EquivariantCellMap.prod_map_apply, EquivariantCellMap.prod_map_apply]
  -- The associator of circle cells is compatible with the isomorphisms `prodTotalIso` through
  -- which both products of generators are evaluated.
  have key := ConcreteCategory.congr_hom
    (CircleCell.prodAssoc_totalIso_comp_prodTotalIso (Y.circleCell g.idx) (Y'.circleCell g'.idx)
      (Y''.circleCell g''.idx)) y
  simp only [CategoryTheory.comp_apply, PLCell.Iso.coe_prod, PLCell.coe_prodAssoc, Prod.map,
    CategoryTheory.id_apply, Equiv.prodAssoc_apply] at key
  rw [prodAssoc_hom_cellHom]
  refine Eq.trans ?_ (EquivariantCellMap.prod_map_apply (X := X) (X' := X' × X'') g.val
    (EquivariantCellMap.prod g'.val g''.val) _).symm
  rw [EquivariantCellMap.prod_map_apply (X := X') (X' := X'') g'.val g''.val]
  -- Both sides evaluate `g`, `g'` and `g''` at the three coordinates of `key`. They agree with
  -- the function below by the definitions of `Homeomorph.prodAssoc` and of the circle cells of
  -- products (`prod_circleCell`), which `rw` cannot apply inside the dependent points.
  exact (congrArg (fun t : (Y.circleCell g.idx).total × ((Y'.circleCell g'.idx).total ×
      (Y''.circleCell g''.idx).total) =>
    (((EquivariantCellMap.map (X := X) g.val t.1).1,
        ((EquivariantCellMap.map (X := X') g'.val t.2.1).1,
          (EquivariantCellMap.map (X := X'') g''.val t.2.2).1)),
      ((EquivariantCellMap.map (X := X) g.val t.1).2,
        ((EquivariantCellMap.map (X := X') g'.val t.2.1).2,
          (EquivariantCellMap.map (X := X'') g''.val t.2.2).2)))) key).symm

end EquivariantFamily

end CircleMFSet

end SymplecticGeometry

end
