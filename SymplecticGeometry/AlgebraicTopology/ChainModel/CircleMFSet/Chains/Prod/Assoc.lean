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
of the generators, the isomorphism of total cells of the associator sends a point
`(n, n', u, n'', v, w)` to `(n, (n', n'', v), v + u, w)`, since its isomorphism of bases is
`SymplecticGeometry.CircleCell.prodAssocBaseIso` and its shift is `0`. Evaluating the products on
explicit points (`SymplecticGeometry.CircleMFSet.EquivariantFamily.prod_val_map_apply_mk`), both
evaluate `g`, `g'` and `g''` at `(n, u + v + w)`, `(n', v + w)` and `(n'', w)`, as
`SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso_apply` states for the
isomorphisms `SymplecticGeometry.CircleCell.prodTotalIso` of the circle cells.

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
  obtain ⟨⟨⟨a, ⟨⟨b, c⟩, v⟩⟩, s⟩, w⟩ := x
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point `((a, ((b, c), v)), s, w)` is the image of `((((a, b), s - v), c), v, w)` under the
  -- isomorphism of total cells of the associator, whose base isomorphism is
  -- `CircleCell.prodAssocBaseIso` and whose shift is `0`.
  have hx : CircleCell.Hom.totalIso (Hom.cellHom (prodAssoc Y Y' Y'').hom
        ((g.idx, g'.idx), g''.idx))
        ((((((a, b), HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) s v), c), v), w) :
          (((Y.prod Y').prod Y'').circleCell ((g.idx, g'.idx), g''.idx)).total) =
      ((((a, ((b, c), v)), s), w) : ((Y.prod (Y'.prod Y'')).circleCell
        (g.idx, (g'.idx, g''.idx))).total) := by
    -- The morphism of bases of the associator is `prodBaseAssoc` by definition
    -- (`prodAssoc_hom_base`); the isomorphism of cells depends on it, so `rw` cannot replace it.
    have hα : (Hom.base (prodAssoc Y Y' Y'').hom).iso ((g.idx, g'.idx), g''.idx) _ = _ :=
      prodBaseAssoc_hom_iso_apply Y Y' Y'' ((g.idx, g'.idx), g''.idx)
        (((((a, b), HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) s v), c), v))
    rw [Hom.totalIso_cellHom_apply, prodAssoc_hom_shift_apply, hα]
    simp only [add_sub_cancel, zero_add]
    -- The two sides differ only in the index of the cell that types them,
    -- `(Hom.base (prodAssoc Y Y' Y'').hom).map _` against `(g.idx, (g'.idx, g''.idx))`, which
    -- agree by definition.
    rfl
  refine (congrArg (fun z => ((Homeomorph.prodAssoc X X' X'') z.1, z.2))
    ((congrArg (EquivariantCellMap.map (X := (X × X') × X'') (pushforward
      (prodAssoc Y Y' Y'').hom ((prod ((prod g g').cast hm) g'').cast hn)).val) hx.symm).trans
        (pushforward_val_map_totalIso_apply _ _ _))).trans ?_
  simp only [prodAssoc_hom_spaceMap, MFSet.Family.Generator.cast_val]
  rw [prod_val_map_apply_mk ((prod g g').cast hm) g'' ((a, b), _) c v w,
    MFSet.Family.Generator.cast_val, prod_val_map_apply_mk g g' a b _ _]
  refine Eq.trans ?_ (prod_val_map_apply_mk g ((prod g' g'').cast hk) a ((b, c), v) s w).symm
  rw [MFSet.Family.Generator.cast_val, prod_val_map_apply_mk g' g'' b c v w]
  rw [← add_assoc, sub_add_cancel]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Homeomorph.coe_toContinuousMap,
    ← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_apply]
  -- `simp` leaves `Equiv.prodAssoc_apply` unapplied at the points of the spaces of the circle
  -- cells; it is applied as a term.
  exact congrArg (Prod.mk _) (Equiv.prodAssoc_apply _ _ _ _)

end EquivariantFamily

end CircleMFSet

end SymplecticGeometry

end
