/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Transfer
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.CrossProduct
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Orientation

/-!
# The transfer and the product of two equivariant chains

Let `Y` and `Y'` be circle MF-sets, `X` and `X'` spaces with actions of `Circle`, and `w` an
orientation of the model circle. This file compares two ways of going from an equivariant chain
of `Y` on `X` and an equivariant chain of `Y'` on `X'` to a chain of the MF-set
`forget.obj Y ⊗ forget.obj Y'`, the product of their MF-sets of total cells, on `X × X'`
[Pardon2016, §8.7]:

* take their product `SymplecticGeometry.CircleMFSet.intChainsCross`, an equivariant chain of
  `Y.prod Y'`, then its transfer `SymplecticGeometry.CircleMFSet.intTransfer`, a chain of the
  MF-set of total cells `forget.obj (Y.prod Y')`, and push it forward along the comparison
  `(SymplecticGeometry.CircleMFSet.forgetProdIso Y Y').hom`;
* take the transfers of both chains, then their cross product of chains of MF-sets
  `SymplecticGeometry.MFSet.intChainsCross`.

The product raises degrees by one and so does the transfer, so on generators `[g, z]` of degree
`p` and `[g', z']` of degree `q` both give a chain of degree `p + q + 2`, the summand of the same
generator
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward_circleShearShift_map_prod`).
The first gives it at the transport along `CircleCell.prodTotalIso` of the orientation
`((z ⊗ z') ⊗ w) ⊗ w`, the second at `(z ⊗ w) ⊗ (z' ⊗ w)`. The isomorphism `prodTotalIso` is
`(n, n', u, v) ↦ ((n, u + v), (n', v))`: the shear of the two circle coordinates fixes `w ⊗ w`,
and moving the first circle factor past the base cell of `g'`, of dimension `q`, gives the Koszul
sign `(-1) ^ q`
(`SymplecticGeometry.CircleCell.orientationEquiv_prodTotalIso_orientationProd_tmul`).
So the two composites differ by the sign `(-1) ^ q`, which is `1` when `q = 0`.

Over a commutative ring `R`, the comparison is stated in each pair of degrees, and on each summand
`(p, q)` of the tensor product `Y.chains X R ⊗ Y'.chains X' R` through
`HomologicalComplex.ιTensorObj`: the product and the transfer land in truncations
`ChainComplex.truncate`, and there is no map from the tensor product of two truncations to the
truncation of a tensor product with which to state it as an equality of maps of complexes; the
sign also depends on the summand.

## Main results

* `SymplecticGeometry.CircleMFSet.intChainsPushforward_intTransfer_intChainsCross_tmul`: the
  comparison over `ℤ` on two generators.
* `SymplecticGeometry.CircleMFSet.intChainsPushforward_comp_intTransfer_comp_intChainsCross`: the
  same, as an equality of linear maps.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_f_comp_transfer_f_comp_chainsCross`: the same
  over a commutative ring `R`, in each pair of degrees.
* `SymplecticGeometry.CircleMFSet.ιTensorObj_chainsProd_transfer_chainsPushforward_f`: the same
  over `R` on the summands of the tensor product of complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe v v' w w'

namespace CircleMFSet

open MFSet.Family

section Int

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']

/-- The generator of the transfer of a product of equivariant generators `g` and `g'`, pushed
forward along the comparison `forgetProdIso Y Y'`, is the product of the generators of the
transfers of `g` and of `g'`. Both have the index `(g.idx, g'.idx)`, and both maps send a point
`((n, u), (n', v))` to the pair of the first components of `g` at `(n, u)` and of `g'` at
`(n', v)`. -/
theorem EquivariantFamily.pushforward_circleShearShift_map_prod {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q) :
    MFSet.CellMapFamily.pushforward (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet)
        (forgetProdIso Y Y').hom
        (((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).map
          ((Y.prod Y').equivariantFamilyFst (X × X'))).circleShearShift =
      (MFSet.CellMapFamily.prod (g.map (Y.equivariantFamilyFst X)).circleShearShift
        (g'.map (Y'.equivariantFamilyFst X')).circleShearShift).cast (by omega) := by
  refine MFSet.CellMapFamily.generator_ext rfl fun x => ?_
  have e : (Y.circleCell g.idx).prodTotalIso (Y'.circleCell g'.idx)
      (inv ((forgetProdIso Y Y').hom.iso (g.idx, g'.idx)) x) = x :=
    IsIso.inv_hom_id_apply ((forgetProdIso Y Y').hom.iso (g.idx, g'.idx)) x
  refine (MFSet.CellMapFamily.pushforward_val_apply _ _ _).trans ?_
  refine (equivariantFamilyFst_app_apply (Y := Y.prod Y') (X := X × X') (g.idx, g'.idx)
    ((EquivariantFamily.prod g g').cast _).val _).trans ?_
  refine (congrArg Prod.fst (EquivariantCellMap.prod_map_apply g.val g'.val _)).trans ?_
  rw [eqToHom_refl, CategoryTheory.id_apply, MFSet.Family.Generator.cast_val]
  refine Eq.trans ?_ (MFSet.CellMapFamily.prod_val_apply
    (g.map (Y.equivariantFamilyFst X)).circleShearShift
    (g'.map (Y'.equivariantFamilyFst X')).circleShearShift x).symm
  exact (congrArg (fun y : (Y.circleCell g.idx).total.prod (Y'.circleCell g'.idx).total =>
    ((EquivariantCellMap.map (X := X) g.val y.1).1,
      (EquivariantCellMap.map (X := X') g'.val y.2).1)) e).trans
    (Prod.ext (equivariantFamilyFst_app_apply g.idx g.val x.1).symm
      (equivariantFamilyFst_app_apply g'.idx g'.val x.2).symm)

-- `forget.obj Y` is `Y.toMFSet` by definition, and the monoidal product of MF-sets is their
-- product. The statements below give the pushforward along `forgetProdIso Y Y'` its source
-- `(Y.prod Y').toMFSet` and its target `Y.toMFSet.prod Y'.toMFSet`, the MF-sets of the chains that
-- the transfer and the cross product of chains of MF-sets take values in, so that both sides have
-- the same types up to syntax.

/-- **The transfer and the product of two equivariant chains**, on generators: the transfer of
the product of `[g, z]` of degree `p` and `[g', z']` of degree `q`, pushed forward along the
comparison `forgetProdIso Y Y'`, is `(-1) ^ q` times the cross product of chains of MF-sets of
the transfers of `[g, z]` and of `[g', z']`. -/
theorem intChainsPushforward_intTransfer_intChainsCross_tmul (w : PLCell.circle.orientation ⊤)
    {p q n : ℕ} (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    MFSet.intChainsPushforward (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet)
        (X := X × X') (forgetProdIso Y Y').hom (n + 1 + 1)
        (intTransfer (X × X') w (n + 1) (intChainsCross Y Y' X X' w p q n h
          ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
            (Y'.equivariantFamily X').intChainsLof g' z'))) =
      (-1 : ℤ) ^ q • MFSet.intChainsCross Y.toMFSet Y'.toMFSet X X' (p + 1) (q + 1) (n + 1 + 1)
        (by omega)
        (intTransfer X w p ((Y.equivariantFamily X).intChainsLof g z) ⊗ₜ
          intTransfer X' w q ((Y'.equivariantFamily X').intChainsLof g' z')) := by
  refine (congrArg (fun x => MFSet.intChainsPushforward (Y := (Y.prod Y').toMFSet)
    (Z := Y.toMFSet.prod Y'.toMFSet) (X := X × X') (forgetProdIso Y Y').hom (n + 1 + 1)
    (intTransfer (X × X') w (n + 1) x)) (intChainsCross_tmul w h g g' z z')).trans ?_
  refine (congrArg (MFSet.intChainsPushforward (Y := (Y.prod Y').toMFSet)
    (Z := Y.toMFSet.prod Y'.toMFSet) (X := X × X') (forgetProdIso Y Y').hom (n + 1 + 1))
    (intTransfer_intChainsLof w _ _)).trans ?_
  refine (MFSet.intChainsPushforward_intChainsLof _ _ _).trans ?_
  have hr := (congrArg₂ (fun a b => MFSet.intChainsCross Y.toMFSet Y'.toMFSet X X' (p + 1)
    (q + 1) (n + 1 + 1) (by omega) (a ⊗ₜ b)) (intTransfer_intChainsLof w g z)
    (intTransfer_intChainsLof w g' z')).trans
    (MFSet.intChainsCross_tmul (by omega) (g.map (Y.equivariantFamilyFst X)).circleShearShift
      (g'.map (Y'.equivariantFamilyFst X')).circleShearShift
      ((Y.base.cell g.idx).orientationProdCircle w z)
      ((Y'.base.cell g'.idx).orientationProdCircle w z'))
  refine Eq.trans ?_ ((congrArg ((-1 : ℤ) ^ q • ·) hr).trans (map_zsmul _ _ _).symm).symm
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.pushforward_circleShearShift_map_prod h g g') (heq_of_eq ?_)
  -- The isomorphism of cells of the comparison is `CircleCell.prodTotalIso`.
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (forgetProdIso_hom_iso Y Y' (g.idx, g'.idx)) _
    (CircleCell.prodTotalIso_idxIso_apply_mk _ _ ⊤ ⊤ ⊤ ⊤)) _).trans ?_
  refine (congrArg (PLCell.Iso.orientationEquiv _ _)
    (PLCell.orientationProdCircle_apply _ w _)).trans ?_
  refine (CircleCell.orientationEquiv_prodTotalIso_orientationProd_tmul (Y.circleCell g.idx)
    (Y'.circleCell g'.idx) ⊤ ⊤ z z' w w).trans ?_
  rw [PLCell.orientationProdCircle_apply, PLCell.orientationProdCircle_apply]
  -- The base cells of the circle cells are the base cells of `Y` and `Y'`, and the cells of
  -- `Y.toMFSet` and `Y'.toMFSet` are their products with the circle, by definition.
  exact congrArg (fun k : ℕ => (-1 : ℤ) ^ k • _) g'.dim_top

/-- **The transfer and the product of two equivariant chains** over `ℤ`: on chains of degrees `p`
and `q`, the product `intChainsCross` followed by the transfer and the pushforward along the
comparison `forgetProdIso Y Y'` is `(-1) ^ q` times the tensor product of the transfers followed
by the cross product of chains of MF-sets `MFSet.intChainsCross`. -/
theorem intChainsPushforward_comp_intTransfer_comp_intChainsCross
    (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    MFSet.intChainsPushforward (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet)
        (X := X × X') (forgetProdIso Y Y').hom (n + 1 + 1) ∘ₗ
        intTransfer (X × X') w (n + 1) ∘ₗ intChainsCross Y Y' X X' w p q n h =
      (-1 : ℤ) ^ q • (MFSet.intChainsCross Y.toMFSet Y'.toMFSet X X' (p + 1) (q + 1) (n + 1 + 1)
        (by omega) ∘ₗ TensorProduct.map (intTransfer X w p) (intTransfer X' w q)) := by
  refine MFSet.Family.intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul]
  exact intChainsPushforward_intTransfer_intChainsCross_tmul w h g g' z z'

end Int

/-! ### Over a commutative ring -/

section Ring

universe t

-- As for `SymplecticGeometry.CircleMFSet.transfer`, whose chains over `R` need the space in a
-- universe that contains that of the circle MF-set, the circle MF-sets are in `Type` here.
variable {Y Y' : CircleMFSet.{0}} {X : Type w} {X' : Type w'} [TopologicalSpace X]
  [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X'] {R : Type t} [CommRing R]

/-- **The transfer and the product of two equivariant chains** over a commutative ring `R`: on
chains of degrees `p` and `q`, the product `chainsCross` followed by the transfer and the
pushforward along the comparison `forgetProdIso Y Y'` is `(-1) ^ q` times the tensor product of
the transfers followed by the cross product of chains of MF-sets `MFSet.chainsCross`. -/
theorem chainsPushforward_f_comp_transfer_f_comp_chainsCross (w : PLCell.circle.orientation ⊤)
    (p q n : ℕ) (h : p + q = n) :
    ((MFSet.chainsPushforward (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet) (X × X')
        R (forgetProdIso Y Y').hom).f (n + 1 + 1)).hom ∘ₗ
        ((transfer (X × X') R w).f (n + 1)).hom ∘ₗ chainsCross Y Y' X X' R w p q n h =
      (-1 : ℤ) ^ q • (MFSet.chainsCross Y.toMFSet Y'.toMFSet X X' R (p + 1) (q + 1) (n + 1 + 1)
        (by omega) ∘ₗ
          TensorProduct.map ((transfer X R w).f p).hom ((transfer X' R w).f q).hom) := by
  refine MFSet.Family.chains_tensor_hom_ext fun a b => ?_
  have e := LinearMap.congr_fun
    (intChainsPushforward_comp_intTransfer_comp_intChainsCross w p q n h) (a ⊗ₜ b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul] at e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, chainsCross_tmul_tmul, transfer_f, transfer_f, transfer_f,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, MFSet.chainsCross_tmul_tmul]
  rw [← tmul_smul, ← e]
  exact (MFSet.chainsPushforward_f_apply (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet)
    (X := X × X') (forgetProdIso Y Y').hom (n + 1 + 1) _).trans (LinearMap.baseChange_tmul _ _ _)

end Ring

/-! Mathlib's monoidal structure on `ModuleCat.{t} R` needs the modules in the universe of `R`,
so here the spaces of the circle MF-sets and the spaces `X` and `X'` are in `Type`, as for
`SymplecticGeometry.CircleMFSet.chainsProd`. -/

section RingComplex

universe t

variable {Y Y' : CircleMFSet.{0}} {X X' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] {R : Type t} [CommRing R]

/-- **The transfer and the product of two equivariant chains**, on the summand of degrees
`(p, q)` of the tensor product of complexes `Y.chains X R ⊗ Y'.chains X' R`: the product
`chainsProd` followed by the transfer and the pushforward along the comparison
`forgetProdIso Y Y'` is `(-1) ^ q` times the tensor product of the transfers, followed by the
inclusion of the summand of degrees `(p + 1, q + 1)` and the cross product of chains of MF-sets
`MFSet.chainsProd`. -/
theorem ιTensorObj_chainsProd_transfer_chainsPushforward_f (w : PLCell.circle.orientation ⊤)
    (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (Y'.chains X' R) p q n h ≫
        (chainsProd Y Y' X X' R w).f n ≫ (transfer (X × X') R w).f (n + 1) ≫
          (MFSet.chainsPushforward (Y := (Y.prod Y').toMFSet) (Z := Y.toMFSet.prod Y'.toMFSet)
            (X × X') R (forgetProdIso Y Y').hom).f (n + 1 + 1) =
      (-1 : ℤ) ^ q • (((transfer X R w).f p ⊗ₘ (transfer X' R w).f q) ≫
        HomologicalComplex.ιTensorObj (Y.toMFSet.chains X R) (Y'.toMFSet.chains X' R) (p + 1)
          (q + 1) (n + 1 + 1) (by omega) ≫
        (MFSet.chainsProd Y.toMFSet Y'.toMFSet X X' R).f (n + 1 + 1)) := by
  rw [ιTensorObj_chainsProd_f_assoc, MFSet.ιTensorObj_chainsProd_f]
  ext : 1
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zsmul,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_tensorHom, LinearMap.comp_assoc]
  exact chainsPushforward_f_comp_transfer_f_comp_chainsCross w p q n h

end RingComplex

end CircleMFSet

end SymplecticGeometry

end
