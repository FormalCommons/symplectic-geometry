/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Transfer
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.CrossProduct
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# The transfer and the cross product with chains of MF-sets

Let `Y` be a circle MF-set, `X` a space with an action of `Circle`, `M` an MF-set and `X'` a
space on which `Circle` acts trivially. This file compares two ways of going from an equivariant
chain of `Y` on `X` and a chain of `M` on `X'` to a chain of the MF-set `(forget.obj Y).prod M`
on `X × X'` [Pardon2016, §8.7]:

* take the cross product `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet`, an equivariant
  chain of `Y.prodMFSet M`, then its transfer `SymplecticGeometry.CircleMFSet.intTransfer`, a
  chain of the MF-set of total cells `forget.obj (Y.prodMFSet M)`, and push it forward along the
  comparison `(SymplecticGeometry.CircleMFSet.forgetProdMFSetIso Y M).hom`;
* take the transfer of the equivariant chain, a chain of `forget.obj Y`, then the cross product of
  chains of MF-sets `SymplecticGeometry.MFSet.intChainsCross` with the chain of `M`.

On generators `[g, z]` of degree `p` and `[g', z']` of degree `q`, both give the summand of the
same generator of degree `p + q + 1`. The first gives it at the transport along
`PLCell.prodRightComm` of the orientation `(z ⊗ z') ⊗ w`, the second at `(z ⊗ w) ⊗ z'`, where `w`
is the orientation of the model circle that the transfer uses. Moving the circle factor past the
cell of `M`, of dimension `q`, gives the Koszul sign `(-1) ^ q`
(`SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_orientationProd_tmul`), so the two
composites differ by that sign.

The comparison over a commutative ring `R` is stated on each summand `(p, q)` of the tensor
product `Y.chains X R ⊗ M.chains X' R`, through `HomologicalComplex.ιTensorObj`: the transfer
lands in the truncation `ChainComplex.truncate` of the chains of the MF-set of total cells, and
there is no map from the tensor product of a truncation with a complex to the truncation of their
tensor product to state it as an equality of maps of complexes.

## Main results

* `SymplecticGeometry.CircleMFSet.intChainsPushforward_comp_intTransfer_comp_intChainsCrossMFSet`:
  the comparison over `ℤ`, as an equality of linear maps.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_f_comp_transfer_f_comp_chainsCrossMFSet`: the
  same over a commutative ring `R`, in each bidegree.
* `SymplecticGeometry.CircleMFSet.ιTensorObj_chainsProdMFSet_transfer_chainsPushforward_f`: the
  same over `R` on the summands of the tensor product of complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe w w'

namespace CircleMFSet

variable {Y : CircleMFSet.{0}} {M : MFSet.{0}} {X : Type w} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type w'} [TopologicalSpace X'] [MulAction Circle X']

/-- The generator of the transfer of a product of generators, pushed forward along the
comparison `forgetProdMFSetIso Y M`, is the product of the generator of the transfer of the first
factor with the second factor. Both have the index `(g.idx, g'.idx)`, and both maps send a point
`((x, u), y)` to the pair of the first component of `g` at `(x, u)` and of `g'` at `y`. -/
theorem EquivariantFamily.pushforward_circleShearShift_map_prodMFSet
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (M.cellMapFamily X').Generator q) :
    MFSet.CellMapFamily.pushforward (forgetProdMFSetIso Y M).hom
        (((prodMFSet hX' g g').cast h).map
          ((Y.prodMFSet M).equivariantFamilyFst (X × X'))).circleShearShift =
      (MFSet.CellMapFamily.prod (g.map (Y.equivariantFamilyFst X)).circleShearShift g').cast
        (by omega) := by
  refine MFSet.CellMapFamily.generator_ext rfl fun x => ?_
  obtain ⟨⟨a, u⟩, b⟩ := x
  have e : inv ((Y.circleCell g.idx).prodCellTotalIso (M.cell g'.idx)) ((a, u), b) =
      ((a, b), u) := by
    rw [← CircleCell.prodCellTotalIso_apply (Y.circleCell g.idx) (M.cell g'.idx) ((a, b), u)]
    exact IsIso.hom_inv_id_apply _ _
  refine (MFSet.CellMapFamily.pushforward_val_apply _ _ _).trans ?_
  refine (congrArg (((prodMFSet hX' g g').cast h).map
    ((Y.prodMFSet M).equivariantFamilyFst (X × X'))).circleShearShift.val e).trans ?_
  refine (equivariantFamilyFst_app_apply (Y := Y.prodMFSet M) (X := X × X') (g.idx, g'.idx)
    ((prodMFSet hX' g g').cast h).val ((a, b), u)).trans ?_
  refine (congrArg Prod.fst (prodMFSet_val_map_apply_mk hX' g g' a b u)).trans ?_
  rw [eqToHom_refl, CategoryTheory.id_apply, MFSet.Family.Generator.cast_val]
  refine Eq.trans ?_ (MFSet.CellMapFamily.prod_val_apply
    (g.map (Y.equivariantFamilyFst X)).circleShearShift g' ((a, u), b)).symm
  exact Prod.ext (equivariantFamilyFst_app_apply g.idx g.val (a, u)).symm rfl

-- `forget.obj Y` is `Y.toMFSet` by definition. The statements below give the pushforward along
-- `forgetProdMFSetIso Y M` its source `(Y.prodMFSet M).toMFSet` and target `Y.toMFSet.prod M`,
-- the MF-sets of the chains that the transfer and the cross products take values in, so that the
-- two sides and the composites have the same types up to syntax and `rw` can work in them.

/-- **The transfer and the cross product with chains of MF-sets**, on generators: the transfer of
the cross product of `[g, z]` of degree `p` with `[g', z']` of degree `q`, pushed forward along
the comparison `forgetProdMFSetIso Y M`, is `(-1) ^ q` times the cross product of chains of
MF-sets of the transfer of `[g, z]` with `[g', z']`. -/
theorem intChainsPushforward_intTransfer_intChainsCrossMFSet_tmul (w : PLCell.circle.orientation ⊤)
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (M.cellMapFamily X').Generator q)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (M.cell g'.idx).orientation ⊤) :
    MFSet.intChainsPushforward (Y := (Y.prodMFSet M).toMFSet) (Z := Y.toMFSet.prod M) (X := X × X')
        (forgetProdMFSetIso Y M).hom (n + 1)
        (intTransfer (X × X') w n (intChainsCrossMFSet Y M X X' hX' p q n h
          (MFSet.Family.intChainsLof g z ⊗ₜ MFSet.Family.intChainsLof g' z'))) =
      (-1 : ℤ) ^ q • MFSet.intChainsCross Y.toMFSet M X X' (p + 1) q (n + 1) (by omega)
        (intTransfer X w p (MFSet.Family.intChainsLof g z) ⊗ₜ MFSet.Family.intChainsLof g' z') := by
  refine (congrArg (fun x => MFSet.intChainsPushforward (Y := (Y.prodMFSet M).toMFSet)
    (Z := Y.toMFSet.prod M) (X := X × X') (forgetProdMFSetIso Y M).hom (n + 1)
    (intTransfer (X × X') w n x)) (intChainsCrossMFSet_tmul hX' h g g' z z')).trans ?_
  refine (congrArg (MFSet.intChainsPushforward (Y := (Y.prodMFSet M).toMFSet)
    (Z := Y.toMFSet.prod M) (X := X × X') (forgetProdMFSetIso Y M).hom (n + 1))
    (intTransfer_intChainsLof w _ _)).trans ?_
  refine (MFSet.intChainsPushforward_intChainsLof _ _ _).trans ?_
  have hr := (congrArg (fun x => MFSet.intChainsCross Y.toMFSet M X X' (p + 1) q (n + 1)
    (by omega) (x ⊗ₜ MFSet.Family.intChainsLof g' z')) (intTransfer_intChainsLof w g z)).trans
    (MFSet.intChainsCross_tmul (by omega) (g.map (Y.equivariantFamilyFst X)).circleShearShift g'
      ((Y.base.cell g.idx).orientationProdCircle w z) z')
  refine Eq.trans ?_ ((congrArg ((-1 : ℤ) ^ q • ·) hr).trans (map_zsmul _ _ _).symm).symm
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.pushforward_circleShearShift_map_prodMFSet hX' h g g') (heq_of_eq ?_)
  -- The isomorphism of cells of the comparison is `PLCell.prodRightComm`, which moves the circle
  -- factor past the cell of `M`.
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    ((forgetProdMFSetIso_hom_iso Y M (g.idx, g'.idx)).trans
      (CircleCell.prodCellTotalIso_def (Y.circleCell g.idx) (M.cell g'.idx))) _
    (PLCell.prodRightComm_idxIso_apply_mk (⊤ : (Y.base.cell g.idx).Idx) (⊤ : (M.cell g'.idx).Idx)
      (⊤ : PLCell.circle.Idx))) _).trans ?_
  refine (congrArg (PLCell.Iso.orientationEquiv _ _)
    (PLCell.orientationProdCircle_apply _ w _)).trans ?_
  refine (PLCell.orientationEquiv_prodRightComm_orientationProd_tmul _ _ _ z z' w).trans ?_
  have hs : (-1 : ℤ) ^ ((M.cell g'.idx).dim ⊤ * PLCell.circle.dim ⊤) = (-1) ^ q := by
    rw [g'.dim_top, PLCell.circle_dim, mul_one]
  rw [hs, PLCell.orientationProdCircle_apply]
  -- The cell of `Y.toMFSet` at `g.idx`, in which the right side takes its product orientation,
  -- is the product of `Y.base.cell g.idx` with the circle by definition.
  rfl

/-- **The transfer and the cross product with chains of MF-sets** over `ℤ`: on chains of degrees
`p` and `q`, the cross product `intChainsCrossMFSet` followed by the transfer and the
pushforward along the comparison `forgetProdMFSetIso Y M` is `(-1) ^ q` times the transfer on
the first factor followed by the cross product of chains of MF-sets `MFSet.intChainsCross`. -/
theorem intChainsPushforward_comp_intTransfer_comp_intChainsCrossMFSet
    (w : PLCell.circle.orientation ⊤)
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ) (h : p + q = n) :
    MFSet.intChainsPushforward (Y := (Y.prodMFSet M).toMFSet) (Z := Y.toMFSet.prod M) (X := X × X')
        (forgetProdMFSetIso Y M).hom (n + 1) ∘ₗ
        intTransfer (X × X') w n ∘ₗ intChainsCrossMFSet Y M X X' hX' p q n h =
      (-1 : ℤ) ^ q • (MFSet.intChainsCross Y.toMFSet M X X' (p + 1) q (n + 1) (by omega) ∘ₗ
        (intTransfer X w p).rTensor ((M.cellMapFamily X').intChains q)) := by
  refine MFSet.Family.intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul]
  exact intChainsPushforward_intTransfer_intChainsCrossMFSet_tmul w hX' h g g' z z'

/-! ### Over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- **The transfer and the cross product with chains of MF-sets** over a commutative ring `R`: on
chains of degrees `p` and `q`, the cross product `chainsCrossMFSet` followed by the transfer
and the pushforward along the comparison `forgetProdMFSetIso Y M` is `(-1) ^ q` times the
transfer on the first factor followed by the cross product of chains of MF-sets
`MFSet.chainsCross`. -/
theorem chainsPushforward_f_comp_transfer_f_comp_chainsCrossMFSet
    (w : PLCell.circle.orientation ⊤)
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ) (h : p + q = n) :
    ((MFSet.chainsPushforward (Y := (Y.prodMFSet M).toMFSet) (Z := Y.toMFSet.prod M) (X × X') R
        (forgetProdMFSetIso Y M).hom).f (n + 1)).hom ∘ₗ
        ((transfer (X × X') R w).f n).hom ∘ₗ chainsCrossMFSet Y M X X' R hX' p q n h =
      (-1 : ℤ) ^ q • (MFSet.chainsCross Y.toMFSet M X X' R (p + 1) q (n + 1) (by omega) ∘ₗ
        ((transfer X R w).f p).hom.rTensor ((M.chains X' R).X q)) := by
  refine MFSet.Family.chains_tensor_hom_ext fun a b => ?_
  have e := LinearMap.congr_fun
    (intChainsPushforward_comp_intTransfer_comp_intChainsCrossMFSet w hX' p q n h) (a ⊗ₜ b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul] at e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, chainsCrossMFSet_tmul_tmul, transfer_f, transfer_f, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    MFSet.chainsCross_tmul_tmul, ← tmul_smul, ← e]
  exact (MFSet.chainsPushforward_f_apply _ _ _).trans (LinearMap.baseChange_tmul _ _ _)

section Complex

/-! Mathlib's monoidal structure on `ModuleCat.{t} R` needs the modules in the universe of `R`, so
here the spaces are in `Type`, as for `SymplecticGeometry.CircleMFSet.chainsProdMFSet`. -/

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] {X' : Type} [TopologicalSpace X']
  [MulAction Circle X']

/-- **The transfer and the cross product with chains of MF-sets**, on the summand of degrees
`(p, q)` of the tensor product of complexes `Y.chains X R ⊗ M.chains X' R`: the cross product
`chainsProdMFSet` followed by the transfer and the pushforward along the comparison
`forgetProdMFSetIso Y M` is `(-1) ^ q` times the transfer on the first factor followed by the
inclusion of the summand of degrees `(p + 1, q)` and the cross product of chains of MF-sets
`MFSet.chainsProd`. -/
theorem ιTensorObj_chainsProdMFSet_transfer_chainsPushforward_f (w : PLCell.circle.orientation ⊤)
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (M.chains X' R) p q n h ≫
        (chainsProdMFSet Y M X X' R hX').f n ≫ (transfer (X × X') R w).f n ≫
          (MFSet.chainsPushforward (Y := (Y.prodMFSet M).toMFSet) (Z := Y.toMFSet.prod M) (X × X')
            R (forgetProdMFSetIso Y M).hom).f (n + 1) =
      (-1 : ℤ) ^ q • ((transfer X R w).f p ▷ (M.chains X' R).X q ≫
        HomologicalComplex.ιTensorObj (Y.toMFSet.chains X R) (M.chains X' R) (p + 1) q (n + 1)
          (by omega) ≫ (MFSet.chainsProd Y.toMFSet M X X' R).f (n + 1)) := by
  rw [ιTensorObj_chainsProdMFSet_f_assoc, MFSet.ιTensorObj_chainsProd_f]
  ext : 1
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zsmul,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_whiskerRight, LinearMap.comp_assoc]
  exact chainsPushforward_f_comp_transfer_f_comp_chainsCrossMFSet w hX' p q n h

end Complex

end Ring


end CircleMFSet

end SymplecticGeometry

end
