/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.CircleShear
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Prod

/-!
# The product of equivariant chains: its Leibniz rule and its naturality

Let `Y` and `Y'` be circle MF-sets and `X`, `X'` spaces with actions of `Circle`. For generators
`g` of degree `p` of the equivariant chains of `Y` on `X` and `g'` of degree `q` of those of `Y'`
on `X'`, the product `SymplecticGeometry.CircleMFSet.EquivariantFamily.prod g g'` has degree
`p + q + 1`, since the base cell of its index is `(N × N') × S¹`. Its summand is the orientation
module of that cell; for an orientation `w` of the model circle, the orientations `z` of `N` and
`z'` of `N'` give the orientation `(z ⊗ z') ⊗ w` (`PLCell.orientationProd` twice).

This file proves the Leibniz rule for the differential of such a product of generators, read in
degree `n + 1` for `p + q = n` through `SymplecticGeometry.MFSet.Family.Generator.cast`
(`SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`) [Pardon2016, §8.7]. The
model circle has no stratum of codimension one, so the strata of codimension one of the base
cell are the `((s, ⊤), ⊤)` and the `((⊤, t), ⊤)` (`PLCell.finsum_codimOne_prod_of_isEmpty`, then
`PLCell.finsum_codimOne_prod`). The faces there are products of a face of one generator with
the other (`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_left`,
`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_right`), and the face coefficients
are those of `SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_left` and
`SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_right`. As the circle coordinate comes last,
the sign on the second sum is `(-1) ^ p`, as for MF-sets.

The proof is adapted from that of
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`
(`MFSet/Chains/Family/Prod.lean`), for products of generators under a pairing of families over
MF-sets, with its steps at the strata of each kind. The transport of product orientations
`SymplecticGeometry.CircleMFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul` is adapted from
`SymplecticGeometry.MFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul`
(`MFSet/Chains/FaceCoeff/Prod.lean`), with a circle factor added.

The product of equivariant chains `SymplecticGeometry.CircleMFSet.intChainsCross w p q n h`, for
`p + q = n`, is the linear map from the tensor product of the equivariant chains of degrees `p` and
`q` to those of degree `n + 1` of `Y.prod Y'` on `X × X'` that sends `[g, z] ⊗ [g', z']` to the
product of generators at `(z ⊗ z') ⊗ w`. Like `SymplecticGeometry.CircleMFSet.intTransfer`, it
takes the orientation `w` of the model circle as an argument. Its Leibniz rule, degree by degree
(`SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross` and its cases where a degree
is zero), follows from the Leibniz rule on generators. The sign `(-1) ^ p` of that rule is the
sign of the differential of a tensor product of complexes on the summand of degrees `(p, q)`, so
the map on generators needs no sign. The definition and these proofs follow
`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` and
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross`
(`MFSet/Chains/Family/Prod.lean`), for pairings of families over MF-sets.

These maps, for all `p` and `q`, form the morphism of complexes
`SymplecticGeometry.CircleMFSet.intChainComplexCross w` from the tensor product of the complexes of
equivariant chains of `Y` and of `Y'` to the truncation `ChainComplex.truncate` of the complex of
equivariant chains of `Y.prod Y'`, whose module in degree `n` is that of degree `n + 1`: the
product raises degrees by one, as `SymplecticGeometry.CircleMFSet.transfer` does. Over a
commutative ring `R`, the product of chains of degrees `p` and `q` is the base change
`SymplecticGeometry.CircleMFSet.chainsCross` of the product over `ℤ`, through Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`; its Leibniz rule is that over `ℤ` on the
elements `1 ⊗ x`, which span the chains over `R`, and these maps form the morphism of complexes
`SymplecticGeometry.CircleMFSet.chainsProd w`. Both follow
`SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` and
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd` (`MFSet/Chains/Family/Prod.lean`). Their
construction by `HomologicalComplex.mapBifunctorDesc`, and their compatibility with the
differentials summand by summand, are adapted, as there, from Tau Ceti's `cubicalCrossProduct` and
its proof (`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`), for normalized
cubical chains.

The product is natural in both factors, over `ℤ` and over `R`. For morphisms of circle MF-sets
`f : Y ⟶ Z` and `f' : Y' ⟶ Z'`, the product followed by the truncation of the map of equivariant
chains induced by `SymplecticGeometry.CircleMFSet.prodMap f f'` is the tensor product of the maps
induced by `f` and `f'` followed by the product
(`SymplecticGeometry.CircleMFSet.intChainComplexCross_comp_truncate_map_intChainComplexPushforward`,
`SymplecticGeometry.CircleMFSet.chainsProd_comp_truncate_map_chainsPushforward`). On generators,
the image of a product under `prodMap f f'` is the product of the images
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward_prod`): the isomorphisms of total
cells of `prodMap f f'` and of `f`, `f'` agree through `CircleCell.prodTotalIso`
(`SymplecticGeometry.CircleMFSet.prodTotalIso_inv_totalIso_cellHom_prodMap_apply`). The
isomorphism of base cells of `prodMap f f'` is the product of those of `f` and `f'` followed by a
shear of the circle coordinate, which fixes product orientations, so it transports
`(z ⊗ z') ⊗ w` to the product orientation of the transports of `z` and `z'` and of `w`
(`SymplecticGeometry.CircleMFSet.orientationEquiv_prodBaseMap_iso_orientationProd_tmul`). In the
same way, for continuous equivariant maps `f : X → X₁` and `f' : X' → X₁'`, the product commutes
with the maps of equivariant chains induced by `f`, `f'` and `f × f'`
(`SymplecticGeometry.CircleMFSet.intChainComplexCross_comp_truncate_map_intChainComplexMap`,
`SymplecticGeometry.CircleMFSet.chainsProd_comp_truncate_map_chainsMap`). These statements and
their proofs are adapted from `SymplecticGeometry.MFSet.CellMapFamily.pushforward_prod`,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexPushforward`,
`SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward`,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexMap` and
`SymplecticGeometry.MFSet.chainsProd_comp_chainsMap` (`MFSet/Chains/CrossProduct.lean`), for the
cross product of chains of MF-sets, with the truncation on the target side as in
`SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsPushforward`. The reduction of
the complex-level statements to the degreewise ones is adapted, as there, from Tau Ceti's
`cubicalCrossProduct_naturality`
(`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.intChainsCross`: the product of equivariant chains of degrees
  `p` and `q`.
* `SymplecticGeometry.CircleMFSet.intChainComplexCross`: the product over `ℤ` as a morphism of
  complexes into the truncation.
* `SymplecticGeometry.CircleMFSet.chainsCross`: the product over `R` of equivariant chains of
  degrees `p` and `q`.
* `SymplecticGeometry.CircleMFSet.chainsProd`: the product over `R` as a morphism of complexes into
  the truncation.

## Main results

* `SymplecticGeometry.CircleMFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul`: the
  transport of orientations along `eqToHom` of cells of `Y.prod Y'`, on product orientations.
* `SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`: the Leibniz rule for
  the differential of a product of generators.
* `SymplecticGeometry.CircleMFSet.intChainsCross_tmul`: the product of chains on two generators.
* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross`,
  `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_left`,
  `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_right`: the Leibniz
  rule for the product of equivariant chains.
* `SymplecticGeometry.CircleMFSet.ιTensorObj_intChainComplexCross_f`,
  `SymplecticGeometry.CircleMFSet.intChainComplexCross_f_ιTensorObj_tmul`: the morphism of
  complexes over `ℤ` on a summand and on two generators.
* `SymplecticGeometry.CircleMFSet.chainsCross_chainsLof_tmul`: the product over `R` on two
  generators.
* `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross`,
  `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross_zero_left`,
  `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross_zero_right`: the Leibniz rule over
  `R`.
* `SymplecticGeometry.CircleMFSet.ιTensorObj_chainsProd_f`,
  `SymplecticGeometry.CircleMFSet.chainsProd_f_ιTensorObj_chainsLof_tmul`: the morphism of
  complexes over `R` on a summand and on two generators.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward_prod`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward_prod`,
  `SymplecticGeometry.CircleMFSet.EquivariantCellMap.postcomp_prod`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_equivariantFamilyMap_prod`: products of
  equivariant maps and of generators under morphisms of circle MF-sets and equivariant maps.
* `SymplecticGeometry.CircleMFSet.orientationEquiv_prodBaseMap_iso_orientationProd_tmul`: the
  transport of product orientations along the isomorphisms of cells of `prodBaseMap f f'`.
* `SymplecticGeometry.CircleMFSet.intChainsPushforward_comp_intChainsCross`,
  `CircleMFSet.intChainComplexCross_comp_truncate_map_intChainComplexPushforward`,
  `SymplecticGeometry.CircleMFSet.chainsPushforward_f_comp_chainsCross`,
  `SymplecticGeometry.CircleMFSet.chainsProd_comp_truncate_map_chainsPushforward`: naturality of the
  product in morphisms of circle MF-sets, over `ℤ` and over `R`.
* `SymplecticGeometry.CircleMFSet.intChainsMap_prodMap_comp_intChainsCross`,
  `SymplecticGeometry.CircleMFSet.intChainComplexCross_comp_truncate_map_intChainComplexMap`,
  `SymplecticGeometry.CircleMFSet.chainsMap_prodMap_f_comp_chainsCross`,
  `SymplecticGeometry.CircleMFSet.chainsProd_comp_truncate_map_chainsMap`: naturality of the
  product in equivariant maps, over `ℤ` and over `R`.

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

/-- The transport of orientations along the isomorphism `eqToHom` of cells of `Y.prod Y'` along an
equality `(i, j) = (i', j')` sends `(z ⊗ z') ⊗ w` to the product orientation of the transports of
`z` and `z'` along the isomorphisms `eqToHom` of cells of `Y.base` and of `Y'.base`, and of `w`. -/
theorem orientationEquiv_eqToHom_prod_orientationProd_tmul {i i' : Y.base.ι}
    {j j' : Y'.base.ι} (hi : i = i') (hj : j = j') (z : (Y.base.cell i).orientation ⊤)
    (z' : (Y'.base.cell j).orientation ⊤) (w : PLCell.circle.orientation ⊤) :
    PLCell.Iso.orientationEquiv
        (eqToHom (congrArg (Y.prod Y').base.cell (Prod.ext hi hj : (i, j) = (i', j'))))
        (PLCell.Iso.idxIso _).map_top
        (((Y.base.cell i).prod (Y'.base.cell j)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (Y'.base.cell j) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) =
      ((Y.base.cell i').prod (Y'.base.cell j')).orientationProd PLCell.circle ⊤ ⊤
        ((Y.base.cell i').orientationProd (Y'.base.cell j') ⊤ ⊤
          (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.base.cell hi))
              (PLCell.Iso.idxIso _).map_top z ⊗ₜ
            PLCell.Iso.orientationEquiv (eqToHom (congrArg Y'.base.cell hj))
              (PLCell.Iso.idxIso _).map_top z') ⊗ₜ w) := by
  subst hi hj
  simp only [eqToHom_refl, PLCell.Iso.orientationEquiv_id]
  -- `simp` does not close this: the identity is on the orientation module of `⊤`, and the product
  -- orientation lies in that of `(⊤, ⊤)`, which agree only by definition (`PLCell.prod_top`).
  exact LinearEquiv.refl_apply _
-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The term of the differential of a product of generators at a stratum `((s, ⊤), ⊤)`. -/
private theorem intChainsLof_faceAt_prod_left (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n)
    (s : {s : (Y.base.cell g.idx).Idx // (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1})
    (hu : ((Y.prod Y').base.cell (g.idx, g'.idx)).dim ⊤ =
      ((Y.prod Y').base.cell (g.idx, g'.idx)).dim
        ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
          ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) + 1)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        (((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
          ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
            ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu)
        ((Y.prod Y').base.faceCoeff (g.idx, g'.idx) (((s.val, ⊤), ⊤)) hu
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
          g').cast (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
            (congrArg (fun k : ℕ => k + 1) h)))
        (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
          PLCell.circle ⊤ ⊤
          ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
            (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) := by
  have hs := g.dim_eq_sub_one_of_codimOne s.property
  have he : ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
      ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu =
      (EquivariantFamily.prod (g.faceAt s.val hs) g').cast
        (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
          (congrArg (fun k : ℕ => k + 1) h)) := by
    rw [Generator.face_eq_faceAt, Generator.faceAt_cast,
      ← Generator.cast_faceAt _ _ (congrArg₂ (· + ·) (congrArg₂ (· + ·) hs g'.dim_top)
        (PLCell.circle_dim ⊤)),
      EquivariantFamily.faceAt_prod g g' s.val ⊤ hs g'.dim_top, Generator.faceAt_top]
  rw [prodBase_faceCoeff_left Y Y' g.idx g'.idx s.val s.property z z' w]
  refine (intChainsLof_eq_of_eq he _).trans ?_
  rw [orientationEquiv_eqToHom_prod_orientationProd_tmul (i := Y.base.faceIdx g.idx s.val) rfl
    (Y'.base.faceIdx_top g'.idx)]
  simp

/-- The term of the differential of a product of generators at a stratum `((⊤, t), ⊤)`. -/
private theorem intChainsLof_faceAt_prod_right (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n)
    (t : {t : (Y'.base.cell g'.idx).Idx //
      (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1})
    (hu : ((Y.prod Y').base.cell (g.idx, g'.idx)).dim ⊤ =
      ((Y.prod Y').base.cell (g.idx, g'.idx)).dim
        ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
          ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) + 1)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        (((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
          ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
            ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu)
        ((Y.prod Y').base.faceCoeff (g.idx, g'.idx) (((⊤, t.val), ⊤)) hu
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      (-1 : ℤ) ^ p • ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g
          (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
          ((Nat.add_right_comm p (q - 1) 1).trans (g'.add_sub_one_eq_of_codimOne (p := p + 1)
            t.property ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))))
        (((Y.base.cell g.idx).prod (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
          PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val)) ⊤ ⊤
            (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  have ht := g'.dim_eq_sub_one_of_codimOne t.property
  have he : ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
      ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu =
      (EquivariantFamily.prod g (g'.faceAt t.val ht)).cast
        ((Nat.add_right_comm p (q - 1) 1).trans (g'.add_sub_one_eq_of_codimOne (p := p + 1)
          t.property ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))) := by
    rw [Generator.face_eq_faceAt, Generator.faceAt_cast,
      ← Generator.cast_faceAt _ _ (congrArg₂ (· + ·) (congrArg₂ (· + ·) g.dim_top ht)
        (PLCell.circle_dim ⊤)),
      EquivariantFamily.faceAt_prod g g' ⊤ t.val g.dim_top ht, Generator.faceAt_top]
  have hp : (-1 : ℤ) ^ (Y.base.cell g.idx).dim ⊤ = (-1) ^ p := by rw [g.dim_top]
  rw [prodBase_faceCoeff_right Y Y' g.idx g'.idx t.val t.property z z' w, hp]
  refine (LinearMap.map_smul (((Y.prod Y').equivariantFamily (X × X')).intChainsLof _) _ _).trans ?_
  refine congrArg (fun x => (-1 : ℤ) ^ p • x) ((intChainsLof_eq_of_eq he _).trans ?_)
  rw [orientationEquiv_eqToHom_prod_orientationProd_tmul (j := Y'.base.faceIdx g'.idx t.val)
    (Y.base.faceIdx_top g.idx) rfl]
  simp

/-- The **Leibniz rule** for the differential of a product of equivariant generators `g` of
degree `p` and `g'` of degree `q`, with `p + q = n`, read in degree `n + 1`, on the orientation
`(z ⊗ z') ⊗ w`: the sum over the strata `s` of codimension one of the base cell of `g` of the
products of the faces of `g` at `s` with `g'`, plus `(-1) ^ p` times the sum over the strata `t` of
codimension one of the base cell of `g'` of the products of `g` with the faces of `g'` at `t`. -/
theorem intDifferential_intChainsLof_cast_prod (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential n
        (((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      ∑ᶠ s : {s : (Y.base.cell g.idx).Idx //
          (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
            g').cast (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
              (congrArg (fun k : ℕ => k + 1) h)))
          (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
              (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) +
        (-1 : ℤ) ^ p •
          ∑ᶠ t : {t : (Y'.base.cell g'.idx).Idx //
              (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1},
            ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
              ((EquivariantFamily.prod g
                (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
                ((Nat.add_right_comm p (q - 1) 1).trans
                  (g'.add_sub_one_eq_of_codimOne (p := p + 1) t.property
                    ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))))
              (((Y.base.cell g.idx).prod
                  (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
                PLCell.circle ⊤ ⊤
                ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))
                  ⊤ ⊤ (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  refine (intDifferential_intChainsLof _ _).trans ?_
  refine (PLCell.finsum_codimOne_prod_of_isEmpty
    ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)) PLCell.circle _).trans ?_
  refine (PLCell.finsum_codimOne_prod (X := Y.base.cell g.idx) (Y := Y'.base.cell g'.idx) _).trans
    ?_
  rw [smul_finsum' _ (Set.toFinite _)]
  refine congrArg₂ (· + ·) (finsum_congr fun s => ?_) (finsum_congr fun t => ?_)
  · -- The face coefficient in the goal is indexed by the cast product, which is `(g.idx, g'.idx)`
    -- by definition; `congr 1` closes that equation much faster than `exact` or `rfl`.
    convert intChainsLof_faceAt_prod_left w g g' h s
      ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr
        (Or.inl ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff s.val ⊤).mpr (Or.inl ⟨s.property, rfl⟩),
          rfl⟩)) z z' using 2
    congr 1
  · -- The face coefficient in the goal is indexed by the cast product, which is `(g.idx, g'.idx)`
    -- by definition; `congr 1` closes that equation much faster than `exact` or `rfl`.
    convert intChainsLof_faceAt_prod_right w g g' h t
      ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr
        (Or.inl ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ t.val).mpr (Or.inr ⟨rfl, t.property⟩),
          rfl⟩)) z z' using 2
    congr 1

/-! ### The product as a linear map -/

variable (Y Y' X X') in
open scoped Classical in
/-- The **product of equivariant chains** of degree `p` of `Y` on `X` and of degree `q` of `Y'`
on `X'`, with values in the equivariant chains of degree `n + 1` of `Y.prod Y'` on `X × X'`, for
`p + q = n` and an orientation `w` of the model circle: it sends `[g, z] ⊗ [g', z']` to the
summand of the product of generators `EquivariantFamily.prod g g'`, read in degree `n + 1`, at the
orientation `(z ⊗ z') ⊗ w`. -/
def intChainsCross (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    (Y.equivariantFamily X).intChains p ⊗[ℤ] (Y'.equivariantFamily X').intChains q →ₗ[ℤ]
      ((Y.prod Y').equivariantFamily (X × X')).intChains (n + 1) :=
  DirectSum.toModule ℤ _ _
      (fun gg : (Y.equivariantFamily X).Generator p × (Y'.equivariantFamily X').Generator q =>
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
            ((EquivariantFamily.prod gg.1 gg.2).cast (congrArg (fun k : ℕ => k + 1) h)) ∘ₗ
          (((Y.base.cell gg.1.idx).prod (Y'.base.cell gg.2.idx)).orientationProd PLCell.circle
              ⊤ ⊤).toLinearMap ∘ₗ
            (TensorProduct.mk ℤ _ _).flip w ∘ₗ
              ((Y.base.cell gg.1.idx).orientationProd (Y'.base.cell gg.2.idx) ⊤ ⊤).toLinearMap) ∘ₗ
    (TensorProduct.directSum ℤ ℤ
        (fun g : (Y.equivariantFamily X).Generator p => (Y.base.cell g.idx).orientation ⊤)
        (fun g' : (Y'.equivariantFamily X').Generator q =>
          (Y'.base.cell g'.idx).orientation ⊤)).toLinearMap

variable (Y Y' X X') in
open scoped Classical in
/-- `SymplecticGeometry.CircleMFSet.intChainsCross` is the sum, over the pairs of generators, of
the products of generators at the orientations `(z ⊗ z') ⊗ w`, read through
`TensorProduct.directSum`. -/
theorem intChainsCross_def (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    intChainsCross Y Y' X X' w p q n h =
      DirectSum.toModule ℤ _ _
          (fun gg : (Y.equivariantFamily X).Generator p × (Y'.equivariantFamily X').Generator q =>
            ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
                ((EquivariantFamily.prod gg.1 gg.2).cast (congrArg (fun k : ℕ => k + 1) h)) ∘ₗ
              (((Y.base.cell gg.1.idx).prod (Y'.base.cell gg.2.idx)).orientationProd PLCell.circle
                  ⊤ ⊤).toLinearMap ∘ₗ
                (TensorProduct.mk ℤ _ _).flip w ∘ₗ
                  ((Y.base.cell gg.1.idx).orientationProd (Y'.base.cell gg.2.idx) ⊤ ⊤).toLinearMap)
          ∘ₗ
        (TensorProduct.directSum ℤ ℤ
            (fun g : (Y.equivariantFamily X).Generator p => (Y.base.cell g.idx).orientation ⊤)
            (fun g' : (Y'.equivariantFamily X').Generator q =>
              (Y'.base.cell g'.idx).orientation ⊤)).toLinearMap :=
  (rfl)

/-- The product of `[g, z]` and `[g', z']` is the product of generators
`EquivariantFamily.prod g g'`, read in degree `n + 1`, at the orientation `(z ⊗ z') ⊗ w`. -/
@[simp]
theorem intChainsCross_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ (Y'.equivariantFamily X').intChainsLof g' z') =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) := by
  classical
  rw [intChainsCross_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, intChainsLof_def,
    intChainsLof_def, TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  -- What is left is `LinearMap.comp_apply`, `LinearMap.flip_apply` and `TensorProduct.mk_apply`,
  -- which `rw` cannot use here: the orientation module of the stratum `(⊤, ⊤)` of a product cell
  -- is that of `⊤` only by definition (`PLCell.prod_top`), so the composite is not type-correct
  -- at reducible transparency.
  rfl

/-- The product of the differential of `[g, z]` with `[g', z']`: the first sum of the Leibniz rule
`SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`. -/
private theorem intChainsCross_intDifferential_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator (p + 1))
    (g' : (Y'.equivariantFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intDifferential p ((Y.equivariantFamily X).intChainsLof g z) ⊗ₜ
          (Y'.equivariantFamily X').intChainsLof g' z') =
      ∑ᶠ s : {s : (Y.base.cell g.idx).Idx //
          (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
            g').cast (congrArg (fun k : ℕ => k + 1) h : p + 1 - 1 + q + 1 = n + 1))
          (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
              (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- `g.face s _` is `g.faceAt s _` (`Generator.face_eq_faceAt`), and the casts of the two products
  -- differ only in their proofs.
  exact intChainsCross_tmul w h (g.face s.val s.property) g' _ z'

/-- The product of `[g, z]` with the differential of `[g', z']`: the second sum of the Leibniz
rule `SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`, without its sign. -/
private theorem intChainsCross_tmul_intDifferential (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator (q + 1)) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
          (Y'.equivariantFamily X').intDifferential q
            ((Y'.equivariantFamily X').intChainsLof g' z')) =
      ∑ᶠ t : {t : (Y'.base.cell g'.idx).Idx //
          (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod g
            (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
            (congrArg (fun k : ℕ => k + 1) h : p + (q + 1 - 1) + 1 = n + 1))
          (((Y.base.cell g.idx).prod
              (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))
              ⊤ ⊤ (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, tmul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- As in `intChainsCross_intDifferential_tmul`: the generators agree by `face_eq_faceAt`.
  exact intChainsCross_tmul w h g (g'.face t.val t.property) z _

/-- The **Leibniz rule** for the product of equivariant chains: on chains of degrees `p + 1` and
`q + 1`, the differential of the product is the product with the differential of the first
factor, plus `(-1) ^ (p + 1)` times the product with the differential of the second. -/
theorem intDifferential_comp_intChainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w p (q + 1) n (by omega) ∘ₗ
          ((Y.equivariantFamily X).intDifferential p).rTensor
            ((Y'.equivariantFamily X').intChains (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          intChainsCross Y Y' X X' w (p + 1) q n (by omega) ∘ₗ
            ((Y'.equivariantFamily X').intDifferential q).lTensor
              ((Y.equivariantFamily X).intChains (p + 1)) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_intDifferential_tmul,
    intChainsCross_tmul_intDifferential]

/-- The Leibniz rule for the product of equivariant chains of degrees `0` and `q + 1`: the
differential of the product is the product with the differential of the second factor. -/
theorem intDifferential_comp_intChainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w 0 (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w 0 q n (by omega) ∘ₗ
        ((Y'.equivariantFamily X').intDifferential q).lTensor
          ((Y.equivariantFamily X).intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_tmul_intDifferential,
    g.finsum_codimOne_eq_zero, zero_add, pow_zero, one_smul]

/-- The Leibniz rule for the product of equivariant chains of degrees `p + 1` and `0`: the
differential of the product is the product with the differential of the first factor. -/
theorem intDifferential_comp_intChainsCross_zero_right (w : PLCell.circle.orientation ⊤)
    {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) 0 (n + 1) h =
      intChainsCross Y Y' X X' w p 0 n (by omega) ∘ₗ
        ((Y.equivariantFamily X).intDifferential p).rTensor
          ((Y'.equivariantFamily X').intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_intDifferential_tmul,
    g'.finsum_codimOne_eq_zero, smul_zero, add_zero]

end Int

/-! ### The product as a morphism of complexes over `ℤ`

Mathlib's monoidal structure on `ModuleCat.{u} ℤ` is defined only for `u = 0`, as `ℤ : Type`, so
here the spaces of the circle MF-sets and the spaces `X` and `X'` are in `Type`. As the product
raises the degree by one, its target is the truncation `ChainComplex.truncate` of the complex of
equivariant chains of `Y.prod Y'`, whose module in degree `n` is that of degree `n + 1`. -/

section Complex

variable {Y Y' : CircleMFSet.{0}} {X X' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X']

variable (Y Y' X X') in
/-- The **product of equivariant chains** over `ℤ`, for an orientation `w` of the model circle, as
a morphism of complexes from the tensor product of the complexes of equivariant chains of `Y` on
`X` and of `Y'` on `X'` to the truncation of the complex of equivariant chains of `Y.prod Y'` on
`X × X'`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.CircleMFSet.intChainsCross w p q (p + q)`. -/
def intChainComplexCross (w : PLCell.circle.orientation ⊤) :
    (Y.equivariantFamily X).intChainComplex ⊗ (Y'.equivariantFamily X').intChainComplex ⟶
      ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex where
  f n := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ModuleCat.ofHom (intChainsCross Y Y' X X' w p q n h)
  comm' := by
    rintro _ n rfl
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    have hd : ((Y.equivariantFamily X).intChainComplex ⊗
        (Y'.equivariantFamily X').intChainComplex).d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor _) (ComplexShape.down ℕ)
            (n + 1) n :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, ← Category.assoc, hd, Preadditive.comp_add,
      Preadditive.add_comp, ChainComplex.truncate_obj_d, intChainComplex_d]
    have h' : p + q = n + 1 := h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [ChainComplex.ιTensorObj_D₁_zero, Limits.zero_comp, zero_add,
        ChainComplex.ιTensorObj_D₂_succ, Preadditive.zsmul_comp, Category.assoc, pow_zero,
        one_smul, HomologicalComplex.ι_mapBifunctorDesc, intChainComplex_d]
      ext1
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_whiskerLeft]
      exact intDifferential_comp_intChainsCross_zero_left w h'
    · obtain rfl : p = n := by omega
      rw [ChainComplex.ιTensorObj_D₂_zero, Limits.zero_comp, add_zero,
        ChainComplex.ιTensorObj_D₁_succ, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
        intChainComplex_d]
      ext1
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_whiskerRight]
      exact intDifferential_comp_intChainsCross_zero_right w h'
    · rw [ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ, Category.assoc,
        Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
        HomologicalComplex.ι_mapBifunctorDesc, intChainComplex_d, intChainComplex_d]
      ext1
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zsmul, ModuleCat.hom_ofHom,
        ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight]
      exact intDifferential_comp_intChainsCross w h'

/-- On the summand of degrees `(p, q)` of the tensor product, the product of complexes of
equivariant chains over `ℤ` is `SymplecticGeometry.CircleMFSet.intChainsCross w p q n h`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_intChainComplexCross_f (w : PLCell.circle.orientation ⊤) (p q n : ℕ)
    (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.equivariantFamily X).intChainComplex
          (Y'.equivariantFamily X').intChainComplex p q n h ≫
        (intChainComplexCross Y Y' X X' w).f n =
      ModuleCat.ofHom (intChainsCross Y Y' X X' w p q n h) := by
  rw [intChainComplexCross]
  exact HomologicalComplex.ι_mapBifunctorDesc (K₁ := (Y.equivariantFamily X).intChainComplex)
    (K₂ := (Y'.equivariantFamily X').intChainComplex) (F := curriedTensor _)
    (c := ComplexShape.down ℕ) _ _ _ _

/-- The product of complexes of equivariant chains over `ℤ` sends the element `[g, z] ⊗ [g', z']`
of the summand of degrees `(p, q)` of the tensor product to the product of generators
`EquivariantFamily.prod g g'`, read in degree `n + 1`, at the orientation `(z ⊗ z') ⊗ w`. -/
theorem intChainComplexCross_f_ιTensorObj_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((intChainComplexCross Y Y' X X' w).f n).hom
        ((HomologicalComplex.ιTensorObj (Y.equivariantFamily X).intChainComplex
            (Y'.equivariantFamily X').intChainComplex p q n h).hom
          ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
            (Y'.equivariantFamily X').intChainsLof g' z')) =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) :=
  (congrArg (fun φ => φ.hom ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
      (Y'.equivariantFamily X').intChainsLof g' z'))
    (ιTensorObj_intChainComplexCross_f w p q n h)).trans (intChainsCross_tmul w h g g' z z')

end Complex

/-! ### The product over a commutative ring

For a commutative ring `R`, the equivariant chains over `R` are those over `ℤ` with their scalars
extended to `R`, so the product over `R` is the base change of the product over `ℤ`, read through
`TensorProduct.AlgebraTensorModule.distribBaseChange`, as for
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross`. Its Leibniz rule follows from the one over
`ℤ` on the elements `1 ⊗ x`, which span the chains over `R`. -/

section Ring

universe t

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']
  {R : Type t} [CommRing R]

variable (Y Y' X X' R) in
/-- The **product of equivariant chains** over `R` of degree `p` of `Y` on `X` and of degree `q`
of `Y'` on `X'`, with values in the equivariant chains over `R` of degree `n + 1` of `Y.prod Y'`
on `X × X'`, for `p + q = n` and an orientation `w` of the model circle: the base change of
`SymplecticGeometry.CircleMFSet.intChainsCross`, which sends `(r ⊗ a) ⊗ (s ⊗ b)` to
`(r * s) ⊗ (a × b)`. -/
def chainsCross (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    (Y.chains X R).X p ⊗[R] (Y'.chains X' R).X q →ₗ[R]
      ((Y.prod Y').chains (X × X') R).X (n + 1) :=
  (intChainsCross Y Y' X X' w p q n h).baseChange R ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R
      ((Y.equivariantFamily X).intChains p)
      ((Y'.equivariantFamily X').intChains q)).symm.toLinearMap

variable (Y Y' X X' R) in
/-- `SymplecticGeometry.CircleMFSet.chainsCross` unfolded. -/
theorem chainsCross_def (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    chainsCross Y Y' X X' R w p q n h =
      (intChainsCross Y Y' X X' w p q n h).baseChange R ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R
          ((Y.equivariantFamily X).intChains p)
          ((Y'.equivariantFamily X').intChains q)).symm.toLinearMap :=
  (rfl)

/-- The product over `R` sends `(r ⊗ a) ⊗ (s ⊗ b)` to `(r * s) ⊗ (a × b)`, where `a × b` is the
product over `ℤ`. -/
theorem chainsCross_tmul_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ} (h : p + q = n)
    (r s : R) (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) :
    chainsCross Y Y' X X' R w p q n h ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) =
      (r * s) ⊗ₜ intChainsCross Y Y' X X' w p q n h (a ⊗ₜ b) := by
  rw [chainsCross_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul]

/-- The product over `R` of `[g, r ⊗ z]` and `[g', s ⊗ z']` is the product of generators
`EquivariantFamily.prod g g'`, read in degree `n + 1`, at `r * s` times the orientation
`(z ⊗ z') ⊗ w`. -/
theorem chainsCross_chainsLof_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (r s : R) (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    chainsCross Y Y' X X' R w p q n h (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ z')) =
      chainsLof R ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        ((r * s) ⊗ₜ
          ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) := by
  rw [chainsLof_tmul, chainsLof_tmul, chainsCross_tmul_tmul, intChainsCross_tmul]
  -- The summand of the cast product is the orientation module of the product of cells only up to
  -- unfolding, which `rw` cannot see under `Family.chainsLof`; `exact` unifies up to it.
  exact (chainsLof_tmul _ _ _).symm

/-- The **Leibniz rule** for the product of equivariant chains over `R`, on chains of degrees
`p + 1` and `q + 1`: the base change of
`SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross`. -/
theorem chains_d_comp_chainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w p (q + 1) n (by omega) ∘ₗ
          ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          chainsCross Y Y' X X' R w (p + 1) q n (by omega) ∘ₗ
            ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X (p + 1)) := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, chainsCross_tmul_tmul,
    chains_d_apply, LinearMap.baseChange_tmul, chains_d_apply, LinearMap.baseChange_tmul,
    chainsCross_tmul_tmul, chains_d_apply, LinearMap.baseChange_tmul, chainsCross_tmul_tmul,
    mul_one,
    ← LinearMap.comp_apply (((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1)),
    intDifferential_comp_intChainsCross w h, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    tmul_add, tmul_smul]

/-- The Leibniz rule for the product of equivariant chains over `R` of degrees `0` and `q + 1`. -/
theorem chains_d_comp_chainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w 0 (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w 0 q n (by omega) ∘ₗ
        ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X 0) := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, chainsCross_tmul_tmul,
    chains_d_apply, LinearMap.baseChange_tmul, chains_d_apply, LinearMap.baseChange_tmul,
    chainsCross_tmul_tmul, mul_one,
    ← LinearMap.comp_apply (((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1)),
    intDifferential_comp_intChainsCross_zero_left w h, LinearMap.comp_apply,
    LinearMap.lTensor_tmul]

/-- The Leibniz rule for the product of equivariant chains over `R` of degrees `p + 1` and `0`. -/
theorem chains_d_comp_chainsCross_zero_right (w : PLCell.circle.orientation ⊤) {p n : ℕ}
    (h : p + 1 + 0 = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) 0 (n + 1) h =
      chainsCross Y Y' X X' R w p 0 n (by omega) ∘ₗ
        ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X 0) := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, chainsCross_tmul_tmul,
    chains_d_apply, LinearMap.baseChange_tmul, chains_d_apply, LinearMap.baseChange_tmul,
    chainsCross_tmul_tmul, mul_one,
    ← LinearMap.comp_apply (((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1)),
    intDifferential_comp_intChainsCross_zero_right w h, LinearMap.comp_apply,
    LinearMap.rTensor_tmul]

end Ring

/-! As for `SymplecticGeometry.CircleMFSet.intChainComplexCross`, Mathlib's monoidal structure on
`ModuleCat.{t} R` needs the modules in the universe of `R`, so here the spaces of the circle
MF-sets and the spaces `X` and `X'` are in `Type`. -/

section RingComplex

universe t

variable {Y Y' : CircleMFSet.{0}} {X X' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] {R : Type t} [CommRing R]

variable (Y Y' X X' R) in
/-- The **product of equivariant chains** over a commutative ring `R`, for an orientation `w` of
the model circle, as a morphism of complexes from the tensor product of the complexes of
equivariant chains of `Y` on `X` and of `Y'` on `X'` to the truncation of the complex of
equivariant chains of `Y.prod Y'` on `X × X'`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.CircleMFSet.chainsCross`, the base change of the product over `ℤ`. -/
def chainsProd (w : PLCell.circle.orientation ⊤) :
    Y.chains X R ⊗ Y'.chains X' R ⟶ ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R) where
  f n := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ModuleCat.ofHom (chainsCross Y Y' X X' R w p q n h)
  comm' := by
    rintro _ n rfl
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    have hd : (Y.chains X R ⊗ Y'.chains X' R).d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor _) (ComplexShape.down ℕ)
            (n + 1) n :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, ← Category.assoc, hd, Preadditive.comp_add,
      Preadditive.add_comp, ChainComplex.truncate_obj_d]
    have h' : p + q = n + 1 := h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [ChainComplex.ιTensorObj_D₁_zero, Limits.zero_comp, zero_add,
        ChainComplex.ιTensorObj_D₂_succ, Preadditive.zsmul_comp, Category.assoc, pow_zero,
        one_smul, HomologicalComplex.ι_mapBifunctorDesc]
      exact ModuleCat.hom_ext (chains_d_comp_chainsCross_zero_left w h')
    · obtain rfl : p = n := by omega
      rw [ChainComplex.ιTensorObj_D₂_zero, Limits.zero_comp, add_zero,
        ChainComplex.ιTensorObj_D₁_succ, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
      exact ModuleCat.hom_ext (chains_d_comp_chainsCross_zero_right w h')
    · rw [ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ, Category.assoc,
        Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
        HomologicalComplex.ι_mapBifunctorDesc]
      exact ModuleCat.hom_ext (chains_d_comp_chainsCross w h')

/-- On the summand of degrees `(p, q)` of the tensor product, the product of complexes of
equivariant chains over `R` is `SymplecticGeometry.CircleMFSet.chainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_chainsProd_f (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (Y'.chains X' R) p q n h ≫
        (chainsProd Y Y' X X' R w).f n =
      ModuleCat.ofHom (chainsCross Y Y' X X' R w p q n h) := by
  rw [chainsProd]
  exact HomologicalComplex.ι_mapBifunctorDesc (K₁ := Y.chains X R) (K₂ := Y'.chains X' R)
    (F := curriedTensor _) (c := ComplexShape.down ℕ) _ _ _ _

/-- The product of complexes of equivariant chains over `R` sends the element
`[g, r ⊗ z] ⊗ [g', s ⊗ z']` of the summand of degrees `(p, q)` of the tensor product to the product
of generators `EquivariantFamily.prod g g'`, read in degree `n + 1`, at `r * s` times the
orientation `(z ⊗ z') ⊗ w`. -/
theorem chainsProd_f_ιTensorObj_chainsLof_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator q) (r s : R) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((chainsProd Y Y' X X' R w).f n).hom
        ((HomologicalComplex.ιTensorObj (Y.chains X R) (Y'.chains X' R) p q n h).hom
          (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ z'))) =
      chainsLof R ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        ((r * s) ⊗ₜ
          ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) :=
  (congrArg (fun φ => φ.hom (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ z')))
    (ιTensorObj_chainsProd_f w p q n h)).trans (chainsCross_chainsLof_tmul w h g g' r s z z')

end RingComplex

/-! ### Naturality in morphisms of circle MF-sets and in equivariant maps -/

section Naturality

variable {Y Z : CircleMFSet.{v}} {Y' Z' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']

/-- The image under `prodMap f f'` of the product of equivariant maps `σ` and `σ'` is the product
of their images under `f` and `f'`. -/
@[simp]
theorem EquivariantCellMap.pushforward_prod (f : Y ⟶ Z) (f' : Y' ⟶ Z') {i : Y.base.ι}
    {i' : Y'.base.ι} (σ : Y.EquivariantCellMap X i) (σ' : Y'.EquivariantCellMap X' i') :
    (σ.prod σ').pushforward (prodMap f f') =
      (σ.pushforward f).prod (X := X) (X' := X') (σ'.pushforward f') := by
  -- The point of the total cell of `(i, i')` at which both sides evaluate `σ` and `σ'` is the
  -- same, by `prodTotalIso_inv_totalIso_cellHom_prodMap_apply`.
  refine EquivariantCellMap.ext fun x => ?_
  rw [pushforward_map_apply, prod_map_apply]
  refine Eq.trans ?_ (EquivariantCellMap.prod_map_apply _ _ _).symm
  rw [pushforward_map_apply, pushforward_map_apply]
  exact congrArg (fun q => (((σ.map q.1).1, (σ'.map q.2).1),
    (Hom.spaceMap f (σ.map q.1).2, Hom.spaceMap f' (σ'.map q.2).2)))
    (prodTotalIso_inv_totalIso_cellHom_prodMap_apply f f' i i' x)

/-- The image under `prodMap f f'` of the product of generators `g` and `g'` is the product of
their images under `f` and `f'`. -/
@[simp]
theorem EquivariantFamily.pushforward_prod {m n : ℕ} (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (g : (Y.equivariantFamily X).Generator m) (g' : (Y'.equivariantFamily X').Generator n) :
    pushforward (prodMap f f') (prod g g') = prod (pushforward f g) (pushforward f' g') :=
  Generator.ext rfl (EquivariantCellMap.pushforward_prod f f' g.val g'.val)

/-- The transport of orientations along the isomorphism of cells of `prodBaseMap f f'` at
`(i, i')` sends `(z ⊗ z') ⊗ w` to the product orientation of the transports of `z` and `z'` along
the isomorphisms of base cells of `f` and of `f'`, and of `w`. That isomorphism shears the circle
coordinate, which fixes product orientations. -/
theorem orientationEquiv_prodBaseMap_iso_orientationProd_tmul (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (i : Y.base.ι) (i' : Y'.base.ι) (z : (Y.base.cell i).orientation ⊤)
    (z' : (Y'.base.cell i').orientation ⊤) (w : PLCell.circle.orientation ⊤) :
    PLCell.Iso.orientationEquiv ((prodBaseMap f f').iso (i, i')) (PLCell.Iso.idxIso _).map_top
        (((Y.base.cell i).prod (Y'.base.cell i')).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (Y'.base.cell i') ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) =
      ((Z.base.cell ((Hom.base f).map i)).prod
          (Z'.base.cell ((Hom.base f').map i'))).orientationProd PLCell.circle ⊤ ⊤
        ((Z.base.cell ((Hom.base f).map i)).orientationProd
          (Z'.base.cell ((Hom.base f').map i')) ⊤ ⊤
          (PLCell.Iso.orientationEquiv ((Hom.base f).iso i) (PLCell.Iso.idxIso _).map_top z ⊗ₜ
            PLCell.Iso.orientationEquiv ((Hom.base f').iso i') (PLCell.Iso.idxIso _).map_top z') ⊗ₜ
          w) :=
  -- The isomorphism of cells of `prodBaseMap f f'` is `PLCell.circleShearProd` of the product of
  -- those of `f` and `f'` (`MFSet.circleShearMap_iso`, `MFSet.prodMap_iso`), by definition.
  (PLCell.orientationEquiv_circleShearProd_orientationProd_tmul _ ⊤
      (((Hom.base f).iso i).prod ((Hom.base f').iso i')) (OrderIso.map_top _)
      (OrderIso.map_top _) _ w).trans
    (congrArg (fun x => ((Z.base.cell ((Hom.base f).map i)).prod
        (Z'.base.cell ((Hom.base f').map i'))).orientationProd PLCell.circle ⊤ ⊤ (x ⊗ₜ w))
      (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
        (OrderIso.map_top _) z z'))

/-- **Naturality of the product of equivariant chains in morphisms of circle MF-sets**: the
product followed by the map of equivariant chains induced by `prodMap f f'` is the product of the
images under the maps of equivariant chains induced by `f` and by `f'`. -/
theorem intChainsPushforward_comp_intChainsCross (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z)
    (f' : Y' ⟶ Z') (p q n : ℕ) (h : p + q = n) :
    intChainsPushforward (X := X × X') (prodMap f f') (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w p q n h =
      intChainsCross Z Z' X X' w p q n h ∘ₗ
        TensorProduct.map (intChainsPushforward f p) (intChainsPushforward f' q) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, intChainsCross_tmul,
    intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof, intChainsCross_tmul]
  exact (intChainsPushforward_intChainsLof _ _ _).trans <|
    intChainsLof_congr
      (congrArg (Generator.cast _) (EquivariantFamily.pushforward_prod f f' g g'))
      (heq_of_eq (orientationEquiv_prodBaseMap_iso_orientationProd_tmul f f' g.idx g'.idx z z' w))

variable {X₁ : Type w} {X₁' : Type w'} [TopologicalSpace X₁] [MulAction Circle X₁]
  [TopologicalSpace X₁'] [MulAction Circle X₁']

/-- The composite of the product of equivariant maps `σ` and `σ'` with `f × f'` is the product of
their composites with `f` and with `f'`. -/
theorem EquivariantCellMap.postcomp_prod {i : Y.base.ι} {i' : Y'.base.ι} (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) (σ : Y.EquivariantCellMap X i)
    (σ' : Y'.EquivariantCellMap X' i') :
    (σ.prod σ').postcomp (f.prodMap f') (fun c x => Prod.ext (hf c x.1) (hf' c x.2)) =
      (σ.postcomp f hf).prod (X := X₁) (X' := X₁') (σ'.postcomp f' hf') :=
  EquivariantCellMap.ext fun x => by
    rw [postcomp_map_apply, prod_map_apply, prod_map_apply, postcomp_map_apply,
      postcomp_map_apply, ContinuousMap.prodMap_apply, Prod.map_apply]

/-- The image of the product of generators `g` and `g'` under the morphism of families induced by
`f × f'` is the product of their images under the morphisms induced by `f` and by `f'`. -/
theorem EquivariantFamily.map_equivariantFamilyMap_prod {m n : ℕ} (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (g : (Y.equivariantFamily X).Generator m) (g' : (Y'.equivariantFamily X').Generator n) :
    (prod g g').map ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
        (fun c x => Prod.ext (hf c x.1) (hf' c x.2))) =
      prod (g.map (Y.equivariantFamilyMap f hf)) (g'.map (Y'.equivariantFamilyMap f' hf')) :=
  Generator.ext rfl (by
    rw [cast_eq, Generator.map_val, equivariantFamilyMap_app, prod_val, prod_val,
      Generator.map_val, Generator.map_val, equivariantFamilyMap_app, equivariantFamilyMap_app]
    exact EquivariantCellMap.postcomp_prod f hf f' hf' _ _)

/-- **Naturality of the product of equivariant chains in equivariant maps**: for continuous
equivariant maps `f : X → X₁` and `f' : X' → X₁'`, the product followed by the map of equivariant
chains induced by `f × f'` is the product of the images under the maps of equivariant chains
induced by `f` and by `f'`. -/
theorem intChainsMap_prodMap_comp_intChainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (f : C(X, X₁)) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (f' : C(X', X₁')) (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    intChainsMap ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
          (fun c x => Prod.ext (hf c x.1) (hf' c x.2))) (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w p q n h =
      intChainsCross Y Y' X₁ X₁' w p q n h ∘ₗ
        TensorProduct.map (intChainsMap (Y.equivariantFamilyMap f hf) p)
          (intChainsMap (Y'.equivariantFamilyMap f' hf') q) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, intChainsCross_tmul, TensorProduct.map_tmul,
    intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsCross_tmul]
  -- `rw` cannot reach the left side, whose orientation lies in the module of the product cell only
  -- up to unfolding; the generators of the two sides agree by
  -- `EquivariantFamily.map_equivariantFamilyMap_prod`. Elaborating the two arguments of
  -- `intChainsLof_congr` separately keeps the unification of the generators cheap.
  refine (intChainsMap_intChainsLof _ _ _).trans (intChainsLof_congr ?_ ?_)
  · exact congrArg (Generator.cast _)
      (EquivariantFamily.map_equivariantFamilyMap_prod f hf f' hf' g g')
  · -- The indices of `g.map _` and `g'.map _` are those of `g` and `g'` (`Generator.map_idx`), by
    -- definition, so the two orientations are the same term.
    rfl

end Naturality

/-! As for `SymplecticGeometry.CircleMFSet.intChainComplexCross`, the spaces of the circle
MF-sets and the spaces `X`, `X'`, `X₁` and `X₁'` are in `Type` here. -/

section NaturalityComplex

variable {Y Y' Z Z' : CircleMFSet.{0}} {X X' X₁ X₁' : Type} [TopologicalSpace X]
  [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X'] [TopologicalSpace X₁]
  [MulAction Circle X₁] [TopologicalSpace X₁'] [MulAction Circle X₁']

/-- **Naturality of the product of complexes of equivariant chains over `ℤ` in morphisms of
circle MF-sets**: the product followed by the truncation of the map of complexes induced by
`prodMap f f'` is the tensor product of the maps of complexes induced by `f` and by `f'` followed
by the product. -/
@[reassoc]
theorem intChainComplexCross_comp_truncate_map_intChainComplexPushforward
    (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    intChainComplexCross Y Y' X X' w ≫
        ChainComplex.truncate.map (intChainComplexPushforward (X × X') (prodMap f f')) =
      (intChainComplexPushforward X f ⊗ₘ intChainComplexPushforward X' f') ≫
        intChainComplexCross Z Z' X X' w := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    ιTensorObj_intChainComplexCross_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc,
    ιTensorObj_intChainComplexCross_f, intChainComplexPushforward_f, intChainComplexPushforward_f,
    intChainComplexPushforward_f]
  exact ModuleCat.hom_ext (intChainsPushforward_comp_intChainsCross w f f' p q n h)

/-- **Naturality of the product of complexes of equivariant chains over `ℤ` in equivariant
maps**: for continuous equivariant maps `f : X → X₁` and `f' : X' → X₁'`, the product followed by
the truncation of the map of complexes induced by `f × f'` is the tensor product of the maps of
complexes induced by `f` and by `f'` followed by the product. -/
@[reassoc]
theorem intChainComplexCross_comp_truncate_map_intChainComplexMap
    (w : PLCell.circle.orientation ⊤) (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    intChainComplexCross Y Y' X X' w ≫
        ChainComplex.truncate.map (intChainComplexMap ((Y.prod Y').equivariantFamilyMap
          (f.prodMap f') (fun c x => Prod.ext (hf c x.1) (hf' c x.2)))) =
      (intChainComplexMap (Y.equivariantFamilyMap f hf) ⊗ₘ
          intChainComplexMap (Y'.equivariantFamilyMap f' hf')) ≫
        intChainComplexCross Y Y' X₁ X₁' w := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    ιTensorObj_intChainComplexCross_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc,
    ιTensorObj_intChainComplexCross_f, intChainComplexMap_f, intChainComplexMap_f,
    intChainComplexMap_f]
  exact ModuleCat.hom_ext (intChainsMap_prodMap_comp_intChainsCross w h f hf f' hf')

end NaturalityComplex

section NaturalityRing

universe t

variable {Y Z : CircleMFSet.{v}} {Y' Z' : CircleMFSet.{v'}} {X X₁ : Type w} {X' X₁' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']
  [TopologicalSpace X₁] [MulAction Circle X₁] [TopologicalSpace X₁'] [MulAction Circle X₁']
  {R : Type t} [CommRing R]

/-- **Naturality of the product of equivariant chains over `R` in morphisms of circle MF-sets**:
the base change of `SymplecticGeometry.CircleMFSet.intChainsPushforward_comp_intChainsCross`. -/
theorem chainsPushforward_f_comp_chainsCross (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z)
    (f' : Y' ⟶ Z') (p q n : ℕ) (h : p + q = n) :
    ((chainsPushforward (X × X') R (prodMap f f')).f (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w p q n h =
      chainsCross Z Z' X X' R w p q n h ∘ₗ
        TensorProduct.map ((chainsPushforward X R f).f p).hom
          ((chainsPushforward X' R f').f q).hom := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, chainsCross_tmul_tmul,
    chainsPushforward_f_apply, chainsPushforward_f_apply, chainsPushforward_f_apply,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    chainsCross_tmul_tmul]
  exact congrArg _
    (LinearMap.congr_fun (intChainsPushforward_comp_intChainsCross w f f' p q n h) (a ⊗ₜ b))

/-- **Naturality of the product of equivariant chains over `R` in equivariant maps**: the base
change of `SymplecticGeometry.CircleMFSet.intChainsMap_prodMap_comp_intChainsCross`. -/
theorem chainsMap_prodMap_f_comp_chainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (f : C(X, X₁)) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (f' : C(X', X₁')) (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    ((chainsMap R ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
          (fun c x => Prod.ext (hf c x.1) (hf' c x.2)))).f (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w p q n h =
      chainsCross Y Y' X₁ X₁' R w p q n h ∘ₗ
        TensorProduct.map ((chainsMap R (Y.equivariantFamilyMap f hf)).f p).hom
          ((chainsMap R (Y'.equivariantFamilyMap f' hf')).f q).hom := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, chainsCross_tmul_tmul,
    chainsMap_f_apply, chainsMap_f_apply, chainsMap_f_apply, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, chainsCross_tmul_tmul]
  exact congrArg _
    (LinearMap.congr_fun (intChainsMap_prodMap_comp_intChainsCross w h f hf f' hf') (a ⊗ₜ b))

end NaturalityRing

/-! As for `SymplecticGeometry.CircleMFSet.chainsProd`, the spaces of the circle MF-sets and the
spaces `X`, `X'`, `X₁` and `X₁'` are in `Type` here. -/

section NaturalityRingComplex

universe t

variable {Y Y' Z Z' : CircleMFSet.{0}} {X X' X₁ X₁' : Type} [TopologicalSpace X]
  [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X'] [TopologicalSpace X₁]
  [MulAction Circle X₁] [TopologicalSpace X₁'] [MulAction Circle X₁'] {R : Type t} [CommRing R]

/-- **Naturality of the product of complexes of equivariant chains over `R` in morphisms of
circle MF-sets**: the product followed by the truncation of the map of complexes induced by
`prodMap f f'` is the tensor product of the maps of complexes induced by `f` and by `f'` followed
by the product. -/
@[reassoc]
theorem chainsProd_comp_truncate_map_chainsPushforward (w : PLCell.circle.orientation ⊤)
    (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    chainsProd Y Y' X X' R w ≫
        ChainComplex.truncate.map (chainsPushforward (X × X') R (prodMap f f')) =
      (chainsPushforward X R f ⊗ₘ chainsPushforward X' R f') ≫ chainsProd Z Z' X X' R w := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    ιTensorObj_chainsProd_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProd_f]
  exact ModuleCat.hom_ext (chainsPushforward_f_comp_chainsCross w f f' p q n h)

/-- **Naturality of the product of complexes of equivariant chains over `R` in equivariant
maps**: for continuous equivariant maps `f : X → X₁` and `f' : X' → X₁'`, the product followed by
the truncation of the map of complexes induced by `f × f'` is the tensor product of the maps of
complexes induced by `f` and by `f'` followed by the product. -/
@[reassoc]
theorem chainsProd_comp_truncate_map_chainsMap (w : PLCell.circle.orientation ⊤) (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    chainsProd Y Y' X X' R w ≫
        ChainComplex.truncate.map (chainsMap R ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
          (fun c x => Prod.ext (hf c x.1) (hf' c x.2)))) =
      (chainsMap R (Y.equivariantFamilyMap f hf) ⊗ₘ chainsMap R (Y'.equivariantFamilyMap f' hf')) ≫
        chainsProd Y Y' X₁ X₁' R w := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    ιTensorObj_chainsProd_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProd_f]
  exact ModuleCat.hom_ext (chainsMap_prodMap_f_comp_chainsCross w h f hf f' hf')

end NaturalityRingComplex

end CircleMFSet

end SymplecticGeometry

end
