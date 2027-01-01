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
public import Mathlib.Algebra.Homology.Monoidal
import SymplecticGeometry.Algebra.Homology.Monoidal.TensorDesc

/-!
# The product of equivariant chains: its Leibniz rule and its naturality

Let `Y` and `Y'` be circle MF-sets and `X`, `X'` spaces with actions of `Circle`. For generators
`g` of degree `p` of the equivariant chains of `Y` on `X` and `g'` of degree `q` of those of `Y'`
on `X'`, the product `SymplecticGeometry.CircleMFSet.EquivariantFamily.prod g g'` has degree
`p + q + 1`, since the base cell of its index is `(N × N') × S¹`. Its summand is the orientation
module of that cell; for an orientation `w` of the model circle, the orientations `z` of `N` and
`z'` of `N'` give the orientation `(z ⊗ z') ⊗ w` (`PLCell.orientationProd` twice).

The MF-set of bases of `Y.prod Y'` is the sheared product of `Y.base.prod Y'.base` with the
circle, so the family of equivariant maps of `Y.prod Y'` gives a family over `Y.base.prod Y'.base`
(`SymplecticGeometry.MFSet.Family.circleShearBase`), and
`SymplecticGeometry.CircleMFSet.prodPairing` pairs into it the families of equivariant maps of `Y`
and of `Y'`. The product `EquivariantFamily.prod g g'` is the shift
(`SymplecticGeometry.MFSet.Family.Generator.circleShearShift`) of the product of `g` and `g'`
under this pairing, and on summands, the shift
`SymplecticGeometry.MFSet.Family.intChainsCircleShear w` sends the summand of the latter at
`z ⊗ z'` to that of the former at `(z ⊗ z') ⊗ w`
(`SymplecticGeometry.CircleMFSet.intChainsCircleShear_intChainsLof_cast_prod`).

So everything here comes from the cross product of chains of families over MF-sets
(`MFSet/Chains/Family/Prod.lean`), followed by the shift, which commutes with the differentials
with no sign (`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear`) and
vanishes after the differential in degree zero
(`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear_zero`). The Leibniz
rule for the differential of a product of generators, read in degree `n + 1` for `p + q = n`
(`SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`) [Pardon2016, §8.7], is
the shift of `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod` for
`prodPairing`. As the circle coordinate comes last, the sign on its second sum is `(-1) ^ p`, as
for MF-sets.

The product of equivariant chains `SymplecticGeometry.CircleMFSet.intChainsCross w p q n h`, for
`p + q = n`, is the linear map from the tensor product of the equivariant chains of degrees `p` and
`q` to those of degree `n + 1` of `Y.prod Y'` on `X × X'` that sends `[g, z] ⊗ [g', z']` to the
product of generators at `(z ⊗ z') ⊗ w`: it is the cross product
`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` under `prodPairing`, followed by the
shift. Like `SymplecticGeometry.CircleMFSet.intTransfer`, it takes the orientation `w` of the model
circle as an argument. Its Leibniz rule, degree by degree
(`SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross` and its cases where a degree
is zero), is that of `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross`
followed by the shift. The sign `(-1) ^ p` of that rule is the sign of the differential of a
tensor product of complexes on the summand of degrees `(p, q)`, so the map on generators needs no
sign.

These maps, for all `p` and `q`, form the morphism of complexes
`SymplecticGeometry.CircleMFSet.intChainComplexCross w` from the tensor product of the complexes of
equivariant chains of `Y` and of `Y'` to the truncation `ChainComplex.truncate` of the complex of
equivariant chains of `Y.prod Y'`, whose module in degree `n` is that of degree `n + 1`: the
product raises degrees by one, as `SymplecticGeometry.CircleMFSet.transfer` does. Over a
commutative ring `R`, the product of chains of degrees `p` and `q`,
`SymplecticGeometry.CircleMFSet.chainsCross`, is in the same way the cross product over `R`
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross` under `prodPairing`, followed by the shift
over `R` `SymplecticGeometry.MFSet.Family.chainsCircleShear`; it is also the base change of the
product over `ℤ` (`SymplecticGeometry.CircleMFSet.chainsCross_tmul_tmul`). Its Leibniz rules are
those of `SymplecticGeometry.MFSet.Family.Pairing.chains_d_comp_chainsCross` followed by the
shift, and these maps form the morphism of complexes
`SymplecticGeometry.CircleMFSet.chainsProd w`. As
`SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` and
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd` (`MFSet/Chains/Family/Prod.lean`), both are
built by `ChainComplex.linearTensorDesc`, the form for modules of `ChainComplex.tensorDesc`
(`SymplecticGeometry/Algebra/Homology/Monoidal/TensorDesc.lean`), from the products in each pair
of degrees and their Leibniz rules, with the truncation as target:
its differential from degree `n + 1` to degree `n` is that from `n + 2` to `n + 1`
(`ChainComplex.truncate_obj_d`), which is the differential in those rules.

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
morphism of base MF-sets of `prodMap f f'` is a morphism of sheared products over
`MFSet.prodMap f.base f'.base`, so the map of chains that it induces commutes with the shift
(`SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsCircleShear`), and the
naturality over `ℤ` is that of the cross product under `prodPairing`
(`SymplecticGeometry.MFSet.Family.Pairing.intChainsPushforward_comp_intChainsCross`) followed by
the shift. In the
same way, for continuous equivariant maps `f : X → X₁` and `f' : X' → X₁'`, the product commutes
with the maps of equivariant chains induced by `f`, `f'` and `f × f'`
(`SymplecticGeometry.CircleMFSet.intChainComplexCross_comp_truncate_map_intChainComplexMap`,
`SymplecticGeometry.CircleMFSet.chainsProd_comp_truncate_map_chainsMap`). There the map of
chains of `f × f'` commutes with the shift through the morphism of families over the base that it
induces (`SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsCircleShear`), which sends
products under `prodPairing` to the products of the images
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_circleShearBase_prodPairing_prod`), and the
naturality over `ℤ` is that of the cross product under `prodPairing` in morphisms of families
(`SymplecticGeometry.MFSet.Family.Pairing.intChainsMap_comp_intChainsCross`). These statements and
their proofs are adapted from `SymplecticGeometry.MFSet.CellMapFamily.pushforward_prod`,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexPushforward`,
`SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward`,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexMap` and
`SymplecticGeometry.MFSet.chainsProd_comp_chainsMap` (`MFSet/Chains/CrossProduct.lean`), for the
cross product of chains of MF-sets, with the truncation on the target side as in
`SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsPushforward`. The reduction of
the complex-level statements to the degreewise ones is `ChainComplex.linearTensorDesc_naturality`,
the form for modules of `ChainComplex.tensorDesc_naturality`, which adapts Tau Ceti's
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

* `SymplecticGeometry.CircleMFSet.intChainsCircleShear_intChainsLof_cast_prod`: the shift of a
  product of generators under `prodPairing` is their product `EquivariantFamily.prod`.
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
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_circleShearBase_prodPairing_prod`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_equivariantFamilyMap_prod`: products of
  equivariant maps and of generators under morphisms of circle MF-sets and equivariant maps.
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

/-- The shift `SymplecticGeometry.MFSet.Family.intChainsCircleShear w n` of the summand of the
product of generators `g` and `g'` under `SymplecticGeometry.CircleMFSet.prodPairing`, read in
degree `n`, at the orientation `z ⊗ z'` is the summand of their product
`EquivariantFamily.prod g g'`, read in degree `n + 1`, at the orientation `(z ⊗ z') ⊗ w`. -/
theorem intChainsCircleShear_intChainsLof_cast_prod (w : PLCell.circle.orientation ⊤)
    {p q n : ℕ} (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intChainsCircleShear w n
        (intChainsLof (((prodPairing Y Y' X X').prod g g').cast h)
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z'))) =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) := by
  -- The shift of the cast product and the cast of `EquivariantFamily.prod g g'` have the same
  -- index and element (`EquivariantFamily.prod_def`).
  exact (intChainsCircleShear_intChainsLof w _ _).trans (intChainsLof_congr
    (Generator.ext rfl rfl) (heq_of_eq (PLCell.orientationProdCircle_apply _ w _)))

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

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
  rcases n with _ | n
  · -- In degree zero both generators have degree zero, so both sums are empty, and the shift
    -- from degree zero is killed by the differential.
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [← intChainsCircleShear_intChainsLof_cast_prod w h, ← LinearMap.comp_apply,
      intDifferential_comp_intChainsCircleShear_zero, LinearMap.zero_apply,
      g.finsum_codimOne_eq_zero, g'.finsum_codimOne_eq_zero, smul_zero, add_zero]
  · rw [← intChainsCircleShear_intChainsLof_cast_prod w h, ← LinearMap.comp_apply,
      intDifferential_comp_intChainsCircleShear, LinearMap.comp_apply,
      Pairing.intDifferential_intChainsLof_cast_prod, map_add, map_zsmul,
      map_finsum _ (Set.toFinite _), map_finsum _ (Set.toFinite _)]
    exact congrArg₂ (fun a b => a + (-1 : ℤ) ^ p • b)
      (finsum_congr fun s => intChainsCircleShear_intChainsLof_cast_prod w _ _ g' _ z')
      (finsum_congr fun t => intChainsCircleShear_intChainsLof_cast_prod w _ g _ z _)

/-! ### The product as a linear map -/

variable (Y Y' X X') in
/-- The **product of equivariant chains** of degree `p` of `Y` on `X` and of degree `q` of `Y'`
on `X'`, with values in the equivariant chains of degree `n + 1` of `Y.prod Y'` on `X × X'`, for
`p + q = n` and an orientation `w` of the model circle: the cross product
`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` under
`SymplecticGeometry.CircleMFSet.prodPairing`, followed by the shift
`SymplecticGeometry.MFSet.Family.intChainsCircleShear w n`. It sends `[g, z] ⊗ [g', z']` to the
summand of the product of generators `EquivariantFamily.prod g g'`, read in degree `n + 1`, at the
orientation `(z ⊗ z') ⊗ w` (`SymplecticGeometry.CircleMFSet.intChainsCross_tmul`). -/
def intChainsCross (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    (Y.equivariantFamily X).intChains p ⊗[ℤ] (Y'.equivariantFamily X').intChains q →ₗ[ℤ]
      ((Y.prod Y').equivariantFamily (X × X')).intChains (n + 1) :=
  ((Y.prod Y').equivariantFamily (X × X')).intChainsCircleShear w n ∘ₗ
    (prodPairing Y Y' X X').intChainsCross p q n h

variable (Y Y' X X') in
/-- `SymplecticGeometry.CircleMFSet.intChainsCross` is the shift of the cross product of chains
under `SymplecticGeometry.CircleMFSet.prodPairing`. -/
theorem intChainsCross_def (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    intChainsCross Y Y' X X' w p q n h =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsCircleShear w n ∘ₗ
        (prodPairing Y Y' X X').intChainsCross p q n h :=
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
  rw [intChainsCross_def, LinearMap.comp_apply, Pairing.intChainsCross_tmul,
    intChainsCircleShear_intChainsLof_cast_prod]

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
  rw [intChainsCross_def, intChainsCross_def, intChainsCross_def, ← LinearMap.comp_assoc,
    intDifferential_comp_intChainsCircleShear, LinearMap.comp_assoc,
    Pairing.intDifferential_comp_intChainsCross, LinearMap.comp_add, LinearMap.comp_smul,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The Leibniz rule for the product of equivariant chains of degrees `0` and `q + 1`: the
differential of the product is the product with the differential of the second factor. -/
theorem intDifferential_comp_intChainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w 0 (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w 0 q n (by omega) ∘ₗ
        ((Y'.equivariantFamily X').intDifferential q).lTensor
          ((Y.equivariantFamily X).intChains 0) := by
  rw [intChainsCross_def, intChainsCross_def, ← LinearMap.comp_assoc,
    intDifferential_comp_intChainsCircleShear, LinearMap.comp_assoc,
    Pairing.intDifferential_comp_intChainsCross_zero_left, LinearMap.comp_assoc]

/-- The Leibniz rule for the product of equivariant chains of degrees `p + 1` and `0`: the
differential of the product is the product with the differential of the first factor. -/
theorem intDifferential_comp_intChainsCross_zero_right (w : PLCell.circle.orientation ⊤)
    {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) 0 (n + 1) h =
      intChainsCross Y Y' X X' w p 0 n (by omega) ∘ₗ
        ((Y.equivariantFamily X).intDifferential p).rTensor
          ((Y'.equivariantFamily X').intChains 0) := by
  rw [intChainsCross_def, intChainsCross_def, ← LinearMap.comp_assoc,
    intDifferential_comp_intChainsCircleShear, LinearMap.comp_assoc,
    Pairing.intDifferential_comp_intChainsCross_zero_right, LinearMap.comp_assoc]

end Int

/-! ### The product as a morphism of complexes over `ℤ`

Mathlib's monoidal structure on `ModuleCat.{u} ℤ` is defined only for `u = 0`, as `ℤ : Type`, so
here the spaces of the circle MF-sets and the spaces `X` and `X'` are in `Type`. As the product
raises the degree by one, its target is the truncation `ChainComplex.truncate` of the complex of
equivariant chains of `Y.prod Y'`, whose module in degree `n` is that of degree `n + 1`. -/

section Complex

variable {Y Y' : CircleMFSet.{0}} {X X' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X']

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross` for
chains of degrees `p + 1` and `q + 1`, written with the differentials and modules of the complexes
of equivariant chains and of the truncation. -/
theorem truncate_intChainComplex_d_comp_intChainsCross (w : PLCell.circle.orientation ⊤)
    {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex).d
          (n + 1) n).hom ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w p (q + 1) n (by omega) ∘ₗ
          ((Y.equivariantFamily X).intChainComplex.d (p + 1) p).hom.rTensor
            ((Y'.equivariantFamily X').intChainComplex.X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) • intChainsCross Y Y' X X' w (p + 1) q n (by omega) ∘ₗ
          ((Y'.equivariantFamily X').intChainComplex.d (q + 1) q).hom.lTensor
            ((Y.equivariantFamily X).intChainComplex.X (p + 1)) := by
  simpa only [ChainComplex.truncate_obj_d, intChainComplexD_succ, ModuleCat.hom_ofHom] using
    intDifferential_comp_intChainsCross w h

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_left`
for chains of degrees `0` and `q + 1`, written with the differentials and modules of the complexes
of equivariant chains and of the truncation. -/
theorem truncate_intChainComplex_d_comp_intChainsCross_zero_left
    (w : PLCell.circle.orientation ⊤) {q n : ℕ} (h : 0 + (q + 1) = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex).d
          (n + 1) n).hom ∘ₗ
        intChainsCross Y Y' X X' w 0 (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w 0 q n (by omega) ∘ₗ
        ((Y'.equivariantFamily X').intChainComplex.d (q + 1) q).hom.lTensor
          ((Y.equivariantFamily X).intChainComplex.X 0) := by
  simpa only [ChainComplex.truncate_obj_d, intChainComplexD_succ, ModuleCat.hom_ofHom] using
    intDifferential_comp_intChainsCross_zero_left w h

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_right`
for chains of degrees `p + 1` and `0`, written with the differentials and modules of the complexes
of equivariant chains and of the truncation. -/
theorem truncate_intChainComplex_d_comp_intChainsCross_zero_right
    (w : PLCell.circle.orientation ⊤) {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex).d
          (n + 1) n).hom ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) 0 (n + 1) h =
      intChainsCross Y Y' X X' w p 0 n (by omega) ∘ₗ
        ((Y.equivariantFamily X).intChainComplex.d (p + 1) p).hom.rTensor
          ((Y'.equivariantFamily X').intChainComplex.X 0) := by
  simpa only [ChainComplex.truncate_obj_d, intChainComplexD_succ, ModuleCat.hom_ofHom] using
    intDifferential_comp_intChainsCross_zero_right w h

variable (Y Y' X X') in
/-- The **product of equivariant chains** over `ℤ`, for an orientation `w` of the model circle, as
a morphism of complexes from the tensor product of the complexes of equivariant chains of `Y` on
`X` and of `Y'` on `X'` to the truncation of the complex of equivariant chains of `Y.prod Y'` on
`X × X'`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.CircleMFSet.intChainsCross w p q (p + q)`. -/
def intChainComplexCross (w : PLCell.circle.orientation ⊤) :
    (Y.equivariantFamily X).intChainComplex ⊗ (Y'.equivariantFamily X').intChainComplex ⟶
      ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex :=
  ChainComplex.linearTensorDesc (K := (Y.equivariantFamily X).intChainComplex)
    (L := (Y'.equivariantFamily X').intChainComplex)
    (M := ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex)
    (intChainsCross Y Y' X X' w)
    (fun _ _ _ h => truncate_intChainComplex_d_comp_intChainsCross w h)
    (fun _ _ h => truncate_intChainComplex_d_comp_intChainsCross_zero_left w h)
    (fun _ _ h => truncate_intChainComplex_d_comp_intChainsCross_zero_right w h)

variable (Y Y' X X') in
/-- `SymplecticGeometry.CircleMFSet.intChainComplexCross` unfolded. -/
theorem intChainComplexCross_def (w : PLCell.circle.orientation ⊤) :
    intChainComplexCross Y Y' X X' w =
      ChainComplex.linearTensorDesc (K := (Y.equivariantFamily X).intChainComplex)
        (L := (Y'.equivariantFamily X').intChainComplex)
        (M := ChainComplex.truncate.obj ((Y.prod Y').equivariantFamily (X × X')).intChainComplex)
        (intChainsCross Y Y' X X' w)
        (fun _ _ _ h => truncate_intChainComplex_d_comp_intChainsCross w h)
        (fun _ _ h => truncate_intChainComplex_d_comp_intChainsCross_zero_left w h)
        (fun _ _ h => truncate_intChainComplex_d_comp_intChainsCross_zero_right w h) :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the product of complexes of
equivariant chains over `ℤ` is `SymplecticGeometry.CircleMFSet.intChainsCross w p q n h`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_intChainComplexCross_f (w : PLCell.circle.orientation ⊤) (p q n : ℕ)
    (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.equivariantFamily X).intChainComplex
          (Y'.equivariantFamily X').intChainComplex p q n h ≫
        (intChainComplexCross Y Y' X X' w).f n =
      ModuleCat.ofHom (intChainsCross Y Y' X X' w p q n h) :=
  ChainComplex.ιTensorObj_linearTensorDesc_f _ _ _ _ p q n h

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

For a commutative ring `R`, the product over `R` is the cross product of chains over `R`
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross` under
`SymplecticGeometry.CircleMFSet.prodPairing`, followed by the shift over `R`
`SymplecticGeometry.MFSet.Family.chainsCircleShear`, as over `ℤ`. Its Leibniz rules are those of
`SymplecticGeometry.MFSet.Family.Pairing.chains_d_comp_chainsCross` followed by the shift, which
commutes with the differentials (`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear`).
-/

section Ring

universe t

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']
  {R : Type t} [CommRing R]

variable (Y Y' X X' R) in
/-- The **product of equivariant chains** over `R` of degree `p` of `Y` on `X` and of degree `q`
of `Y'` on `X'`, with values in the equivariant chains over `R` of degree `n + 1` of `Y.prod Y'`
on `X × X'`, for `p + q = n` and an orientation `w` of the model circle: the cross product of
chains over `R` `SymplecticGeometry.MFSet.Family.Pairing.chainsCross` under
`SymplecticGeometry.CircleMFSet.prodPairing`, followed by the shift
`SymplecticGeometry.MFSet.Family.chainsCircleShear R w n`. It sends `(r ⊗ a) ⊗ (s ⊗ b)` to
`(r * s) ⊗ (a × b)`, where `a × b` is the product over `ℤ`
(`SymplecticGeometry.CircleMFSet.chainsCross_tmul_tmul`). -/
def chainsCross (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    (Y.chains X R).X p ⊗[R] (Y'.chains X' R).X q →ₗ[R]
      ((Y.prod Y').chains (X × X') R).X (n + 1) :=
  ((Y.prod Y').equivariantFamily (X × X')).chainsCircleShear R w n ∘ₗ
    (prodPairing Y Y' X X').chainsCross R p q n h

variable (Y Y' X X' R) in
/-- `SymplecticGeometry.CircleMFSet.chainsCross` is the shift over `R` of the cross product of
chains over `R` under `SymplecticGeometry.CircleMFSet.prodPairing`. -/
theorem chainsCross_def (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    chainsCross Y Y' X X' R w p q n h =
      ((Y.prod Y').equivariantFamily (X × X')).chainsCircleShear R w n ∘ₗ
        (prodPairing Y Y' X X').chainsCross R p q n h :=
  (rfl)

/-- The product over `R` sends `(r ⊗ a) ⊗ (s ⊗ b)` to `(r * s) ⊗ (a × b)`, where `a × b` is the
product over `ℤ`. -/
theorem chainsCross_tmul_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ} (h : p + q = n)
    (r s : R) (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) :
    chainsCross Y Y' X X' R w p q n h ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) =
      (r * s) ⊗ₜ intChainsCross Y Y' X X' w p q n h (a ⊗ₜ b) := by
  rw [chainsCross_def, LinearMap.comp_apply, Pairing.chainsCross_tmul_tmul,
    chainsCircleShear_tmul, intChainsCross_def, LinearMap.comp_apply]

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
`p + 1` and `q + 1`: the shift over `R` of
`SymplecticGeometry.MFSet.Family.Pairing.chains_d_comp_chainsCross` for `prodPairing`. -/
theorem chains_d_comp_chainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w p (q + 1) n (by omega) ∘ₗ
          ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          chainsCross Y Y' X X' R w (p + 1) q n (by omega) ∘ₗ
            ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X (p + 1)) := by
  rw [chainsCross_def, chainsCross_def, chainsCross_def, ← LinearMap.comp_assoc,
    chains_d_comp_chainsCircleShear, LinearMap.comp_assoc, Pairing.chains_d_comp_chainsCross,
    LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The Leibniz rule for the product of equivariant chains over `R` of degrees `0` and `q + 1`. -/
theorem chains_d_comp_chainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w 0 (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w 0 q n (by omega) ∘ₗ
        ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X 0) := by
  rw [chainsCross_def, chainsCross_def, ← LinearMap.comp_assoc, chains_d_comp_chainsCircleShear,
    LinearMap.comp_assoc, Pairing.chains_d_comp_chainsCross_zero_left, LinearMap.comp_assoc]

/-- The Leibniz rule for the product of equivariant chains over `R` of degrees `p + 1` and `0`. -/
theorem chains_d_comp_chainsCross_zero_right (w : PLCell.circle.orientation ⊤) {p n : ℕ}
    (h : p + 1 + 0 = n + 1) :
    (((Y.prod Y').chains (X × X') R).d (n + 1 + 1) (n + 1)).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) 0 (n + 1) h =
      chainsCross Y Y' X X' R w p 0 n (by omega) ∘ₗ
        ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X 0) := by
  rw [chainsCross_def, chainsCross_def, ← LinearMap.comp_assoc, chains_d_comp_chainsCircleShear,
    LinearMap.comp_assoc, Pairing.chains_d_comp_chainsCross_zero_right, LinearMap.comp_assoc]

end Ring

/-! As for `SymplecticGeometry.CircleMFSet.intChainComplexCross`, Mathlib's monoidal structure on
`ModuleCat.{t} R` needs the modules in the universe of `R`, so here the spaces of the circle
MF-sets and the spaces `X` and `X'` are in `Type`. -/

section RingComplex

universe t

variable {Y Y' : CircleMFSet.{0}} {X X' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] {R : Type t} [CommRing R]

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross` for chains of
degrees `p + 1` and `q + 1`, written with the differential of the truncation. -/
theorem truncate_chains_d_comp_chainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R)).d (n + 1) n).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w p (q + 1) n (by omega) ∘ₗ
          ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          chainsCross Y Y' X X' R w (p + 1) q n (by omega) ∘ₗ
            ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X (p + 1)) := by
  rw [ChainComplex.truncate_obj_d]
  exact chains_d_comp_chainsCross w h

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross_zero_left` for
chains of degrees `0` and `q + 1`, written with the differential of the truncation. -/
theorem truncate_chains_d_comp_chainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R)).d (n + 1) n).hom ∘ₗ
        chainsCross Y Y' X X' R w 0 (q + 1) (n + 1) h =
      chainsCross Y Y' X X' R w 0 q n (by omega) ∘ₗ
        ((Y'.chains X' R).d (q + 1) q).hom.lTensor ((Y.chains X R).X 0) := by
  rw [ChainComplex.truncate_obj_d]
  exact chains_d_comp_chainsCross_zero_left w h

/-- The Leibniz rule `SymplecticGeometry.CircleMFSet.chains_d_comp_chainsCross_zero_right` for
chains of degrees `p + 1` and `0`, written with the differential of the truncation. -/
theorem truncate_chains_d_comp_chainsCross_zero_right (w : PLCell.circle.orientation ⊤)
    {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R)).d (n + 1) n).hom ∘ₗ
        chainsCross Y Y' X X' R w (p + 1) 0 (n + 1) h =
      chainsCross Y Y' X X' R w p 0 n (by omega) ∘ₗ
        ((Y.chains X R).d (p + 1) p).hom.rTensor ((Y'.chains X' R).X 0) := by
  rw [ChainComplex.truncate_obj_d]
  exact chains_d_comp_chainsCross_zero_right w h

variable (Y Y' X X' R) in
/-- The **product of equivariant chains** over a commutative ring `R`, for an orientation `w` of
the model circle, as a morphism of complexes from the tensor product of the complexes of
equivariant chains of `Y` on `X` and of `Y'` on `X'` to the truncation of the complex of
equivariant chains of `Y.prod Y'` on `X × X'`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.CircleMFSet.chainsCross`, the base change of the product over `ℤ`. -/
def chainsProd (w : PLCell.circle.orientation ⊤) :
    Y.chains X R ⊗ Y'.chains X' R ⟶ ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R) :=
  ChainComplex.linearTensorDesc (K := Y.chains X R) (L := Y'.chains X' R)
    (M := ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R)) (chainsCross Y Y' X X' R w)
    (fun _ _ _ h => truncate_chains_d_comp_chainsCross w h)
    (fun _ _ h => truncate_chains_d_comp_chainsCross_zero_left w h)
    (fun _ _ h => truncate_chains_d_comp_chainsCross_zero_right w h)

variable (Y Y' X X' R) in
/-- `SymplecticGeometry.CircleMFSet.chainsProd` unfolded. -/
theorem chainsProd_def (w : PLCell.circle.orientation ⊤) :
    chainsProd Y Y' X X' R w =
      ChainComplex.linearTensorDesc (K := Y.chains X R) (L := Y'.chains X' R)
        (M := ChainComplex.truncate.obj ((Y.prod Y').chains (X × X') R))
        (chainsCross Y Y' X X' R w)
        (fun _ _ _ h => truncate_chains_d_comp_chainsCross w h)
        (fun _ _ h => truncate_chains_d_comp_chainsCross_zero_left w h)
        (fun _ _ h => truncate_chains_d_comp_chainsCross_zero_right w h) :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the product of complexes of
equivariant chains over `R` is `SymplecticGeometry.CircleMFSet.chainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_chainsProd_f (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (Y'.chains X' R) p q n h ≫
        (chainsProd Y Y' X X' R w).f n =
      ModuleCat.ofHom (chainsCross Y Y' X X' R w p q n h) :=
  ChainComplex.ιTensorObj_linearTensorDesc_f (R := R) _ _ _ _ p q n h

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

/-- **Naturality of the product of equivariant chains in morphisms of circle MF-sets**: the
product followed by the map of equivariant chains induced by `prodMap f f'` is the product of the
images under the maps of equivariant chains induced by `f` and by `f'`. -/
theorem intChainsPushforward_comp_intChainsCross (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z)
    (f' : Y' ⟶ Z') (p q n : ℕ) (h : p + q = n) :
    intChainsPushforward (X := X × X') (prodMap f f') (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w p q n h =
      intChainsCross Z Z' X X' w p q n h ∘ₗ
        TensorProduct.map (intChainsPushforward f p) (intChainsPushforward f' q) := by
  rw [intChainsCross_def, intChainsCross_def, intChainsPushforward_def, intChainsPushforward_def,
    intChainsPushforward_def]
  -- The morphism of base MF-sets of `prodMap f f'` is the morphism of sheared products
  -- `prodBaseMap f f'` over `MFSet.prodMap f.base f'.base`, so the map of chains that it induces
  -- commutes with the shift. The proofs of compatibility of the shifts in the sheared products
  -- are not found by unification, so they are given, and `rw` rewrites with the stated form.
  have hshear :
      MFSet.Family.intChainsPushforward (equivariantFamilyHomOver (X × X') (prodMap f f'))
          (n + 1) ∘ₗ
        ((Y.prod Y').equivariantFamily (X × X')).intChainsCircleShear w n =
      ((Z.prod Z').equivariantFamily (X × X')).intChainsCircleShear w n ∘ₗ
        MFSet.Family.intChainsPushforward
          (HomOver.circleShearBase (hc_add := fun x => Y.prodBaseShift_add_prodBaseShift_of_eq Y' x)
            (hc'_add := fun x => Z.prodBaseShift_add_prodBaseShift_of_eq Z' x)
            (hk_face := fun x _ hu y hy => prodBaseShift_add_shift_sub_shift f f' x hu y hy)
            (equivariantFamilyHomOver (X × X') (prodMap f f'))) n :=
    intChainsPushforward_comp_intChainsCircleShear _ w n
  rw [← LinearMap.comp_assoc, hshear, LinearMap.comp_assoc, LinearMap.comp_assoc,
    (prodPairing Y Y' X X').intChainsPushforward_comp_intChainsCross (prodPairing Z Z' X X')
      _ _ _ p q n h]
  -- The image of a product of generators under `prodMap f f'` is the product of their images;
  -- `HomOver.circleShearBase` is not exposed, so its maps are read by `circleShearBase_app`.
  refine fun g g' => Generator.ext rfl ((cast_eq _ _).trans ?_)
  rw [Generator.pushforward_val]
  refine (HomOver.circleShearBase_app
    (hc_add := fun x => Y.prodBaseShift_add_prodBaseShift_of_eq Y' x)
    (hc'_add := fun x => Z.prodBaseShift_add_prodBaseShift_of_eq Z' x)
    (hk_face := fun x _ hu y hy => prodBaseShift_add_shift_sub_shift f f' x hu y hy) _ _ _).trans ?_
  rw [equivariantFamilyHomOver_app, Pairing.prod_val, Pairing.prod_val, prodPairing_pair,
    prodPairing_pair, Generator.pushforward_val, Generator.pushforward_val,
    equivariantFamilyHomOver_app, equivariantFamilyHomOver_app]
  exact EquivariantCellMap.pushforward_prod f f' g.val g'.val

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

/-- The image of the product under `SymplecticGeometry.CircleMFSet.prodPairing` of generators `g`
and `g'` under the morphism of families over the base induced by `f × f'` is the product of their
images under the morphisms induced by `f` and by `f'`. -/
theorem EquivariantFamily.map_circleShearBase_prodPairing_prod {m n : ℕ} (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (g : (Y.equivariantFamily X).Generator m) (g' : (Y'.equivariantFamily X').Generator n) :
    ((prodPairing Y Y' X X').prod g g').map ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
        (fun c x => Prod.ext (hf c x.1) (hf' c x.2))).circleShearBase =
      (prodPairing Y Y' X₁ X₁').prod (g.map (Y.equivariantFamilyMap f hf))
        (g'.map (Y'.equivariantFamilyMap f' hf')) :=
  Generator.ext rfl (by
    rw [cast_eq, Generator.map_val, Hom.circleShearBase_app, equivariantFamilyMap_app,
      Pairing.prod_val, Pairing.prod_val, prodPairing_pair, prodPairing_pair, Generator.map_val,
      Generator.map_val, equivariantFamilyMap_app, equivariantFamilyMap_app]
    exact EquivariantCellMap.postcomp_prod f hf f' hf' _ _)

/-- The image of the product of generators `g` and `g'` under the morphism of families induced by
`f × f'` is the product of their images under the morphisms induced by `f` and by `f'`. -/
theorem EquivariantFamily.map_equivariantFamilyMap_prod {m n : ℕ} (f : C(X, X₁))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X₁'))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (g : (Y.equivariantFamily X).Generator m) (g' : (Y'.equivariantFamily X').Generator n) :
    (prod g g').map ((Y.prod Y').equivariantFamilyMap (f.prodMap f')
        (fun c x => Prod.ext (hf c x.1) (hf' c x.2))) =
      prod (g.map (Y.equivariantFamilyMap f hf)) (g'.map (Y'.equivariantFamilyMap f' hf')) := by
  rw [prod_def, prod_def, ← Generator.circleShearShift_map,
    map_circleShearBase_prodPairing_prod f hf f' hf' g g']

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
  -- The map of chains of `f × f'` commutes with the shift, through the morphism of families over
  -- the base that it induces, and that morphism sends products under `prodPairing` to products.
  rw [intChainsCross_def, intChainsCross_def, ← LinearMap.comp_assoc,
    intChainsMap_comp_intChainsCircleShear, LinearMap.comp_assoc, LinearMap.comp_assoc,
    (prodPairing Y Y' X X').intChainsMap_comp_intChainsCross (prodPairing Y Y' X₁ X₁') _ _ _ p q n h
      (EquivariantFamily.map_circleShearBase_prodPairing_prod f hf f' hf')]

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
  rw [intChainComplexCross_def, intChainComplexCross_def]
  refine ChainComplex.linearTensorDesc_naturality fun p q n h => ?_
  rw [ChainComplex.truncate_map_f, intChainComplexPushforward_f, intChainComplexPushforward_f,
    intChainComplexPushforward_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact intChainsPushforward_comp_intChainsCross w f f' p q n h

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
  rw [intChainComplexCross_def, intChainComplexCross_def]
  refine ChainComplex.linearTensorDesc_naturality fun p q n h => ?_
  rw [ChainComplex.truncate_map_f, intChainComplexMap_f, intChainComplexMap_f,
    intChainComplexMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact intChainsMap_prodMap_comp_intChainsCross w h f hf f' hf'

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
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_)
    (intChainsPushforward_comp_intChainsCross w f f' p q n h)
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, chainsPushforward_f_apply,
      LinearMap.baseChange_tmul, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, TensorProduct.map_tmul, chainsPushforward_f_apply,
      chainsPushforward_f_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      chainsCross_tmul_tmul, mul_one, LinearMap.comp_apply, TensorProduct.map_tmul]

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
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_)
    (intChainsMap_prodMap_comp_intChainsCross w h f hf f' hf')
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, chainsMap_f_apply,
      LinearMap.baseChange_tmul, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, TensorProduct.map_tmul, chainsMap_f_apply, chainsMap_f_apply,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, chainsCross_tmul_tmul, mul_one,
      LinearMap.comp_apply, TensorProduct.map_tmul]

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
  rw [chainsProd_def, chainsProd_def]
  refine ChainComplex.linearTensorDesc_naturality (R := R) fun p q n h => ?_
  rw [ChainComplex.truncate_map_f]
  exact chainsPushforward_f_comp_chainsCross w f f' p q n h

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
  rw [chainsProd_def, chainsProd_def]
  refine ChainComplex.linearTensorDesc_naturality (R := R) fun p q n h => ?_
  rw [ChainComplex.truncate_map_f]
  exact chainsMap_prodMap_f_comp_chainsCross w h f hf f' hf'

end NaturalityRingComplex

end CircleMFSet

end SymplecticGeometry

end
