/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Basic
public import Mathlib.Algebra.Homology.Augment
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Prod

/-!
# The product of equivariant chains and its Leibniz rule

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

end CircleMFSet

end SymplecticGeometry

end
