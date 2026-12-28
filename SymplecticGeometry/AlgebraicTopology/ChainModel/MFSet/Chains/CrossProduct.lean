/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import TauCeti.Algebra.Homology.Monoidal.Summand
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Prod
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward

/-!
# The cross product of chains of MF-sets

For MF-sets `Y` and `Y'` and spaces `X` and `X'`, the cross product of chains over `ℤ` is the
morphism of complexes `SymplecticGeometry.MFSet.intChainComplexCross` from the tensor product
`(Y.cellMapFamily X).intChainComplex ⊗ (Y'.cellMapFamily X').intChainComplex` (Mathlib's monoidal
structure on `ChainComplex (ModuleCat ℤ) ℕ`) to the complex of chains
`((Y.prod Y').cellMapFamily (X × X')).intChainComplex` of the product of MF-sets [Pardon2016, §8.7].
On the summand of degrees `(p, q)` it is the linear map `SymplecticGeometry.MFSet.intChainsCross`,
which sends `[g, z] ⊗ [g', w]` to the product of generators `CellMapFamily.prod g g'` with the
product orientation of `z` and `w` (`PLCell.orientationProd`). For a commutative ring `R`, the
cross product over `R` is the morphism of complexes `SymplecticGeometry.MFSet.chainsProd` from
`Y.chains X R ⊗ Y'.chains X' R` to `(Y.prod Y').chains (X × X') R`, which is the base change
`SymplecticGeometry.MFSet.chainsCross` of `SymplecticGeometry.MFSet.intChainsCross` on the summand
of degrees `(p, q)`.

These four are the cross products of chains of families of `MFSet/Chains/Family/Prod.lean`
(`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross`,
`SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross`,
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross` and
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd`) under the pairing
`SymplecticGeometry.MFSet.cellMapPairing` of the families of continuous maps, where their Leibniz
rules are proved. This file gives them on generators and proves their naturality and
associativity.

The cross product is natural in morphisms of MF-sets: for `f : Y ⟶ Z` and `f' : Y' ⟶ Z'`, the image
of a product of generators under `MFSet.prodMap f f'` is the product of their images
(`SymplecticGeometry.MFSet.CellMapFamily.pushforward_prod`), and the transport of orientations
along the product of two isomorphisms of cells sends a product orientation to the product of the
transports (`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`), so pushing forward along
`MFSet.prodMap f f'` after the cross product is the cross product after pushing forward along `f`
and `f'`, over `ℤ` and, by base change, over `R`.

It is also natural in continuous maps of the two spaces [Pardon2016, §8.7]: the map of
chains induced by `f × f'` sends the product of generators `CellMapFamily.prod g g'` to the product
of the images of `g` under `f` and of `g'` under `f'`, which has the same index, so the orientations
need no transport (`SymplecticGeometry.MFSet.intChainsMap_prodMap_comp_intChainsCross`).

The naturality of the morphisms of complexes, both in morphisms of MF-sets,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexPushforward` and
`SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward`, and in continuous maps,
`SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexMap` and
`SymplecticGeometry.MFSet.chainsProd_comp_chainsMap`, is adapted from Tau Ceti's
`cubicalCrossProduct_naturality`
(`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`), for normalized cubical
chains. The reduction of the associativity of these morphisms of complexes,
`SymplecticGeometry.MFSet.intChainComplexCross_assoc` and
`SymplecticGeometry.MFSet.chainsProd_assoc`, to the summands of degrees `(p, q, r)` is adapted from
Tau Ceti's `truncLE'TensorHom_assoc` (`TauCeti/Algebra/Homology/Monoidal/TruncLE.lean`).

## Main definitions

* `SymplecticGeometry.MFSet.intChainsCross`: the cross product of chains of degrees `p` and `q`.
* `SymplecticGeometry.MFSet.intChainComplexCross`: the cross product as a morphism of complexes.
* `SymplecticGeometry.MFSet.chainsCross`: the cross product of chains over a commutative ring `R`
  of degrees `p` and `q`.
* `SymplecticGeometry.MFSet.chainsProd`: the cross product over `R` as a morphism of complexes.

## Main results

* `SymplecticGeometry.MFSet.intChainsCross_tmul`: the cross product of two generators.
* `SymplecticGeometry.MFSet.ιTensorObj_intChainComplexCross_f`: the morphism of complexes on the
  summand of degrees `(p, q)`.
* `SymplecticGeometry.MFSet.chainsCross_tmul_tmul`: the cross product over `R` on pure tensors.
* `SymplecticGeometry.MFSet.ιTensorObj_chainsProd_f`: the morphism of complexes over `R` on the
  summand of degrees `(p, q)`.
* `SymplecticGeometry.MFSet.intChainsPushforward_comp_intChainsCross`,
  `SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexPushforward`: naturality of
  the cross product over `ℤ` in morphisms of MF-sets.
* `SymplecticGeometry.MFSet.chainsPushforward_f_comp_chainsCross`,
  `SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward`: naturality of the cross product
  over `R` in morphisms of MF-sets.
* `SymplecticGeometry.MFSet.intChainsMap_prodMap_comp_intChainsCross`,
  `SymplecticGeometry.MFSet.intChainComplexCross_comp_intChainComplexMap`,
  `SymplecticGeometry.MFSet.chainsMap_prodMap_f_comp_chainsCross`,
  `SymplecticGeometry.MFSet.chainsProd_comp_chainsMap`: naturality of the cross product, over `ℤ`
  and over `R`, in continuous maps of the two spaces; a map of only one space is the case where the
  other map is the identity.
* `SymplecticGeometry.MFSet.intChainsCross_assoc`,
  `SymplecticGeometry.MFSet.intChainComplexCross_assoc`,
  `SymplecticGeometry.MFSet.chainsCross_assoc`, `SymplecticGeometry.MFSet.chainsProd_assoc`:
  associativity of the cross product, over `ℤ` and
  over `R`, after pushing forward along the associators of MF-sets and of spaces.
* `SymplecticGeometry.MFSet.intChains_tensor_tensor_hom_ext`,
  `SymplecticGeometry.MFSet.chains_tensor_tensor_hom_ext`: linear maps out of an iterated tensor
  product of chains are determined on generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

variable {Y Y' : MFSet.{u}} {X : Type v} {X' : Type w} [TopologicalSpace X] [TopologicalSpace X']

/-- The image of a product of generators under the product `MFSet.prodMap f f'` of morphisms of
MF-sets is the product of their images under `f` and `f'`. -/
@[simp]
theorem CellMapFamily.pushforward_prod {Z Z' : MFSet.{u}} {m n : ℕ} (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (g : (Y.cellMapFamily X).Generator m) (g' : (Y'.cellMapFamily X').Generator n) :
    CellMapFamily.pushforward (prodMap f f') (CellMapFamily.prod g g') =
      CellMapFamily.prod (CellMapFamily.pushforward f g) (CellMapFamily.pushforward f' g') :=
  -- The cells of both indices are the product of the cells of `f.map g.idx` and `f'.map g'.idx`,
  -- and the inverse of a product of isomorphisms of cells is the product of the inverses.
  CellMapFamily.generator_ext rfl fun x =>
    (congrArg (CellMapFamily.prod g g').val (ConcreteCategory.congr_hom
      (PLCell.Iso.inv_prod (f.iso g.idx) (f'.iso g'.idx)) x)).trans
      ((congrArg (CellMapFamily.prod g g').val (PLCell.Iso.hom_prod_apply _ _ x)).trans
        (congrArg
          (CellMapFamily.prod (CellMapFamily.pushforward f g) (CellMapFamily.pushforward f' g')).val
          ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans
            (ConcreteCategory.id_apply x))).symm)

variable (Y Y' X X') in
/-- The **cross product** of chains of degree `p` of `Y` on `X` and of degree `q` of `Y'` on `X'`,
with values in the chains of degree `n = p + q` of `Y.prod Y'` on `X × X'`: the cross product
`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` under the pairing
`SymplecticGeometry.MFSet.cellMapPairing`. It sends `[g, z] ⊗ [g', w]` to the summand of the
product of generators `CellMapFamily.prod g g'`, read in degree `n`, at the product orientation of
`z` and `w`. -/
def intChainsCross (p q n : ℕ) (h : p + q = n) :
    (Y.cellMapFamily X).intChains p ⊗[ℤ] (Y'.cellMapFamily X').intChains q →ₗ[ℤ]
        ((Y.prod Y').cellMapFamily (X × X')).intChains n :=
  (cellMapPairing Y Y' X X').intChainsCross p q n h

variable (Y Y' X X') in
/-- `SymplecticGeometry.MFSet.intChainsCross` is the cross product of chains under the pairing of
the families of continuous maps. -/
theorem intChainsCross_def (p q n : ℕ) (h : p + q = n) :
    intChainsCross Y Y' X X' p q n h = (cellMapPairing Y Y' X X').intChainsCross p q n h :=
  (rfl)

/-- The cross product of `[g, z]` and `[g', w]` is the product of generators
`CellMapFamily.prod g g'`, read in degree `n`, at the product orientation of `z` and `w`. -/
@[simp]
theorem intChainsCross_tmul {p q n : ℕ} (h : p + q = n) (g : (Y.cellMapFamily X).Generator p)
    (g' : (Y'.cellMapFamily X').Generator q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    intChainsCross _ _ _ _ p q n h (Family.intChainsLof g z ⊗ₜ Family.intChainsLof g' w) =
      Family.intChainsLof ((CellMapFamily.prod g g').cast h)
        ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) := by
  rw [intChainsCross_def]
  -- `CellMapFamily.prod g g'` is `(cellMapPairing Y Y' X X').prod g g'` (`CellMapFamily.prod_def`),
  -- which `rw` cannot replace under `Family.intChainsLof`, as the type of the orientation depends
  -- on the generator; `exact` unifies up to that definition.
  exact (cellMapPairing Y Y' X X').intChainsCross_tmul h g g' z w

/-- **Naturality of the cross product in morphisms of MF-sets**: the cross product of chains
followed by the map of chains induced by the product `MFSet.prodMap f f'` is the cross product of
the images under the maps of chains induced by `f` and by `f'`. -/
theorem intChainsPushforward_comp_intChainsCross {Z Z' : MFSet.{u}} (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (p q n : ℕ) (h : p + q = n) :
    intChainsPushforward (prodMap f f') n ∘ₗ intChainsCross Y Y' X X' p q n h =
      intChainsCross Z Z' X X' p q n h ∘ₗ
        TensorProduct.map (intChainsPushforward f p) (intChainsPushforward f' q) := by
  refine Family.intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, intChainsCross_tmul,
    intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof, intChainsCross_tmul]
  -- `rw` cannot reach the left side, whose orientation lies in the module of the product cell only
  -- up to unfolding; the generators of the two sides agree by `CellMapFamily.pushforward_prod`.
  -- The isomorphism of cells of `prodMap f f'` is the product of those of `f` and `f'`.
  exact (intChainsPushforward_intChainsLof _ _ _).trans <|
    Family.intChainsLof_congr
        (congrArg (Family.Generator.cast h) (CellMapFamily.pushforward_prod f f' g g'))
      (heq_of_eq ((LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
        (prodMap_iso f f' (g.idx, g'.idx)) _ (OrderIso.map_top _)) _).trans
        (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
          (OrderIso.map_top _) z w)))

/-! ### Naturality in continuous maps -/

section Naturality

variable {X₁ : Type*} {X₁' : Type*} [TopologicalSpace X₁] [TopologicalSpace X₁']

/-- **Naturality of the cross product** of chains in continuous maps: for `f : X → X₁` and
`f' : X' → X₁'`, the cross product followed by the map of chains induced by `f × f'` is the
tensor product of the maps of chains induced by `f` and `f'` followed by the cross product. -/
theorem intChainsMap_prodMap_comp_intChainsCross {p q n : ℕ} (h : p + q = n) (f : C(X, X₁))
    (f' : C(X', X₁')) :
    (Y.prod Y').intChainsMap (f.prodMap f') n ∘ₗ intChainsCross Y Y' X X' p q n h =
      intChainsCross Y Y' X₁ X₁' p q n h ∘ₗ
        TensorProduct.map (Y.intChainsMap f p) (Y'.intChainsMap f' q) := by
  refine Family.intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, intChainsCross_tmul, TensorProduct.map_tmul,
    intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsCross_tmul]
  -- The image of `(CellMapFamily.prod g g').cast h` under `f × f'` is, by definition, the generator
  -- `(CellMapFamily.prod (CellMapFamily.postcomp f g) (CellMapFamily.postcomp f' g')).cast h`, with
  -- the same index; `rw` cannot replace a generator under `Family.intChainsLof`, as the type of the
  -- orientation depends on it.
  exact intChainsMap_intChainsLof _ _ _

end Naturality

section Complex

/-! ### The cross product as a morphism of complexes

Mathlib's monoidal structure on `ModuleCat.{w} ℤ` is defined only for `w = 0`, as `ℤ : Type`, so
here the MF-sets have indices in `Type` and the spaces are in `Type`. -/

variable {Y Y' : MFSet.{0}} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

variable (Y Y' X X') in
/-- The **cross product** of chains of MF-sets over `ℤ`, as a morphism of complexes from the
tensor product of the complexes of chains of `Y` on `X` and of `Y'` on `X'` to the complex of
chains of `Y.prod Y'` on `X × X'`: the morphism of complexes
`SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` of the pairing
`SymplecticGeometry.MFSet.cellMapPairing`. On the summand of degrees `(p, q)` it is
`SymplecticGeometry.MFSet.intChainsCross`. -/
def intChainComplexCross :
    (Y.cellMapFamily X).intChainComplex ⊗ (Y'.cellMapFamily X').intChainComplex ⟶
        ((Y.prod Y').cellMapFamily (X × X')).intChainComplex :=
  (cellMapPairing Y Y' X X').intChainComplexCross

variable (Y Y' X X') in
/-- `SymplecticGeometry.MFSet.intChainComplexCross` is the cross product of complexes under the
pairing of the families of continuous maps. -/
theorem intChainComplexCross_def :
    intChainComplexCross Y Y' X X' = (cellMapPairing Y Y' X X').intChainComplexCross :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes is
the cross product of chains `SymplecticGeometry.MFSet.intChainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_intChainComplexCross_f (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj ((Y.cellMapFamily X).intChainComplex)
        ((Y'.cellMapFamily X').intChainComplex) p q n h ≫
        (intChainComplexCross Y Y' X X').f n =
      ModuleCat.ofHom (intChainsCross Y Y' X X' p q n h) := by
  rw [intChainComplexCross_def, intChainsCross_def,
    Family.Pairing.ιTensorObj_intChainComplexCross_f]

/-- **Naturality of the cross product of complexes in morphisms of MF-sets**: the cross product
followed by the map of complexes induced by `MFSet.prodMap f f'` is the tensor product of the maps
of complexes induced by `f` and by `f'` followed by the cross product. -/
@[reassoc]
theorem intChainComplexCross_comp_intChainComplexPushforward {Z Z' : MFSet.{0}} (f : Y ⟶ Z)
    (f' : Y' ⟶ Z') :
    intChainComplexCross Y Y' X X' ≫ intChainComplexPushforward (X × X') (prodMap f f') =
      (intChainComplexPushforward X f ⊗ₘ intChainComplexPushforward X' f') ≫
        intChainComplexCross Z Z' X X' := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ιTensorObj_intChainComplexCross_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc,
    ιTensorObj_intChainComplexCross_f, intChainComplexPushforward_f, intChainComplexPushforward_f,
    intChainComplexPushforward_f]
  exact ModuleCat.hom_ext (intChainsPushforward_comp_intChainsCross f f' p q n h)

/-- **Naturality of the cross product** of complexes of chains over `ℤ` in continuous maps: for
`f : X → X₁` and `f' : X' → X₁'`, the cross product followed by the map of complexes induced by
`f × f'` is the tensor product of the maps of complexes induced by `f` and `f'` followed by the
cross product. -/
@[reassoc]
theorem intChainComplexCross_comp_intChainComplexMap {X₁ X₁' : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₁'] (f : C(X, X₁)) (f' : C(X', X₁')) :
    intChainComplexCross Y Y' X X' ≫ (Y.prod Y').intChainComplexMap (f.prodMap f') =
      (Y.intChainComplexMap f ⊗ₘ Y'.intChainComplexMap f') ≫
        intChainComplexCross Y Y' X₁ X₁' := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTensorObj_intChainComplexCross_f_assoc,
    HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_intChainComplexCross_f,
    intChainComplexMap_f, intChainComplexMap_f, intChainComplexMap_f]
  exact ModuleCat.hom_ext (intChainsMap_prodMap_comp_intChainsCross h f f')

end Complex

section Ring

/-! ### The cross product over a commutative ring

The cross product over a commutative ring `R` is the base change of the cross product over `ℤ`,
as in `SymplecticGeometry.MFSet.Family.Pairing.chainsCross`. -/

universe t

variable {R : Type t} [CommRing R]

variable (Y Y' X X' R) in
/-- The **cross product** of chains over `R` of degree `p` of `Y` on `X` and of degree `q` of `Y'`
on `X'`, with values in the chains over `R` of degree `n = p + q` of `Y.prod Y'` on `X × X'`: the
cross product `SymplecticGeometry.MFSet.Family.Pairing.chainsCross` under the pairing
`SymplecticGeometry.MFSet.cellMapPairing`, the base change of
`SymplecticGeometry.MFSet.intChainsCross`, which sends `(r ⊗ a) ⊗ (s ⊗ b)` to
`(r * s) ⊗ (a × b)`. -/
def chainsCross (p q n : ℕ) (h : p + q = n) :
    (Y.chains X R).X p ⊗[R] (Y'.chains X' R).X q →ₗ[R] ((Y.prod Y').chains (X × X') R).X n :=
  (cellMapPairing Y Y' X X').chainsCross R p q n h

variable (Y Y' X X' R) in
/-- `SymplecticGeometry.MFSet.chainsCross` is the cross product of chains over `R` under the
pairing of the families of continuous maps. -/
theorem chainsCross_def (p q n : ℕ) (h : p + q = n) :
    chainsCross Y Y' X X' R p q n h = (cellMapPairing Y Y' X X').chainsCross R p q n h :=
  (rfl)

/-- The cross product over `R` sends `(r ⊗ a) ⊗ (s ⊗ b)` to `(r * s) ⊗ (a × b)`, where `a × b` is
the cross product over `ℤ`. -/
theorem chainsCross_tmul_tmul {p q n : ℕ} (h : p + q = n) (r s : R)
    (a : (Y.cellMapFamily X).intChains p)
    (b : (Y'.cellMapFamily X').intChains q) :
    chainsCross Y Y' X X' R p q n h ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) =
      (r * s) ⊗ₜ intChainsCross Y Y' X X' p q n h (a ⊗ₜ b) := by
  rw [chainsCross_def, intChainsCross_def, Family.Pairing.chainsCross_tmul_tmul]

/-- **Naturality of the cross product over `R` in morphisms of MF-sets**: the cross product of
chains over `R` followed by the map of chains induced by `MFSet.prodMap f f'` is the cross product
of the images under the maps of chains induced by `f` and by `f'`. -/
theorem chainsPushforward_f_comp_chainsCross {Z Z' : MFSet.{u}} (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (p q n : ℕ) (h : p + q = n) :
    ((chainsPushforward (X × X') R (prodMap f f')).f n).hom ∘ₗ
        chainsCross Y Y' X X' R p q n h =
      chainsCross Z Z' X X' R p q n h ∘ₗ
        TensorProduct.map ((chainsPushforward X R f).f p).hom
          ((chainsPushforward X' R f').f q).hom := by
  refine Family.chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, chainsCross_tmul_tmul,
    chainsPushforward_f_apply, chainsPushforward_f_apply,
    chainsPushforward_f_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, chainsCross_tmul_tmul,
    ← LinearMap.comp_apply (intChainsPushforward (prodMap f f') n),
    intChainsPushforward_comp_intChainsCross, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- **Naturality of the cross product** of chains over `R` in continuous maps: for `f : X → X₁`
and `f' : X' → X₁'`, the cross product followed by the map of chains induced by `f × f'` is the
tensor product of the maps of chains induced by `f` and `f'` followed by the cross product. -/
theorem chainsMap_prodMap_f_comp_chainsCross {X₁ : Type v} {X₁' : Type w} [TopologicalSpace X₁]
    [TopologicalSpace X₁'] {p q n : ℕ} (h : p + q = n) (f : C(X, X₁)) (f' : C(X', X₁')) :
    ((chainsMap R (f.prodMap f')).f n).hom ∘ₗ chainsCross Y Y' X X' R p q n h =
      chainsCross Y Y' X₁ X₁' R p q n h ∘ₗ
        TensorProduct.map ((chainsMap R f).f p).hom ((chainsMap R f').f q).hom := by
  refine Family.chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, chainsCross_tmul_tmul,
    chainsMap_f_apply, chainsMap_f_apply, chainsMap_f_apply,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    chainsCross_tmul_tmul, ← LinearMap.comp_apply ((Y.prod Y').intChainsMap (f.prodMap f') n),
    intChainsMap_prodMap_comp_intChainsCross, LinearMap.comp_apply, TensorProduct.map_tmul]

section Complex

/-! As for `SymplecticGeometry.MFSet.intChainComplexCross`, Mathlib's monoidal structure on
`ModuleCat.{t} R` needs the modules in the universe of `R`, so here the MF-sets have indices in
`Type` and the spaces are in `Type`. -/

-- `R` is declared again after `Y`, `Y'`, `X` and `X'`, so that the explicit arguments of
-- `SymplecticGeometry.MFSet.chainsProd` come in the order of those of
-- `SymplecticGeometry.MFSet.chainsCross`.
variable {Y Y' : MFSet.{0}} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {R : Type t}
  [CommRing R]

variable (Y Y' X X' R) in
/-- The **cross product** of chains of MF-sets over a commutative ring `R`, as a morphism of
complexes from the tensor product of the complexes of chains of `Y` on `X` and of `Y'` on `X'` to
the complex of chains of `Y.prod Y'` on `X × X'`: the morphism of complexes
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd` of the pairing
`SymplecticGeometry.MFSet.cellMapPairing`. On the summand of degrees `(p, q)` it is
`SymplecticGeometry.MFSet.chainsCross`, the base change of the cross product over `ℤ`. -/
def chainsProd : Y.chains X R ⊗ Y'.chains X' R ⟶ (Y.prod Y').chains (X × X') R :=
  (cellMapPairing Y Y' X X').chainsProd R

variable (Y Y' X X' R) in
/-- `SymplecticGeometry.MFSet.chainsProd` is the cross product of complexes over `R` under the
pairing of the families of continuous maps. -/
theorem chainsProd_def : chainsProd Y Y' X X' R = (cellMapPairing Y Y' X X').chainsProd R :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes over
`R` is the cross product of chains `SymplecticGeometry.MFSet.chainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_chainsProd_f (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (Y'.chains X' R) p q n h ≫
        (chainsProd Y Y' X X' R).f n =
      ModuleCat.ofHom (chainsCross Y Y' X X' R p q n h) := by
  rw [chainsProd_def, chainsCross_def, Family.Pairing.ιTensorObj_chainsProd_f]

/-- **Naturality of the cross product of complexes over `R` in morphisms of MF-sets**: the cross
product followed by the map of complexes induced by `MFSet.prodMap f f'` is the tensor product of
the maps of complexes induced by `f` and by `f'` followed by the cross product. -/
@[reassoc]
theorem chainsProd_comp_chainsPushforward {Z Z' : MFSet.{0}} (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    chainsProd Y Y' X X' R ≫ chainsPushforward (X × X') R (prodMap f f') =
      (chainsPushforward X R f ⊗ₘ chainsPushforward X' R f') ≫ chainsProd Z Z' X X' R := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTensorObj_chainsProd_f_assoc,
    HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProd_f]
  exact ModuleCat.hom_ext (chainsPushforward_f_comp_chainsCross f f' p q n h)

/-- **Naturality of the cross product** of complexes of chains over `R` in continuous maps: for
`f : X → X₁` and `f' : X' → X₁'`, the cross product followed by the map of complexes induced by
`f × f'` is the tensor product of the maps of complexes induced by `f` and `f'` followed by the
cross product. -/
@[reassoc]
theorem chainsProd_comp_chainsMap {X₁ X₁' : Type} [TopologicalSpace X₁] [TopologicalSpace X₁']
    (f : C(X, X₁)) (f' : C(X', X₁')) :
    chainsProd Y Y' X X' R ≫ chainsMap R (f.prodMap f') =
      (chainsMap R f ⊗ₘ chainsMap R f') ≫ chainsProd Y Y' X₁ X₁' R := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTensorObj_chainsProd_f_assoc,
    HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProd_f]
  exact ModuleCat.hom_ext (chainsMap_prodMap_f_comp_chainsCross h f f')

end Complex

end Ring


/-! ### Associativity

The cross product is strictly associative: the two ways of composing it on three factors agree
once the iterated product of the first three MF-sets on `(X × X') × X''` is pushed forward along
the associator `MFSet.prodAssoc` of MF-sets and along the associator `Homeomorph.prodAssoc` of
spaces. On generators this holds because the pushforward of
`CellMapFamily.prod (CellMapFamily.prod g g') g''` along these associators has the same index and
map as `CellMapFamily.prod g (CellMapFamily.prod g' g'')`, and because the transport of
orientations along `PLCell.prodAssoc` takes the iterated product orientation `(z ⊗ w) ⊗ v` to
`z ⊗ (w ⊗ v)` (`PLCell.orientationEquiv_prodAssoc_orientationProd_tmul`). -/

section Associativity

variable {Y Y' Y'' : MFSet.{u}} {X : Type v} {X' : Type w} {X'' : Type*} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace X'']

/-- The inclusions of the summands of two generators of the form `⟨i, _, σ⟩` and `⟨i, _, σ'⟩`,
with the same index `i`, agree when their maps agree. -/
private theorem intChainsLof_mk_congr {X₀ : Type*} [TopologicalSpace X₀] {n : ℕ} {Z : MFSet.{u}}
    {i : Z.ι} {hi hi' : (Z.cell i).dim ⊤ = n} {σ σ' : C(Z.cell i, X₀)} (h : σ = σ')
    (x : (Z.cell i).orientation ⊤) :
    Family.intChainsLof (⟨i, hi, σ⟩ : (Z.cellMapFamily X₀).Generator n) x = Family.intChainsLof
        ⟨i, hi', σ'⟩ x := by
  subst h
  rfl

/-- The map of the pushforward of `CellMapFamily.prod (CellMapFamily.prod g g') g''` along the
associators of MF-sets and of spaces is the map of
`CellMapFamily.prod g (CellMapFamily.prod g' g'')`, on the cell of their common index. -/
private theorem CellMapFamily.val_postcomp_pushforward_prodAssoc {m n k mn nk l : ℕ}
    (g : (Y.cellMapFamily X).Generator m) (g' : (Y'.cellMapFamily X').Generator n)
        (g'' : (Y''.cellMapFamily X'').Generator k)
    (hmn : m + n = mn) (hl : mn + k = l) (hnk : n + k = nk) (hl' : m + nk = l) :
    (CellMapFamily.postcomp (Homeomorph.prodAssoc X X' X'').toContinuousMap
        (CellMapFamily.pushforward (prodAssoc Y Y' Y'').hom
          ((CellMapFamily.prod ((CellMapFamily.prod g g').cast hmn) g'').cast hl))).val =
      (((CellMapFamily.prod g ((CellMapFamily.prod g' g'').cast hnk)).cast hl').val :
        C((Y.prod (Y'.prod Y'')).cell (g.idx, (g'.idx, g''.idx)), X × X' × X'')) :=
  -- On a point `x`, both sides are `(g.val x.1, (g'.val x.2.1, g''.val x.2.2))` once the inverse of
  -- `PLCell.prodAssoc` is read as the inverse of `Equiv.prodAssoc`.
  ContinuousMap.ext fun x =>
    congrArg
      (fun y => Homeomorph.prodAssoc X X' X''
        ((CellMapFamily.prod (CellMapFamily.prod g g') g'').val y))
      (congrFun (PLCell.coe_inv_prodAssoc (Y.cell g.idx) (Y'.cell g'.idx) (Y''.cell g''.idx)) x)

/-- Two linear maps out of the iterated tensor product of the chains of degrees `p`, `q` and `r`
of `Y`, `Y'` and `Y''` agree when they agree on the iterated tensor products of elements of the
summands of generators. -/
theorem intChains_tensor_tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module ℤ M] {p q r : ℕ}
    {f f' : ((Y.cellMapFamily X).intChains p ⊗[ℤ] (Y'.cellMapFamily X').intChains q) ⊗[ℤ]
        (Y''.cellMapFamily X'').intChains r →ₗ[ℤ] M}
    (h : ∀ (g : (Y.cellMapFamily X).Generator p) (z : (Y.cell g.idx).orientation ⊤)
        (g' : (Y'.cellMapFamily X').Generator q)
      (w : (Y'.cell g'.idx).orientation ⊤) (g'' : (Y''.cellMapFamily X'').Generator r)
      (v : (Y''.cell g''.idx).orientation ⊤),
      f ((Family.intChainsLof g z ⊗ₜ Family.intChainsLof g' w) ⊗ₜ Family.intChainsLof g'' v) =
        f' ((Family.intChainsLof g z ⊗ₜ Family.intChainsLof g' w) ⊗ₜ Family.intChainsLof g'' v)) :
    f = f' := by
  classical
  refine TensorProduct.ext (Family.intChains_tensor_hom_ext fun g z g' w => ?_)
  refine DirectSum.linearMap_ext ℤ fun g'' => LinearMap.ext fun v => ?_
  simpa [Family.intChainsLof_def] using h g z g' w g'' v

/-- The step of `SymplecticGeometry.MFSet.intChainsCross_assoc` on the summands of three generators,
once both sides are written as the summand of a product of generators. -/
private theorem intChainsMap_intChainsPushforward_intChainsLof_prod_prod {p q r m k n : ℕ}
    (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n)
    (g : (Y.cellMapFamily X).Generator p) (z : (Y.cell g.idx).orientation ⊤)
    (g' : (Y'.cellMapFamily X').Generator q) (w : (Y'.cell g'.idx).orientation ⊤)
    (g'' : (Y''.cellMapFamily X'').Generator r) (v : (Y''.cell g''.idx).orientation ⊤) :
    (Y.prod (Y'.prod Y'')).intChainsMap (Homeomorph.prodAssoc X X' X'').toContinuousMap n
        (intChainsPushforward (prodAssoc Y Y' Y'').hom n
          (Family.intChainsLof
            ((CellMapFamily.prod ((CellMapFamily.prod g g').cast hm) g'').cast hn)
            (((Y.cell g.idx).prod (Y'.cell g'.idx)).orientationProd (Y''.cell g''.idx) ⊤ ⊤
              ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w) ⊗ₜ v)))) =
      Family.intChainsLof ((CellMapFamily.prod g ((CellMapFamily.prod g' g'').cast hk)).cast hn')
        ((Y.cell g.idx).orientationProd ((Y'.cell g'.idx).prod (Y''.cell g''.idx)) ⊤ ⊤
          (z ⊗ₜ (Y'.cell g'.idx).orientationProd (Y''.cell g''.idx) ⊤ ⊤ (w ⊗ₜ v))) := by
  refine (congrArg (intChainsMap _ n) (intChainsPushforward_intChainsLof _ _ _)).trans <|
    (intChainsMap_intChainsLof _ _ _).trans ?_
  -- The two generators have the index `(g.idx, (g'.idx, g''.idx))` and the same map; they are
  -- compared through that index, as unifying them directly unfolds their maps.
  refine (intChainsLof_mk_congr (X₀ := X × X' × X'') (Z := Y.prod (Y'.prod Y'')) (n := n)
    (i := (g.idx, (g'.idx, g''.idx)))
    (hi' := ((CellMapFamily.prod g ((CellMapFamily.prod g' g'').cast hk)).cast hn').dim_top)
    (σ' := ((CellMapFamily.prod g ((CellMapFamily.prod g' g'').cast hk)).cast hn').val)
    (CellMapFamily.val_postcomp_pushforward_prodAssoc g g' g'' hm hn hk hn') _).trans ?_
  refine congrArg
    (Family.intChainsLof (F := (Y.prod (Y'.prod Y'')).cellMapFamily (X × X' × X''))
      ((CellMapFamily.prod g ((CellMapFamily.prod g' g'').cast hk)).cast hn')) ?_
  -- The isomorphism of cells of `prodAssoc` at the index of the generator is `PLCell.prodAssoc`
  -- (`prodAssoc_hom_iso`), so the two transports of orientations agree
  -- (`PLCell.Iso.orientationEquiv_congr`).
  have e : PLCell.Iso.orientationEquiv
        ((prodAssoc Y Y' Y'').hom.iso
          (((CellMapFamily.prod ((CellMapFamily.prod g g').cast hm) g'').cast hn).idx))
        (PLCell.Iso.idxIso _).map_top =
      PLCell.Iso.orientationEquiv
        (PLCell.prodAssoc (Y.cell g.idx) (Y'.cell g'.idx) (Y''.cell g''.idx))
        (PLCell.prodAssoc_idxIso_apply_mk ⊤ ⊤ ⊤) :=
    PLCell.Iso.orientationEquiv_congr (prodAssoc_hom_iso Y Y' Y'' _) _ _
  rw [e]
  exact PLCell.orientationEquiv_prodAssoc_orientationProd_tmul ⊤ ⊤ ⊤ z w v

/-- **Associativity of the cross product** of chains over `ℤ`: the cross product of chains of
degrees `p`, `q` and `r`, taken first on the first two factors, then pushed forward along the
associator `MFSet.prodAssoc` of MF-sets and the associator `Homeomorph.prodAssoc` of spaces, is
the cross product taken first on the last two factors, after the associator of tensor
products. -/
theorem intChainsCross_assoc {p q r m k n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hk : q + r = k) (hn' : p + k = n) :
    (Y.prod (Y'.prod Y'')).intChainsMap (Homeomorph.prodAssoc X X' X'').toContinuousMap n ∘ₗ
        intChainsPushforward (prodAssoc Y Y' Y'').hom n ∘ₗ
          intChainsCross (Y.prod Y') Y'' (X × X') X'' m r n hn ∘ₗ
            (intChainsCross Y Y' X X' p q m hm).rTensor ((Y''.cellMapFamily X'').intChains r) =
      intChainsCross Y (Y'.prod Y'') X (X' × X'') p k n hn' ∘ₗ
        (intChainsCross Y' Y'' X' X'' q r k hk).lTensor ((Y.cellMapFamily X).intChains p) ∘ₗ
          (TensorProduct.assoc ℤ _ _ _).toLinearMap := by
  refine intChains_tensor_tensor_hom_ext fun g z g' w g'' v => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  rw [intChainsCross_tmul hm g g' z w, intChainsCross_tmul hk g' g'' w v]
  -- The outer cross products are rewritten by instances of `intChainsCross_tmul` stated here, as
  -- `rw` cannot unify its orientation with a product orientation, which lies in the orientation
  -- module of the product cell only up to unfolding.
  rw [intChainsCross_tmul hn ((CellMapFamily.prod g g').cast hm) g''
      ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) v,
    intChainsCross_tmul hn' g ((CellMapFamily.prod g' g'').cast hk) z
      ((Y'.cell g'.idx).orientationProd (Y''.cell g''.idx) ⊤ ⊤ (w ⊗ₜ v))]
  exact intChainsMap_intChainsPushforward_intChainsLof_prod_prod hm hn hk hn' g z g' w g'' v

section Complex

-- As for `SymplecticGeometry.MFSet.intChainComplexCross`, the MF-sets have indices in `Type` and
-- the spaces are in `Type`.
variable {Y Y' Y'' : MFSet.{0}} {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X'']

variable (Y Y' Y'' X X' X'') in
open HomologicalComplex in
/-- **Associativity of the cross product** of complexes of chains of MF-sets over `ℤ`, with no
homotopy: the cross product of the chains of `Y`, `Y'` and `Y''` taken first on the first two
factors, then pushed forward along the associator `MFSet.prodAssoc` of MF-sets and the associator
`Homeomorph.prodAssoc` of spaces, is the cross product taken first on the last two factors, after
the associator of the tensor product of complexes [Pardon2016, §8.7]. -/
@[reassoc]
theorem intChainComplexCross_assoc :
    (intChainComplexCross Y Y' X X' ▷ (Y''.cellMapFamily X'').intChainComplex) ≫
        intChainComplexCross (Y.prod Y') Y'' (X × X') X'' ≫
        intChainComplexPushforward ((X × X') × X'') (prodAssoc Y Y' Y'').hom ≫
          (Y.prod (Y'.prod Y'')).intChainComplexMap
            (Homeomorph.prodAssoc X X' X'').toContinuousMap =
      (α_ _ _ _).hom ≫ ((Y.cellMapFamily X).intChainComplex ◁ intChainComplexCross Y' Y'' X' X'') ≫
        intChainComplexCross Y (Y'.prod Y'') X (X' × X'') := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p q r h => ?_
  have h' : p + q + r = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h']
  simp only [comp_f, Category.assoc, ι_whiskerRight_assoc, ιTensorObj_intChainComplexCross_f_assoc]
  rw [ι_ι_associator_hom_assoc ((Y.cellMapFamily X).intChainComplex)
      ((Y'.cellMapFamily X').intChainComplex)
      ((Y''.cellMapFamily X'').intChainComplex) p q r (p + q) (q + r) n rfl rfl h' (by omega),
    ι_whiskerLeft_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  rw [ιTensorObj_intChainComplexCross_f, ιTensorObj_intChainComplexCross_f,
    ιTensorObj_intChainComplexCross_f, intChainComplexPushforward_f, intChainComplexMap_f]
  exact ModuleCat.hom_ext (intChainsCross_assoc (Y := Y) (Y' := Y') (Y'' := Y'') (X := X)
    (X' := X') (X'' := X'') rfl h' rfl (by omega))

end Complex

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- Two `R`-linear maps out of the iterated tensor product over `R` of the chains of degrees `p`,
`q` and `r` of `Y`, `Y'` and `Y''` agree when they agree on the iterated tensor products of the
elements `1 ⊗ a`, `1 ⊗ b` and `1 ⊗ c`, for chains `a`, `b` and `c` over `ℤ`. -/
theorem chains_tensor_tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module R M] {p q r : ℕ}
    {f f' : ((Y.chains X R).X p ⊗[R] (Y'.chains X' R).X q) ⊗[R] (Y''.chains X'' R).X r →ₗ[R] M}
    (h : ∀ (a : (Y.cellMapFamily X).intChains p) (b : (Y'.cellMapFamily X').intChains q)
        (c : (Y''.cellMapFamily X'').intChains r),
      f (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) = f' (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c))) :
    f = f' := by
  refine TensorProduct.ext (Family.chains_tensor_hom_ext fun a b => LinearMap.ext fun y => ?_)
  induction y using TensorProduct.inductionOn with
  | tmul s c =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    simpa using congrArg (s • ·) (h a b c)
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']

/-- The left side of `SymplecticGeometry.MFSet.chainsCross_assoc` on `(1 ⊗ a) ⊗ (1 ⊗ b) ⊗
(1 ⊗ c)`: `1` tensored with the left side of `SymplecticGeometry.MFSet.intChainsCross_assoc` on
`(a ⊗ b) ⊗ c`. -/
private theorem chainsMap_chainsPushforward_chainsCross_chainsCross_tmul {p q r m n : ℕ}
    (hm : p + q = m) (hn : m + r = n) (a : (Y.cellMapFamily X).intChains p)
        (b : (Y'.cellMapFamily X').intChains q)
    (c : (Y''.cellMapFamily X'').intChains r) :
    ((chainsMap R (Homeomorph.prodAssoc X X' X'').toContinuousMap).f n).hom
        (((chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom).f n).hom
          (chainsCross (Y.prod Y') Y'' (X × X') X'' R m r n hn
            ((chainsCross Y Y' X X' R p q m hm
              ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b))) ⊗ₜ (1 ⊗ₜ c)))) =
      1 ⊗ₜ (Y.prod (Y'.prod Y'')).intChainsMap (Homeomorph.prodAssoc X X' X'').toContinuousMap n
          (intChainsPushforward (prodAssoc Y Y' Y'').hom n
            (intChainsCross (Y.prod Y') Y'' (X × X') X'' m r n hn
              (intChainsCross Y Y' X X' p q m hm (a ⊗ₜ b) ⊗ₜ c))) := by
  rw [chainsCross_tmul_tmul, chainsCross_tmul_tmul, chainsPushforward_f_apply,
    LinearMap.baseChange_tmul, chainsMap_f_apply, LinearMap.baseChange_tmul, mul_one,
    mul_one]

/-- `SymplecticGeometry.MFSet.intChainsCross_assoc` on an iterated tensor product of chains. -/
private theorem intChainsCross_assoc_tmul_tmul {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) (a : (Y.cellMapFamily X).intChains p)
    (b : (Y'.cellMapFamily X').intChains q) (c : (Y''.cellMapFamily X'').intChains r) :
    (Y.prod (Y'.prod Y'')).intChainsMap (Homeomorph.prodAssoc X X' X'').toContinuousMap n
        (intChainsPushforward (prodAssoc Y Y' Y'').hom n
          (intChainsCross (Y.prod Y') Y'' (X × X') X'' m r n hn
            (intChainsCross Y Y' X X' p q m hm (a ⊗ₜ b) ⊗ₜ c))) =
      intChainsCross Y (Y'.prod Y'') X (X' × X'') p k n hn'
        (a ⊗ₜ intChainsCross Y' Y'' X' X'' q r k hk (b ⊗ₜ c)) := by
  have key := LinearMap.congr_fun (intChainsCross_assoc hm hn hk hn') ((a ⊗ₜ b) ⊗ₜ c)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] using key

/-- **Associativity of the cross product** of chains over `R`: the base change of
`SymplecticGeometry.MFSet.intChainsCross_assoc`. -/
theorem chainsCross_assoc {p q r m k n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hk : q + r = k) (hn' : p + k = n) :
    ((chainsMap R (Homeomorph.prodAssoc X X' X'').toContinuousMap).f n).hom ∘ₗ
        ((chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom).f n).hom ∘ₗ
          chainsCross (Y.prod Y') Y'' (X × X') X'' R m r n hn ∘ₗ
            (chainsCross Y Y' X X' R p q m hm).rTensor ((Y''.chains X'' R).X r) =
      chainsCross Y (Y'.prod Y'') X (X' × X'') R p k n hn' ∘ₗ
        (chainsCross Y' Y'' X' X'' R q r k hk).lTensor ((Y.chains X R).X p) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap := by
  refine chains_tensor_tensor_hom_ext fun a b c => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  rw [chainsMap_chainsPushforward_chainsCross_chainsCross_tmul,
    intChainsCross_assoc_tmul_tmul hm hn hk hn', chainsCross_tmul_tmul,
    chainsCross_tmul_tmul, mul_one, mul_one]

section Complex

-- As for `SymplecticGeometry.MFSet.chainsProd`, the MF-sets have indices in `Type` and the
-- spaces are in `Type`.
variable {Y Y' Y'' : MFSet.{0}} {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] {R : Type t} [CommRing R]

variable (Y Y' Y'' X X' X'' R) in
open HomologicalComplex in
/-- **Associativity of the cross product** of complexes of chains of MF-sets over `R`, with no
homotopy: the cross product of the chains of `Y`, `Y'` and `Y''` taken first on the first two
factors, then pushed forward along the associator `MFSet.prodAssoc` of MF-sets and the associator
`Homeomorph.prodAssoc` of spaces, is the cross product taken first on the last two factors, after
the associator of the tensor product of complexes [Pardon2016, §8.7]. -/
@[reassoc]
theorem chainsProd_assoc :
    (chainsProd Y Y' X X' R ▷ Y''.chains X'' R) ≫ chainsProd (Y.prod Y') Y'' (X × X') X'' R ≫
        chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom ≫
          chainsMap R (Homeomorph.prodAssoc X X' X'').toContinuousMap =
      (α_ _ _ _).hom ≫ (Y.chains X R ◁ chainsProd Y' Y'' X' X'' R) ≫
        chainsProd Y (Y'.prod Y'') X (X' × X'') R := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p q r h => ?_
  have h' : p + q + r = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h']
  simp only [comp_f, Category.assoc, ι_whiskerRight_assoc, ιTensorObj_chainsProd_f_assoc]
  rw [ι_ι_associator_hom_assoc (Y.chains X R) (Y'.chains X' R) (Y''.chains X'' R) p q r (p + q)
      (q + r) n rfl rfl h' (by omega),
    ι_whiskerLeft_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  rw [ιTensorObj_chainsProd_f, ιTensorObj_chainsProd_f, ιTensorObj_chainsProd_f]
  refine ModuleCat.hom_ext ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, LinearMap.comp_assoc]
  exact chainsCross_assoc rfl h' rfl (by omega)

end Complex

end Ring

end Associativity

end MFSet

end SymplecticGeometry

end
