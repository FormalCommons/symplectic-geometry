/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.CrossProduct
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Symmetric
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Graded commutativity of the cross product of chains of MF-sets

The cross product of chains of MF-sets (`SymplecticGeometry.MFSet.intChainsCross`,
`SymplecticGeometry.MFSet.chainsProd`) is graded commutative on the nose, once the product in one
order is carried to the product in the other order by the symmetry
`SymplecticGeometry.MFSet.prodComm` of the product of MF-sets (through
`SymplecticGeometry.MFSet.intChainsPushforward`, `SymplecticGeometry.MFSet.chainsPushforward`) and
by the swap `ContinuousMap.prodSwap` of the two spaces (through
`SymplecticGeometry.MFSet.intChainsMap`, `SymplecticGeometry.MFSet.chainsMap`). No homotopy and no
quotient of chains by isomorphisms of cells is involved.

On generators, the symmetry of MF-sets followed by the swap of spaces sends the product of
generators `g.prod g'` to `g'.prod g`
(`SymplecticGeometry.MFSet.Generator.postcomp_prodSwap_pushforward_prodComm`), and the transport
of orientations along the symmetry of cells `PLCell.prodComm` sends the product orientation of
`z ⊗ w` to `(-1) ^ (p * q)` times that of `w ⊗ z`
(`SymplecticGeometry.PLCell.orientationEquiv_prodComm_orientationProd_tmul`). On complexes, the
exchange of factors with this Koszul sign is Tau Ceti's signed interchange
`HomologicalComplex.tensorBraiding` of tensor products of complexes indexed by
`ComplexShape.down ℕ`, whose sign on the summand of degrees `(p, q)` is `(-1) ^ (p * q)`
(`ComplexShape.σ_down_ℕ`).

The statement and proof on complexes follow those of the naturality of the cross product,
`SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward`, summand by summand.

## Main results

* `SymplecticGeometry.MFSet.intChainsCross_comm`: graded commutativity of the cross product over
  `ℤ`, degree by degree.
* `SymplecticGeometry.MFSet.intChainComplexCross_comm`: the same for the morphism of complexes
  over `ℤ`, with the signed interchange of tensor products of complexes.
* `SymplecticGeometry.MFSet.chainsCross_comm`, `SymplecticGeometry.MFSet.chainsProd_comm`: the
  same over a commutative ring `R`.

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

/-- The image of a product of generators `g.prod g'` under the symmetry `MFSet.prodComm` of the
product of MF-sets, followed by the swap `X × X' → X' × X` of the spaces, is the product of
generators `g'.prod g` in the other order, read in the same degree. -/
theorem Generator.postcomp_prodSwap_pushforward_prodComm {m n k : ℕ} (h : m + n = k)
    (g : Y.Generator X m) (g' : Y'.Generator X' n) :
    (((g.prod g').cast h).pushforward (prodComm Y Y').hom).postcomp ContinuousMap.prodSwap =
      (g'.prod g).cast (by omega) :=
  -- Both have the index `(g'.idx, g.idx)`; the inverse of `PLCell.prodComm` is `PLCell.prodComm`
  -- in the other order, which swaps the coordinates of a point, so both maps send `(x', x)` to
  -- `(g'.map x', g.map x)`.
  Generator.ext rfl fun x =>
    (congrArg (fun y => ContinuousMap.prodSwap ((g.prod g').map y))
      ((ConcreteCategory.congr_hom (PLCell.inv_prodComm _ _) x).trans
        (congrFun (PLCell.coe_prodComm _ _) x))).trans
    (congrArg (g'.prod g).map ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans
      (ConcreteCategory.id_apply x))).symm

/-- The symmetry of the cross product on two generators: the step of `intChainsCross_comm`. -/
private theorem intChainsMap_intChainsPushforward_intChainsCross_tmul {p q n : ℕ}
    (h : p + q = n) (g : Y.Generator X p) (g' : Y'.Generator X' q)
    (z : (Y.cell g.idx).orientation ⊤) (w : (Y'.cell g'.idx).orientation ⊤) :
    (Y'.prod Y).intChainsMap ContinuousMap.prodSwap n
        (intChainsPushforward (prodComm Y Y').hom n
          (intChainsCross Y Y' X X' p q n h (Y.intChainsLof g z ⊗ₜ Y'.intChainsLof g' w))) =
      (-1 : ℤ) ^ (p * q) •
        intChainsCross Y' Y X' X q p n (by omega)
          (Y'.intChainsLof g' w ⊗ₜ Y.intChainsLof g z) := by
  rw [intChainsCross_tmul, intChainsCross_tmul]
  refine (congrArg _ (intChainsPushforward_intChainsLof _ _ _)).trans
    ((intChainsMap_intChainsLof _ _ _).trans
      ((intChainsLof_eq_of_eq (Generator.postcomp_prodSwap_pushforward_prodComm h g g') _).trans
        ?_))
  refine Eq.trans (congrArg _ ?_) (map_zsmul ((Y'.prod Y).intChainsLof _) _ _)
  -- The transport along the `eqToHom` of the equal generators is the identity; the isomorphism of
  -- cells of `prodComm Y Y'` at `(g.idx, g'.idx)` is `PLCell.prodComm` (`prodComm_hom_iso`), which
  -- carries the Koszul sign of the dimensions of the top strata, `p` and `q`.
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr (eqToHom_refl _ _) _
    (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_id _ _) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr (prodComm_hom_iso Y Y' _) _
    (PLCell.prodComm_idxIso_apply_mk ⊤ ⊤)) _).trans ?_
  exact (PLCell.orientationEquiv_prodComm_orientationProd_tmul (⊤ : (Y.cell g.idx).Idx)
    (⊤ : (Y'.cell g'.idx).Idx) z w).trans
    (congrArg (· • _) (by rw [g.dim_top, g'.dim_top]))

/-- **Graded commutativity of the cross product** of chains over `ℤ`: the cross product of chains
of degrees `p` and `q`, followed by the map of chains induced by the symmetry `MFSet.prodComm` of
the product of MF-sets and by the swap of the spaces, is `(-1) ^ (p * q)` times the exchange of
the two factors followed by the cross product in the other order. -/
theorem intChainsCross_comm {p q n : ℕ} (h : p + q = n) :
    (Y'.prod Y).intChainsMap ContinuousMap.prodSwap n ∘ₗ
        intChainsPushforward (prodComm Y Y').hom n ∘ₗ intChainsCross Y Y' X X' p q n h =
      (-1 : ℤ) ^ (p * q) •
        (intChainsCross Y' Y X' X q p n (by omega) ∘ₗ
          (TensorProduct.comm ℤ (Y.intChains X p) (Y'.intChains X' q)).toLinearMap) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  exact intChainsMap_intChainsPushforward_intChainsCross_tmul h g g' z w

section Complex

variable {Y Y' : MFSet.{0}} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- **Graded commutativity of the cross product** of complexes of chains over `ℤ`: the cross
product followed by the map of complexes induced by the symmetry `MFSet.prodComm` of the product
of MF-sets and by the swap of the spaces is the signed interchange of the tensor product of
complexes (`HomologicalComplex.tensorBraiding`), which is `(-1) ^ (p * q)` times the exchange of
the factors on the summand of degrees `(p, q)`, followed by the cross product in the other
order. -/
@[reassoc]
theorem intChainComplexCross_comm :
    intChainComplexCross Y Y' X X' ≫ intChainComplexPushforward (X × X') (prodComm Y Y').hom ≫
        (Y'.prod Y).intChainComplexMap ContinuousMap.prodSwap =
      (HomologicalComplex.tensorBraiding (Y.intChainComplex X) (Y'.intChainComplex X')).hom ≫
        intChainComplexCross Y' Y X' X := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ιTensorObj_intChainComplexCross_f_assoc,
    HomologicalComplex.ιTensorObj_tensorBraiding_hom_f_assoc, Units.smul_def,
    ComplexShape.val_σ_down_ℕ, Preadditive.zsmul_comp, Category.assoc,
    ιTensorObj_intChainComplexCross_f,
    intChainComplexPushforward_f, intChainComplexMap_f]
  -- The modules of the complexes of chains over `ℤ` are the chains `intChains` only by
  -- definition (`intChainComplex_X`), so the goal is not type-correct at reducible transparency
  -- and `rw` with `ModuleCat.hom_comp` fails on it, as in
  -- `intChainComplexCross_comp_intChainComplexPushforward`. We rewrite the braiding by
  -- `ModuleCat.MonoidalCategory.braiding_hom_hom` inside a term, and `exact` then identifies it
  -- with the goal through `ModuleCat.hom_comp` and `ModuleCat.hom_zsmul`, which are `rfl`.
  exact ModuleCat.hom_ext ((intChainsCross_comm h).trans
    (congrArg (fun f => (-1 : ℤ) ^ (p * q) • (Y'.intChainsCross Y X' X q p n _ ∘ₗ f))
      (ModuleCat.MonoidalCategory.braiding_hom_hom ((Y.intChainComplex X).X p)
        ((Y'.intChainComplex X').X q)).symm))

end Complex

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- **Graded commutativity of the cross product** of chains over a commutative ring `R`: the base
change of `SymplecticGeometry.MFSet.intChainsCross_comm`. The cross product of chains of degrees
`p` and `q`, followed by the map of chains induced by the symmetry `MFSet.prodComm` of the product
of MF-sets and by the swap of the spaces, is `(-1) ^ (p * q)` times the exchange of the two
factors followed by the cross product in the other order. -/
theorem chainsCross_comm {p q n : ℕ} (h : p + q = n) :
    ((chainsMap R (ContinuousMap.prodSwap : C(X × X', X' × X))).f n).hom ∘ₗ
        ((chainsPushforward (X × X') R (prodComm Y Y').hom).f n).hom ∘ₗ
          chainsCross Y Y' X X' R p q n h =
      (-1 : ℤ) ^ (p * q) •
        (chainsCross Y' Y X' X R q p n (by omega) ∘ₗ
          (TensorProduct.comm R ((Y.chains X R).X p) ((Y'.chains X' R).X q)).toLinearMap) := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainsCross_tmul_tmul,
    chainsPushforward_f_chainsXIso_inv, LinearMap.baseChange_tmul, chainsMap_f_chainsXIso_inv,
    LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, chainsCross_tmul_tmul,
    ← LinearMap.comp_apply (intChainsPushforward (prodComm Y Y').hom n),
    ← LinearMap.comp_apply ((Y'.prod Y).intChainsMap ContinuousMap.prodSwap n),
    intChainsCross_comm, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, tmul_smul, map_zsmul, mul_comm]

section Complex

variable {Y Y' : MFSet.{0}} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {R : Type t} [CommRing R]

/-- **Graded commutativity of the cross product** of complexes of chains over a commutative ring
`R`: the cross product `SymplecticGeometry.MFSet.chainsProd` followed by the map of complexes
induced by the symmetry `MFSet.prodComm` of the product of MF-sets and by the swap of the spaces is
the signed interchange of the tensor product of complexes (`HomologicalComplex.tensorBraiding`),
which is `(-1) ^ (p * q)` times the exchange of the factors on the summand of degrees `(p, q)`,
followed by the cross product in the other order. -/
@[reassoc]
theorem chainsProd_comm :
    chainsProd Y Y' X X' R ≫ chainsPushforward (X × X') R (prodComm Y Y').hom ≫
        chainsMap R ContinuousMap.prodSwap =
      (HomologicalComplex.tensorBraiding (Y.chains X R) (Y'.chains X' R)).hom ≫
        chainsProd Y' Y X' X R := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ιTensorObj_chainsProd_f_assoc, HomologicalComplex.ιTensorObj_tensorBraiding_hom_f_assoc,
    Units.smul_def, ComplexShape.val_σ_down_ℕ, Preadditive.zsmul_comp, Category.assoc,
    ιTensorObj_chainsProd_f]
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_assoc,
    ModuleCat.MonoidalCategory.braiding_hom_hom]
  exact chainsCross_comm h

end Complex

end Ring

end MFSet

end SymplecticGeometry

end
