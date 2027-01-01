/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Unit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProjectedFundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.Singular.IntCastULift
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.FundamentalChain.Homologous
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# The fundamental chain of the total cell of a point, on the model circle

Let `S = simplicial hE` be the standard simplicial circle MF-set of a space `E` with a principal
orbit bundle, `τ` an ordered triangulation of its MF-set of total cells, `w` an orientation of the
model circle and `f` a singular `0`-simplex of `E/S¹`. The total cell of the index `(0, f)` is
`Δ⁰ × S¹`, and `SymplecticGeometry.CircleMFSet.totalFundamentalChain τ hτ R w f` is its
`τ`-fundamental chain, oriented by the product of the standard orientation of the point with `w`.
This file shows that its pushforward to the model circle along the left unitor
`SymplecticGeometry.PLCell.simplexZeroProd` (the second projection), read on the universe lift of
the circle, is the fundamental singular chain of `w` with its coefficients cast from `ULift ℤ` to
`R` (`TopCat.uliftIntCastChainsHom`), the chain that `SymplecticGeometry.orbitCycle` pushes forward
along the orbit maps, plus the singular boundary of a `2`-chain
(`SymplecticGeometry.CircleMFSet.exists_singularChains_map_totalFundamentalChain_eq_add_d`).
This is the case `n = 0` of the comparison of the transfer with the orbit cycles in the proof of
[Pardon2016, Lemma 8.7.10].

The chain map of `τ` sends the generator to the pushforward, along the map of the generator read
on `τ.cell (0, f)`, of the fundamental singular chain of the transport of the orientation along
`τ.cellIso`
(`MFSet.Triangulation.chainsToSimplicial_comp_simplicialChainsIso_hom_f_chainsLof_tmul`).
Followed by the left unitor, that map is the isomorphism of cells
`inv (τ.cellIso (0, f)) ≫ PLCell.simplexZeroProd PLCell.circle`, along which the transported
orientation goes back to the product orientation and then to `w`
(`SymplecticGeometry.PLCell.orientationEquiv_simplexZeroProd_orientationProd_tmul`). The model
circle has a single stratum, so an isomorphism of cells onto it carries fundamental singular chains
to fundamental singular chains up to a boundary
(`SymplecticGeometry.PLCell.Iso.exists_singularChains_map_fundamentalSingularChain_eq_add_d`), and
the change of universe and of coefficients commutes with pushforwards and with the differentials
(`TopCat.singularChains_map_f_uliftIntCastChainsHom`,
`TopCat.singularChains_d_uliftIntCastChainsHom`).

## Main results

* `SymplecticGeometry.CircleMFSet.exists_singularChains_map_totalFundamentalChain_eq_add_d`: the
  fundamental chain of the total cell of a singular `0`-simplex, pushed to the lifted model circle,
  is the chain that `orbitCycle` pushes forward along orbit maps, at `w`, plus a boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti
open scoped TensorProduct

namespace SymplecticGeometry.CircleMFSet

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (τ : (simplicial hE).toMFSet.Triangulation)
  (hτ : τ.IsOrdered) (R : Type) [CommRing R] (w : PLCell.circle.orientation ⊤)

/-- The product orientation of the standard orientation of the point with `w`, transported to
`τ.cell (0, f)` along `τ.cellIso` and then along `inv (τ.cellIso (0, f))` followed by the left
unitor, is `w`. -/
private theorem orientationEquiv_inv_cellIso_comp_simplexZeroProd
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (h : PLCell.Iso.idxIso (inv (τ.cellIso ⟨⟨0⟩, f⟩) ≫ PLCell.simplexZeroProd PLCell.circle) ⊤ =
      ⊤) :
    PLCell.Iso.orientationEquiv (inv (τ.cellIso ⟨⟨0⟩, f⟩) ≫ PLCell.simplexZeroProd PLCell.circle) h
        (PLCell.Iso.orientationEquiv (τ.cellIso ⟨⟨0⟩, f⟩) (PLCell.Iso.idxIso _).map_top
          (((simplicial hE).base.cell ⟨⟨0⟩, f⟩).orientationProdCircle w
            (PLCell.stdSimplexOrientation ⊤))) = w := by
  rw [PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.idxIso _).map_top, LinearEquiv.trans_apply,
    PLCell.Iso.orientationEquiv_inv _ (PLCell.Iso.idxIso _).map_top,
    LinearEquiv.symm_apply_apply, PLCell.orientationProdCircle_apply]
  exact PLCell.orientationEquiv_simplexZeroProd_orientationProd_tmul (X := PLCell.circle) ⊤ w

/-- **The fundamental chain of the total cell of a point, on the model circle.** For a singular
`0`-simplex `f` of `E/S¹`, the pushforward of `totalFundamentalChain τ hτ R w f` along the left
unitor `PLCell.simplexZeroProd PLCell.circle` of `Δ⁰ × S¹`, followed by the homeomorphism of the
model circle with its universe lift, is the fundamental singular chain of `w` with its coefficients
cast to `R` by `TopCat.uliftIntCastChainsHom`, plus the singular boundary of a `2`-chain of the
lifted model circle. -/
theorem exists_singularChains_map_totalFundamentalChain_eq_add_d
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E)) :
    ∃ b : ((singularChains R).obj (TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle))).X 2,
      (((singularChains R).map (TopCat.ofHom (ContinuousMap.ofClass
          (ConcreteCategory.hom (PLCell.simplexZeroProd PLCell.circle))) ≫
          (TopCat.isoOfHomeo (TopCat.of PLCell.circle).uliftFunctorObjHomeo).hom)).f 1).hom
          (totalFundamentalChain τ hτ R w f) =
        TopCat.uliftIntCastChainsHom.{0, 0} R (TopCat.of PLCell.circle) 1
            (PLCell.circle.fundamentalSingularChain ⊤ w) +
          (((singularChains R).obj (TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle))).d
            2 1).hom b := by
  rw [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    singularChains_map_totalFundamentalChain]
  -- The shifted generator, written with its index `⟨⟨0⟩, f⟩` as a field, so that its cells
  -- reduce to `Δ⁰ × S¹` without unfolding `MFSet.Family.Generator.circleShearShift`.
  set g0 := (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top,
      ContinuousMap.ofClass (ConcreteCategory.hom (PLCell.simplexZeroProd PLCell.circle))⟩ :
      ((simplicial hE).toMFSet.cellMapFamily
        (TopCat.of PLCell.circle)).circleShearBase.Generator 0)
  set g : ((simplicial hE).toMFSet.cellMapFamily (TopCat.of PLCell.circle)).Generator (0 + 1) :=
    ⟨⟨⟨0⟩, f⟩, g0.circleShearShift.dim_top,
      ContinuousMap.ofClass (ConcreteCategory.hom (PLCell.simplexZeroProd PLCell.circle))⟩
  have hg : MFSet.Family.chainsLof R g0.circleShearShift
      (1 ⊗ₜ ((simplicial hE).base.cell ⟨⟨0⟩, f⟩).orientationProdCircle w
        (PLCell.stdSimplexOrientation ⊤)) =
      MFSet.Family.chainsLof R g
        (1 ⊗ₜ ((simplicial hE).base.cell ⟨⟨0⟩, f⟩).orientationProdCircle w
          (PLCell.stdSimplexOrientation ⊤)) := rfl
  rw [hg]
  -- `erw`: the chains of the lemma are those of `TopCat.of PLCell.circle`, those of the goal of
  -- `PLCell.circle.carrier`, which is the same space only up to unfolding `TopCat.of`.
  erw [MFSet.Triangulation.chainsToSimplicial_comp_simplicialChainsIso_hom_f_chainsLof_tmul
    (X := TopCat.of PLCell.circle)]
  rw [one_smul]
  set e : τ.cell ⟨⟨0⟩, f⟩ ⟶ PLCell.circle :=
    inv (τ.cellIso ⟨⟨0⟩, f⟩) ≫ PLCell.simplexZeroProd PLCell.circle
  -- The map of `g` on the triangulated cell is `simplexZeroProd` after `inv (τ.cellIso _)`, which
  -- is the identity on points.
  have hγ : τ.generatorMap g = ContinuousMap.ofClass (ConcreteCategory.hom e) := by
    ext p
    rw [MFSet.Triangulation.generatorMap_apply, ContinuousMap.coe_ofClass,
      ContinuousMap.coe_ofClass,
      ConcreteCategory.comp_apply]
    exact congrArg (PLCell.simplexZeroProd PLCell.circle)
      (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation _) p).symm
  have hnat : (TopCat.isoOfHomeo (TopCat.of (τ.cell g.idx)).uliftFunctorObjHomeo).inv ≫
      TopCat.ofHom (τ.generatorMap g) ≫
        (TopCat.isoOfHomeo (TopCat.of PLCell.circle).uliftFunctorObjHomeo).hom =
      TopCat.uliftFunctor.map (TopCat.ofHom (τ.generatorMap g)) := by
    ext x
    rfl
  -- The orientation transports back to `w`, and the map of `g` becomes the universe lift of the
  -- isomorphism of cells `e`. `erw`: the degree `0 + 1` of the goal is `1` only by unfolding.
  erw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    Category.assoc, hnat, TopCat.singularChains_map_f_uliftIntCastChainsHom]
  set z := PLCell.Iso.orientationEquiv (τ.cellIso ⟨⟨0⟩, f⟩) (PLCell.Iso.idxIso _).map_top
    (((simplicial hE).base.cell ⟨⟨0⟩, f⟩).orientationProdCircle w (PLCell.stdSimplexOrientation ⊤))
  have he : e.idxIso ⊤ = ⊤ := (PLCell.Iso.idxIso e).map_top
  have hw : e.orientationEquiv he z = w :=
    orientationEquiv_inv_cellIso_comp_simplexZeroProd τ w f he
  have hdim : PLCell.circle.dim ⊤ = (τ.cell ⟨⟨0⟩, f⟩).dim ⊤ := by
    rw [← PLCell.Iso.dim_idxIso e ⊤, he]
  have key : ∀ (m : ℕ) (hm : (τ.cell ⟨⟨0⟩, f⟩).dim ⊤ = m),
      ∃ b : ((singularChains (ULift.{0} ℤ)).obj (TopCat.of PLCell.circle)).X (m + 1),
        (((singularChains (ULift.{0} ℤ)).obj (TopCat.of PLCell.circle)).XIsoOfEq hm).hom.hom
          ((((singularChains (ULift.{0} ℤ)).map (TopCat.ofHom (τ.generatorMap g))).f _).hom
            ((τ.cell ⟨⟨0⟩, f⟩).fundamentalSingularChain ⊤ z)) =
        (((singularChains (ULift.{0} ℤ)).obj (TopCat.of PLCell.circle)).XIsoOfEq
            (hdim.trans hm)).hom.hom (PLCell.circle.fundamentalSingularChain ⊤ w) +
          (((singularChains (ULift.{0} ℤ)).obj (TopCat.of PLCell.circle)).d (m + 1) m).hom b := by
    intro m hm
    subst hm
    obtain ⟨b, hb⟩ := PLCell.Iso.exists_singularChains_map_fundamentalSingularChain_eq_add_d e he z
    refine ⟨b, ?_⟩
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply, hγ, hb, hw]
  obtain ⟨b, hb⟩ := key 1 (g.dim_top_triangulation τ)
  refine ⟨TopCat.uliftIntCastChainsHom.{0, 0} R (TopCat.of PLCell.circle) 2 b, ?_⟩
  rw [TopCat.singularChains_d_uliftIntCastChainsHom]
  -- `erw`: the degree `1 + 1` of `b` is `2` only by unfolding.
  erw [← map_add]
  refine congrArg _ ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.XIsoOfEq_hom_naturality
    ((singularChains (ULift.{0} ℤ)).map (TopCat.ofHom (τ.generatorMap g)))
    (g.dim_top_triangulation τ)) _).symm.trans ?_
  -- `hb` at `m = 1`: the change of degree from `PLCell.circle.dim ⊤` to `1` is the identity.
  exact hb

end SymplecticGeometry.CircleMFSet

end
