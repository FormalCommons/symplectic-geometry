/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Relative
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.CrossProduct

/-!
# The relative cross product of chains of MF-sets

For pairs of spaces `P = (X, A)` and `P' = (X', A')`, the product pair is Tau Ceti's
`TopPair.ofSubset (P.prodSubspace P')`, the pair `(X × X', A × X' ∪ X × A')`. For MF-sets `Y` and
`Y'` and a commutative ring `R`, the **relative cross product**
`SymplecticGeometry.MFSet.relChainsProd` is the morphism of complexes

`Y.relChains P R ⊗ Y'.relChains P' R ⟶ (Y.prod Y').relChains (P × P') R`

induced on the cokernels by the cross product of chains `SymplecticGeometry.MFSet.chainsProd`
[Pardon2016, §8.7]: it sends `[a] ⊗ [b]` to `[a × b]`
(`SymplecticGeometry.MFSet.relChainsπ_tensorHom_relChainsπ_relChainsProd`). That is, it commutes
with the cross product of chains and the projections, the second maps of the short exact
sequences of the pairs. As for `SymplecticGeometry.MFSet.chainsProd`, the MF-sets have indices
in `Type` and the pairs are in `TopPair.{0}`.

The cross product carries the chains on `A` tensored with those on `X'` into the chains on
`A × X'`, and the chains on `X` tensored with those on `A'` into the chains on `X × A'`, by its
naturality in continuous maps (`SymplecticGeometry.MFSet.chainsProd_comp_chainsMap`); both vanish
in the relative chains of the product pair. The inclusions of the chains of the subspaces split
in each degree (`SymplecticGeometry.MFSet.isSplitMono_chainsPairMap_f`), so tensoring the short
exact sequence of a pair with a complex, on either side, keeps it short exact (Tau Ceti's
`HomologicalComplex.shortExact_tensorRightShortComplex` and
`HomologicalComplex.shortExact_tensorLeftShortComplex`). The cross product therefore descends in
the first variable and then in the second.

The relative cross product commutes with the maps of relative chains induced by maps of pairs
(`SymplecticGeometry.MFSet.relChainsProd_comp_relChainsMap`), through the product of the maps of
the spaces as a map of product pairs, and with those induced by morphisms of MF-sets
(`SymplecticGeometry.MFSet.relChainsProd_comp_relChainsPushforward`).

The construction, by descent along the projections tensored with a complex, is adapted from Tau
Ceti's `TauCeti.cubicalCrossProductPair` and `TopCat.shufflePair`
(`TauCeti/AlgebraicTopology/Singular/Cubical/Kunneth/Pair.lean`,
`TauCeti/AlgebraicTopology/Singular/Kunneth/Pair.lean`), and so is the proof of its naturality in
both pairs, from `TauCeti.cubicalCrossProductPair_naturality`.

## Main definitions

* `SymplecticGeometry.MFSet.relChainsProd`: the relative cross product.

## Main results

* `SymplecticGeometry.MFSet.shortExact_tensorRightShortComplex_relChainsShortComplex`,
  `SymplecticGeometry.MFSet.shortExact_tensorLeftShortComplex_relChainsShortComplex`: the short
  exact sequence of a pair stays short exact when tensored with a complex.
* `SymplecticGeometry.MFSet.relChainsπ_tensorHom_relChainsπ_relChainsProd`: the relative cross
  product is induced by `SymplecticGeometry.MFSet.chainsProd` on the cokernels.
* `SymplecticGeometry.MFSet.relChainsProd_comp_relChainsMap`: naturality in maps of pairs.
* `SymplecticGeometry.MFSet.relChainsProd_comp_relChainsPushforward`: naturality in morphisms of
  MF-sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace SymplecticGeometry

universe t

namespace MFSet

/-! ### Tensor products of the short exact sequences of pairs -/

section ShortExact

variable (Y : MFSet.{0}) (P : TopPair.{0}) (R : Type t) [CommRing R]

/-- The first map of the short exact sequence of chains of a pair is a split monomorphism in each
degree. -/
instance isSplitMono_relChainsShortComplex_f_f (n : ℕ) :
    IsSplitMono ((Y.relChainsShortComplex P R).f.f n) :=
  inferInstanceAs (IsSplitMono ((Y.chainsPairMap P R).f n))

/-- Tensoring the short exact sequence of chains of a pair on the right with a complex keeps it
short exact. -/
theorem shortExact_tensorRightShortComplex_relChainsShortComplex
    (K : ChainComplex (ModuleCat.{t} R) ℕ) :
    (HomologicalComplex.tensorRightShortComplex K (Y.relChainsShortComplex P R)).ShortExact :=
  HomologicalComplex.shortExact_tensorRightShortComplex _ _
    (Y.relChainsShortComplex_shortExact P R)

/-- Tensoring the short exact sequence of chains of a pair on the left with a complex keeps it
short exact. -/
theorem shortExact_tensorLeftShortComplex_relChainsShortComplex
    (K : ChainComplex (ModuleCat.{t} R) ℕ) :
    (HomologicalComplex.tensorLeftShortComplex K (Y.relChainsShortComplex P R)).ShortExact :=
  HomologicalComplex.shortExact_tensorLeftShortComplex _
    (Y.relChainsShortComplex_shortExact P R)

end ShortExact

/-! ### The relative cross product -/

section RelativeProd

variable (Y Y' : MFSet.{0}) (P P' : TopPair.{0}) (R : Type t) [CommRing R]

/-- The cross product followed by the projection to the relative chains of the product pair
vanishes on the chains on `A` tensored with those on `X'`. -/
private theorem chainsPairMap_whiskerRight_chainsProd_relChainsπ :
    Y.chainsPairMap P R ▷ Y'.chains P'.fst R ≫ chainsProd Y Y' P.fst P'.fst R ≫
      (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R = 0 := by
  have h := chainsProd_comp_chainsMap (Y := Y) (Y' := Y') (R := R) P.map.hom
    (ContinuousMap.id P'.fst)
  rw [chainsMap_id, tensorHom_id] at h
  have hc : P.map.hom.prodMap (ContinuousMap.id P'.fst) =
      (TopPair.ofSubset (P.prodSubspace P')).map.hom.comp (P.prodSubspaceInl P').hom :=
    ContinuousMap.ext fun x => (P.coe_prodSubspaceInl_apply P' x).symm
  have hc' : chainsMap (Y := Y.prod Y') R (P.map.hom.prodMap (ContinuousMap.id P'.fst)) =
      chainsMap R (P.prodSubspaceInl P').hom ≫
        (Y.prod Y').chainsPairMap (TopPair.ofSubset (P.prodSubspace P')) R :=
    (congrArg (chainsMap R) hc).trans (chainsMap_comp R _ _)
  have hπ : chainsMap (Y := Y.prod Y') R (P.map.hom.prodMap (ContinuousMap.id P'.fst)) ≫
      (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R = 0 :=
    (congrArg (· ≫ _) hc').trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Y.prod Y').chainsPairMap_relChainsπ _ R)).trans Limits.comp_zero))
  -- The products of spaces are read both as `TopCat` products and as products of types, which
  -- agree only up to unfolding, so these steps are terms rather than rewrites.
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hπ).trans Limits.comp_zero))

/-- The cross product followed by the projection to the relative chains of the product pair
vanishes on the chains on `X` tensored with those on `A'`. -/
private theorem whiskerLeft_chainsPairMap_chainsProd_relChainsπ :
    Y.chains P.fst R ◁ Y'.chainsPairMap P' R ≫ chainsProd Y Y' P.fst P'.fst R ≫
      (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R = 0 := by
  have h := chainsProd_comp_chainsMap (Y := Y) (Y' := Y') (R := R) (ContinuousMap.id P.fst)
    P'.map.hom
  rw [chainsMap_id, id_tensorHom] at h
  have hc : (ContinuousMap.id P.fst).prodMap P'.map.hom =
      (TopPair.ofSubset (P.prodSubspace P')).map.hom.comp (P.prodSubspaceInr P').hom :=
    ContinuousMap.ext fun x => (P.coe_prodSubspaceInr_apply P' x).symm
  have hc' : chainsMap (Y := Y.prod Y') R ((ContinuousMap.id P.fst).prodMap P'.map.hom) =
      chainsMap R (P.prodSubspaceInr P').hom ≫
        (Y.prod Y').chainsPairMap (TopPair.ofSubset (P.prodSubspace P')) R :=
    (congrArg (chainsMap R) hc).trans (chainsMap_comp R _ _)
  have hπ : chainsMap (Y := Y.prod Y') R ((ContinuousMap.id P.fst).prodMap P'.map.hom) ≫
      (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R = 0 :=
    (congrArg (· ≫ _) hc').trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Y.prod Y').chainsPairMap_relChainsπ _ R)).trans Limits.comp_zero))
  -- The products of spaces are read both as `TopCat` products and as products of types, which
  -- agree only up to unfolding, so these steps are terms rather than rewrites.
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hπ).trans Limits.comp_zero))

/-- The cross product descended in the first variable: the map from the relative chains of `P`
tensored with the chains on `X'` to the relative chains of the product pair. -/
private def relChainsProdLeft :
    Y.relChains P R ⊗ Y'.chains P'.fst R ⟶
      (Y.prod Y').relChains (TopPair.ofSubset (P.prodSubspace P')) R :=
  have hS := Y.shortExact_tensorRightShortComplex_relChainsShortComplex P R (Y'.chains P'.fst R)
  have := hS.epi_g
  hS.exact.gIsCokernel.desc
    (CokernelCofork.ofπ _ (chainsPairMap_whiskerRight_chainsProd_relChainsπ Y Y' P P' R))

private theorem relChainsπ_whiskerRight_relChainsProdLeft :
    Y.relChainsπ P R ▷ Y'.chains P'.fst R ≫ relChainsProdLeft Y Y' P P' R =
      chainsProd Y Y' P.fst P'.fst R ≫
        (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R :=
  have hS := Y.shortExact_tensorRightShortComplex_relChainsShortComplex P R (Y'.chains P'.fst R)
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

private theorem whiskerLeft_chainsPairMap_relChainsProdLeft :
    Y.relChains P R ◁ Y'.chainsPairMap P' R ≫ relChainsProdLeft Y Y' P P' R = 0 := by
  have : Epi (Y.relChainsπ P R ▷ Y'.chains P'.snd R) :=
    (Y.shortExact_tensorRightShortComplex_relChainsShortComplex P R (Y'.chains P'.snd R)).epi_g
  refine (cancel_epi (Y.relChainsπ P R ▷ Y'.chains P'.snd R)).1 ?_
  rw [← whisker_exchange_assoc, relChainsπ_whiskerRight_relChainsProdLeft,
    whiskerLeft_chainsPairMap_chainsProd_relChainsπ, Limits.comp_zero]

/-- The **relative cross product** of chains of MF-sets over a commutative ring `R`, for pairs
`P = (X, A)` and `P' = (X', A')`: the morphism of complexes from the tensor product of the
relative chains of `Y` on `P` and of `Y'` on `P'` to the relative chains of `Y.prod Y'` on the
product pair `(X × X', A × X' ∪ X × A')`, induced by the cross product
`SymplecticGeometry.MFSet.chainsProd` on the cokernels
(`SymplecticGeometry.MFSet.relChainsπ_tensorHom_relChainsπ_relChainsProd`). -/
def relChainsProd :
    Y.relChains P R ⊗ Y'.relChains P' R ⟶
      (Y.prod Y').relChains (TopPair.ofSubset (P.prodSubspace P')) R :=
  have hS := Y'.shortExact_tensorLeftShortComplex_relChainsShortComplex P' R (Y.relChains P R)
  have := hS.epi_g
  hS.exact.gIsCokernel.desc
    (CokernelCofork.ofπ _ (whiskerLeft_chainsPairMap_relChainsProdLeft Y Y' P P' R))

/-- The tensor product of the projections to the relative chains of two pairs is an
epimorphism. -/
instance epi_relChainsπ_tensorHom_relChainsπ :
    Epi (Y.relChainsπ P R ⊗ₘ Y'.relChainsπ P' R) := by
  have h₁ : Epi (Y.relChainsπ P R ▷ Y'.chains P'.fst R) :=
    (Y.shortExact_tensorRightShortComplex_relChainsShortComplex P R (Y'.chains P'.fst R)).epi_g
  have h₂ : Epi (Y.relChains P R ◁ Y'.relChainsπ P' R) :=
    (Y'.shortExact_tensorLeftShortComplex_relChainsShortComplex P' R (Y.relChains P R)).epi_g
  rw [tensorHom_def]
  exact epi_comp' h₁ h₂

/-- The relative cross product is **induced by the cross product** on the cokernels: it sends
`[a] ⊗ [b]` to `[a × b]`. -/
@[reassoc (attr := simp)]
theorem relChainsπ_tensorHom_relChainsπ_relChainsProd :
    (Y.relChainsπ P R ⊗ₘ Y'.relChainsπ P' R) ≫ relChainsProd Y Y' P P' R =
      chainsProd Y Y' P.fst P'.fst R ≫
        (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R := by
  have hS := Y'.shortExact_tensorLeftShortComplex_relChainsShortComplex P' R (Y.relChains P R)
  have := hS.epi_g
  rw [tensorHom_def, Category.assoc]
  -- `erw`: the second map of `HomologicalComplex.tensorLeftShortComplex` is
  -- `HomologicalComplex.tensorHom (𝟙 _) π'`, which is the whiskering `_ ◁ π'` only after unfolding.
  erw [hS.exact.gIsCokernel.fac _ WalkingParallelPair.one]
  exact relChainsπ_whiskerRight_relChainsProdLeft Y Y' P P' R

variable {Y Y' P P'}

/-- **Naturality of the relative cross product in maps of pairs**: for maps of pairs
`f : (X, A) ⟶ (Z, B)` and `f' : (X', A') ⟶ (Z', B')`, the tensor product of the induced
maps of relative chains followed by the relative cross product is the relative cross product
followed by the map induced by the map of product pairs
`(X × X', A × X' ∪ X × A') ⟶ (Z × Z', B × Z' ∪ Z × B')` given by the product of the maps of the
spaces. -/
@[reassoc]
theorem relChainsProd_comp_relChainsMap {Q Q' : TopPair.{0}} (f : P ⟶ Q) (f' : P' ⟶ Q') :
    (Y.relChainsMap R f ⊗ₘ Y'.relChainsMap R f') ≫ relChainsProd Y Y' Q Q' R =
      relChainsProd Y Y' P P' R ≫ (Y.prod Y').relChainsMap R
        (TopPair.ofSubsetMap (TopPair.Hom.fst f ⊗ₘ TopPair.Hom.fst f')
          (TopCat.mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map f)
            (TopPair.mapsTo_range_map f'))) := by
  refine (cancel_epi (Y.relChainsπ P R ⊗ₘ Y'.relChainsπ P' R)).1 ?_
  have hc : chainsMap (Y := Y.prod Y') R (TopPair.Hom.fst (TopPair.ofSubsetMap
        (TopPair.Hom.fst f ⊗ₘ TopPair.Hom.fst f') (TopCat.mapsTo_tensorHom_preimage_union _ _
          (TopPair.mapsTo_range_map f) (TopPair.mapsTo_range_map f')))).hom =
      chainsMap R ((TopPair.Hom.fst f).hom.prodMap (TopPair.Hom.fst f').hom) := by
    rw [TopPair.ofSubsetMap_fst]
    -- The product of two maps in `TopCat` is `ContinuousMap.prodMap` of the two maps
    -- (`TopCat.tensor_apply`), with `X ⊗ X'` unfolding to `X × X'`.
    rfl
  rw [tensorHom_comp_tensorHom_assoc, relChainsπ_relChainsMap, relChainsπ_relChainsMap,
    ← tensorHom_comp_tensorHom_assoc, relChainsπ_tensorHom_relChainsπ_relChainsProd,
    relChainsπ_tensorHom_relChainsπ_relChainsProd_assoc]
  -- As in `chainsPairMap_whiskerRight_chainsProd_relChainsπ`, the remaining steps are terms.
  exact (chainsProd_comp_chainsMap_assoc _ _ _).symm.trans <| (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) hc.symm).trans (relChainsπ_relChainsMap _ _ _).symm)).trans
      (Category.assoc _ _ _).symm

/-- **Naturality of the relative cross product in morphisms of MF-sets**: for `f : Y ⟶ Z` and
`f' : Y' ⟶ Z'`, the tensor product of the induced maps of relative chains followed by the relative
cross product is the relative cross product followed by the map induced by
`MFSet.prodMap f f'`. -/
theorem relChainsProd_comp_relChainsPushforward {Z Z' : MFSet.{0}} (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    (relChainsPushforward P R f ⊗ₘ relChainsPushforward P' R f') ≫ relChainsProd Z Z' P P' R =
      relChainsProd Y Y' P P' R ≫
        relChainsPushforward (TopPair.ofSubset (P.prodSubspace P')) R (prodMap f f') := by
  refine (cancel_epi (Y.relChainsπ P R ⊗ₘ Y'.relChainsπ P' R)).1 ?_
  rw [tensorHom_comp_tensorHom_assoc, relChainsπ_relChainsPushforward,
    relChainsπ_relChainsPushforward, ← tensorHom_comp_tensorHom_assoc,
    relChainsπ_tensorHom_relChainsπ_relChainsProd,
    relChainsπ_tensorHom_relChainsπ_relChainsProd_assoc]
  -- As in `chainsPairMap_whiskerRight_chainsProd_relChainsπ`, the remaining steps are terms.
  have h := chainsProd_comp_chainsPushforward (X := P.fst) (X' := P'.fst) (R := R) f f'
  have hπ : chainsPushforward (P.fst × P'.fst) R (prodMap f f') ≫
      (Z.prod Z').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R =
        (Y.prod Y').relChainsπ (TopPair.ofSubset (P.prodSubspace P')) R ≫
          relChainsPushforward (TopPair.ofSubset (P.prodSubspace P')) R (prodMap f f') :=
    (relChainsπ_relChainsPushforward (TopPair.ofSubset (P.prodSubspace P')) R (prodMap f f')).symm
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hπ).trans (Category.assoc _ _ _).symm

end RelativeProd

end MFSet

end SymplecticGeometry

end
