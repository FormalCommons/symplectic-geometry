/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial

/-!
# Orbit maps to singular chains, through a natural chain map to simplicial chains

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. Given a natural
transformation `c` from the chains of the base MF-set `Y.base` to the chains of the standard
simplicial MF-set `SymplecticGeometry.MFSet.simplicial`, both as functors of the space
(`SymplecticGeometry.MFSet.chainsFunctor`), this file defines the chain map
`SymplecticGeometry.CircleMFSet.chainsToSingularOfNatTrans` from the equivariant chains of `Y` on
`X` to the singular chains of the orbit space `(X × Y.space)/S¹`. It is the composite of

* the map of chains of the orbit maps `SymplecticGeometry.CircleMFSet.orbitFamilyHom`, which reads
  the equivariant chains of `Y` on `X` as chains of `Y.base` on the orbit space;
* the component of `c` at the orbit space;
* the isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` of the chains of the standard
  simplicial MF-set with the singular chains.

It is natural in continuous equivariant maps `f : X → X'`
(`SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfNatTrans`), since each of the
three maps is: the orbit maps by
`SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_orbitFamilyHom`, `c` by its naturality,
and the isomorphism with singular chains by
`SymplecticGeometry.MFSet.chainsMap_comp_simplicialChainsIso_hom`. No continuity of the action on
`X` is needed.

The chain maps used in the proof of [Pardon2016, Lemma 8.7.10] are cases of it: for a morphism of
MF-sets `g : Y.base ⟶ MFSet.simplicial`, `c` is the map of chains of `g`
(`SymplecticGeometry.MFSet.chainsPushforwardNatTrans`), which gives
`SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom`, and from it
`SymplecticGeometry.CircleMFSet.simplicialChainsIso` and
`SymplecticGeometry.CircleMFSet.simplicialPLToSingular`; for an ordered triangulation of `Y.base`,
`c` is its chain map to the simplicial chains
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialNatTrans`), which gives
`SymplecticGeometry.CircleMFSet.chainsToSingular`.

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe, and the base MF-set of a circle MF-set is in `Type`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.chainsToSingularOfNatTrans`: the chain map from the equivariant
  chains of `Y` on `X` to the singular chains of `(X × Y.space)/S¹`, through a natural chain map
  `c` to the chains of `MFSet.simplicial`.
* `SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom`: its case for the map of chains of a
  morphism from `Y.base` to `MFSet.simplicial`.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfNatTrans`: the chain map is
  natural in continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfBaseHom`: so is its case for a
  morphism of MF-sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proofs of
  Lemmas 8.7.7 and 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

/-! ### Through a natural chain map to the standard simplicial MF-set -/

section OfNatTrans

variable (Y : CircleMFSet.{0}) {R : Type} [CommRing R]
  (c : MFSet.chainsFunctor.{0, 0, 0} Y.base R ⟶ MFSet.chainsFunctor.{0, 0, 0} MFSet.simplicial R)
  (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- The **chain map to singular chains through a natural chain map to simplicial chains**: for a
circle MF-set `Y` and a natural transformation `c` from the chains of `Y.base` to those of
`MFSet.simplicial`, as functors of the space, the chain map of complexes of `R`-modules from the
equivariant chains of `Y` on `X` to the singular chains of `(X × Y.space)/S¹` given by the map of
chains of the orbit maps (`CircleMFSet.orbitFamilyHom`), then the component of `c` at the orbit
space, then the isomorphism `MFSet.simplicialChainsIso` of the chains of `MFSet.simplicial` with
the singular chains. -/
def chainsToSingularOfNatTrans :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
    c.app (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) ≫
      (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom

/-- `CircleMFSet.chainsToSingularOfNatTrans` unfolded. -/
theorem chainsToSingularOfNatTrans_def :
    chainsToSingularOfNatTrans Y c X =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        c.app (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom :=
  (rfl)

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

/-- **`CircleMFSet.chainsToSingularOfNatTrans` is natural in the space**: for a continuous
equivariant map `f : X → X'`, the map of equivariant chains induced by `f` followed by the chain
map on `X'` is the chain map on `X` followed by the map of singular chains induced by the map of
orbit spaces `(X × Y.space)/S¹ → (X' × Y.space)/S¹` of `f × id` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_chainsToSingularOfNatTrans (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ chainsToSingularOfNatTrans Y c X' =
      chainsToSingularOfNatTrans Y c X ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap Y.space f hf)) := by
  have hc := c.naturality (TopCat.ofHom (orbitProdMap Y.space f hf))
  rw [MFSet.chainsFunctor_map, MFSet.chainsFunctor_map, TopCat.hom_ofHom] at hc
  rw [chainsToSingularOfNatTrans_def, chainsToSingularOfNatTrans_def,
    ← MFSet.Family.chainsMap_comp_assoc, equivariantFamilyMap_comp_orbitFamilyHom,
    MFSet.Family.chainsMap_comp, Category.assoc, MFSet.Family.chainsMap_cellMapFamilyMap,
    reassoc_of% hc]
  exact congrArg (fun φ => _ ≫ _ ≫ φ) (MFSet.chainsMap_comp_simplicialChainsIso_hom R
    (TopCat.ofHom (orbitProdMap Y.space f hf)))

end OfNatTrans

/-! ### Through a morphism to the standard simplicial MF-set -/

section OfBaseHom

variable (Y : CircleMFSet.{0}) (g : Y.base ⟶ MFSet.simplicial.{0})
  (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

/-- The **chain map to singular chains along a morphism to the standard simplicial MF-set**: for a
circle MF-set `Y` and a morphism of MF-sets `g` from its base to `MFSet.simplicial`, the chain map
of complexes of `R`-modules from the equivariant chains of `Y` on `X` to the singular chains of
`(X × Y.space)/S¹` given by the map of chains of the orbit maps (`CircleMFSet.orbitFamilyHom`),
then the map of chains of `g` (`MFSet.chainsPushforward`), then the isomorphism
`MFSet.simplicialChainsIso` of the chains of `MFSet.simplicial` with the singular chains. It is
`CircleMFSet.chainsToSingularOfNatTrans` for `MFSet.chainsPushforwardNatTrans R g`. -/
def chainsToSingularOfBaseHom :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  chainsToSingularOfNatTrans Y (MFSet.chainsPushforwardNatTrans R g) X

/-- `CircleMFSet.chainsToSingularOfBaseHom` is `CircleMFSet.chainsToSingularOfNatTrans` for the
maps of chains of `g`. -/
theorem chainsToSingularOfBaseHom_eq_chainsToSingularOfNatTrans :
    chainsToSingularOfBaseHom Y g X R =
      chainsToSingularOfNatTrans Y (MFSet.chainsPushforwardNatTrans R g) X :=
  (rfl)

/-- `CircleMFSet.chainsToSingularOfBaseHom` unfolded. -/
theorem chainsToSingularOfBaseHom_def :
    chainsToSingularOfBaseHom Y g X R =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        MFSet.chainsPushforward (orbitRel.Quotient Circle (X × Y.space)) R g ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
            R).hom := by
  rw [chainsToSingularOfBaseHom_eq_chainsToSingularOfNatTrans, chainsToSingularOfNatTrans_def,
    MFSet.chainsPushforwardNatTrans_app]

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

/-- **`CircleMFSet.chainsToSingularOfBaseHom` is natural in the space**: for a continuous
equivariant map `f : X → X'`, the map of equivariant chains induced by `f` followed by the chain
map on `X'` is the chain map on `X` followed by the map of singular chains induced by the map of
orbit spaces `(X × Y.space)/S¹ → (X' × Y.space)/S¹` of `f × id` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_chainsToSingularOfBaseHom (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ chainsToSingularOfBaseHom Y g X' R =
      chainsToSingularOfBaseHom Y g X R ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap Y.space f hf)) := by
  rw [chainsToSingularOfBaseHom_eq_chainsToSingularOfNatTrans,
    chainsToSingularOfBaseHom_eq_chainsToSingularOfNatTrans]
  exact chainsMap_comp_chainsToSingularOfNatTrans _ _ f hf

end OfBaseHom

end SymplecticGeometry.CircleMFSet

end
