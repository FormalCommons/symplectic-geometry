/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial

/-!
# From the equivariant chains of a circle MF-set to the singular chains of the orbit space

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. Given a natural
transformation `c` from the chains of the base MF-set `Y.base` to the chains of the standard
simplicial MF-set `SymplecticGeometry.MFSet.simplicial`, both as functors of the space
(`SymplecticGeometry.MFSet.chainsFunctor`), this file defines the chain map
`SymplecticGeometry.CircleMFSet.chainsToSingularOfNatTrans` from the equivariant chains of `Y` on
`X` to the singular chains of the orbit space `(X × Y.space)/S¹`. It is the composite of

* the map of chains of the orbit maps `SymplecticGeometry.CircleMFSet.orbitFamilyHom`, which sends
  an equivariant map over a base cell to its continuous map from the base cell to the orbit
  space, so reads the equivariant chains of `Y` on `X` as chains of `Y.base` on the orbit space;
* the component at the orbit space of `c` followed by the natural isomorphism
  `SymplecticGeometry.MFSet.simplicialChainsNatIso` of the chains of the standard simplicial
  MF-set with the singular chains, whose components are
  `SymplecticGeometry.MFSet.simplicialChainsIso`.

It is natural in continuous equivariant maps `f : X → X'`
(`SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfNatTrans`), since the orbit maps
are (`SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_orbitFamilyHom`) and the second map
is the component of a natural transformation. No continuity of the action on `X` is needed.

The chain maps used in the proof of [Pardon2016, Lemma 8.7.10] are cases of it:

* for a morphism of MF-sets `g : Y.base ⟶ MFSet.simplicial`, `c` is the map of chains of `g`
  (`SymplecticGeometry.MFSet.chainsPushforwardNatTrans`), which gives
  `SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom`, and from it the chain maps of
  `SymplecticGeometry.CircleMFSet.simplicialChainsIso` and
  `SymplecticGeometry.CircleMFSet.simplicialPLToSingular`;
* for an ordered triangulation `τ` of `Y.base`
  (`SymplecticGeometry.MFSet.Triangulation.IsOrdered`), `c` is its chain map to the simplicial
  chains (`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialNatTrans`), which gives
  `SymplecticGeometry.CircleMFSet.chainsToSingular`. On the summand of a generator it is the
  singular chain read from the fundamental simplicial chain of its triangulated cell along its
  orbit map (`SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`).

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe, and the base MF-set of a circle MF-set is in `Type`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.chainsToSingularOfNatTrans`: the chain map from the equivariant
  chains of `Y` on `X` to the singular chains of `(X × Y.space)/S¹`, through a natural chain map
  `c` to the chains of `MFSet.simplicial`.
* `SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom`: its case for the map of chains of a
  morphism from `Y.base` to `MFSet.simplicial`.
* `SymplecticGeometry.CircleMFSet.chainsToSingular`: its case for an ordered triangulation of
  `Y.base`.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfNatTrans`: the chain map is
  natural in continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfBaseHom` and
  `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingular`: so are its two cases.
* `SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`: the chain map of a
  triangulation on the summand of a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proofs of
  Lemmas 8.7.7 and 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti
open scoped TensorProduct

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
chains of the orbit maps (`CircleMFSet.orbitFamilyHom`), then the component at the orbit space of
`c` followed by the natural isomorphism `MFSet.simplicialChainsNatIso` of the chains of
`MFSet.simplicial` with the singular chains. -/
def chainsToSingularOfNatTrans :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
    (c ≫ (MFSet.simplicialChainsNatIso R).hom).app
      (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))

/-- `CircleMFSet.chainsToSingularOfNatTrans` unfolded: the map of chains of the orbit maps, then
the component of `c`, then the isomorphism `MFSet.simplicialChainsIso`. -/
theorem chainsToSingularOfNatTrans_def :
    chainsToSingularOfNatTrans Y c X =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        c.app (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
            R).hom := by
  rw [chainsToSingularOfNatTrans, NatTrans.comp_app, MFSet.simplicialChainsNatIso_hom_app]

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
  have hc := (c ≫ (MFSet.simplicialChainsNatIso R).hom).naturality
    (TopCat.ofHom (orbitProdMap Y.space f hf))
  rw [MFSet.chainsFunctor_map, TopCat.hom_ofHom] at hc
  rw [chainsToSingularOfNatTrans, chainsToSingularOfNatTrans,
    ← MFSet.Family.chainsMap_comp_assoc, equivariantFamilyMap_comp_orbitFamilyHom,
    MFSet.Family.chainsMap_comp, Category.assoc, MFSet.Family.chainsMap_cellMapFamilyMap, hc,
    Category.assoc]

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

variable {X R} in
/-- **`chainsToSingularOfBaseHom` on the summand of a generator**: it sends `r ⊗ z` in the summand
of a generator `c` to the singular chain that corresponds, under `MFSet.simplicialChainsToSingular`,
to `r ⊗` the transport of `z` along `g.iso c.idx` in the summand of the image under `g` of the
generator of `Y.base` given by the orbit map of `c`. -/
theorem chainsToSingularOfBaseHom_f_chainsLof_tmul {n : ℕ}
    (c : (Y.equivariantFamily X).Generator n) (r : R) (z : (Y.base.cell c.idx).orientation ⊤) :
    ((chainsToSingularOfBaseHom Y g X R).f n).hom (MFSet.Family.chainsLof R c (r ⊗ₜ z)) =
      (MFSet.simplicialChainsToSingular (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R
        n).hom (MFSet.Family.chainsLof R
          (MFSet.CellMapFamily.pushforward g (c.map (Y.orbitFamilyHom X)))
          (r ⊗ₜ PLCell.Iso.orientationEquiv (g.iso c.idx)
            (PLCell.Iso.idxIso _).map_top z)) := by
  rw [chainsToSingularOfBaseHom_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    MFSet.Family.chainsMap_f_apply, MFSet.Family.baseChange_intChainsMap_chainsLof,
    MFSet.simplicialChainsIso_hom_f]
  -- The image of `c` under the orbit maps has the index of `c` (`MFSet.Family.Generator.map_idx`,
  -- true by definition), on which the type of `z` depends, so the equation is used by `exact`.
  exact congrArg _ (MFSet.chainsPushforward_f_chainsLof_tmul R g (c.map (Y.orbitFamilyHom X)) r z)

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

/-! ### Through an ordered triangulation of the base -/

section Triangulation

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

/-- **The chain map from the equivariant chains of a circle MF-set to the singular chains of the
orbit space**, for an ordered triangulation `τ` of the base MF-set `Y.base`: the map of chains of
the orbit maps (`CircleMFSet.orbitFamilyHom`), which reads the equivariant chains of `Y` on `X` as
chains of `Y.base` on `(X × Y.space)/S¹`, followed by the chain map
`MFSet.Triangulation.chainsToSimplicial` of `τ` and the isomorphism `MFSet.simplicialChainsIso` of
the chains of the standard simplicial MF-set with the singular chains. It is
`CircleMFSet.chainsToSingularOfNatTrans` for `MFSet.Triangulation.chainsToSimplicialNatTrans`. -/
def chainsToSingular :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  chainsToSingularOfNatTrans Y (τ.chainsToSimplicialNatTrans R hτ) X

/-- `SymplecticGeometry.CircleMFSet.chainsToSingular` is
`SymplecticGeometry.CircleMFSet.chainsToSingularOfNatTrans` for the chain map of `τ`. -/
theorem chainsToSingular_eq_chainsToSingularOfNatTrans :
    chainsToSingular τ hτ X R =
      chainsToSingularOfNatTrans Y (τ.chainsToSimplicialNatTrans R hτ) X :=
  (rfl)

/-- `SymplecticGeometry.CircleMFSet.chainsToSingular` unfolded. -/
theorem chainsToSingular_def :
    chainsToSingular τ hτ X R =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
            R).hom := by
  rw [chainsToSingular_eq_chainsToSingularOfNatTrans, chainsToSingularOfNatTrans_def,
    MFSet.Triangulation.chainsToSimplicialNatTrans_app]

variable {X R} in
/-- **`chainsToSingular` on the summand of a generator**: it sends `r ⊗ z` in the summand of a
generator `g` to the singular chain that corresponds to `r` tensor the fundamental simplicial chain
of the top stratum of the triangulated cell `τ.cell g.idx` along the orbit map of `g`, of the
transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSingular_f_chainsLof_tmul {n : ℕ} (g : (Y.equivariantFamily X).Generator n)
    (r : R) (z : (Y.base.cell g.idx).orientation ⊤) :
    ((chainsToSingular τ hτ X R).f n).hom (MFSet.Family.chainsLof R g (r ⊗ₜ z)) =
      (MFSet.simplicialChainsToSingular (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R
        n).hom (r ⊗ₜ MFSet.fundamentalSimplicialChain (τ.cell g.idx)
          (τ.generatorMap (g.map (Y.orbitFamilyHom X))) ⊤
          (g.dim_top_triangulation τ)
          (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z)) := by
  rw [chainsToSingular_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    MFSet.Family.chainsMap_f_apply, MFSet.Family.baseChange_intChainsMap_chainsLof,
    MFSet.simplicialChainsIso_hom_f]
  -- The image of `g` under the orbit maps has the index of `g` (`MFSet.Family.Generator.map_idx`,
  -- true by definition), on which the type of `z` depends, so the equation is used by `exact`.
  exact congrArg _ (τ.chainsToSimplicial_f_chainsLof_tmul R hτ (g.map (Y.orbitFamilyHom X)) r z)

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

/-- **`chainsToSingular` is natural in the space**: for a continuous equivariant map
`f : X → X'`, the map of equivariant chains induced by `f` followed by `chainsToSingular` on `X'`
is `chainsToSingular` on `X` followed by the map of singular chains induced by the map of orbit
spaces `(X × Y.space)/S¹ → (X' × Y.space)/S¹` of `f × id` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_chainsToSingular (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ chainsToSingular τ hτ X' R =
      chainsToSingular τ hτ X R ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap Y.space f hf)) := by
  rw [chainsToSingular_eq_chainsToSingularOfNatTrans,
    chainsToSingular_eq_chainsToSingularOfNatTrans]
  exact chainsMap_comp_chainsToSingularOfNatTrans _ _ f hf

end Triangulation

end SymplecticGeometry.CircleMFSet

end
