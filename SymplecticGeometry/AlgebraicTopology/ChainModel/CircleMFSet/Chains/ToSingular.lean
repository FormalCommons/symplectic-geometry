/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic

/-!
# From the equivariant chains of a circle MF-set to the singular chains of the orbit space

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. For an ordered triangulation
`τ` of the base MF-set `Y.base` (`SymplecticGeometry.MFSet.Triangulation.IsOrdered`), this file
defines the chain map `SymplecticGeometry.CircleMFSet.chainsToSingular` from the equivariant chains
of `Y` on `X` to the singular chains of the orbit space `(X × Y.space)/S¹`, used in the proof of
[Pardon2016, Lemma 8.7.10]. It is the composite of three maps:

* the map of chains of the orbit maps `SymplecticGeometry.CircleMFSet.orbitFamilyHom`, which sends
  an equivariant map over a base cell to its continuous map from the base cell to the orbit
  space, so to a chain of the MF-set `Y.base` on the orbit space;
* the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of `τ` to the chains of
  the standard simplicial MF-set on the orbit space, which sends a generator to the pushforward of
  the fundamental chain of its triangulated cell;
* the isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` of those chains with the singular
  chains.

On the summand of a generator it is the singular chain read from the fundamental simplicial chain
of its triangulated cell along its orbit map
(`SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`). It is natural in continuous
equivariant maps `f : X → X'` (`SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingular`),
since each of the three maps is: the orbit maps by
`SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_orbitFamilyHom`, `chainsToSimplicial`
by `SymplecticGeometry.MFSet.Triangulation.chainsMap_comp_chainsToSimplicial` and the isomorphism
with singular chains by `SymplecticGeometry.MFSet.chainsMap_comp_simplicialChainsIso_hom`. The
composite and its naturality follow those of `SymplecticGeometry.CircleMFSet.simplicialChainsIso`
and `SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`, with
`chainsToSimplicial` in place of the map of chains of a morphism of families over
`MFSet.singularToSimplicial`.

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe, and the base MF-set of a circle MF-set is in `Type`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.chainsToSingular`: the chain map from the equivariant chains of
  `Y` on `X` to the singular chains of `(X × Y.space)/S¹`, for an ordered triangulation of
  `Y.base`.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`: the chain map on the summand
  of a generator.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingular`: the chain map is natural in
  continuous equivariant maps of `X`.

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

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

/-- **The chain map from the equivariant chains of a circle MF-set to the singular chains of the
orbit space**, for an ordered triangulation `τ` of the base MF-set `Y.base`: the map of chains of
the orbit maps (`CircleMFSet.orbitFamilyHom`), which reads the equivariant chains of `Y` on `X` as
chains of `Y.base` on `(X × Y.space)/S¹`, followed by the chain map
`MFSet.Triangulation.chainsToSimplicial` of `τ` and the isomorphism `MFSet.simplicialChainsIso` of
the chains of the standard simplicial MF-set with the singular chains. -/
def chainsToSingular :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
    τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
      (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom

/-- `SymplecticGeometry.CircleMFSet.chainsToSingular` unfolded. -/
theorem chainsToSingular_def :
    chainsToSingular τ hτ X R =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom :=
  (rfl)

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
          ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
          (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z)) := by
  rw [chainsToSingular_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.Family.chainsMap R (Y.orbitFamilyHom X)).f n).hom,
    MFSet.Family.chainsMap_f_chainsLof, MFSet.simplicialChainsIso_hom_f]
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
  rw [chainsToSingular_def, chainsToSingular_def, ← MFSet.Family.chainsMap_comp_assoc,
    equivariantFamilyMap_comp_orbitFamilyHom, MFSet.Family.chainsMap_comp, Category.assoc,
    MFSet.Family.chainsMap_cellMapFamilyMap,
    MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc]
  exact congrArg (fun φ => _ ≫ _ ≫ φ) (MFSet.chainsMap_comp_simplicialChainsIso_hom R
    (TopCat.ofHom (orbitProdMap Y.space f hf)))

end SymplecticGeometry.CircleMFSet

end
