/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import Mathlib.Algebra.Homology.QuasiIso
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Homotopy
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Subdivision
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy

/-!
# The pushforward from the simplicial MF-set into a saturated one is a quasi-isomorphism

For a saturated MF-set `Y` and a morphism `f : MFSet.simplicial ⟶ Y`, the map of chains
`SymplecticGeometry.MFSet.chainsPushforward X R f`, from the chains of the standard simplicial
MF-set, which are the singular chains of `X` (`SymplecticGeometry.MFSet.simplicialChainsIso`), to
the chains of `Y`, is a homotopy equivalence, hence a quasi-isomorphism
(`SymplecticGeometry.MFSet.IsSaturated.quasiIso_chainsPushforward`).

The homotopy inverse is the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`
of the subdivision `τ'` of a triangulation `τ` of `Y` that carries the barycentric subdivision of
the standard simplices on the image of `f`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulation`).

* The retraction `h` of the cylinder MF-set of `τ'` onto `Y` and `f`
  (`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_retraction`) carries the
  cylinder homotopy `SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` of the
  cylinder data `SymplecticGeometry.MFSet.cellMapFamilyCylinderData` to a homotopy
  from `chainsToSimplicial ≫ chainsPushforward f` to the identity.
* On the other side, `chainsPushforward f ≫ chainsToSimplicial` is, through
  `simplicialChainsIso`, Tau Ceti's singular barycentric subdivision applied twice
  (`SymplecticGeometry.MFSet.Triangulation.chainsPushforward_comp_chainsToSimplicial_subdivision`),
  and each subdivision is homotopic to the identity (`TauCeti.singularSubdivisionHomotopy`).

This is the argument of [Pardon2016, Lemma 8.7.7], where the second composite is the identity; the
library's ordered triangulations need the subdivisions that make it the square of the singular
subdivision instead.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`: the pushforward along
  `f` is a homotopy equivalence of chain complexes.
* `SymplecticGeometry.MFSet.IsSaturated.quasiIso_chainsPushforward`: the pushforward along `f`
  is a quasi-isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace MFSet

universe u

variable {Y : MFSet.{u}}

/-- **The pushforward from the simplicial MF-set into a saturated one is a homotopy equivalence.**
For a saturated MF-set `Y`, a morphism `f : MFSet.simplicial ⟶ Y`, a space `X` and a commutative
ring `R`, a homotopy equivalence of chain complexes over `R` from the chains of `MFSet.simplicial`
to those of `Y` whose underlying map is `chainsPushforward X R f`
(`SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv_hom`). Its inverse is
`chainsToSimplicial` of a subdivided triangulation of `Y`. The MF-set, the space and the ring are
in one universe, as `simplicialChainsIso` requires. -/
def IsSaturated.chainsPushforwardHomotopyEquiv (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (X : TopCat.{u}) (R : Type u) [CommRing R] :
    HomotopyEquiv (simplicial.{u}.chains X R) (Y.chains X R) :=
  let τ := (hY.exists_triangulation f).choose
  let hf := (hY.exists_triangulation f).choose_spec.2
  let hτ := τ.isOrdered_subdivision
  let h := (hY.exists_triangulationCylinder_retraction (τ.subdivision.simplicialAssignment hτ)
      hasCollaredCells_simplicial f).choose
  let hh := (hY.exists_triangulationCylinder_retraction (τ.subdivision.simplicialAssignment hτ)
      hasCollaredCells_simplicial f).choose_spec
  let S := singularSubdivisionHomotopy (ModuleCat.of R R) X
  { hom := chainsPushforward X R f
    inv := τ.subdivision.chainsToSimplicial X R hτ
    homotopyHomInvId :=
      (Homotopy.ofEq (by
        rw [τ.chainsPushforward_comp_chainsToSimplicial_subdivision f hf X R]
        simp only [Category.assoc])).trans <|
        (((S.symm.comp S.symm).compLeft
          ((simplicialChainsIso X R).hom ≫ eqToHom (singularChains_obj R X))).compRight
          (eqToHom (singularChains_obj R X).symm ≫ (simplicialChainsIso X R).inv)).trans <|
          Homotopy.ofEq (by simp)
    homotopyInvHomId :=
      (Homotopy.ofEq (by
        rw [cellMapFamilyCylinderData_ψ₁, Family.chainsPushforward_cellMapFamilyHomOver,
          ← Triangulation.chainsToSimplicial_def, ← hh.2, chainsPushforward_comp,
          Category.assoc])).trans <|
        (((cellMapFamilyCylinderData X
          (τ.subdivision.simplicialAssignment hτ)).chainsCylinderHomotopy hτ R).compRight
            (chainsPushforward X R h)).trans <|
          Homotopy.ofEq (by
            rw [cellMapFamilyCylinderData_ψ₀, Family.chainsPushforward_cellMapFamilyHomOver,
              ← chainsPushforward_comp, hh.1, chainsPushforward_id]) }

/-- The underlying map of `SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`
is the pushforward along `f`. -/
@[simp]
theorem IsSaturated.chainsPushforwardHomotopyEquiv_hom (hY : Y.IsSaturated)
    (f : simplicial.{u} ⟶ Y) (X : TopCat.{u}) (R : Type u) [CommRing R] :
    (hY.chainsPushforwardHomotopyEquiv f X R).hom = chainsPushforward X R f :=
  (rfl)

/-- **The pushforward from the simplicial MF-set into a saturated one is a quasi-isomorphism.**
For a saturated MF-set `Y`, a morphism `f : MFSet.simplicial ⟶ Y`, a space `X` and a commutative
ring `R`, the map of chains `chainsPushforward X R f` from the chains of `MFSet.simplicial`, the
singular chains of `X`, to the chains of `Y` induces isomorphisms on homology. This is the core
of [Pardon2016, Lemma 8.7.7], for the saturation `SymplecticGeometry.MFSet.IsSaturated` of this
library, which is not Pardon's. The MF-set, the space and the ring are in one universe, as
`simplicialChainsIso` requires. -/
theorem IsSaturated.quasiIso_chainsPushforward (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (X : TopCat.{u}) (R : Type u) [CommRing R] :
    QuasiIso (chainsPushforward X R f) :=
  hY.chainsPushforwardHomotopyEquiv_hom f X R ▸
    (hY.chainsPushforwardHomotopyEquiv f X R).quasiIso_hom

end MFSet

end SymplecticGeometry

end
