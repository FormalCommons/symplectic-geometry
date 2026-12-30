/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToSingular.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import Mathlib.Algebra.Homology.QuasiIso
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prism
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToSingular.Simplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Triangulation
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation

/-!
# The pushforward from the simplicial circle MF-set into a saturated one is a quasi-isomorphism

Let `Y : CircleMFSet.{0}` be saturated, with space `E = Y.space`, and `τ` an ordered triangulation
of its base MF-set `Y.base`. The chain map `CircleMFSet.chainsToSingular τ hτ X R`, from the
equivariant chains of `Y` on `X` to the singular chains of `(X × E)/S¹`, is a homotopy
equivalence (`SymplecticGeometry.CircleMFSet.IsSaturated.chainsToSingularHomotopyEquiv`), hence a
quasi-isomorphism (`SymplecticGeometry.CircleMFSet.IsSaturated.quasiIso_chainsToSingular`). For
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `E` as map of spaces, the
map `Ψ_F`, the inverse of `CircleMFSet.simplicialChainsIso` followed by the map of chains of `F`,
is a homotopy inverse of it
(`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv`), so the map of
chains of `F` is a quasi-isomorphism
(`SymplecticGeometry.CircleMFSet.IsSaturated.quasiIso_chainsPushforward`).

Write `A` for `chainsToSingular τ hτ X R`.

* `Ψ_F ≫ A` is homotopic to the identity for every such `F`
  (`SymplecticGeometry.CircleMFSet.chainsPushforwardChainsToSingularHomotopy`).
* Take a retraction `h` of the cylinder `CircleMFSet.triangulationCylinder τ hτ` onto `Y`
  (`SymplecticGeometry.CircleMFSet.IsSaturated.exists_triangulationCylinder_retraction`), its
  restriction `G` to the end `1` and `G₀ := simplicialToSimplicialPL _ ≫ G`. Since `A` factors
  through the chains of `simplicialPL`
  (`CircleMFSet.chainsToSimplicialPL_comp_simplicialPLToSingular`),
  the prism homotopy (`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPrismHomotopy`) and the
  cylinder homotopy (`SymplecticGeometry.CircleMFSet.chainsToSimplicialPLHomotopy`) make
  `A ≫ Ψ_{G₀}` homotopic to the identity. So `A` is a homotopy equivalence with inverse `Ψ_{G₀}`.
* Then for any `F`, `Ψ_{G₀}` is homotopic to `Ψ_F ≫ A ≫ Ψ_{G₀}`, hence to `Ψ_F`: a one-sided
  homotopy inverse of a homotopy equivalence is a two-sided one, and Mathlib's
  `HomotopyEquiv.copy` puts `Ψ_F` in place of `Ψ_{G₀}`.

This adapts the proofs of `SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`
and `SymplecticGeometry.MFSet.IsSaturated.quasiIso_chainsPushforward`, where the homotopy inverse
is also the chain map of a triangulation and one composite is homotopic to the identity through
the retraction of a cylinder, and follows the proof of
[Pardon2016, Lemma 8.7.10], for the saturation `SymplecticGeometry.CircleMFSet.IsSaturated` of this
library, which is not Pardon's.

## Main results

* `SymplecticGeometry.CircleMFSet.IsSaturated.chainsToSingularHomotopyEquiv`: `chainsToSingular`
  of an ordered triangulation of the base of a saturated circle MF-set is a homotopy equivalence.
* `SymplecticGeometry.CircleMFSet.IsSaturated.quasiIso_chainsToSingular`: it is a
  quasi-isomorphism.
* `SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv`: the homotopy
  equivalence from the singular chains of `(X × E)/S¹` to the equivariant chains of `Y` given by
  the pushforward along `F`, with inverse `chainsToSingular τ hτ X R`.
* `SymplecticGeometry.CircleMFSet.IsSaturated.quasiIso_chainsPushforward`: the map of chains of
  `F` is a quasi-isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

variable {Y : CircleMFSet.{0}} (hY : Y.IsSaturated) (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (R : Type) [CommRing R]

include hY in
/-- **`chainsToSingular` of a saturated circle MF-set is a homotopy equivalence.** For a saturated
circle MF-set `Y` and an ordered triangulation `τ` of `Y.base`, a homotopy equivalence from the
equivariant chains of `Y` on `X` to the singular chains of `(X × Y.space)/S¹` whose underlying
map is `CircleMFSet.chainsToSingular τ hτ X R`
(`SymplecticGeometry.CircleMFSet.IsSaturated.chainsToSingularHomotopyEquiv_hom`). Its inverse is
the inverse of `CircleMFSet.simplicialChainsIso` followed by the map of chains of a morphism
`simplicial Y.hasPrincipalOrbitBundle ⟶ Y` built from a retraction of
`CircleMFSet.triangulationCylinder τ hτ` onto `Y`. -/
def IsSaturated.chainsToSingularHomotopyEquiv :
    HomotopyEquiv (Y.chains X R)
      ((singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))) :=
  let hh := (hY.exists_triangulationCylinder_retraction τ hτ).choose_spec.1
  let G := triangulationCylinderι₁ τ hτ ≫ (hY.exists_triangulationCylinder_retraction τ hτ).choose
  have hG₀ : Hom.spaceMap (simplicialToSimplicialPL Y.hasPrincipalOrbitBundle ≫ G) =
      ContinuousMap.id Y.space := by
    rw [comp_spaceMap, spaceMap_triangulationCylinderι₁_comp_eq_id τ hτ hh,
      simplicialToSimplicialPL_spaceMap]
    exact ContinuousMap.comp_id _
  { hom := chainsToSingular τ hτ X R
    inv := (simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫
      chainsPushforward X R (simplicialToSimplicialPL Y.hasPrincipalOrbitBundle ≫ G)
    homotopyHomInvId :=
      (Homotopy.ofEq (by
        rw [← chainsToSimplicialPL_comp_simplicialPLToSingular τ hτ X R, Category.assoc])).trans <|
        ((hY.chainsPrismHomotopy X R G).compLeft (chainsToSimplicialPL τ hτ X R)).trans
          (chainsToSimplicialPLHomotopy X R hh)
    homotopyInvHomId :=
      (Homotopy.ofEq (Category.assoc _ _ _)).trans
        (chainsPushforwardChainsToSingularHomotopy τ hτ R _ hG₀) }

/-- The underlying map of
`SymplecticGeometry.CircleMFSet.IsSaturated.chainsToSingularHomotopyEquiv` is
`CircleMFSet.chainsToSingular τ hτ X R`. -/
@[simp]
theorem IsSaturated.chainsToSingularHomotopyEquiv_hom :
    (hY.chainsToSingularHomotopyEquiv τ hτ X R).hom = chainsToSingular τ hτ X R :=
  (rfl)

include hY in
/-- **`chainsToSingular` of a saturated circle MF-set is a quasi-isomorphism.** For a saturated
circle MF-set `Y` and an ordered triangulation `τ` of `Y.base`, the chain map
`CircleMFSet.chainsToSingular τ hτ X R` induces isomorphisms on homology. -/
theorem IsSaturated.quasiIso_chainsToSingular : QuasiIso (chainsToSingular τ hτ X R) := by
  simpa using (hY.chainsToSingularHomotopyEquiv τ hτ X R).quasiIso_hom

include hY in
/-- **The pushforward from the simplicial circle MF-set into a saturated one is a homotopy
equivalence.** For a saturated circle MF-set `Y`, an ordered triangulation `τ` of `Y.base` and
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `Y.space` as map of spaces, a
homotopy equivalence from the singular chains of `(X × Y.space)/S¹` to the equivariant chains of
`Y` on `X`, whose underlying map is the inverse of `CircleMFSet.simplicialChainsIso` followed by
the map of chains of `F`
(`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv_hom`), and whose
inverse is `CircleMFSet.chainsToSingular τ hτ X R`
(`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv_inv`). This is the
homotopy equivalence of the proof of [Pardon2016, Lemma 8.7.10], for the saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` of this library, which is not Pardon's. -/
def IsSaturated.chainsPushforwardHomotopyEquiv
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    HomotopyEquiv ((singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))))
      (Y.chains X R) :=
  let e : HomotopyEquiv _ _ := hY.chainsToSingularHomotopyEquiv τ hτ X R
  let Ψ := (simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F
  -- `Ψ` is a left inverse of `e.hom` up to homotopy, hence homotopic to `e.inv`:
  -- `e.inv ∼ (Ψ ≫ e.hom) ≫ e.inv = Ψ ≫ (e.hom ≫ e.inv) ∼ Ψ`.
  let hΨ : Homotopy (Ψ ≫ e.hom) (𝟙 _) :=
    (Homotopy.ofEq (Category.assoc _ _ _)).trans
      (chainsPushforwardChainsToSingularHomotopy τ hτ R F hF)
  e.symm.copy <| (Homotopy.ofEq (Category.id_comp _).symm).trans <|
    (hΨ.symm.compRight e.inv).trans <| (Homotopy.ofEq (Category.assoc _ _ _)).trans <|
      (e.homotopyHomInvId.compLeft Ψ).trans (Homotopy.ofEq (Category.comp_id _))

/-- The underlying map of
`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv` is the inverse of
`CircleMFSet.simplicialChainsIso` followed by the map of chains of `F`. -/
@[simp]
theorem IsSaturated.chainsPushforwardHomotopyEquiv_hom
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    (hY.chainsPushforwardHomotopyEquiv τ hτ X R F hF).hom =
      (simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F :=
  (rfl)

/-- The inverse of `SymplecticGeometry.CircleMFSet.IsSaturated.chainsPushforwardHomotopyEquiv`
is `CircleMFSet.chainsToSingular τ hτ X R`. -/
@[simp]
theorem IsSaturated.chainsPushforwardHomotopyEquiv_inv
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    (hY.chainsPushforwardHomotopyEquiv τ hτ X R F hF).inv = chainsToSingular τ hτ X R :=
  (rfl)

include hY in
/-- **The pushforward from the simplicial circle MF-set into a saturated one is a
quasi-isomorphism.** For a saturated circle MF-set `Y` and
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `Y.space` as map of spaces,
the map of equivariant chains `chainsPushforward X R F`, from the chains of the simplicial circle
MF-set, which are the singular chains of `(X × Y.space)/S¹`
(`CircleMFSet.simplicialChainsIso`), to the chains of `Y`, induces isomorphisms on homology. This
is the core of the proof of [Pardon2016, Lemma 8.7.10], for the saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` of this library, which is not Pardon's; the
hypothesis on the map of spaces is the convention of the morphisms this library builds. -/
theorem IsSaturated.quasiIso_chainsPushforward
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    QuasiIso (chainsPushforward X R F) := by
  obtain ⟨τ, hτ⟩ := hY.hasCollaredCells.exists_triangulation_isOrdered
  have := (hY.chainsPushforwardHomotopyEquiv τ hτ X R F hF).quasiIso_hom
  rw [chainsPushforwardHomotopyEquiv_hom] at this
  exact (quasiIso_iff_comp_left _ _).mp this

end SymplecticGeometry.CircleMFSet

end
