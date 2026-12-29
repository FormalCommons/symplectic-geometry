/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Homotopy
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial

/-!
# The cylinder homotopy of the chain map to simplicial chains

Let `τ` be an ordered triangulation of an MF-set `Y`, and `h` a morphism from the cylinder MF-set
`SymplecticGeometry.MFSet.triangulationCylinder (τ.simplicialAssignment hτ)` to `Y` whose
restriction to the end `0` is the identity of `Y`. The cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` of the cylinder data
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData` of the families of continuous maps, followed
by the map of chains of `h`, is a homotopy from
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` followed by the map of chains of the
restriction of `h` to the end `1` to the identity of the chains of `Y`
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialHomotopy`). Such an `h` exists when
`Y` is saturated (`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_retraction`),
and the homotopy is one half of the homotopy equivalence
`SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`; the homotopy itself does not
ask for saturation. Its counterpart for circle MF-sets is
`SymplecticGeometry.CircleMFSet.chainsToSimplicialPLHomotopy`.

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialHomotopy`: the homotopy from
  `chainsToSimplicial` followed by the map of chains of `triangulationCylinderι₁ _ ≫ h` to the
  identity.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialHomotopy_hom`: its components are
  those of the cylinder homotopy, followed by the map of chains of `h`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v w

namespace MFSet.Triangulation

variable {Y : MFSet.{u}} {τ : Y.Triangulation} {hτ : τ.IsOrdered}
  (X : Type v) [TopologicalSpace X] (R : Type w) [CommRing R]

/-- **The cylinder homotopy of the chain map to simplicial chains.** For an ordered triangulation
`τ` of `Y` and a morphism `h : triangulationCylinder (τ.simplicialAssignment hτ) ⟶ Y` that
restricts to the identity of `Y` at the end `0`, the chain map `τ.chainsToSimplicial X R hτ`,
followed by the map of chains of the restriction `triangulationCylinderι₁ _ ≫ h` of `h` to the
end `1`, is homotopic to the identity. It is the cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` of the cylinder data
`cellMapFamilyCylinderData X (τ.simplicialAssignment hτ)`, followed by the map of chains of `h`.
It plays the part of the homotopy given by the cylinder in the proof of
[Pardon2016, Lemma 8.7.7]. -/
def chainsToSimplicialHomotopy {h : triangulationCylinder (τ.simplicialAssignment hτ) ⟶ Y}
    (hh : triangulationCylinderι₀ (τ.simplicialAssignment hτ) ≫ h = 𝟙 Y) :
    Homotopy
      (τ.chainsToSimplicial X R hτ ≫
        chainsPushforward X R (triangulationCylinderι₁ (τ.simplicialAssignment hτ) ≫ h))
      (𝟙 _) :=
  (Homotopy.ofEq (by
    rw [chainsPushforward_comp, chainsToSimplicial_def, cellMapFamilyCylinderData_ψ₁,
      Family.chainsPushforward_cellMapFamilyHomOver, Category.assoc])).trans <|
    (((cellMapFamilyCylinderData X (τ.simplicialAssignment hτ)).chainsCylinderHomotopy hτ
        R).compRight (chainsPushforward X R h)).trans <|
      Homotopy.ofEq (by
        rw [cellMapFamilyCylinderData_ψ₀, Family.chainsPushforward_cellMapFamilyHomOver,
          ← chainsPushforward_comp, hh, chainsPushforward_id])

/-- The components of the cylinder homotopy of the chain map to simplicial chains are those of
the cylinder homotopy of the cylinder data of the families of continuous maps, followed by the map
of chains of `h`. -/
theorem chainsToSimplicialHomotopy_hom
    {h : triangulationCylinder (τ.simplicialAssignment hτ) ⟶ Y}
    (hh : triangulationCylinderι₀ (τ.simplicialAssignment hτ) ≫ h = 𝟙 Y) (i j : ℕ) :
    (chainsToSimplicialHomotopy X R hh).hom i j =
      ((cellMapFamilyCylinderData X (τ.simplicialAssignment hτ)).chainsCylinderHomotopy hτ R).hom
          i j ≫
        (chainsPushforward X R h).f j := by
  rw [chainsToSimplicialHomotopy, Homotopy.trans_hom, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, Pi.zero_apply, zero_add, add_zero, Homotopy.compRight_hom]

end MFSet.Triangulation

end SymplecticGeometry

end
