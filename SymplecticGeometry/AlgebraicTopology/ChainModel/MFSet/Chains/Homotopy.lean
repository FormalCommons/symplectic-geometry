/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Homotopy
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Relative
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Simplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FromSimplicial
import TauCeti.Algebra.Homology.Homotopy

/-!
# Chain homotopies between pushforwards from the simplicial MF-set

For a saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y` from the standard simplicial
MF-set `SymplecticGeometry.MFSet.simplicial`, there is a morphism `h` to `Y` from the cylinder
MF-set `triangulationCylinder`, for the assignment by dimension `simplicialAssignment`, of the
standard triangulation `SymplecticGeometry.MFSet.simplicialTriangulation`, with ends `f` and `g`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`).

The families of continuous maps from the cells have cylinder data for the standard triangulation
(`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`), and their cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` goes from the chain map
`chainsToSimplicial` of the standard triangulation followed by the pushforward along the end `1`
to the pushforward along the end `0`. That chain map is the identity
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`), so this is
a homotopy between the pushforwards along the two ends: the prism homotopy of the simplices
(`SymplecticGeometry.MFSet.simplicialCylinderHomotopy`). Composing it with the pushforward along
`h` shows that the pushforwards along `f` and `g` are
chain homotopic (`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`). This
is the step of the proof of [Pardon2016, Lemma 8.7.7] that shows that the pushforward from the
simplicial chains does not depend, up to homotopy, on the morphism.

The prism homotopy is natural in the space
(`SymplecticGeometry.MFSet.chainsMap_f_comp_simplicialCylinderHomotopy_hom`), and so is the
pushforward along `h`. So on a pair of spaces `P`, the homotopy on `P.fst` sends the image of
the chains on `P.snd` into the image of the chains on `P.snd`, and descends to the relative
chains by Tau Ceti's `Homotopy.descCokernel`: the pushforwards of relative chains along `f`
and `g` are chain homotopic
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_relChainsPushforward`). This
follows Tau Ceti's `SSetPair.Homotopy.chainComplexMap`, which descends a homotopy to relative
simplicial chains in the same way.

## Main definitions

* `SymplecticGeometry.MFSet.simplicialCylinderHomotopy`: the prism homotopy between the
  pushforwards along the two ends of the cylinder MF-set of the standard triangulation.

## Main results

* `SymplecticGeometry.MFSet.chainsMap_f_comp_simplicialCylinderHomotopy_hom`: the prism homotopy
  is natural in the space.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`: the pushforwards
  of chains along two morphisms from `simplicial` into a saturated MF-set are chain homotopic.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_relChainsPushforward`: the same for
  the pushforwards of relative chains on a pair.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u v w

variable {X : Type v} [TopologicalSpace X] {R : Type w} [CommRing R] {Y : MFSet.{u}}

variable (X R) in
/-- The **prism homotopy** on the chains over `R` of the standard simplicial MF-set on `X`: the
homotopy between the pushforwards along the two ends `triangulationCylinderι₀` and
`triangulationCylinderι₁` of the cylinder MF-set of the standard triangulation
`SymplecticGeometry.MFSet.simplicialTriangulation`, given by the cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` of the cylinder data
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData` of that triangulation, whose chain map
`chainsToSimplicial` is the identity. -/
def simplicialCylinderHomotopy :
    Homotopy
      (chainsPushforward X R
        (triangulationCylinderι₀
            (simplicialTriangulation.{u}.simplicialAssignment isOrdered_simplicialTriangulation)))
      (chainsPushforward X R
        (triangulationCylinderι₁
            (simplicialTriangulation.{u}.simplicialAssignment
              isOrdered_simplicialTriangulation))) :=
  (Homotopy.ofEq (by
    rw [cellMapFamilyCylinderData_ψ₀, Family.chainsPushforward_cellMapFamilyHomOver])).trans <|
    ((cellMapFamilyCylinderData X (simplicialTriangulation.{u}.simplicialAssignment
        isOrdered_simplicialTriangulation)).chainsCylinderHomotopy
          isOrdered_simplicialTriangulation R).symm.trans <|
      Homotopy.ofEq (by
        rw [cellMapFamilyCylinderData_ψ₁, Family.chainsPushforward_cellMapFamilyHomOver,
          ← Triangulation.chainsToSimplicial_def,
          Triangulation.chainsToSimplicial_simplicialTriangulation, Category.id_comp])

variable (X R) in
/-- The components of the prism homotopy are those of the cylinder homotopy of the cylinder data
of the families of continuous maps for the standard triangulation, with the opposite sign. -/
theorem simplicialCylinderHomotopy_hom (i j : ℕ) :
    (simplicialCylinderHomotopy X R).hom i j =
      -((cellMapFamilyCylinderData X (simplicialTriangulation.{u}.simplicialAssignment
        isOrdered_simplicialTriangulation)).chainsCylinderHomotopy
          isOrdered_simplicialTriangulation R).hom i j := by
  rw [simplicialCylinderHomotopy, Homotopy.trans_hom, Homotopy.trans_hom, Homotopy.symm_hom,
    Homotopy.ofEq_hom, Homotopy.ofEq_hom]
  simp only [Pi.zero_apply, zero_add, add_zero]

variable (R) in
/-- **Naturality of the prism homotopy in the space**: for a continuous map `φ : X → X'`, the
components of the prism homotopies on `X` and on `X'` commute with the maps of chains induced by
`φ`. The morphisms of families induced by `φ` carry the cylinder data of the families of
continuous maps on `X` to those on `X'`
(`SymplecticGeometry.MFSet.cellMapFamilyMap_app_cylinderLift`), so this is the naturality of the
cylinder homotopy of cylinder data,
`SymplecticGeometry.MFSet.Family.CylinderData.chainsMap_f_comp_chainsCylinderHomotopy_hom`. -/
@[reassoc]
theorem chainsMap_f_comp_simplicialCylinderHomotopy_hom {X' : Type v} [TopologicalSpace X']
    (φ : C(X, X')) (i j : ℕ) :
    (chainsMap R φ).f i ≫ (simplicialCylinderHomotopy.{u} X' R).hom i j =
      (simplicialCylinderHomotopy X R).hom i j ≫ (chainsMap R φ).f j := by
  rw [simplicialCylinderHomotopy_hom, simplicialCylinderHomotopy_hom, Preadditive.comp_neg,
    Preadditive.neg_comp, chainsMap_def, chainsMap_def,
    Family.CylinderData.chainsMap_f_comp_chainsCylinderHomotopy_hom _ _ R _
      (simplicial.{u}.cellMapFamilyMap φ) ((triangulationCylinder _).cellMapFamilyMap φ)
      fun k x => by
        rw [cellMapFamilyCylinderData_app, cellMapFamilyCylinderData_app,
          cellMapFamilyMap_app_cylinderLift]]

variable (X R) in
/-- **Pushforwards from the simplicial MF-set into a saturated MF-set are homotopic.** For a
saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y`, the maps of chains over a
commutative ring `R` that they induce, from the chains of `simplicial` on `X` to those of `Y`,
are chain homotopic. This is the homotopy in the proof of [Pardon2016, Lemma 8.7.7], for the
saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_homotopy_chainsPushforward (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) :
    Nonempty (Homotopy (chainsPushforward X R f) (chainsPushforward X R g)) := by
  obtain ⟨h, rfl, rfl⟩ := hY.exists_triangulationCylinder_simplicialTriangulation_hom f g
  rw [chainsPushforward_comp, chainsPushforward_comp]
  exact ⟨(simplicialCylinderHomotopy X R).compRight (chainsPushforward X R h)⟩

variable (R) in
/-- **Relative pushforwards from the simplicial MF-set into a saturated MF-set are homotopic.**
For a saturated MF-set `Y`, two morphisms `f g : simplicial ⟶ Y` and a pair of spaces `P`, the
maps of relative chains over a commutative ring `R` that they induce, from the relative chains of
`simplicial` on `P` to those of `Y`, are chain homotopic. The homotopy is the one of
`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward` on `P.fst`, which
descends to the relative chains by Tau Ceti's `Homotopy.descCokernel`, since the prism homotopy
is natural in the space. -/
theorem IsSaturated.nonempty_homotopy_relChainsPushforward (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) (P : TopPair.{v}) :
    Nonempty (Homotopy (relChainsPushforward P R f) (relChainsPushforward P R g)) := by
  obtain ⟨h, rfl, rfl⟩ := hY.exists_triangulationCylinder_simplicialTriangulation_hom f g
  refine ⟨Homotopy.descCokernel ((simplicialCylinderHomotopy P.fst R).compRight
      (chainsPushforward P.fst R h)) (simplicial.chainsPairMap P R) (simplicial.relChainsπ P R)
      (Y.relChainsπ P R) (simplicial.chainsPairMap_f_relChainsπ_f P R)
      (simplicial.isColimitRelChainsCokernelCoforkX P R) (fun i j => ?_) ?_ ?_⟩
  · -- The prism homotopy and the pushforward along `h` are natural in the space, so the composite
    -- starts with the map of chains induced by the inclusion of the pair, which vanishes in the
    -- relative chains.
    rw [Homotopy.compRight_hom, chainsPairMap, Category.assoc,
      chainsMap_f_comp_simplicialCylinderHomotopy_hom_assoc, ← HomologicalComplex.comp_f_assoc,
      chainsMap_comp_chainsPushforward, HomologicalComplex.comp_f_assoc,
      chainsPairMap_f_relChainsπ_f, Limits.comp_zero, Limits.comp_zero]
  · rw [relChainsπ_relChainsPushforward, chainsPushforward_comp, Category.assoc]
  · rw [relChainsπ_relChainsPushforward, chainsPushforward_comp, Category.assoc]

end MFSet

end SymplecticGeometry

end
