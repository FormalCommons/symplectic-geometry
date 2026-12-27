/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Simplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FromSimplicial

/-!
# Chain homotopies between pushforwards from the simplicial MF-set

For a saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y` from the standard simplicial
MF-set `SymplecticGeometry.MFSet.simplicial`, there is a morphism `h` to `Y` from the cylinder
MF-set `triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation` of the
standard triangulation `SymplecticGeometry.MFSet.simplicialTriangulation`, with ends `f` and `g`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`).

The cylinder homotopy `SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy` of the
standard triangulation goes from its chain map `chainsToSimplicial` followed by the pushforward
along the end `1` to the pushforward along the end `0`. That chain map is the identity
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`), so this is
a homotopy between the pushforwards along the two ends: the prism homotopy of the simplices.
Composing it with the pushforward along `h` shows that the pushforwards along `f` and `g` are
chain homotopic (`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`). This
is the step of the proof of [Pardon2016, Lemma 8.7.7] that shows that the pushforward from the
simplicial chains does not depend, up to homotopy, on the morphism.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`: the pushforwards
  of chains along two morphisms from `simplicial` into a saturated MF-set are chain homotopic.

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
/-- **Pushforwards from the simplicial MF-set into a saturated MF-set are homotopic.** For a
saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y`, the maps of chains over a
commutative ring `R` that they induce, from the chains of `simplicial` on `X` to those of `Y`,
are chain homotopic. This is the homotopy in the proof of [Pardon2016, Lemma 8.7.7], for the
saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_homotopy_chainsPushforward (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) :
    Nonempty (Homotopy (chainsPushforward X R f) (chainsPushforward X R g)) := by
  obtain ⟨h, rfl, rfl⟩ := hY.exists_triangulationCylinder_simplicialTriangulation_hom f g
  have H := simplicialTriangulation.chainsCylinderHomotopy X R isOrdered_simplicialTriangulation
  rw [Triangulation.chainsToSimplicial_simplicialTriangulation, Category.id_comp] at H
  rw [chainsPushforward_comp, chainsPushforward_comp]
  exact ⟨(H.compRight (chainsPushforward X R h)).symm⟩

end MFSet

end SymplecticGeometry

end
