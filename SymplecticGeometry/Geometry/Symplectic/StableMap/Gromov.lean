/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology

/-!
# The compactness hypothesis on the moduli space of stable maps

For a family `Jfam` of almost complex structures on `M` over a topological space `P`, Gromov
compactness says that the moduli space `SymplecticGeometry.StableMap.moduli Jfam g n β` of stable
maps of genus `g` with `n` marks in the class `β`, with the Gromov topology, is compact, and the
uniqueness of Gromov limits says that it is Hausdorff ([Pardon2016], Definition 9.1.3, where both
are quoted from the literature). The library does not prove these facts; this file states them
as the `Prop`-valued structure `SymplecticGeometry.StableMap.CompactnessHypothesis`, which the
theorems on the implicit atlas of stable maps take as a hypothesis.

From such a hypothesis `hc`, the moduli space is a compact space and a Hausdorff space
(`hc.compactSpace`, `hc.t2Space`). When `P` and `M` are Hausdorff, so is the thickened space of
every finite set of thickening data
(`SymplecticGeometry.StableMap.CompactnessHypothesis.t2Space_thickened`): the thickened space of
no data is homeomorphic to the moduli space
(`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph`), and the others are Hausdorff by the
choice of their topology, whether or not the hypothesis holds
(`SymplecticGeometry.StableMap.t2Space_thickened`). These are the forms in which Tau Ceti's
implicit atlases (`TauCeti.ImplicitAtlas`) ask for compactness of the base and for Hausdorff
thickenings, as in the proof of [Pardon2016], Theorem 9.2.10.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3 and Theorem 9.2.10.
-/

public section

open scoped Manifold ContDiff
open TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} [TopologicalSpace P]

variable (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ) (β : secondHomology M) in
/-- **The compactness hypothesis**: the moduli space of stable maps of genus `g` with `n` marks in
the class `β`, for the family `Jfam` of almost complex structures over `P`, with the Gromov
topology, is compact and Hausdorff. These are Gromov's compactness theorem and the uniqueness of
Gromov limits, which [Pardon2016], Definition 9.1.3, quotes from the literature and the library
does not prove. -/
structure CompactnessHypothesis : Prop where
  /-- The moduli space of stable maps is compact. -/
  compactSpace : CompactSpace (moduli Jfam g n β)
  /-- The moduli space of stable maps is Hausdorff. -/
  t2Space : T2Space (moduli Jfam g n β)

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}

/-- The compactness hypothesis holds exactly when the moduli space is compact and Hausdorff. -/
theorem compactnessHypothesis_iff :
    CompactnessHypothesis Jfam g n β ↔
      CompactSpace (moduli Jfam g n β) ∧ T2Space (moduli Jfam g n β) :=
  ⟨fun hc ↦ ⟨hc.compactSpace, hc.t2Space⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace CompactnessHypothesis

/-- Under the compactness hypothesis, the thickened space of every finite set of thickening data
is Hausdorff, when the space of parameters and the manifold are. -/
theorem t2Space_thickened [T2Space P] [T2Space M] (hc : CompactnessHypothesis Jfam g n β)
    (A : Finset (Datum I M g n)) : T2Space (thickened Jfam g n β A) := by
  rcases eq_or_ne A ∅ with rfl | hA
  · have := hc.t2Space
    exact (thickenedEmptyHomeomorph Jfam g n β).isEmbedding.t2Space
  · exact StableMap.t2Space_thickened hA

end CompactnessHypothesis

end StableMap

end SymplecticGeometry

end
