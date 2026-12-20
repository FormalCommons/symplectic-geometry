/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Duality
public import TauCeti.Topology.Dimension.Covering
import SymplecticGeometry.Topology.CoveringDimension.Circle
import SymplecticGeometry.Topology.CoveringDimension.OnePoint
import SymplecticGeometry.Topology.Sheaves.Cech.CoveringDimension

/-!
# Local homology along a closed subset of small covering dimension

Let `M` be a Hausdorff space charted on a real normed space `E` of finite dimension `n`, a
topological `n`-manifold without boundary, `k` a ring and `X ⊆ M` closed. Duality
(`localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`) identifies the
local homology `Hₘ(M, M ∖ X; k)` with the Čech cohomology in degree `n - m` of a sheaf on the
one-point compactification `OnePoint X`, and Čech cohomology of a sheaf vanishes above the
covering dimension (`TauCeti.HasCoveringDimensionLE.isZero_cechCohomology_obj`). So local
homology along `X` vanishes in the degrees `m` with `m + d < n` when `OnePoint X` has covering
dimension at most `d`. For a compact `X`, `OnePoint X` has the covering dimension of `X`.

A subset homeomorphic to the circle has covering dimension at most `1`, and local homology along
any closed subset vanishes above `n` (`isZero_localHomology_of_isClosed_of_lt`), so local
homology along such a subset is concentrated in the degrees `n - 1` and `n`. This is the step of
the proof of [Pardon2016, Lemma 8.1.4] that concerns the local homology of a manifold at an
orbit of a circle action.

## Main results

* `SymplecticGeometry.isZero_localHomology_of_hasCoveringDimensionLE_onePoint`: if `OnePoint X`
  has covering dimension at most `d`, then `Hₘ(M, M ∖ X; k)` vanishes for `m + d < n`.
* `SymplecticGeometry.isZero_localHomology_of_isCompact_of_hasCoveringDimensionLE`: the same for a
  compact `X` of covering dimension at most `d`.
* `SymplecticGeometry.isZero_localHomology_of_homeomorph_circle`: for a subset `X` homeomorphic to
  the circle, `Hₘ(M, M ∖ X; k)` vanishes unless `m + 1 = n` or `m = n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 and the proof of Lemma 8.1.4.
-/

public section

open CategoryTheory Limits TauCeti

universe w

namespace SymplecticGeometry

variable {n : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {X : Set M}
  (k : Type w) [Ring k]

/-- **Local homology along a closed subset of covering dimension at most `d` vanishes in degrees
below `n - d`.** For a closed subset `X` of a Hausdorff space `M` charted on a real normed space of
finite dimension `n`, such that `OnePoint X` has covering dimension at most `d`, a ring `k` and
`m + d < n`, the local homology `Hₘ(M, M ∖ X; k)` vanishes: it is the Čech cohomology in degree
`n - m > d` of `onePointOrientationSheaf E X k` on `OnePoint X`. -/
theorem isZero_localHomology_of_hasCoveringDimensionLE_onePoint (hn : Module.finrank ℝ E = n)
    (hX : IsClosed X) {d : ℕ} (hd : HasCoveringDimensionLE (OnePoint X) d) {m : ℕ}
    (hm : m + d < n) : IsZero (TauCeti.localHomology (ModuleCat.of k k) X m) :=
  (HasCoveringDimensionLE.isZero_cechCohomology_obj (X := TopCat.of (OnePoint X)) hd
    (onePointOrientationSheaf E X k) (n := n - m) (by omega)).of_iso
      (localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology k hn hX (m := m)
        (p := n - m) (by omega))

/-- **Local homology along a compact subset of covering dimension at most `d` vanishes in degrees
below `n - d`.** For a compact subset `X` of covering dimension at most `d` of a Hausdorff space `M`
charted on a real normed space of finite dimension `n`, a ring `k` and `m + d < n`, the local
homology `Hₘ(M, M ∖ X; k)` vanishes. -/
theorem isZero_localHomology_of_isCompact_of_hasCoveringDimensionLE
    (hn : Module.finrank ℝ E = n) (hX : IsCompact X) {d : ℕ} (hd : HasCoveringDimensionLE X d)
    {m : ℕ} (hm : m + d < n) : IsZero (TauCeti.localHomology (ModuleCat.of k k) X m) :=
  have := isCompact_iff_compactSpace.1 hX
  isZero_localHomology_of_hasCoveringDimensionLE_onePoint k hn hX.isClosed
    (OnePoint.hasCoveringDimensionLE_iff.2 hd) hm

/-- **Local homology along a circle.** For a subset `X` homeomorphic to the circle of a Hausdorff
space `M` charted on a real normed space of finite dimension `n`, a topological `n`-manifold
without boundary, and a ring `k`, the local homology `Hₘ(M, M ∖ X; k)` vanishes unless
`m + 1 = n` or `m = n`. -/
theorem isZero_localHomology_of_homeomorph_circle (hn : Module.finrank ℝ E = n) (e : X ≃ₜ Circle)
    {m : ℕ} (hm₁ : m + 1 ≠ n) (hm : m ≠ n) :
    IsZero (TauCeti.localHomology (ModuleCat.of k k) X m) := by
  have hX : IsCompact X := isCompact_iff_compactSpace.2 e.symm.compactSpace
  rcases lt_or_gt_of_ne hm with h | h
  · exact isZero_localHomology_of_isCompact_of_hasCoveringDimensionLE k hn hX (d := 1)
      e.hasCoveringDimensionLE_one_of_circle (by omega)
  · exact isZero_localHomology_of_isClosed_of_lt _ hn hX.isClosed h

end SymplecticGeometry

end
