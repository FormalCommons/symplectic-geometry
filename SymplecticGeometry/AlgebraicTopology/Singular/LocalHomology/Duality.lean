/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.ExtensionByZero
public import TauCeti.Topology.Sheaves.KSheaf.OpenCoverCech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Cech

/-!
# Poincaré–Lefschetz duality for closed subsets

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` closed, `N` a tame boundary
subset of `M` (`IsTameBoundarySubset`), `k` a ring and `𝔬 = orientationSheaf k M I` the
orientation sheaf of `M`. Write `W = M° ∪ int N` for the union of the interior of `M` and the
interior of `N` in the boundary, `j : W → M`, `i : X → M` and `f : X → OnePoint X` for the
inclusions. This file proves that the cohomology of the global sections of the relative cone
`relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)`, the cone
`[C_(n - •)(N, N ∖ X) → C_(n + 1 - •)(M, M ∖ X)]` with `C_(n - p)(N, N ∖ X) ⊕
C_(n + 1 - p)(M, M ∖ X)` in degree `p`, is the Čech cohomology with compact supports of `X`
with coefficients in `i^* j_! j^* 𝔬`, computed on the one-point compactification `OnePoint X`
with the coefficients extended by zero along `f`: the Čech cohomology of the sheaf
`relativeConeOrientationSheaf n X N I k = f_! i^* j_! j^* 𝔬`.

The cone is a pure homotopy K-sheaf on `OnePoint X` (`isPure_relativeConeKPresheaf`), so the
cohomology of its global sections is the compact-cover Čech cohomology of its cohomology in
degree `0` (Tau Ceti's `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`, Pardon's
Proposition A.5.4), and that K-sheaf is the K-presheaf of `f_! i^* j_! j^* 𝔬`
(`relativeConeHomologyZeroIso`). On the compact Hausdorff space `OnePoint X`, the compact-cover
Čech cohomology of the K-presheaf of a presheaf is its open-cover Čech cohomology (Tau Ceti's
`TopCat.Presheaf.compactCoverCechCohomologyIso`, Pardon's Lemma A.4.11).

Pardon defines Čech cohomology with compact supports as a colimit over the compact subsets of
`X` of Čech cohomology with supports in them, and passes to the one-point compactification by his
Lemma A.4.7, which neither the library nor Tau Ceti proves; the statements here take the
cohomology on `OnePoint X`.

## Main definitions

* `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology`: the cohomology in
  degree `p` of the global sections of the relative cone is the compact-cover Čech cohomology in
  degree `p` of the K-presheaf of `f_! i^* j_! j^* 𝔬` on `OnePoint X`.
* `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology`: the
  same with the open-cover Čech cohomology of `f_! i^* j_! j^* 𝔬` on `OnePoint X`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace TauCeti.Topology
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {X N : Set M}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **Poincaré–Lefschetz duality for a closed subset, relative to a tame boundary subset.** For a
closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset
`N`, a ring `k`, a model `I` on a space of dimension `n + 1` that gives `M` the interior of
`𝓡∂ (n + 1)`, and `p : ℕ`, the cohomology in degree `p` of the global sections of the relative
cone `relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)` on `OnePoint X`, the cone
`[C_(n - •)(N, N ∖ X) → C_(n + 1 - •)(M, M ∖ X)]`, is isomorphic to the compact-cover Čech
cohomology in degree `p` of the K-presheaf of the sheaf
`relativeConeOrientationSheaf n X N I k = f_! i^* j_! j^* 𝔬` on `OnePoint X`. Here
`𝔬 = orientationSheaf k M I`, `j` is the inclusion of the union `W` of the interior of `M` and
the interior of `N` in the boundary, `i : X → M` and `f : X → OnePoint X` are the inclusions.

This is [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)] with Čech cohomology with
compact supports taken on the one-point compactification `OnePoint X`, with coefficients
extended by zero, rather than as Pardon's colimit over the compact subsets of `X`.

Milestone: *Poincaré–Lefschetz duality for closed subsets* (`97HF4`, `7GXWP@1`), the general
statement, for the mapping cone with `N`. -/
def relativeConeHomologyIsoCompactCoverCechCohomology (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    ((relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)).obj (op ⊤)).homology p ≅
      (compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (relativeConeOrientationSheaf n X N I k).presheaf.toKPresheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isPure_relativeConeKPresheaf _ hX hN).homologyIsoCompactCoverCechCohomology p ≪≫
    (compactCoverCechCohomology _ _ p).mapIso (relativeConeHomologyZeroIso k hE hI hX hN)

lemma relativeConeHomologyIsoCompactCoverCechCohomology_def (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    relativeConeHomologyIsoCompactCoverCechCohomology k hE hI hX hN p =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      (isPure_relativeConeKPresheaf _ hX hN).homologyIsoCompactCoverCechCohomology p ≪≫
        (compactCoverCechCohomology _ _ p).mapIso (relativeConeHomologyZeroIso k hE hI hX hN) :=
  (rfl)

/-- **Poincaré–Lefschetz duality for a closed subset, with open-cover Čech cohomology.** Under
the hypotheses of `relativeConeHomologyIsoCompactCoverCechCohomology`, the cohomology in degree
`p` of the global sections of the relative cone `relativeConeKPresheaf (ModuleCat.of k k) X N
(n + 1)` on `OnePoint X` is isomorphic to the Čech cohomology in degree `p`, for open covers, of
the sheaf `relativeConeOrientationSheaf n X N I k = f_! i^* j_! j^* 𝔬` on `OnePoint X`. -/
def relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology
    (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    ((relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)).obj (op ⊤)).homology p ≅
      (cechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (relativeConeOrientationSheaf n X N I k).presheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  relativeConeHomologyIsoCompactCoverCechCohomology k hE hI hX hN p ≪≫
    (relativeConeOrientationSheaf n X N I k).presheaf.compactCoverCechCohomologyIso p

lemma relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology_def
    (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology k hE hI hX hN p =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      relativeConeHomologyIsoCompactCoverCechCohomology k hE hI hX hN p ≪≫
        (relativeConeOrientationSheaf n X N I k).presheaf.compactCoverCechCohomologyIso p :=
  (rfl)

end SymplecticGeometry

end
