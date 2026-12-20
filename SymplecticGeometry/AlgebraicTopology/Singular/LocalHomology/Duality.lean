/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.ExtensionByZero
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
* `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_of_boundaryless`: for a closed
  subset `X` of a Hausdorff `n`-manifold `M` without boundary (dimension `0` included) and
  `m + p = n`, the local homology `Hₘ(M, M ∖ X)` is the compact-cover Čech cohomology in degree
  `p` of the K-presheaf of `f_! i^* 𝔬` on `OnePoint X`, from the purity of the local chains along
  `X` (`isPure_localChainKPresheaf_relativeConeSupport`), and
  `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`
  the same with open-cover Čech cohomology. The statements above need charts on
  `EuclideanHalfSpace (n + 1)`, so dimension at least `1`.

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

/-! ### Manifolds without boundary -/

section Boundaryless

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [ChartedSpace E M]

/-- **Poincaré–Lefschetz duality for a closed subset of a manifold without boundary.** For a
closed subset `X` of a Hausdorff space `M` charted on a real normed space `E` of finite dimension
`n`, a topological `n`-manifold without boundary (dimension `0` included), a ring `k`, and
`m p : ℕ` with `m + p = n`, the local homology `Hₘ(M, M ∖ X; k)` is isomorphic to the
compact-cover Čech cohomology in degree `p` of the K-presheaf of the sheaf
`onePointOrientationSheaf E X k = f_! i^* 𝔬` on `OnePoint X`. Here
`𝔬 = orientationSheaf k M 𝓘(ℝ, E)` is the orientation sheaf of `M`, and `i : X → M` and
`f : X → OnePoint X` are the inclusions.

The local chains `K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on `OnePoint X` are pure
(`isPure_localChainKPresheaf_relativeConeSupport`), the cohomology in degree `p` of their global
sections is `Hₘ(M, M ∖ X)` (`TauCeti.localChainKPresheafHomologyIsoOf`), and their cohomology in
degree `0` is the K-presheaf of `f_! i^* 𝔬` (`localChainOnePointHomologyZeroIso`).

This is [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)] for a manifold without
boundary, where the relative cone with `N = ∅` is the chains `C_(n - •)(M, M ∖ X)` and `j` is the
identity, with Čech cohomology with compact supports taken on the one-point compactification
`OnePoint X`, with coefficients extended by zero, rather than as Pardon's colimit over the compact
subsets of `X`. -/
def localHomologyIsoCompactCoverCechCohomology_of_boundaryless (hn : Module.finrank ℝ E = n)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationSheaf E X k).presheaf.toKPresheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  eqToIso (congrArg (TauCeti.localHomology (ModuleCat.of k k) · m)
      relativeConeSupport_top.symm) ≪≫
    ((TauCeti.localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (X := TopCat.of (OnePoint X))
      (relativeConeSupport X) n m (i := p) (by omega)).app (op ⊤)).symm ≪≫
    (isPure_localChainKPresheaf_relativeConeSupport _ hX hn).homologyIsoCompactCoverCechCohomology
      p ≪≫
    (compactCoverCechCohomology _ _ p).mapIso (localChainOnePointHomologyZeroIso k hX hn)

lemma localHomologyIsoCompactCoverCechCohomology_of_boundaryless_def
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    localHomologyIsoCompactCoverCechCohomology_of_boundaryless k hn hX h =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      eqToIso (congrArg (TauCeti.localHomology (ModuleCat.of k k) · m)
          relativeConeSupport_top.symm) ≪≫
        ((TauCeti.localChainKPresheafHomologyIsoOf (ModuleCat.of k k)
          (X := TopCat.of (OnePoint X)) (relativeConeSupport X) n m (i := p)
            (by omega)).app (op ⊤)).symm ≪≫
        (isPure_localChainKPresheaf_relativeConeSupport _ hX
          hn).homologyIsoCompactCoverCechCohomology p ≪≫
        (compactCoverCechCohomology _ _ p).mapIso (localChainOnePointHomologyZeroIso k hX hn) :=
  (rfl)

/-- **Poincaré–Lefschetz duality for a closed subset of a manifold without boundary, with
open-cover Čech cohomology.** Under the hypotheses of
`localHomologyIsoCompactCoverCechCohomology_of_boundaryless`, for `m + p = n` the local homology
`Hₘ(M, M ∖ X; k)` is isomorphic to the Čech cohomology in degree `p`, for open covers, of the
sheaf `onePointOrientationSheaf E X k = f_! i^* 𝔬` on `OnePoint X`. -/
def localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (cechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationSheaf E X k).presheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  localHomologyIsoCompactCoverCechCohomology_of_boundaryless k hn hX h ≪≫
    (onePointOrientationSheaf E X k).presheaf.compactCoverCechCohomologyIso p

lemma localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology_def
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology k hn hX h =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      localHomologyIsoCompactCoverCechCohomology_of_boundaryless k hn hX h ≪≫
        (onePointOrientationSheaf E X k).presheaf.compactCoverCechCohomologyIso p :=
  (rfl)

end Boundaryless

end SymplecticGeometry

end
