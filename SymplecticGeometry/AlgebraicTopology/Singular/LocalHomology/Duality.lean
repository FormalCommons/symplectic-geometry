/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.ExtensionByZero
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.Cech.ExtensionByZero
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

For `N = ∅` the cone is the chains `C_(n + 1 - •)(M, M ∖ X)`, whose cohomology in degree `p` is
the local homology `H_(n + 1 - p)(M, M ∖ X)` (`relativeConeKPresheafEmptyHomologyIso`), and `W`
is the interior of `M`. When `M` is also charted on the half-space of `E` where a nonzero
functional is nonnegative (that functional is the `f` of the statements for `N = ∅`, and `ι`
there is the inclusion `X → OnePoint X`), the sheaf `j_! j^* 𝔬` is the orientation sheaf
`𝔬_(M rel ∂)` of `M` relative to its boundary (`relativeConeOrientationSheafEmptyIso`). So
`Hₘ(M, M ∖ X)` is the Čech cohomology in degree `n + 1 - m` of `ι_! i^* 𝔬_(M rel ∂)` on
`OnePoint X`, and that cohomology vanishes in the degrees above `n + 1`, where the chains do.

Pardon defines Čech cohomology with compact supports as a colimit over the compact subsets of
`X` of Čech cohomology with supports in them (Tau Ceti's
`TauCeti.Topology.compactSupportCechCohomology`). On `OnePoint X`, a compact Hausdorff space,
this is Čech cohomology, and the Čech cohomology of `f_! G` on `OnePoint X` is that colimit for
`G` on `X` (`OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso`, from Pardon's Lemmas A.4.7
and A.4.8 as Tau Ceti proves them). So each statement on `OnePoint X` has a corollary in Pardon's
form, with the Čech cohomology with compact supports of `i^* j_! j^* 𝔬` (or `i^* 𝔬_(M rel ∂)`,
or `i^* 𝔬`) on `X` itself.

## Main definitions

* `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology`: the cohomology in
  degree `p` of the global sections of the relative cone is the compact-cover Čech cohomology in
  degree `p` of the K-presheaf of `f_! i^* j_! j^* 𝔬` on `OnePoint X`.
* `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology`: the
  same with the open-cover Čech cohomology of `f_! i^* j_! j^* 𝔬` on `OnePoint X`.
* `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology`: for `N = ∅` and `m + p = n + 1`,
  the local homology `Hₘ(M, M ∖ X)` is the compact-cover Čech cohomology in degree `p` of the
  K-presheaf of `ι_! i^* 𝔬_(M rel ∂)` on `OnePoint X`, and
  `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_cechCohomology` the same with
  open-cover Čech cohomology.
* `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_of_boundaryless`: for a closed
  subset `X` of a Hausdorff `n`-manifold `M` without boundary (dimension `0` included) and
  `m + p = n`, the local homology `Hₘ(M, M ∖ X)` is the compact-cover Čech cohomology in degree
  `p` of the K-presheaf of `f_! i^* 𝔬` on `OnePoint X`, from Tau Ceti's
  `TauCeti.localHomologyIsoCompactCoverCechCohomology`, and
  `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`
  the same with open-cover Čech cohomology. The statements above need charts on
  `EuclideanHalfSpace (n + 1)`, so dimension at least `1`.
* `SymplecticGeometry.relativeConeHomologyIsoCompactSupportCechCohomology`,
  `SymplecticGeometry.localHomologyIsoCompactSupportCechCohomology` and
  `SymplecticGeometry.localHomologyIsoCompactSupportCechCohomology_of_boundaryless`: the same
  three statements with Pardon's Čech cohomology with compact supports on `X` of
  `i^* j_! j^* 𝔬`, `i^* 𝔬_(M rel ∂)` and `i^* 𝔬`.

## Main results

* `SymplecticGeometry.isZero_compactCoverCechCohomology_onePointOrientationRelBoundarySheaf` and
  `SymplecticGeometry.isZero_cechCohomology_onePointOrientationRelBoundarySheaf`: the Čech
  cohomology of `ι_! i^* 𝔬_(M rel ∂)` on `OnePoint X` vanishes in degrees above `n + 1`.
* `SymplecticGeometry.isZero_localHomology_of_isClosed_of_add_one_lt`: the local homology
  `Hₘ(M, M ∖ X)` vanishes for `m > n + 1`.
* `SymplecticGeometry.isZero_localHomology_of_isClosed_of_lt`: for a closed subset `X` of a
  Hausdorff `n`-manifold `M` without boundary, the local homology `Hₘ(M, M ∖ X)` vanishes for
  `m > n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.Topology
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
`relativeConeHomologyIsoCompactSupportCechCohomology` states it with that colimit.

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

/-- **Poincaré–Lefschetz duality for a closed subset, relative to a tame boundary subset, with
Čech cohomology with compact supports of `X`.** Under the hypotheses of
`relativeConeHomologyIsoCompactCoverCechCohomology`, the cohomology in degree `p` of the global
sections of the relative cone `relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)` on
`OnePoint X` is isomorphic to the Čech cohomology with compact supports in degree `p` of the sheaf
`i^* j_! j^* 𝔬` on `X` (with `j_! j^* 𝔬 = interiorUnionOrientationSheaf n N I k`), the colimit
over the compact subsets of `X` of Čech cohomology with supports in them.

This is [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. -/
def relativeConeHomologyIsoCompactSupportCechCohomology (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    ((relativeConeKPresheaf (ModuleCat.of k k) X N (n + 1)).obj (op ⊤)).homology p ≅
      (compactSupportCechCohomology (TopCat.of X) (ModuleCat.{w} k) p).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          (interiorUnionOrientationSheaf n N I k)).presheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology k hE hI hX hN p ≪≫
    (cechCohomology _ _ p).mapIso
      ((sheafToPresheaf _ _).mapIso (eqToIso (relativeConeOrientationSheaf_def n X N I k))) ≪≫
    OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _

lemma relativeConeHomologyIsoCompactSupportCechCohomology_def (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (p : ℕ) :
    relativeConeHomologyIsoCompactSupportCechCohomology k hE hI hX hN p =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      relativeConeHomologyIsoCompactCoverCechCohomology_cechCohomology k hE hI hX hN p ≪≫
        (cechCohomology _ _ p).mapIso
          ((sheafToPresheaf _ _).mapIso (eqToIso (relativeConeOrientationSheaf_def n X N I k))) ≪≫
        OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _ :=
  (rfl)

/-! ### The case `N = ∅` -/

section Empty

attribute [local instance] chartedSpaceHalfSpace in
/-- **Local homology along a closed subset vanishes above the dimension.** For a closed subset
`X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, coefficients in a module `S` and
`m > n + 1`, the local homology `Hₘ(M, M ∖ X; S)` vanishes. It is the cohomology in the negative
degree `n + 1 - m` of the global sections of the local chains along `X` on `OnePoint X`
(`localChainKPresheafOnePointPreimageHomologyIso`), which are pure
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`, in the charts
`chartedSpaceHalfSpace`) and so exact in negative degrees (Tau Ceti's
`TopCat.KPresheaf.IsPure.exactAt_of_neg`, Pardon's Lemma A.5.3). With
`localHomologyIsoCompactCoverCechCohomology`, this is the case `N = ∅` of the duality in the
negative Čech degrees. -/
theorem isZero_localHomology_of_isClosed_of_add_one_lt {Λ : Type w} [Ring Λ]
    (S : ModuleCat.{w} Λ) (hX : IsClosed X) {m : ℕ} (hm : n + 1 < m) :
    IsZero (TauCeti.localHomology S X m) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  ((TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace S hX
      (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (by simp)).exactAt_of_neg ⊤
    (i := ((n + 1 : ℕ) : ℤ) - m) (by omega)).isZero_homology.of_iso
      (localChainKPresheafOnePointPreimageHomologyIso S _ m rfl).symm

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]

/-- For `N = ∅`, under the hypotheses of `localHomologyIsoCompactCoverCechCohomology` and for
`p : ℕ`, the cohomology in degree `p` of the global sections of the relative cone
`relativeConeKPresheaf (ModuleCat.of k k) X ∅ (n + 1)` on `OnePoint X` is isomorphic to the
compact-cover Čech cohomology in degree `p` of the K-presheaf of
`onePointOrientationRelBoundarySheaf X k hf = ι_! i^* 𝔬_(M rel ∂)`: it is
`relativeConeHomologyIsoCompactCoverCechCohomology` followed by
`relativeConeOrientationSheafEmptyIso`. -/
def relativeConeEmptyHomologyIsoCompactCoverCechCohomology (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) (p : ℕ) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    ((relativeConeKPresheaf (ModuleCat.of k k) X ∅ (n + 1)).obj (op ⊤)).homology p ≅
      (compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationRelBoundarySheaf X k hf).presheaf.toKPresheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  relativeConeHomologyIsoCompactCoverCechCohomology k hE hI hX (isTameBoundarySubset_empty n M)
      p ≪≫
    (compactCoverCechCohomology _ _ p).mapIso (TopCat.Presheaf.toKPresheafFunctor.mapIso
      ((sheafToPresheaf _ _).mapIso (relativeConeOrientationSheafEmptyIso X k hf hI)))

lemma relativeConeEmptyHomologyIsoCompactCoverCechCohomology_def (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) (p : ℕ) :
    relativeConeEmptyHomologyIsoCompactCoverCechCohomology k hf hE hI hX p =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      relativeConeHomologyIsoCompactCoverCechCohomology k hE hI hX
          (isTameBoundarySubset_empty n M) p ≪≫
        (compactCoverCechCohomology _ _ p).mapIso (TopCat.Presheaf.toKPresheafFunctor.mapIso
          ((sheafToPresheaf _ _).mapIso (relativeConeOrientationSheafEmptyIso X k hf hI))) :=
  (rfl)

/-- **Poincaré–Lefschetz duality for a closed subset.** For a closed subset `X` of a Hausdorff
`(n + 1)`-manifold with boundary `M`, also charted on a half-space `{x | 0 ≤ f x}` of a space `E`
of dimension `n + 1` with `f ≠ 0` and the same interior, a ring `k`, and `m p : ℕ` with
`m + p = n + 1`, the local homology `Hₘ(M, M ∖ X; k)` is isomorphic to the compact-cover Čech
cohomology in degree `p` of the K-presheaf of the sheaf
`onePointOrientationRelBoundarySheaf X k hf = ι_! i^* 𝔬_(M rel ∂)` on `OnePoint X`. Here
`𝔬_(M rel ∂) = orientationRelBoundarySheaf k M hf` is the orientation sheaf of `M` relative to
its boundary, `i : X → M` and `ι : X → OnePoint X` are the inclusions. In the degrees `p > n + 1`
that no `m` reaches, the right side vanishes
(`isZero_compactCoverCechCohomology_onePointOrientationRelBoundarySheaf`), and in the degrees
`m > n + 1` that no `p` reaches, the left side does
(`isZero_localHomology_of_isClosed_of_add_one_lt`).

This is the case `N = ∅` of `relativeConeHomologyIsoCompactCoverCechCohomology`, the first
statement of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)], with Čech cohomology
with compact supports taken on the one-point compactification `OnePoint X`, with coefficients
extended by zero, rather than as Pardon's colimit over the compact subsets of `X`.
`localHomologyIsoCompactSupportCechCohomology` states it with that colimit.

Milestone: *Poincaré–Lefschetz duality for closed subsets* (`97HF4`, `7GXWP@1`), the case
`N = ∅`. -/
def localHomologyIsoCompactCoverCechCohomology (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ}
    (h : m + p = n + 1) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationRelBoundarySheaf X k hf).presheaf.toKPresheaf :=
  (relativeConeKPresheafEmptyHomologyIso (ModuleCat.of k k) (X := X) (n + 1) m
      (by omega)).symm ≪≫
    relativeConeEmptyHomologyIsoCompactCoverCechCohomology k hf hE hI hX p

lemma localHomologyIsoCompactCoverCechCohomology_def (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ}
    (h : m + p = n + 1) :
    localHomologyIsoCompactCoverCechCohomology k hf hE hI hX h =
      (relativeConeKPresheafEmptyHomologyIso (ModuleCat.of k k) (X := X) (n + 1) m
          (by omega)).symm ≪≫
        relativeConeEmptyHomologyIsoCompactCoverCechCohomology k hf hE hI hX p :=
  (rfl)

/-- **The dual of local homology vanishes above the dimension.** Under the hypotheses of
`localHomologyIsoCompactCoverCechCohomology`, the compact-cover Čech cohomology in degree
`p > n + 1` of the K-presheaf of `onePointOrientationRelBoundarySheaf X k hf` on `OnePoint X`
vanishes: it is the cohomology in degree `p` of the global sections of the relative cone with
`N = ∅`, the chains `C_(n + 1 - •)(M, M ∖ X)`, which vanish there. -/
theorem isZero_compactCoverCechCohomology_onePointOrientationRelBoundarySheaf (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {p : ℕ}
    (hp : n + 1 < p) :
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    have := hX.weaklyLocallyCompactSpace
    IsZero ((compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
      (onePointOrientationRelBoundarySheaf X k hf).presheaf.toKPresheaf) :=
  (exactAt_relativeConeKPresheaf_empty_obj_top (ModuleCat.of k k) (X := X) (n + 1)
    (by omega)).isZero_homology.of_iso
      (relativeConeEmptyHomologyIsoCompactCoverCechCohomology k hf hE hI hX p).symm

/-- **Poincaré–Lefschetz duality for a closed subset, with open-cover Čech cohomology.** Under
the hypotheses of `localHomologyIsoCompactCoverCechCohomology`, for `m + p = n + 1` the local
homology `Hₘ(M, M ∖ X; k)` is isomorphic to the Čech cohomology in degree `p`, for open covers,
of the sheaf `onePointOrientationRelBoundarySheaf X k hf = ι_! i^* 𝔬_(M rel ∂)` on
`OnePoint X`. -/
def localHomologyIsoCompactCoverCechCohomology_cechCohomology (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n + 1) :
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (cechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationRelBoundarySheaf X k hf).presheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  localHomologyIsoCompactCoverCechCohomology k hf hE hI hX h ≪≫
    (onePointOrientationRelBoundarySheaf X k hf).presheaf.compactCoverCechCohomologyIso p

lemma localHomologyIsoCompactCoverCechCohomology_cechCohomology_def (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n + 1) :
    localHomologyIsoCompactCoverCechCohomology_cechCohomology k hf hE hI hX h =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      localHomologyIsoCompactCoverCechCohomology k hf hE hI hX h ≪≫
        (onePointOrientationRelBoundarySheaf X k hf).presheaf.compactCoverCechCohomologyIso p :=
  (rfl)

/-- **Poincaré–Lefschetz duality for a closed subset, with Čech cohomology with compact supports
of `X`.** Under the hypotheses of `localHomologyIsoCompactCoverCechCohomology`, for
`m + p = n + 1` the local homology `Hₘ(M, M ∖ X; k)` is isomorphic to the Čech cohomology with
compact supports in degree `p` of the sheaf `i^* 𝔬_(M rel ∂)` on `X`, the colimit over the compact
subsets of `X` of Čech cohomology with supports in them. Here
`𝔬_(M rel ∂) = orientationRelBoundarySheaf k M hf` is the orientation sheaf of `M` relative to its
boundary and `i : X → M` is the inclusion.

This is the case `N = ∅` of `relativeConeHomologyIsoCompactSupportCechCohomology`, the first
statement of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. -/
def localHomologyIsoCompactSupportCechCohomology (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n + 1) :
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (compactSupportCechCohomology (TopCat.of X) (ModuleCat.{w} k) p).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          (orientationRelBoundarySheaf k M hf)).presheaf :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  localHomologyIsoCompactCoverCechCohomology_cechCohomology k hf hE hI hX h ≪≫
    (cechCohomology _ _ p).mapIso
      ((sheafToPresheaf _ _).mapIso (eqToIso (onePointOrientationRelBoundarySheaf_def X k hf))) ≪≫
    OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _

lemma localHomologyIsoCompactSupportCechCohomology_def (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n + 1) :
    localHomologyIsoCompactSupportCechCohomology k hf hE hI hX h =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      have := hX.weaklyLocallyCompactSpace
      localHomologyIsoCompactCoverCechCohomology_cechCohomology k hf hE hI hX h ≪≫
        (cechCohomology _ _ p).mapIso ((sheafToPresheaf _ _).mapIso
          (eqToIso (onePointOrientationRelBoundarySheaf_def X k hf))) ≪≫
        OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _ :=
  (rfl)

/-- Under the hypotheses of `localHomologyIsoCompactCoverCechCohomology`, the Čech cohomology in
degree `p > n + 1`, for open covers, of `onePointOrientationRelBoundarySheaf X k hf` on
`OnePoint X` vanishes. -/
theorem isZero_cechCohomology_onePointOrientationRelBoundarySheaf (hf : f ≠ 0)
    (hE : Module.finrank ℝ E = n + 1)
    (hI : (f.halfSpaceModelWithCorners hf).interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (hX : IsClosed X) {p : ℕ} (hp : n + 1 < p) :
    IsZero ((cechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
      (onePointOrientationRelBoundarySheaf X k hf).presheaf) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  (isZero_compactCoverCechCohomology_onePointOrientationRelBoundarySheaf k hf hE hI hX hp).of_iso
    ((onePointOrientationRelBoundarySheaf X k hf).presheaf.compactCoverCechCohomologyIso p).symm

end Empty

/-! ### Manifolds without boundary -/

section Boundaryless

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [ChartedSpace E M]

/-- **Local homology along a closed subset of a manifold without boundary vanishes above the
dimension.** For a closed subset `X` of a Hausdorff space `M` charted on a real normed space `E`
of finite dimension `n`, coefficients in a module `S` and `m > n`, the local homology
`Hₘ(M, M ∖ X; S)` vanishes. It is the cohomology in the negative degree `n - m` of the global
sections of the local chains along `X` on `OnePoint X`
(`localChainKPresheafOnePointPreimageHomologyIso`), which are pure
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage`) and so exact in negative degrees
(`TopCat.KPresheaf.IsPure.exactAt_of_neg`). This is the analogue without boundary of
`isZero_localHomology_of_isClosed_of_add_one_lt`, with the same proof. -/
theorem isZero_localHomology_of_isClosed_of_lt {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m : ℕ} (hm : n < m) :
    IsZero (TauCeti.localHomology S X m) :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  ((TauCeti.isPure_localChainKPresheaf_onePointPreimage S hX hn).exactAt_of_neg ⊤
    (i := n - m) (by omega)).isZero_homology.of_iso
      (localChainKPresheafOnePointPreimageHomologyIso S n m rfl).symm

/-- **Poincaré–Lefschetz duality for a closed subset of a manifold without boundary.** For a
closed subset `X` of a Hausdorff space `M` charted on a real normed space `E` of finite dimension
`n`, a topological `n`-manifold without boundary (dimension `0` included), a ring `k`, and
`m p : ℕ` with `m + p = n`, the local homology `Hₘ(M, M ∖ X; k)` is isomorphic to the
compact-cover Čech cohomology in degree `p` of the K-presheaf of the sheaf
`onePointOrientationSheaf E X k = f_! i^* 𝔬` on `OnePoint X`. Here
`𝔬 = orientationSheaf k M 𝓘(ℝ, E)` is the orientation sheaf of `M`, and `i : X → M` and
`f : X → OnePoint X` are the inclusions.

Tau Ceti's `TauCeti.localHomologyIsoCompactCoverCechCohomology` identifies `Hₘ(M, M ∖ X)` with
the compact-cover Čech cohomology in degree `p` of the cohomology in degree `0` of the local
chains `K ↦ C_(n - •)(M, M ∖ (K ∩ X))` on `OnePoint X`, given the vanishing of the local homology
of `M` at points outside degree `n` (`TauCeti.isZero_singularHomology_complSingleton_of_ne`) and
along compact sets above degree `n` (`TauCeti.isZero_localHomology_of_isCompact`). That
cohomology in degree `0` is the K-presheaf of `f_! i^* 𝔬` (`localChainOnePointHomologyZeroIso`).

This is [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)] for a manifold without
boundary, where the relative cone with `N = ∅` is the chains `C_(n - •)(M, M ∖ X)` and `j` is the
identity, with Čech cohomology with compact supports taken on the one-point compactification
`OnePoint X`, with coefficients extended by zero, rather than as Pardon's colimit over the compact
subsets of `X`. `localHomologyIsoCompactSupportCechCohomology_of_boundaryless` states it with
that colimit. -/
def localHomologyIsoCompactCoverCechCohomology_of_boundaryless (hn : Module.finrank ℝ E = n)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    have := ChartedSpace.locallyCompactSpace E M
    have := hX.weaklyLocallyCompactSpace
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (compactCoverCechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{w} k) p).obj
        (onePointOrientationSheaf E X k).presheaf.toKPresheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  TauCeti.localHomologyIsoCompactCoverCechCohomology _ hX (m := n)
      (fun x _ _ hk ↦ TauCeti.isZero_singularHomology_complSingleton_of_ne _ (chartAt E x)
        (mem_chart_source E x) hn hk)
      (fun _ hK _ hk ↦ TauCeti.isZero_localHomology_of_isCompact _ hn hK hk) h ≪≫
    (compactCoverCechCohomology _ _ p).mapIso (localChainOnePointHomologyZeroIso k hX hn)

lemma localHomologyIsoCompactCoverCechCohomology_of_boundaryless_def
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    localHomologyIsoCompactCoverCechCohomology_of_boundaryless k hn hX h =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      TauCeti.localHomologyIsoCompactCoverCechCohomology _ hX (m := n)
          (fun x _ _ hk ↦ TauCeti.isZero_singularHomology_complSingleton_of_ne _ (chartAt E x)
            (mem_chart_source E x) hn hk)
          (fun _ hK _ hk ↦ TauCeti.isZero_localHomology_of_isCompact _ hn hK hk) h ≪≫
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

/-- **Poincaré–Lefschetz duality for a closed subset of a manifold without boundary, with Čech
cohomology with compact supports of `X`.** Under the hypotheses of
`localHomologyIsoCompactCoverCechCohomology_of_boundaryless`, for `m + p = n` the local homology
`Hₘ(M, M ∖ X; k)` is isomorphic to the Čech cohomology with compact supports in degree `p` of the
sheaf `i^* 𝔬` on `X`, the colimit over the compact subsets of `X` of Čech cohomology with
supports in them. Here `𝔬 = orientationSheaf k M 𝓘(ℝ, E)` is the orientation sheaf of `M` and
`i : X → M` is the inclusion.

This is [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)] for a manifold without
boundary, where the relative cone with `N = ∅` is the chains `C_(n - •)(M, M ∖ X)` and `j` is the
identity. -/
def localHomologyIsoCompactSupportCechCohomology_of_boundaryless (hn : Module.finrank ℝ E = n)
    (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    TauCeti.localHomology (ModuleCat.of k k) X m ≅
      (compactSupportCechCohomology (TopCat.of X) (ModuleCat.{w} k) p).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
          (orientationSheaf k M 𝓘(ℝ, E))).presheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  have := hX.weaklyLocallyCompactSpace
  localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology k hn hX h ≪≫
    (cechCohomology _ _ p).mapIso
      ((sheafToPresheaf _ _).mapIso (eqToIso (onePointOrientationSheaf_def E X k))) ≪≫
    OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _

lemma localHomologyIsoCompactSupportCechCohomology_of_boundaryless_def
    (hn : Module.finrank ℝ E = n) (hX : IsClosed X) {m p : ℕ} (h : m + p = n) :
    localHomologyIsoCompactSupportCechCohomology_of_boundaryless k hn hX h =
      have := ChartedSpace.locallyCompactSpace E M
      have := hX.weaklyLocallyCompactSpace
      localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology k hn hX h ≪≫
        (cechCohomology _ _ p).mapIso
          ((sheafToPresheaf _ _).mapIso (eqToIso (onePointOrientationSheaf_def E X k))) ≪≫
        OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso X p _ :=
  (rfl)

end Boundaryless

end SymplecticGeometry

end
