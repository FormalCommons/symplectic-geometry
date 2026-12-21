/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.MorseComplexIso
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.SelfIndexing

/-!
# Integral Morse homology is singular homology

Let `f` be a Morse function on a compact boundaryless manifold `M` modelled on `𝓘(ℝ, E)`, let `X`
be a Morse–Smale pseudo-gradient adapted to `f`, and let `𝔬 : TauCeti.MorseOrientation f X` be
orientation data. This file shows that the homology in degree `n` of Tau Ceti's integral Morse
complex `h.signedMorseComplex 𝔬 hf ℤ` is isomorphic to the singular homology `Hₙ(M; ℤ)`.

The proof has three steps.

1. `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_apply_eq_manifoldMorseIndex_nonempty_iso`
   replaces `f` by a self-indexing Morse function `g`, with the same pseudo-gradient, whose
   integral Morse complex is isomorphic to that of `f`.
2. `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.sublevelChainComplexIsoSignedMorseComplex`
   identifies the integral Morse complex of `g` with the chain complex of the sublevels of `g` at
   the values `j + 1/2`.
3. `TauCeti.IsMorse.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex` computes the
   homology of that sublevel complex as the singular homology of `M`, as cellular homology is
   computed from the skeleta.

The first step is an existence statement, so the isomorphism is not canonical:
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseHomologyIsoSingular`
states that one exists, and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyIsoSingular` is one, chosen with
`Classical.choice`.

The file is Morse theory only, and is in the namespaces of Tau Ceti's Morse theory.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseHomologyIsoSingular`: the
  homology of the integral Morse complex in degree `n` is isomorphic to `Hₙ(M; ℤ)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyIsoSingular`: a choice of such
  an isomorphism.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §§4 and 7.
* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004].
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X)

/-- **Integral Morse homology is singular homology.** Let `f` be a Morse function on a compact
boundaryless manifold `M`, `X` a Morse–Smale pseudo-gradient adapted to `f` and `𝔬` orientation
data. In each degree `n`, the homology of the integral Morse complex of `𝔬` is isomorphic to the
singular homology `Hₙ(M; ℤ)`. -/
theorem nonempty_signedMorseHomologyIsoSingular (n : ℕ) :
    Nonempty ((h.signedMorseComplex 𝔬 hf ℤ).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  classical
  obtain ⟨g, hXg, hgX, hg, 𝔬', hself, ⟨e⟩, -⟩ :=
    h.exists_apply_eq_manifoldMorseIndex_nonempty_iso hf 𝔬 ℤ
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
      (e ≪≫ (hgX.sublevelChainComplexIsoSignedMorseComplex hg 𝔬' hself).symm) ≪≫
    hg.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex hself
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n⟩

/-- **Integral Morse homology is singular homology**, as an isomorphism: under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseHomologyIsoSingular`, an
isomorphism of the homology of the integral Morse complex of `𝔬` in degree `n` with
`Hₙ(M; ℤ)`, chosen with `Classical.choice`. It is not canonical: it goes through a self-indexing
Morse function with the same pseudo-gradient, which is only shown to exist. -/
def signedMorseHomologyIsoSingular (n : ℕ) :
    (h.signedMorseComplex 𝔬 hf ℤ).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) :=
  Classical.choice (h.nonempty_signedMorseHomologyIsoSingular hf 𝔬 n)

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti

end
