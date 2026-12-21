/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.MorseComplexIso
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import SymplecticGeometry.Algebra.Homology.UniversalCoefficient
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.SelfIndexing

/-!
# Integral Morse (co)homology is singular (co)homology

Let `f` be a Morse function on a compact boundaryless manifold `M` modelled on `𝓘(ℝ, E)`, let `X`
be a Morse–Smale pseudo-gradient adapted to `f`, and let `𝔬 : TauCeti.MorseOrientation f X` be
orientation data. This file shows that the homology in degree `n` of Tau Ceti's integral Morse
complex `h.signedMorseComplex 𝔬 hf ℤ` is isomorphic to the singular homology `Hₙ(M; ℤ)`, and
that the cohomology in degree `n` of the integral Morse cochain complex
`h.signedMorseCochainComplex 𝔬 hf ℤ` is isomorphic to the singular cohomology `Hⁿ(M; ℤ)`.

The proof for homology has three steps.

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

Cohomology rests on homology. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIso` identifies the
integral Morse cochain complex with `Hom(CM(f), ℤ)`, the dual of the integral Morse complex, and
the singular cochain complex is by definition the dual of the singular chain complex. Both chain
complexes have free terms over `ℤ`, so by the universal coefficient theorem the cohomology of each
dual is determined by the homology of the complex, up to an isomorphism that is not natural
(`ChainComplex.linearYonedaObjHomologyLinearEquivOfHomologyIso`). With the homology isomorphisms
above this gives
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseCohomologyIsoSingular`, and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyIsoSingular` is such an
isomorphism, chosen with `Classical.choice`. This route does not identify the Morse coboundary
with the connecting maps of the sublevel triples in cohomology.

The file is Morse theory only, and is in the namespaces of Tau Ceti's Morse theory.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseHomologyIsoSingular`: the
  homology of the integral Morse complex in degree `n` is isomorphic to `Hₙ(M; ℤ)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyIsoSingular`: a choice of such
  an isomorphism.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseCohomologyIsoSingular`: the
  cohomology of the integral Morse cochain complex in degree `n` is isomorphic to `Hⁿ(M; ℤ)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyIsoSingular`: a choice of
  such an isomorphism.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §§4 and 7.
* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004].
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1, Theorem 3.2.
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

/-- **Integral Morse cohomology is singular cohomology.** Let `f` be a Morse function on a compact
boundaryless manifold `M`, `X` a Morse–Smale pseudo-gradient adapted to `f` and `𝔬` orientation
data. In each degree `n`, the cohomology of the integral Morse cochain complex of `𝔬` is isomorphic
to the singular cohomology `Hⁿ(M; ℤ)`. -/
theorem nonempty_signedMorseCohomologyIsoSingular (n : ℕ) :
    Nonempty ((h.signedMorseCochainComplex 𝔬 hf ℤ).homology n ≅
      (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) n) := by
  classical
  -- The cycles of both chain complexes are projective and split off, as their terms are free
  -- over `ℤ`; for the singular complex, instance search needs the complex named.
  let S := (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))
  have (j : ℕ) : Projective (S.cycles j) :=
    HomologicalComplex.projective_cycles_of_hasProjectiveDimensionLE_one _ _
  have (j : ℕ) : Projective ((h.signedMorseComplex 𝔬 hf ℤ).X j) := by
    rw [signedMorseComplex_X]
    infer_instance
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
      (h.signedMorseCochainComplexIso 𝔬 hf ℤ) ≪≫
    (ChainComplex.linearYonedaObjHomologyLinearEquivOfHomologyIso.{u} ℤ (X' := S) _
      (fun j ↦ h.signedMorseHomologyIsoSingular hf 𝔬 j) n).toModuleIso⟩

/-- **Integral Morse cohomology is singular cohomology**, as an isomorphism: under the hypotheses
of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_signedMorseCohomologyIsoSingular`, an
isomorphism of the cohomology of the integral Morse cochain complex of `𝔬` in degree `n` with
`Hⁿ(M; ℤ)`, chosen with `Classical.choice`. It is not canonical: it goes through the homology
isomorphisms `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyIsoSingular` and
splittings of the universal coefficient sequences. -/
def signedMorseCohomologyIsoSingular (n : ℕ) :
    (h.signedMorseCochainComplex 𝔬 hf ℤ).homology n ≅
      (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) n :=
  Classical.choice (h.nonempty_signedMorseCohomologyIsoSingular hf 𝔬 n)

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti

end
