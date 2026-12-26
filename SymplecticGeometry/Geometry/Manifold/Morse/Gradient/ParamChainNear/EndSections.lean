/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds

/-!
# The gluing through several boxes: the affine slices at the ends as sections

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`. At the
ends of a broken trajectory, the chains of `SymplecticGeometry.BoxChainData.brokenEndChains` are
cut by two affine slices:
* at a start that is a maximum, by the slice `{y | (D.B 0).readStable y - y₀ ∈ H₀}` through the
  entrance point `e₀ = (D.B 0).read (y₀, 0)` of box `0`, where `H₀` is a complement of the line
  of the velocity of the stable coordinate along the orbit of `e₀`
  (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup`);
* at an end that is a minimum, by the slice `{y | ι ((D.B n).readUnstable y - z₀) ∈ H}` through
  the exit point `(D.B n).read (0, z₀)` of the last box, with `ι` the identification
  `unstableEquivKer` and `H` a complement of the line of the velocity of `ι (readUnstable - z₀)`
  along the orbit of that point
  (`SymplecticGeometry.BoxChainData.`
  `exists_homeomorph_brokenEndChains_eventually_exists_chainLevelPoints_eq`).

Each slice is the zero level of a real function `ℓ ∘ ψ`, for the affine coordinate `ψ` and a
continuous linear form `ℓ` with kernel the complement, which vanishes at the point, is `C¹` there
and has derivative `1` along the orbit of the point: for a single box chart, this is
`SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readStable_sub_section` and
`SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section`
(`Box/Orbit.lean`). This file states the first at the start of the chains of the ends. These
conclusions give, with `one_ne_zero`, the form of the hypotheses on the sections of the
interior boxes in
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`,
which `SymplecticGeometry.BoxChainData.IsGluingTower.exists_sections` gives for those boxes.

## Main results

* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup.`
  `exists_continuousLinearMap_readStable_sub_section`: at a start that is a maximum, the slice
  `(D.B 0).readStable - y₀ ∈ H₀` through the entrance point of box `0` is the zero level of a
  section there.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {bs be : Bool} {n : ℕ} {ρ ρ' : ℕ → ℝ} {x : ℕ → M} {y₀ : (D.B 0).stable} {xs : M}
  {H₀ : Submodule ℝ (D.B 0).stable} {ye : M}

/-- **The slice at a maximum start is the zero level of a section.** In the setting of the chains
of the ends (`BoxChainData.IsBrokenEndChainsSetup`), if the start is a maximum (`bs = false`),
there is a continuous linear form `ℓ₀` on the stable space of box `0` such that
`h = ℓ₀ ((D.B 0).readStable · - y₀)` vanishes exactly on the slice
`(D.B 0).readStable · - y₀ ∈ H₀`, vanishes at the entrance point `e₀ = (D.B 0).read (y₀, 0)`, is
`C¹` at `e₀`, and has derivative `1` at time `0` along the orbit of `e₀`. -/
theorem IsBrokenEndChainsSetup.exists_continuousLinearMap_readStable_sub_section
    (hD : D.IsBrokenEndChainsSetup Γ bs be n ρ ρ' x y₀ xs H₀ ye) (hbs : bs = false) :
    ∃ ℓ₀ : (D.B 0).stable →L[ℝ] ℝ,
      (∀ y, ℓ₀ ((D.B 0).readStable y - y₀) = 0 ↔ (D.B 0).readStable y - y₀ ∈ H₀) ∧
      ℓ₀ ((D.B 0).readStable ((D.B 0).read (y₀, 0)) - y₀) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
        ((D.B 0).read (y₀, 0)) ∧
      deriv (fun s ↦ ℓ₀ ((D.B 0).readStable
        (negGradientFlow g hf s ((D.B 0).read (y₀, 0))) - y₀)) 0 = 1 :=
  (D.B 0).exists_continuousLinearMap_readStable_sub_section (hD.maximum_start hbs).2.2.1
    (hD.slice_start hbs).1 (hD.slice_start hbs).2

end BoxChainData

end SymplecticGeometry

end
