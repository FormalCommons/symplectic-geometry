/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit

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
and has derivative `1` along the orbit of the point. The coordinate `ψ` has the hypotheses of
`SymplecticGeometry.exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one` by
`SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv` and
`SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`.
These conclusions give, with `one_ne_zero`, the form of the hypotheses on the sections of the
interior boxes in
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`,
which `SymplecticGeometry.BoxChainData.IsGluingTower.exists_sections` gives for those boxes.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readStable_sub_section`: the
  slice `readStable - y₀ ∈ H₀` through `B.read (y₀, 0)` is the zero level of a section there.
* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section`:
  the slice `ι (readUnstable - z₀) ∈ H` through `B.read (0, z₀)` is the zero level of a section
  there.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup.`
  `exists_continuousLinearMap_readStable_sub_section`: the first of
  these at the start of the chains of the ends, when it is a maximum.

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

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The slice of stable vectors through an entrance point is the zero level of a section.**
Let `y₀` be a stable vector with `B.addL (y₀, 0)` in the target of `B.q`, `e = B.read (y₀, 0)`,
and `d ≠ 0` the velocity at time `0` of the stable coordinate along the orbit of `e` under the
negative gradient flow `φ`, and let `H₀` be a complement of the line `ℝ ∙ d`. Then there is a
continuous linear form `ℓ` on the stable space such that `h = ℓ (B.readStable · - y₀)` vanishes
exactly on the slice `B.readStable · - y₀ ∈ H₀`, vanishes at `e`, is `C¹` at `e`, and has
derivative `1` at time `0` along the orbit of `e`. -/
theorem exists_continuousLinearMap_readStable_sub_section {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀) :
    ∃ ℓ : B.stable →L[ℝ] ℝ, (∀ y, ℓ (B.readStable y - y₀) = 0 ↔ B.readStable y - y₀ ∈ H₀) ∧
      ℓ (B.readStable (B.read (y₀, 0)) - y₀) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (B.readStable y - y₀)) (B.read (y₀, 0)) ∧
      deriv (fun s ↦ ℓ (B.readStable (negGradientFlow g hf s (B.read (y₀, 0))) - y₀)) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, -, hw, hK⟩ := B.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv hy₀t hd hH₀
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ :=
    exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one g hf hπ hw hK
  exact ⟨ℓ, hℓH, by rw [B.readStable_read hy₀t, sub_self, map_zero], hℓ, hℓv⟩

/-- **The slice of unstable vectors through an exit point is the zero level of a section.** Let
every point `w` of the closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` have
`B.P w = 0`, and let `z₀ ≠ 0` be an unstable vector with `B.addL (0, z₀)` in the target of `B.q`,
whose image under `ι = B.unstableEquivKer` has norm less than `ρ`, such that `x₀ = B.read (0, z₀)`
lies in the unstable set of `c`. Let `H` be a complement of the line spanned by the velocity at
time `0` of `ι (B.readUnstable · - z₀)` along the orbit of `x₀` under the negative gradient flow
`φ`. Then there is a continuous linear form `ℓ` on the kernel of `B.P` such that
`h = ℓ (ι (B.readUnstable · - z₀))` vanishes exactly on the slice `ι (B.readUnstable · - z₀) ∈ H`,
vanishes at `x₀`, is `C¹` at `x₀`, and has derivative `1` at time `0` along the orbit of `x₀`. -/
theorem exists_continuousLinearMap_readUnstable_sub_section {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {z₀ : B.unstable} (hz : B.addL (0, z₀) ∈ B.q.target)
    (hzρ : ‖(B.unstableEquivKer z₀ : E)‖ < ρ) (hz₀ : z₀ ≠ 0)
    (hzU : B.read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) c)
    {H : Submodule ℝ (LinearMap.ker (B.P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ B.unstableEquivKer
      (B.readUnstable (negGradientFlow g hf t (B.read (0, z₀))) - z₀)) 0) H) :
    ∃ ℓ : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] ℝ,
      (∀ y, ℓ (B.unstableEquivKer (B.readUnstable y - z₀)) = 0 ↔
        B.unstableEquivKer (B.readUnstable y - z₀) ∈ H) ∧
      ℓ (B.unstableEquivKer (B.readUnstable (B.read (0, z₀)) - z₀)) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (B.unstableEquivKer (B.readUnstable y - z₀)))
        (B.read (0, z₀)) ∧
      deriv (fun s ↦ ℓ (B.unstableEquivKer
        (B.readUnstable (negGradientFlow g hf s (B.read (0, z₀))) - z₀))) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, -, hw, hK⟩ :=
    B.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv hU hz hzρ hz₀ hzU hH
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ :=
    exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one g hf hπ hw hK
  exact ⟨ℓ, hℓH, by rw [B.readUnstable_read hz, sub_self, map_zero, map_zero], hℓ, hℓv⟩

end NegGradientBoxChart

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
