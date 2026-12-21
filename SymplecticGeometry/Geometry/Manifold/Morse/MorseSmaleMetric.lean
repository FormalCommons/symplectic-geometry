/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.MorseSmale
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric

/-!
# Morse–Smale metrics for a fixed Morse function

Every Morse function `f` on a compact boundaryless manifold has a smooth Riemannian metric `g`
for which its negative gradient flow is Morse–Smale, `SymplecticGeometry.IsMorseSmaleGradient g f`;
the function itself is not changed.

The proof goes through adapted pseudo-gradients and needs no new analysis:

1. `f` has an adapted pseudo-gradient `X₀` (`TauCeti.IsMorse.exists_isAdaptedPseudoGradient`);
2. `X₀` can be changed, away from the critical points, into a Morse–Smale adapted
   pseudo-gradient `X` for the same `f` (`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn`,
   which perturbs the field and not the function);
3. there is a smooth metric `g` with `-∇f = X`
   (`TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq`);
4. the flow of `X` is then the negative gradient flow of `f` for `g`
   (`TauCeti.IsAdaptedPseudoGradient.flow_eq_negGradientFlow`), so the transversality of `X`
   is that of `-∇f`.

## Main declarations

* `SymplecticGeometry.exists_isMorseSmaleGradient`: a Morse function on a compact boundaryless
  manifold has a smooth metric whose negative gradient flow is Morse–Smale.

## References

* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse
  cochain complexes*][Mescher2016], the remark after Definition 1.2.
* [J. Weber, *The Morse–Witten complex via dynamical systems*][Weber2006], the remarks after
  Theorem 3.3.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ}

/-- **Existence of a Morse–Smale metric for a fixed Morse function.** Let `f` be a Morse function
on a compact boundaryless manifold modelled on a finite-dimensional real normed space. Then there
is a smooth Riemannian metric `g` on `M` for which the negative gradient flow of `f` is
Morse–Smale: for all critical points `a` and `b` of `f`, the unstable set of `a` and the stable set
of `b` meet transversally.

Mescher states that the metrics with this property are generic, and Weber that one is found by
perturbing any given metric; this theorem gives one such metric, with no topology on the metrics
and no closeness to a given metric.

Milestone: *Existence of a Morse–Smale metric for a fixed Morse function* (`VSEHZ`,
`WRD00@1`). -/
theorem exists_isMorseSmaleGradient (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      IsMorseSmaleGradient g f := by
  obtain ⟨X₀, hX₀⟩ := hf.exists_isAdaptedPseudoGradient
  obtain ⟨X, hX, -, -, -, -, hMS⟩ := hX₀.exists_isMorseSmale_eqOn hf
  obtain ⟨g, hg⟩ := hX.exists_contMDiffRiemannianMetric_neg_mgradient_eq hf.contMDiff
  refine ⟨g, ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by simp)
  -- `X` is the negative gradient of `f` for `g`, so its adaptedness and its Morse–Smale property
  -- are those of `-∇f`.
  obtain rfl : (fun y ↦ -mgradient 𝓘(ℝ, E) f y) = X := funext hg
  rw [isMorseSmaleGradient_iff hf.contMDiff hf₂, ← hX.flow_eq_negGradientFlow hf₂]
  exact fun _ _ _ _ _ hy ↦ hMS.span_mtangentConeAt_sup_eq_top hy

end SymplecticGeometry

end
