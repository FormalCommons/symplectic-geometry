/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The holomorphic Morse lemma

Let `f : M → ℂ` be holomorphic near a point `p` of a complex manifold `M` modelled on a
finite-dimensional complex normed space `E`. The underlying real manifold of `M` is modelled on
`𝓘(ℝ, E)`, with the same charts, and the critical points of the real part `Re ∘ f` are those of
`f` (`MDifferentiableAt.mfderiv_re_eq_zero_iff`). This file shows that at a critical point `p` of
`f`, the real part has a nondegenerate critical point in Tau Ceti's sense exactly when the
complex Hessian of `f` read in the preferred chart at `p` is injective. This is the library's
`ContDiffAt.isNondegenerateCriticalPoint_re_iff` read in that chart.

## Main results

* `TauCeti.isManifoldNondegenerateCriticalPoint_re_iff`: at a critical point `p` of a function `f`
  holomorphic near `p`, the real part of `f` has a nondegenerate critical point exactly when the
  complex Hessian of `f ∘ (extChartAt 𝓘(ℂ, E) p).symm` at `extChartAt 𝓘(ℂ, E) p p` is injective.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {f : M → ℂ} {p : M}

/-- **Nondegenerate critical points of the real part of a holomorphic function.** Let `f` be
holomorphic near a critical point `p` of a complex manifold modelled on a finite-dimensional
complex normed space `E`. Then the real part `x ↦ Re (f x)` has a nondegenerate critical point
at `p`, for the underlying real manifold, if and only if the complex Hessian of `f` read in the
preferred chart at `p`, as a map `E →L[ℂ] E →L[ℂ] ℂ`, is injective. -/
theorem isManifoldNondegenerateCriticalPoint_re_iff
    (hf : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f y)
    (hcrit : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f p = 0) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (f x).re) p ↔
      Function.Injective
        (fderiv ℂ (fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm)) (extChartAt 𝓘(ℂ, E) p p)) := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) 2 f p :=
    (contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 hf
  have hg : ContDiffAt ℂ 2 (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) :=
    contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 hc
  have hcrit' : fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) = 0 := by
    rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact mvfderiv_eq_zero_iff.2 hcrit
  rw [isManifoldNondegenerateCriticalPoint_iff, extChartAt_modelWithCornersSelf_eq,
    ← extChartAt_modelWithCornersSelf_eq (𝕜 := ℂ)]
  exact hg.isNondegenerateCriticalPoint_re_iff hcrit'

end TauCeti

end
