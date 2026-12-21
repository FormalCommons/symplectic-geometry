/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Euclidean Morse charts under a change of metric

Tau Ceti calls a metric Euclidean in a Morse chart (`TauCeti.MorseChart.IsEuclidean`) when, on the
source of the chart, it is the dot product of the chart's coordinates. This property only sees the
metric on the source of the chart, so it passes to a second metric that agrees with the first on
an open set, once the chart is restricted to that set.

## Main declarations

* `TauCeti.MorseChart.IsEuclidean.restr_of_inner_eq`: a Morse chart in which a metric is
  Euclidean, restricted to an open set on which a second metric agrees with the first, is
  Euclidean for the second metric.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Section 2.2.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

/-- **Euclidean Morse charts under a change of metric.** Let `φ` be a Morse chart of `f` at `x`
in which the metric `g₀` is Euclidean, and let `s` be an open set containing `x` on which the
metric `g` has the same inner products as `g₀`. Then `g` is Euclidean in the restriction of `φ`
to `s`. -/
theorem IsEuclidean.restr_of_inner_eq
    (g₀ g : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    {φ : MorseChart E f x} (hφ : letI := g₀; φ.IsEuclidean) {s : Set M} (hs : IsOpen s)
    (hx : x ∈ s)
    (hg : ∀ y ∈ s, ∀ v w : TangentSpace 𝓘(ℝ, E) y, g.g.inner y v w = g₀.g.inner y v w) :
    letI := g; (φ.restr hs hx).IsEuclidean := by
  let := g
  refine (φ.restr hs hx).isEuclidean_iff.2 fun y hy v w ↦ ?_
  rw [restr_source] at hy
  rw [restr_toChart, OpenPartialHomeomorph.restr_apply, restr_coord,
    RiemannianMetric.inner_riemannianBundle, hg y hy.2 v w]
  let := g₀
  rw [← RiemannianMetric.inner_riemannianBundle]
  exact hφ.inner_eq hy.1 v w

end TauCeti.MorseChart

end
