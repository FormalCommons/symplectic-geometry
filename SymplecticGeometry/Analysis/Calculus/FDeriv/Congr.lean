/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Differentials of functions that agree within a set

Mathlib's `Filter.EventuallyEq.fderiv_eq` compares the differentials of two functions that agree
near a point. This file compares them when the functions agree only near the point within a set
with unique derivatives there, as happens on the boundary of a closed quadrant.

## Main results

* `Filter.EventuallyEq.fderiv_eq_of_nhdsWithin`: two functions differentiable at `q` that agree
  near `q` within a set `s` with unique derivatives at `q` have the same differential at `q`.
-/

public section

open Filter Topology

/-- Two functions that are differentiable at a point `q`, and agree near `q` within a set `s`
with unique derivatives at `q`, have the same differential at `q`. The point `q` need not lie in
`s`. -/
theorem Filter.EventuallyEq.fderiv_eq_of_nhdsWithin {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {q : E} {f g : E → F} (h : f =ᶠ[𝓝[s] q] g) (hs : UniqueDiffWithinAt 𝕜 s q)
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    fderiv 𝕜 f q = fderiv 𝕜 g q := by
  have : (𝓝[s] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs.mem_closure
  rw [← hf.fderivWithin hs, ← hg.fderivWithin hs, h.fderivWithin_eq <|
    tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.mono_left nhdsWithin_le_nhds)
      (hg.continuousAt.mono_left nhdsWithin_le_nhds) h]

end
