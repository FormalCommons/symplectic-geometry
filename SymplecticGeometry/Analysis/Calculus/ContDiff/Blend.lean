/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Congr
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap

/-!
# Blending two functions that agree on a set

For functions `H L` and a weight `w`, the blend `z ↦ AffineMap.lineMap (H z) (L z) (w z)` passes
from `H` to `L` as `w` goes from `0` to `1`. Where `H` and `L` agree the blend is `L`, whatever
`w` is. This file records what that gives near a point `q` of a set `s` when `H` and `L` agree
only on `s` near `q`, as happens when `H` is controlled only on a closed quadrant and `q` lies
on its boundary. Mathlib's `ContDiffAt.lineMap` gives the smoothness of the blend.

* `Filter.EventuallyEq.lineMap_eventuallyEq_right`: if `H =ᶠ[l] L`, the blend is `=ᶠ[l] L`.
* `Filter.EventuallyEq.fderiv_eq_of_nhdsWithin`: two functions differentiable at `q` that agree
  near `q` within a set `s` with unique derivatives at `q` have the same differential at `q`.
* `fderiv_lineMap_of_eventuallyEq_nhdsWithin`: if `H =ᶠ[𝓝[s] q] L` and `s` has unique
  derivatives at `q`, the blend has the differential of `L` at `q`.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Where `H` and `L` agree, a blend `z ↦ lineMap (H z) (L z) (w z)` of them is `L`. -/
theorem Filter.EventuallyEq.lineMap_eventuallyEq_right {α k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {l : Filter α} {H L : α → P}
    (h : H =ᶠ[l] L) (w : α → k) :
    (fun z ↦ AffineMap.lineMap (H z) (L z) (w z)) =ᶠ[l] L := by
  filter_upwards [h] with z hz
  rw [hz, AffineMap.lineMap_same_apply]

/-- Two functions that are differentiable at a point `q`, and agree near `q` within a set `s`
with unique derivatives at `q`, have the same differential at `q`. The point `q` need not lie in
`s`. -/
theorem Filter.EventuallyEq.fderiv_eq_of_nhdsWithin {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {q : E}
    {f g : E → F} (h : f =ᶠ[𝓝[s] q] g) (hs : UniqueDiffWithinAt 𝕜 s q)
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    fderiv 𝕜 f q = fderiv 𝕜 g q := by
  have : (𝓝[s] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs.mem_closure
  rw [← hf.fderivWithin hs, ← hg.fderivWithin hs, h.fderivWithin_eq <|
    tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.mono_left nhdsWithin_le_nhds)
      (hg.continuousAt.mono_left nhdsWithin_le_nhds) h]

/-- If `H` and `L` agree near `q` within a set `s` with unique derivatives at `q`, a blend
`z ↦ lineMap (H z) (L z) (w z)` of them by a weight `w` differentiable at `q` has the
differential of `L` at `q`. -/
theorem fderiv_lineMap_of_eventuallyEq_nhdsWithin {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {q : E}
    {H L : E → F} {w : E → 𝕜} (hH : DifferentiableAt 𝕜 H q) (hL : DifferentiableAt 𝕜 L q)
    (hw : DifferentiableAt 𝕜 w q) (h : H =ᶠ[𝓝[s] q] L) (hs : UniqueDiffWithinAt 𝕜 s q) :
    fderiv 𝕜 (fun z ↦ AffineMap.lineMap (H z) (L z) (w z)) q = fderiv 𝕜 L q :=
  (h.lineMap_eventuallyEq_right w).fderiv_eq_of_nhdsWithin hs
    (hH.hasFDerivAt.lineMap hL.hasFDerivAt hw.hasFDerivAt).differentiableAt hL

end
