/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Smoothness of the segment between two maps where one is only partly smooth

For maps `f g : X → W` and a scalar function `β : X → 𝕜`, the map
`x ↦ AffineMap.lineMap (f x) (g x) (β x)` equals `f` where `β = 0` and `g` where `β = 1`; its
derivative is studied in `SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap`. Mathlib's
`ContDiffOn.lineMap` makes it `C^n` where `f`, `g` and `β` all are. This file shows that it is
`C^n` on an open set where `f` and `β` are, even if `g` is only `C^n` on a smaller open set,
provided `β` vanishes near every point outside it.

## Main results

* `ContDiffOn.lineMap_of_eventuallyEq_zero`: the blend is `C^n` on an open `s` on which `f` and
  `β` are, if `g` is `C^n` on an open `t` and `β` vanishes near each point of `s` outside `t`.
-/

public section

open Filter Topology

variable {𝕜 X W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f g : X → W} {β : X → 𝕜}

/-- The blend `x ↦ lineMap (f x) (g x) (β x)` is `C^n` on an open set `s` on which `f` and `β`
are, if `g` is `C^n` on an open set `t` and `β` vanishes near each point of `s` outside `t`. -/
theorem ContDiffOn.lineMap_of_eventuallyEq_zero {n : WithTop ℕ∞} {s t : Set X} (hs : IsOpen s)
    (ht : IsOpen t) (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g t)
    (hβ : ContDiffOn 𝕜 n β s) (hβt : ∀ x ∈ s, x ∉ t → β =ᶠ[𝓝 x] 0) :
    ContDiffOn 𝕜 n (fun x ↦ AffineMap.lineMap (f x) (g x) (β x)) s := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hfx := hf.contDiffAt (hs.mem_nhds hx)
  by_cases hxt : x ∈ t
  · exact hfx.lineMap (hg.contDiffAt (ht.mem_nhds hxt)) (hβ.contDiffAt (hs.mem_nhds hx))
  · exact hfx.congr_of_eventuallyEq ((hβt x hx hxt).mono fun y hy ↦ by simp [hy])

end
