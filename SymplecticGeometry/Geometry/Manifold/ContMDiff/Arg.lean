/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Smooth periodic functions of the argument, with values in a manifold

A `2π`-periodic map `g : ℝ → M` that is smooth gives a map `z ↦ g (arg z)` on `ℂ` that is smooth
away from the origin, although `arg` jumps across the negative real axis: near such a point,
`g (arg z) = g (arg (-z) + π)`, and `arg (-z)` is smooth there.

The proof is that of Tau Ceti's `ContDiff.contDiffAt_comp_arg`, which treats maps to a normed
space, for maps to a manifold.

## Main results

* `ContMDiff.contMDiffAt_comp_arg`: a smooth `2π`-periodic map of the argument is smooth away
  from the origin.
-/

public section

open Complex Function
open scoped Manifold ContDiff Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth `2π`-periodic map `g` from `ℝ` to a manifold gives a map `w ↦ g (arg w)` that is
smooth at every nonzero complex number. -/
theorem ContMDiff.contMDiffAt_comp_arg {n : WithTop ℕ∞} {g : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ) I n g) (hper : Periodic g (2 * π)) {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) I n (fun w ↦ g (arg w)) z := by
  rcases mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact hg.contMDiffAt.comp z (contDiffAt_arg h).contMDiffAt
  · have h' : ContDiffAt ℝ n (fun w : ℂ ↦ arg (-w) + π) z :=
      ((contDiffAt_arg h).comp z contDiff_neg.contDiffAt).add contDiffAt_const
    refine (hg.contMDiffAt.comp z h'.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact hper.apply_arg_eq_apply_arg_neg_add_pi hw

end
