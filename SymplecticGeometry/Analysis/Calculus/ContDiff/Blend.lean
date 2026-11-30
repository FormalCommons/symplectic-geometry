/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Blending two functions that agree on a set

For functions `H L` and a weight `w` on `E` with values in a ring, the blend
`z ↦ (1 - w z) * H z + w z * L z` passes from `H` to `L` as `w` goes from `0` to `1`. Where `H`
and `L` agree the blend is `L`, whatever `w` is. This file records what that gives near a point
`q` of a set `s` when `H` and `L` agree only on `s` near `q`, as happens when `H` is controlled
only on a closed quadrant and `q` lies on its boundary.

* `Filter.EventuallyEq.one_sub_mul_add_mul`: if `H =ᶠ[l] L`, the blend is `=ᶠ[l] L`.
* `Filter.EventuallyEq.fderiv_eq_of_nhdsWithin`: two functions differentiable at `q` that agree
  near `q` within a set `s` with unique derivatives at `q` have the same differential at `q`.
* `fderiv_one_sub_mul_add_mul_of_eventuallyEq_nhdsWithin`: if `H =ᶠ[𝓝[s] q] L` and `s` has
  unique derivatives at `q`, the blend has the differential of `L` at `q`.
* `ContDiffAt.one_sub_comp_mul_add_comp_mul`: the blend by a cutoff `w = χ ∘ L` of `L` is
  `Cⁿ` at `q` when `H`, `L` and `χ` are, at `q` and `L q`.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Where `H` and `L` agree, a blend `(1 - w) * H + w * L` of them is `L`. -/
theorem Filter.EventuallyEq.one_sub_mul_add_mul {α R : Type*} [Ring R] {l : Filter α}
    {H L : α → R} (h : H =ᶠ[l] L) (w : α → R) :
    (fun z ↦ (1 - w z) * H z + w z * L z) =ᶠ[l] L := by
  filter_upwards [h] with z hz
  rw [hz, ← add_mul, sub_add_cancel, one_mul]

/-- Two functions that are differentiable at a point `q`, and agree near `q` within a set `s`
with unique derivatives at `q`, have the same differential at `q`. The point `q` need not lie in
`s`. -/
theorem Filter.EventuallyEq.fderiv_eq_of_nhdsWithin {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {q : E}
    {f g : E → F} (h : f =ᶠ[𝓝[s] q] g) (hs : UniqueDiffWithinAt 𝕜 s q)
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    fderiv 𝕜 f q = fderiv 𝕜 g q := by
  have : (𝓝[s] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs.mem_closure
  have hq : f q = g q :=
    tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← hf.fderivWithin hs, ← hg.fderivWithin hs, h.fderivWithin_eq hq]

/-- If `H` and `L` agree near `q` within a set `s` with unique derivatives at `q`, a blend
`(1 - w) * H + w * L` of them by a weight `w` differentiable at `q` has the differential of `L`
at `q`. -/
theorem fderiv_one_sub_mul_add_mul_of_eventuallyEq_nhdsWithin {𝕜 𝔸 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {s : Set E} {q : E} {H L w : E → 𝔸} (hH : DifferentiableAt 𝕜 H q)
    (hL : DifferentiableAt 𝕜 L q) (hw : DifferentiableAt 𝕜 w q) (h : H =ᶠ[𝓝[s] q] L)
    (hs : UniqueDiffWithinAt 𝕜 s q) :
    fderiv 𝕜 (fun z ↦ (1 - w z) * H z + w z * L z) q = fderiv 𝕜 L q :=
  (h.one_sub_mul_add_mul w).fderiv_eq_of_nhdsWithin hs (by fun_prop) hL

/-- The blend `(1 - χ ∘ L) * H + (χ ∘ L) * L` of `H` and `L` by a cutoff `χ` of `L` is `Cⁿ` at
`q` when `H` and `L` are `Cⁿ` at `q` and `χ` is `Cⁿ` at `L q`. -/
theorem ContDiffAt.one_sub_comp_mul_add_comp_mul [NormedSpace ℝ E] {n : WithTop ℕ∞} {q : E}
    {H L : E → ℝ} {χ : ℝ → ℝ} (hH : ContDiffAt ℝ n H q) (hL : ContDiffAt ℝ n L q)
    (hχ : ContDiffAt ℝ n χ (L q)) :
    ContDiffAt ℝ n (fun z ↦ (1 - χ (L z)) * H z + χ (L z) * L z) q := by
  have hχL : ContDiffAt ℝ n (fun z ↦ χ (L z)) q := hχ.comp q hL
  exact ((contDiffAt_const.sub hχL).mul hH).add (hχL.mul hL)

end
