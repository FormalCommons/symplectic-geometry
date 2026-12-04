/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Unique differentiability of a sublevel set at a regular point

Let `g : E → ℝ` on a real normed space have a nonzero derivative `ℓ` at `x`. Every direction `v`
with `ℓ v < 0` is tangent at `x` to the sublevel set `{y | g y ≤ g x}`, since `g (x + t • v) < g x`
for small `t > 0` (`HasFDerivAt.mem_tangentConeAt_setOf_le`). These directions form a nonempty
open half-space, which spans `E`, so the sublevel set is a set of unique differentiability at `x`
(`HasFDerivAt.uniqueDiffWithinAt_setOf_le`).

So two functions that are differentiable at `x` and agree on `{g ≤ g x}` have the same
derivative at `x`.
-/

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {ℓ : E →L[ℝ] ℝ}
  {x : E}

/-- If `g` has derivative `ℓ` at `x`, every direction `v` with `ℓ v < 0` is tangent at `x` to the
sublevel set `{y | g y ≤ g x}`. -/
theorem HasFDerivAt.mem_tangentConeAt_setOf_le (hg : HasFDerivAt g ℓ x) {v : E} (hv : ℓ v < 0) :
    v ∈ tangentConeAt ℝ {y | g y ≤ g x} x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (ℓ v) 0 :=
    hg.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl 0)).1
    hd.hasDerivWithinAt
  refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
    (tendsto_id'.2 (nhdsWithin_mono _ fun t (ht : 0 < t) ↦ ht.ne')) ?_
  filter_upwards [hslope.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
  have ht0 : (0 : ℝ) < t := ht0
  have := mul_neg_of_pos_of_neg ht0 ht
  rw [slope_def_field, sub_zero, mul_div_cancel₀ _ ht0.ne'] at this
  simp only [zero_smul, add_zero] at this
  exact (sub_neg.1 this).le

/-- If `g` has a nonzero derivative at `x`, the sublevel set `{y | g y ≤ g x}` is a set of unique
differentiability at `x`. -/
theorem HasFDerivAt.uniqueDiffWithinAt_setOf_le (hg : HasFDerivAt g ℓ x) (hℓ : ℓ ≠ 0) :
    UniqueDiffWithinAt ℝ {y | g y ≤ g x} x := by
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  have hneg : ℓ (-(ℓ w) • w) < 0 := by
    rw [map_smul, smul_eq_mul, neg_mul]
    exact neg_neg_of_pos (mul_self_pos.2 hw)
  have hopen : IsOpen {v | ℓ v < 0} := isOpen_lt ℓ.continuous continuous_const
  have htop : Submodule.span ℝ (tangentConeAt ℝ {y | g y ≤ g x} x) = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ ⟨_, interior_mono (s := {v | ℓ v < 0})
      (fun v (hv : ℓ v < 0) ↦ Submodule.subset_span (hg.mem_tangentConeAt_setOf_le hv))
      (by rw [hopen.interior_eq]; exact hneg)⟩
  refine ⟨?_, subset_closure (le_refl (g x))⟩
  rw [htop, Submodule.top_coe]
  exact dense_univ
