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
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Unique differentiability of a sublevel set at a regular point

Let `g : E → ℝ` on a real normed space have a nonzero derivative `ℓ` at `x`. Every direction `v`
with `ℓ v < 0` is tangent at `x` to the sublevel set `{y | g y ≤ g x}`, since `g (x + t • v) < g x`
for small `t > 0`; it is even in the positive tangent cone
(`HasFDerivAt.mem_posTangentConeAt_setOfPred_le`, `HasFDerivAt.mem_tangentConeAt_setOfPred_le`).
These directions form a nonempty open half-space, which spans `E`, so the sublevel set is a set
of unique differentiability at `x` (`HasFDerivAt.uniqueDiffWithinAt_setOfPred_le`).

So two functions that are differentiable at `x` and agree on `{g ≤ g x}` have the same
derivative at `x`.

These directions also compare the derivatives of two functions with nested sublevels. Let `f`
have a nonzero derivative `f'` at `x` and `g` a derivative `g'` at `x`, and suppose that near `x`
the inequality `f y ≤ f x` implies `g y ≤ g x`. Then `x` is a local maximum of `g` on
`{y | f y ≤ f x}`, so Mathlib's `IsLocalMaxOn.hasFDerivWithinAt_nonpos` gives `g' v ≤ 0` for
each `v` with `f' v < 0`. Moving `v` slightly along a direction where `f'` is negative extends
this to `f' v ≤ 0`; so `0 < g' v` forces `0 < f' v`
(`HasFDerivAt.pos_of_pos_of_eventually_le_imp_le`).
-/

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {ℓ : E →L[ℝ] ℝ}
  {x : E}

/-- If `g` has derivative `ℓ` at `x`, every direction `v` with `ℓ v < 0` is in the positive
tangent cone at `x` of the sublevel set `{y | g y ≤ g x}`. -/
theorem HasFDerivAt.mem_posTangentConeAt_setOfPred_le (hg : HasFDerivAt g ℓ x) {v : E}
    (hv : ℓ v < 0) : v ∈ posTangentConeAt {y | g y ≤ g x} x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (ℓ v) 0 :=
    hg.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl 0)).1
    hd.hasDerivWithinAt
  refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
  filter_upwards [hslope.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
  have ht0 : (0 : ℝ) < t := ht0
  have := mul_neg_of_pos_of_neg ht0 ht
  rw [slope_def_field, sub_zero, mul_div_cancel₀ _ ht0.ne'] at this
  simp only [zero_smul, add_zero] at this
  exact (sub_neg.1 this).le

/-- If `g` has derivative `ℓ` at `x`, every direction `v` with `ℓ v < 0` is tangent at `x` to the
sublevel set `{y | g y ≤ g x}`. -/
theorem HasFDerivAt.mem_tangentConeAt_setOfPred_le (hg : HasFDerivAt g ℓ x) {v : E} (hv : ℓ v < 0) :
    v ∈ tangentConeAt ℝ {y | g y ≤ g x} x :=
  tangentConeAt_mono_field (hg.mem_posTangentConeAt_setOfPred_le hv)

/-- If `g` has a nonzero derivative at `x`, the sublevel set `{y | g y ≤ g x}` is a set of unique
differentiability at `x`. -/
theorem HasFDerivAt.uniqueDiffWithinAt_setOfPred_le (hg : HasFDerivAt g ℓ x) (hℓ : ℓ ≠ 0) :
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
      (fun v (hv : ℓ v < 0) ↦ Submodule.subset_span (hg.mem_tangentConeAt_setOfPred_le hv))
      (by rw [hopen.interior_eq]; exact hneg)⟩
  refine ⟨?_, subset_closure (le_refl (g x))⟩
  rw [htop, Submodule.top_coe]
  exact dense_univ

/-- Let `f` have a nonzero derivative `f'` at `x` and `g` a derivative `g'` at `x`, and suppose
that near `x`, `f y ≤ f x` implies `g y ≤ g x`. Then every direction `v` with `0 < g' v` has
`0 < f' v`. -/
theorem HasFDerivAt.pos_of_pos_of_eventually_le_imp_le {f : E → ℝ} {f' g' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hf' : f' ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 x, f y ≤ f x → g y ≤ g x) {v : E} (hv : 0 < g' v) : 0 < f' v := by
  have hmax : IsLocalMaxOn g {y | f y ≤ f x} x := by
    filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with y h hy using h hy
  have key (w : E) (hw : f' w < 0) : g' w ≤ 0 :=
    hmax.hasFDerivWithinAt_nonpos hg.hasFDerivWithinAt (hf.mem_posTangentConeAt_setOfPred_le hw)
  obtain ⟨u, hu⟩ : ∃ u, f' u < 0 := by
    by_contra! h
    exact hf' (ContinuousLinearMap.ext fun u ↦ le_antisymm (by simpa using h (-u)) (h u))
  by_contra! hfv
  have hcont : Continuous fun ε : ℝ ↦ g' (v + ε • u) := by fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g' (v + ε • u) :=
    nhdsWithin_le_nhds ((hcont.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds hv))
  obtain ⟨ε, hε, hε0 : (0 : ℝ) < ε⟩ := (hev.and self_mem_nhdsWithin).exists
  have := key (v + ε • u) (by
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith)
  linarith
