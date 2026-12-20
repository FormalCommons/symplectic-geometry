/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Order.Field
import SymplecticGeometry.Topology.Homeomorph.FiberwiseStrictMono

/-!
# Changing a gluing parameter by a bounded correction of its logarithm

A gluing parameter `τ ∈ [0, b]` usually stands for the time `t = -log τ`, with `τ = 0` for
`t = ∞`. Let `k` be a function on `[0, b] × Q`, with `Q` a compact set of a Hausdorff space, that
is continuous and bounded where `τ > 0`, and such that, in each fibre `{p}`, the corrected time
`-log τ + k (τ, p)` is strictly decreasing in `τ`. Then the corrected parameter
`τ * e ^ (-k (τ, p)) = e ^ (-(-log τ + k (τ, p)))` is again a gluing parameter: the map
`(τ, p) ↦ (τ * e ^ (-k (τ, p)), p)` is a homeomorphism of `[0, b] × Q` onto the region under the
graph of a positive continuous function `r` on `Q`, a compact neighbourhood of `{0} × Q` in
`[0, ∞) × Q`, fixing `{0} × Q`.

This is how the level transit time of the glued orbits of a gradient flow replaces the box time
as gluing coordinate: there `k` is the difference of the crossing times of two levels.

## Main results

* `SymplecticGeometry.exists_homeomorph_mul_exp_neg`: the homeomorphism above.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Q : Set X} {b R : ℝ}

/-- **Changing a gluing parameter by a bounded correction of its logarithm.** Let `Q` be a
compact set of a Hausdorff space, `b > 0`, and `k` a function on `[0, b] × Q` that is continuous
and bounded by `R` in absolute value on the points with `τ > 0`, and such that for every two
points `(σ, p)` and `(τ, p)` with `0 < σ < τ` the corrected times satisfy
`-log τ + k (τ, p) < -log σ + k (σ, p)`. Then there is a continuous function `r > 0` on `Q` such
that the region `{(s, p) | p ∈ Q, 0 ≤ s ≤ r p}` is compact and a neighbourhood of each `(0, p)`,
`p ∈ Q`, within `[0, ∞) × Q`, and `(τ, p) ↦ (τ * e ^ (-k (τ, p)), p)` is a homeomorphism of
`[0, b] × Q` onto that region. -/
theorem exists_homeomorph_mul_exp_neg (hQ : IsCompact Q) (hb : 0 < b)
    {k : (Icc 0 b ×ˢ Q : Set (ℝ × X)) → ℝ}
    (hk : ContinuousOn k {x | 0 < (x : ℝ × X).1})
    (hR : ∀ x : (Icc 0 b ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 → |k x| ≤ R)
    (hmono : ∀ x y : (Icc 0 b ×ˢ Q : Set (ℝ × X)), (x : ℝ × X).2 = (y : ℝ × X).2 →
      0 < (x : ℝ × X).1 → (x : ℝ × X).1 < (y : ℝ × X).1 →
      -Real.log (y : ℝ × X).1 + k y < -Real.log (x : ℝ × X).1 + k x) :
    ∃ r : X → ℝ, ContinuousOn r Q ∧ (∀ p ∈ Q, 0 < r p) ∧
      IsCompact {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)} ∧
      (∀ p ∈ Q, {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)} ∈ 𝓝[Ici 0 ×ˢ Q] (0, p)) ∧
      ∃ G : (Icc 0 b ×ˢ Q : Set (ℝ × X)) ≃ₜ {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)},
        ∀ x, (G x : ℝ × X) = ((x : ℝ × X).1 * Real.exp (-k x), (x : ℝ × X).2) := by
  classical
  let F : ℝ × X → ℝ := fun z ↦
    if h : z ∈ Icc 0 b ×ˢ Q then z.1 * Real.exp (-k ⟨z, h⟩) else 0
  have hFS : ∀ x : (Icc 0 b ×ˢ Q : Set (ℝ × X)), F x = (x : ℝ × X).1 * Real.exp (-k x) :=
    fun x ↦ dite_eq_left x.property
  -- `F` is continuous on `[0, b] × Q`: by continuity of `k` where `τ > 0`, and by the bound on
  -- `k` at `τ = 0`.
  have hF : ContinuousOn F (Icc 0 b ×ˢ Q) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Icc 0 b ×ˢ Q).domRestrict F =
        fun x : (Icc 0 b ×ˢ Q : Set (ℝ × X)) ↦ (x : ℝ × X).1 * Real.exp (-k x) := funext hFS
    rw [hres, continuous_iff_continuousAt]
    intro x
    have hfst : Continuous fun y : (Icc 0 b ×ˢ Q : Set (ℝ × X)) ↦ (y : ℝ × X).1 :=
      continuous_fst.comp continuous_subtypeVal
    rcases (x.property.1.1 : 0 ≤ (x : ℝ × X).1).lt_or_eq with hx | hx
    · have hopen : IsOpen {y : (Icc 0 b ×ˢ Q : Set (ℝ × X)) | 0 < (y : ℝ × X).1} :=
        isOpen_lt continuous_const hfst
      exact hfst.continuousAt.mul (hk.continuousAt (hopen.mem_nhds hx)).neg.rexp
    · rw [ContinuousAt, ← hx, zero_mul]
      refine squeeze_zero_norm
        (a := fun y : (Icc 0 b ×ˢ Q : Set (ℝ × X)) ↦ (y : ℝ × X).1 * Real.exp R)
        (fun y ↦ ?_) ?_
      · have hy : 0 ≤ (y : ℝ × X).1 := y.property.1.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, Real.abs_exp]
        rcases hy.lt_or_eq with hy | hy
        · exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 ((neg_le_abs _).trans (hR y hy))) hy.le
        · rw [← hy, zero_mul, zero_mul]
      · have := (hfst.continuousAt (x := x)).mul_const (Real.exp R)
        rwa [ContinuousAt, ← hx, zero_mul] at this
  have hFa : ∀ p ∈ Q, F (0, p) = 0 := fun p hp ↦ by
    rw [hFS ⟨(0, p), left_mem_Icc.2 hb.le, hp⟩, zero_mul]
  -- In each fibre, `F` is strictly increasing, since `log F = log τ - k` there.
  have hmono' : ∀ p ∈ Q, StrictMonoOn (fun τ ↦ F (τ, p)) (Icc 0 b) := by
    intro p hp σ hσ τ hτ hστ
    have hτ0 : 0 < τ := hσ.1.trans_lt hστ
    -- `hFS` is stated for points of `[0, b] × Q`, so write the two points as such.
    change F ((⟨(σ, p), hσ, hp⟩ : (Icc 0 b ×ˢ Q : Set (ℝ × X))) : ℝ × X) <
      F ((⟨(τ, p), hτ, hp⟩ : (Icc 0 b ×ˢ Q : Set (ℝ × X))) : ℝ × X)
    rw [hFS, hFS]
    rcases hσ.1.lt_or_eq with hσ0 | hσ0
    · have h := hmono ⟨(σ, p), hσ, hp⟩ ⟨(τ, p), hτ, hp⟩ rfl hσ0 hστ
      calc σ * Real.exp (-k ⟨(σ, p), hσ, hp⟩)
          = Real.exp (Real.log σ + -k ⟨(σ, p), hσ, hp⟩) := by rw [Real.exp_add, Real.exp_log hσ0]
        _ < Real.exp (Real.log τ + -k ⟨(τ, p), hτ, hp⟩) := Real.exp_lt_exp.2 (by linarith)
        _ = τ * Real.exp (-k ⟨(τ, p), hτ, hp⟩) := by rw [Real.exp_add, Real.exp_log hτ0]
    · have h0 : σ * Real.exp (-k ⟨(σ, p), hσ, hp⟩) = 0 := by simp [← hσ0]
      change σ * _ < τ * _
      rw [h0]
      positivity
  have hbmem : b ∈ Icc (0 : ℝ) b := right_mem_Icc.2 hb.le
  have hr : ContinuousOn (fun p ↦ F (b, p)) Q := hF.uncurry_left (f := Function.curry F) b hbmem
  have hr0 : ∀ p ∈ Q, 0 < F (b, p) := fun p hp ↦
    hFa p hp ▸ hmono' p hp (left_mem_Icc.2 hb.le) hbmem hb
  refine ⟨fun p ↦ F (b, p), hr, hr0,
    isCompact_setOf_snd_mem_and_fst_mem_Icc hQ hb.le hF hFa fun p hp ↦ (hmono' p hp).monotoneOn,
    fun p hp ↦ setOf_snd_mem_and_fst_mem_Icc_mem_nhdsWithin (hr p hp) (hr0 p hp),
    fiberwiseStrictMonoHomeomorph hQ hb.le hF hFa hmono', fun x ↦ ?_⟩
  rw [coe_fiberwiseStrictMonoHomeomorph_apply, hFS]

end SymplecticGeometry

end
