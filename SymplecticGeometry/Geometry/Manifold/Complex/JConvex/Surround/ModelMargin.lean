/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BentHandleLeaf
public import TauCeti.Analysis.SpecialFunctions.LinearCutoff
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic

/-!
# The function inside the bent hypersurface of the model handle

For `γ ∈ (0, 1 / 100]`, the level function `bentHandleLevel γ q = q.2 - ϱ (√q.1) ^ 2` of the bent
leaf `ϱ = bentHandleLeaf γ` is not a function of the standard level `64 t - s` where `t ≥ γ²` and
`s` is small. This file blends it into the standard level function `(1 + 64 t - s) / 64` along
`t`, with the cutoff `χ = TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ²) (γ² / 2)`,
which is `Real.smoothTransition (2 t / γ² - 1)`, `0` for `t ≤ γ² / 2` and `1` for `t ≥ γ²`:

* `SymplecticGeometry.bentSurroundLevel γ q = bentHandleLevel γ q +
  χ q * ((1 + 64 q.2 - q.1) / 64 - bentHandleLevel γ q)`.

Its API, for `γ ∈ (0, 1 / 100]`, with `r₀ = κ₀ δ` the radius of the cylinder of the leaf
(`κ₀ = axisTurnRadius`, `δ = bentHandleScale γ`):

* `SymplecticGeometry.bentSurroundLevel_eq_bentHandleLevel`: it is `bentHandleLevel γ` where
  `t ≤ γ² / 2`, as `χ = 0` there, for every `γ`;
* `SymplecticGeometry.contDiff_bentSurroundLevel`: it is smooth on `ℝ × ℝ`;
* `SymplecticGeometry.bentSurroundLevel_eq_standard`: it is the standard level function where
  `γ² ≤ t`, as `χ = 1`, or `1 + 16 γ² ≤ s`, where the leaf is the standard one;
* `SymplecticGeometry.le_bentSurroundLevel`: it is at least `γ² / 4` where `γ² / 2 ≤ t` and
  `s ≤ 1 + 16 γ²`, as both functions that it blends are;
* `SymplecticGeometry.bentSurroundLevel_eventuallyEq`: where it is at most `γ² / 8` it agrees
  with `bentHandleLevel γ` near the point;
* `SymplecticGeometry.bentSurroundLevel_le`: where `t < γ² / 2` it is at most `t - r₀²`;
* `SymplecticGeometry.exists_isLeviPosLevelMarginAt_bentSurroundLevel`: on the handle
  `t ≤ γ²`, `s ≤ (1 + γ)²`, its zero level, read through `shape`, has the margin `c γ⁶` of
  `SymplecticGeometry.IsLeviPosLevelMarginAt`, that of
  `SymplecticGeometry.exists_isLeviPosLevelMarginAt_bentHandleLevel`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7 and Theorem 4.2: the hypersurface around the cylinder, of which this is the function
  inside.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {γ : ℝ}

/-- **The function inside the bent hypersurface of the model handle**: the level function
`bentHandleLevel γ` of the bent leaf, blended into the standard level function
`(1 + 64 t - s) / 64` at `q = (s, t)` by the cutoff
`TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ²) (γ² / 2)` in `t`, which is
`Real.smoothTransition (2 t / γ² - 1)` for `γ ≠ 0`. -/
def bentSurroundLevel (γ : ℝ) (q : ℝ × ℝ) : ℝ :=
  bentHandleLevel γ q + TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2)
    (γ ^ 2 / 2) q * ((1 + 64 * q.2 - q.1) / 64 - bentHandleLevel γ q)

theorem bentSurroundLevel_def (γ : ℝ) (q : ℝ × ℝ) :
    bentSurroundLevel γ q = bentHandleLevel γ q +
      TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2) (γ ^ 2 / 2) q *
        ((1 + 64 * q.2 - q.1) / 64 - bentHandleLevel γ q) :=
  (rfl)

/-- **The function inside the bent hypersurface below the cutoff.** For `q` with
`q.2 ≤ γ² / 2`, the cutoff vanishes, so `bentSurroundLevel γ q = bentHandleLevel γ q`. -/
theorem bentSurroundLevel_eq_bentHandleLevel {q : ℝ × ℝ} (ht : q.2 ≤ γ ^ 2 / 2) :
    bentSurroundLevel γ q = bentHandleLevel γ q := by
  rw [bentSurroundLevel_def, TauCeti.linearCutoff_eq_zero_of_le (by positivity) ht, zero_mul,
    add_zero]

/-- **The function inside the bent hypersurface is smooth** on `ℝ × ℝ`, for
`γ ∈ (0, 1 / 100]`. -/
theorem contDiff_bentSurroundLevel (hγ : γ ∈ Ioc 0 (1 / 100)) :
    ContDiff ℝ ∞ (bentSurroundLevel γ) := by
  have hH := contDiff_bentHandleLevel hγ
  rw [show bentSurroundLevel γ = fun q ↦ bentHandleLevel γ q +
      TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2) (γ ^ 2 / 2) q *
        ((1 + 64 * q.2 - q.1) / 64 - bentHandleLevel γ q) from funext (bentSurroundLevel_def γ)]
  exact hH.add ((TauCeti.contDiff_linearCutoff _ _ _).mul
    ((((contDiff_const.add (contDiff_const.mul contDiff_snd)).sub contDiff_fst).div_const
      _).sub hH))

/-- **The function inside the bent hypersurface is standard off the bend.** For
`γ ∈ (0, 1 / 100]` and `q` with `γ² ≤ q.2` or `1 + 16 γ² ≤ q.1`,
`bentSurroundLevel γ q = (1 + 64 q.2 - q.1) / 64`: in the first case the cutoff is `1`, in the
second `bentHandleLevel γ q` is that standard value. -/
theorem bentSurroundLevel_eq_standard (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ}
    (hq : γ ^ 2 ≤ q.2 ∨ 1 + 16 * γ ^ 2 ≤ q.1) :
    bentSurroundLevel γ q = (1 + 64 * q.2 - q.1) / 64 := by
  have hγ₀ := hγ.1
  rw [bentSurroundLevel_def]
  rcases hq with ht | hs
  · rw [← inv_div, TauCeti.linearCutoff_inv_eq_one_of_add_le (by positivity) (by simp; linarith)]
    ring
  · rw [bentHandleLevel_eq_of_le hγ hs]
    ring

/-- **The function inside the bent hypersurface is large below the standard part.** For
`γ ∈ (0, 1 / 100]` and `q` with `γ² / 2 ≤ q.2` and `q.1 ≤ 1 + 16 γ²`,
`γ² / 4 ≤ bentSurroundLevel γ q`: there the leaf is at most `γ / 2`, so `bentHandleLevel γ q` is
at least `γ² / 4`, as is `(1 + 64 q.2 - q.1) / 64`, and the function is a convex combination of
the two. -/
theorem le_bentSurroundLevel (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ} (ht : γ ^ 2 / 2 ≤ q.2)
    (hs : q.1 ≤ 1 + 16 * γ ^ 2) : γ ^ 2 / 4 ≤ bentSurroundLevel γ q := by
  have hσ := bentHandleLeaf_le_of_le_sqrt hγ (sqrt_le_sqrt hs)
  have hσ₀ := bentHandleLeaf_pos hγ √q.1
  have hH : γ ^ 2 / 4 ≤ bentHandleLevel γ q := by
    rw [bentHandleLevel_def]
    nlinarith
  have h0 := TauCeti.linearCutoff_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2)
    (γ ^ 2 / 2) q
  have h1 := TauCeti.linearCutoff_le_one (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2)
    (γ ^ 2 / 2) q
  rw [bentSurroundLevel_def]
  nlinarith

/-- **The function inside the bent hypersurface near its low values.** For `γ ∈ (0, 1 / 100]`
and `q` with `bentSurroundLevel γ q ≤ γ² / 8`, `bentSurroundLevel γ` agrees with
`bentHandleLevel γ` near `q`: by `le_bentSurroundLevel`, either `q.2 < γ² / 2`, where the
cutoff vanishes nearby, or `1 + 16 γ² < q.1`, where both are the standard level function. -/
theorem bentSurroundLevel_eventuallyEq (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ}
    (hq : bentSurroundLevel γ q ≤ γ ^ 2 / 8) : bentSurroundLevel γ =ᶠ[𝓝 q] bentHandleLevel γ := by
  have hγ₀ := hγ.1
  rcases lt_or_ge q.2 (γ ^ 2 / 2) with ht | ht
  · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds ht)] with x hx
    exact bentSurroundLevel_eq_bentHandleLevel hx.le
  · have hs : 1 + 16 * γ ^ 2 < q.1 := by
      by_contra! hs
      have := le_bentSurroundLevel hγ ht hs
      nlinarith [pow_pos hγ₀ 2]
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with x hx
    rw [bentSurroundLevel_eq_standard hγ (.inr hx.le), bentHandleLevel_eq_of_le hγ hx.le]

/-- **The function inside the bent hypersurface is low below `γ² / 2`.** For
`γ ∈ (0, 1 / 100]` and `q` with `q.2 < γ² / 2`,
`bentSurroundLevel γ q ≤ q.2 - (κ₀ δ)²`, with `κ₀ δ` the radius of the cylinder of the bent leaf
(`κ₀ = axisTurnRadius`, `δ = bentHandleScale γ`), at most `γ / 2` by
`axisTurnRadius_mul_bentHandleScale_le`. -/
theorem bentSurroundLevel_le (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ} (ht : q.2 < γ ^ 2 / 2) :
    bentSurroundLevel γ q ≤ q.2 - (axisTurnRadius * bentHandleScale γ) ^ 2 := by
  have h := axisTurnRadius_mul_le_bentHandleLeaf hγ √q.1
  have h₀ : 0 ≤ axisTurnRadius * bentHandleScale γ :=
    mul_nonneg (by linarith [axisTurnRadius_mem_Icc.1]) (bentHandleScale_pos hγ).le
  rw [bentSurroundLevel_eq_bentHandleLevel ht.le, bentHandleLevel_def]
  nlinarith

/-- **The margin of the bent hypersurface, read on the function inside it.** There is `c > 0`
such that for `γ ∈ (0, 1 / 100]` and every `p` with `bentSurroundLevel γ (shape p) = 0`,
`(shape p).2 ≤ γ ^ 2` and `(shape p).1 ≤ (1 + γ) ^ 2`, the level of
`bentSurroundLevel γ ∘ shape` through `p` has the margin `c γ⁶` of `IsLeviPosLevelMarginAt`. Near
such a point the function is `bentHandleLevel γ` (`bentSurroundLevel_eventuallyEq`), and the
margin is that of `exists_isLeviPosLevelMarginAt_bentHandleLevel`. -/
theorem exists_isLeviPosLevelMarginAt_bentSurroundLevel :
    ∃ c > 0, ∀ {k m : ℕ} {γ : ℝ}, γ ∈ Ioc 0 (1 / 100) →
      ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        bentSurroundLevel γ (shape p) = 0 → (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        IsLeviPosLevelMarginAt (c * γ ^ 6) (bentSurroundLevel γ ∘ shape) p := by
  obtain ⟨c, hc, h⟩ := exists_isLeviPosLevelMarginAt_bentHandleLevel
  refine ⟨c, hc, fun {k m γ} hγ p hp ht hs ↦ ?_⟩
  have he := bentSurroundLevel_eventuallyEq hγ (hp.trans_le (by positivity))
  refine (h hγ p (he.eq_of_nhds ▸ hp) ht hs).congr_of_eventuallyEq ?_
  exact he.comp_tendsto continuous_shape.continuousAt

end SymplecticGeometry

end
