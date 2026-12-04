/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BentHandleLeaf
public import TauCeti.Analysis.SpecialFunctions.LinearCutoff
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ChartLeviForm
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.OrderIso
import SymplecticGeometry.Analysis.Calculus.Deriv.OrderIso
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.SpecialFunctions.ConstAddMulExp
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NormalForm
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic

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
* `SymplecticGeometry.fderiv_bentSurroundLevel_apply`: its differential, through the cutoff and
  the leaf over `s`, `T s = bentHandleLeaf γ (√s) ^ 2`; it is nonpositive on `(1, 0)`
  (`SymplecticGeometry.fderiv_bentSurroundLevel_apply_one_zero_nonpos`), and at least `1` on
  `(0, 1)` where `s ≤ 1` (`SymplecticGeometry.one_le_fderiv_bentSurroundLevel_apply_zero_one`);
* `SymplecticGeometry.exists_isLeviPosLevelMarginAt_bentSurroundLevel`: on the handle
  `t ≤ γ²`, `s ≤ (1 + γ)²`, its zero level, read through `shape`, has the margin `c γ⁶` of
  `SymplecticGeometry.IsLeviPosLevelMarginAt`, that of
  `SymplecticGeometry.exists_isLeviPosLevelMarginAt_bentHandleLevel`.

The file then takes the smoothed maximum, of width `1`, of the model handle function
`Ψst = 64 t - s` and of `g₀ ∘ ℓ`, `ℓ = bentSurroundLevel γ ∘ shape`, for a function `g₀` with
`g₀ (-τ) = -5` and `g₀ 0 = 64 γ² + 2`, and undoes the reparametrization that this makes of the
standard level `(1 + Ψst) / 64`:

* `SymplecticGeometry.bentSurroundReparam τ g₀`: the function
  `y ↦ smoothedMax 1 y (g₀ ((1 + y) / 64))` above `-1 - 64 τ`, glued to the identity below. For
  `τ < 3 / 64` and `g₀` smooth and convex it is a smooth order isomorphism `e` of `ℝ` with
  smooth inverse, `1 ≤ e'` and `0 ≤ e''`
  (`SymplecticGeometry.exists_orderIso_bentSurroundReparam`).
* `SymplecticGeometry.bentSurroundMax k m γ g₀ = smoothedMax 1 Ψst (g₀ ∘ ℓ)`, smooth by
  `SymplecticGeometry.contDiff_bentSurroundMax`, and a function of the shape
  (`SymplecticGeometry.bentSurroundMax_eq_comp_shape`).

The surrounding function is `e⁻¹ ∘ bentSurroundMax k m γ g₀`. Where `s ≤ 4`, it is `Ψst` off
the bend (`SymplecticGeometry.symm_bentSurroundMax_eq_modelHandle`), and `bentSurroundMax` is
`Ψst` where `ℓ ≤ -τ` (`SymplecticGeometry.bentSurroundMax_eq_modelHandle`), so near the axis
(`SymplecticGeometry.bentSurroundMax_eq_modelHandle_of_lt`). The surrounding function is `-1`
exactly where `ℓ = 0` and below `-1` exactly where `ℓ < 0`
(`SymplecticGeometry.symm_bentSurroundMax_eq_neg_one_iff`,
`SymplecticGeometry.symm_bentSurroundMax_lt_neg_one_iff`), so on the core
(`SymplecticGeometry.symm_bentSurroundMax_modelDisc_lt_neg_one`). Near a point where `ℓ = 0`,
`bentSurroundMax` is `g₀ ∘ ℓ`, and near a point with `s ≤ 4` and `ℓ < -τ` it is `Ψst`
(`SymplecticGeometry.bentSurroundMax_eventuallyEq_of_eq_zero`,
`SymplecticGeometry.bentSurroundMax_eventuallyEq_modelHandle`).

These local forms give the differential of the surrounding function, which is differentiable
for differentiable `g₀` (`SymplecticGeometry.differentiable_bentSurroundMax`). Let `g₀` have
positive derivative. Then `bentSurroundMax` has no critical point where `ℓ = 0`
(`SymplecticGeometry.fderiv_bentSurroundMax_ne_zero`), and for `τ < r₀²` every critical point
of it with `s ≤ 4` and `ℓ ≤ 0` is the origin
(`SymplecticGeometry.eq_zero_of_fderiv_bentSurroundMax_eq_zero`). So `-1` is a regular value of
the surrounding function (`SymplecticGeometry.fderiv_symm_bentSurroundMax_ne_zero`), and every
critical point of it with `s ≤ 4` at which it is at most `-1` is the origin
(`SymplecticGeometry.eq_zero_of_fderiv_symm_bentSurroundMax_eq_zero`).

The differential of `bentSurroundMax` also has two signs, for `g₀` with nonnegative derivative:
it is nonpositive on the real part `ι₀ (π₀ p)` of `p`
(`SymplecticGeometry.fderiv_bentSurroundMax_apply_modelDisc_modelDiscProj_nonpos`), and, for
positive `g₀'`, positive on `p - ι₀ (π₀ p)` where `s ≤ 1` and `t > 0`
(`SymplecticGeometry.fderiv_bentSurroundMax_apply_sub_modelDisc_modelDiscProj_pos`), as `ds` and
`dt` take the values `(2 s, 0)` and `(0, 2 t)` on these two vectors. They follow from two
signs of the function `H` of the shape plane with `bentSurroundMax = H ∘ shape`: its differential
is nonpositive on `(1, 0)`
(`SymplecticGeometry.fderiv_smoothedMax_bentSurroundLevel_apply_one_zero_nonpos`) and positive
on `(0, 1)` where `s ≤ 1`
(`SymplecticGeometry.fderiv_smoothedMax_bentSurroundLevel_apply_zero_one_pos`), as the smoothed
maximum has weights in `[0, 1]`; `H` is differentiable by
`SymplecticGeometry.differentiable_smoothedMax_bentSurroundLevel`.

The last part reads all this on a complex manifold `M` through a partial diffeomorphism `Φ`
from `ℂᵏ × ℂᵐ` that is holomorphic to high order along the core. Near the leaf, a convex function
`exp (A ℓ)` of its level is strictly plurisubharmonic through `Φ`, by
`SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact`
(in `SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface`). Then:

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_bentSurroundMax_comp_symm`:
  `bentSurroundMax k m γ g₀ ∘ Φ⁻¹` is strictly plurisubharmonic where both `Ψst ∘ Φ⁻¹` and,
  on the collar `ℓ ≥ -τ`, `g₀ ∘ ℓ ∘ Φ⁻¹` are;
* `SymplecticGeometry.exists_modelSurround_comp_modelChart_symm`: for `Φ` holomorphic to order
  `N ≥ 8` along the core and every small `γ`, a smooth function `Ψ` on `ℂᵏ × ℂᵐ` and a convex
  increasing `g` such that `g ∘ Ψ ∘ Φ⁻¹` is strictly plurisubharmonic on the part `Ψ ≤ -1` of
  the handle, `Ψ` is `Ψst` off the bend and a reparametrization of `Ψst` near the axis, the
  origin is its only critical point with `Ψ ≤ -1` in the handle, the core lies in `Ψ < -1`,
  and `dΨ` has the two signs above. The margin `c γ⁶` of the leaf is carried to `M` by
  `SymplecticGeometry.isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`,
  and the convex function `g₀ = κ + l exp (A y)` of the level is chosen on `M`, after `Φ` and
  `γ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7 and Theorem 4.2: the hypersurface around the cylinder, of which this is the function
  inside; Step 5 of the proof of Theorem 8.5: the smoothed maximum of the standard function and
  a convex function of the level; Proposition 3.38: a convex function of a function with
  `J`-convex levels, here on a compact set of `M`; Theorem 4.2 (iv): the `J`-convexity of the
  bent hypersurface for a complex structure close to the standard one.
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
  have h₀ := (axisTurnRadius_mul_bentHandleScale_pos hγ).le
  rw [bentSurroundLevel_eq_bentHandleLevel ht.le, bentHandleLevel_def]
  nlinarith

/-- **The differential of the function inside the bent hypersurface.** For `γ ∈ (0, 1 / 100]`,
the differential of `bentSurroundLevel γ` at `q = (s, t)` sends `(a, b)` to
`(1 - χ) (b - T' a) + χ (64 b - a) / 64 + χ' b ((1 - s) / 64 + T s)`, where `χ` is the cutoff
of `bentSurroundLevel γ` at `q`, `χ' = ψ' (2 / γ² (t - γ² / 2)) * (2 / γ²)` its derivative in
`t` for `ψ = Real.smoothTransition`, and `T s = bentHandleLeaf γ (√s) ^ 2`. -/
theorem fderiv_bentSurroundLevel_apply (hγ : γ ∈ Ioc 0 (1 / 100)) (q : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ (bentSurroundLevel γ) q (a, b) =
      (1 - TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2) (γ ^ 2 / 2) q) *
          (b - deriv (fun s ↦ bentHandleLeaf γ (√s) ^ 2) q.1 * a) +
        TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2) (γ ^ 2 / 2) q *
          ((64 * b - a) / 64) +
        deriv Real.smoothTransition (2 / γ ^ 2 * (q.2 - γ ^ 2 / 2)) * (2 / γ ^ 2) * b *
          ((1 - q.1) / 64 + bentHandleLeaf γ (√q.1) ^ 2) := by
  have hH := ((contDiff_bentHandleLevel hγ).differentiable (by simp) q).hasFDerivAt
  have hS : HasFDerivAt (fun x : ℝ × ℝ ↦ (1 + 64 * x.2 - x.1) * (1 / 64)) _ q :=
    (((hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 64)).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul_const (1 / 64 : ℝ)
  have h : HasFDerivAt (fun x ↦ bentHandleLevel γ x +
      TauCeti.linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2) (γ ^ 2 / 2) x *
        ((1 + 64 * x.2 - x.1) * (1 / 64) - bentHandleLevel γ x)) _ q :=
    hH.add ((TauCeti.hasFDerivAt_linearCutoff (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (2 / γ ^ 2) (γ ^ 2 / 2) q).mul (hS.sub hH))
  rw [(h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    rw [bentSurroundLevel_def]
    ring)).fderiv]
  simp [fderiv_bentHandleLevel_apply hγ, bentHandleLevel_def]
  ring

/-- **The function inside the bent hypersurface does not increase in `s`.** For
`γ ∈ (0, 1 / 100]`, the differential of `bentSurroundLevel γ` at every `q` is nonpositive on
`(1, 0)`: the leaf over `s` is monotone (`monotone_bentHandleLeaf_sqrt_sq`), and the cutoff does
not depend on `s`. -/
theorem fderiv_bentSurroundLevel_apply_one_zero_nonpos (hγ : γ ∈ Ioc 0 (1 / 100))
    (q : ℝ × ℝ) : fderiv ℝ (bentSurroundLevel γ) q (1, 0) ≤ 0 := by
  have hT := (monotone_bentHandleLeaf_sqrt_sq hγ).deriv_nonneg (x := q.1)
  have h0 := TauCeti.linearCutoff_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2)
    (γ ^ 2 / 2) q
  have h1 := TauCeti.linearCutoff_le_one (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / γ ^ 2)
    (γ ^ 2 / 2) q
  rw [fderiv_bentSurroundLevel_apply hγ]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hT]

/-- **The function inside the bent hypersurface increases in `t` where `s ≤ 1`.** For
`γ ∈ (0, 1 / 100]` and `q` with `q.1 ≤ 1`, the differential of `bentSurroundLevel γ` at `q` is at
least `1` on `(0, 1)`: the cutoff is nondecreasing in `t`, and the standard level function exceeds
`bentHandleLevel γ` by `(1 - s) / 64 + T s ≥ 0` there. -/
theorem one_le_fderiv_bentSurroundLevel_apply_zero_one (hγ : γ ∈ Ioc 0 (1 / 100))
    {q : ℝ × ℝ} (hq : q.1 ≤ 1) : 1 ≤ fderiv ℝ (bentSurroundLevel γ) q (0, 1) := by
  have hχ := Real.smoothTransition.monotone.deriv_nonneg (x := 2 / γ ^ 2 * (q.2 - γ ^ 2 / 2))
  have hr : 0 ≤ (1 - q.1) / 64 + bentHandleLeaf γ (√q.1) ^ 2 := by
    have := sq_nonneg (bentHandleLeaf γ (√q.1))
    linarith
  rw [fderiv_bentSurroundLevel_apply hγ]
  have := mul_nonneg (mul_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 / γ ^ 2)) hr
  linarith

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

/-! ### The smoothed maximum inside the bent hypersurface -/

section SmoothedMax

variable {k m : ℕ} {τ : ℝ} {g₀ : ℝ → ℝ}

/-- **The reparametrization of the smoothed maximum inside the bent hypersurface.** For `τ` and
`g₀ : ℝ → ℝ`, the function equal to `smoothedMax 1 y (g₀ ((1 + y) / 64))` for
`y > -1 - 64 τ` and to `y` otherwise: the smoothed maximum of the identity and `g₀` read on the
standard level `(1 + y) / 64`, glued to the identity below the level `-τ` of the latter. -/
def bentSurroundReparam (τ : ℝ) (g₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if -1 - 64 * τ < y then smoothedMax 1 y (g₀ ((1 + y) / 64)) else y

theorem bentSurroundReparam_def (τ : ℝ) (g₀ : ℝ → ℝ) (y : ℝ) :
    bentSurroundReparam τ g₀ y =
      if -1 - 64 * τ < y then smoothedMax 1 y (g₀ ((1 + y) / 64)) else y :=
  (rfl)

theorem bentSurroundReparam_eq :
    bentSurroundReparam τ g₀ =
      fun y ↦ if -1 - 64 * τ < y then smoothedMax 1 y (g₀ ((1 + y) / 64)) else y :=
  funext (bentSurroundReparam_def τ g₀)

/-- **The reparametrization is the smoothed maximum above `-4`.** If `g₀` is monotone with
`g₀ (-τ) = -5`, then for `-4 ≤ y`,
`bentSurroundReparam τ g₀ y = smoothedMax 1 y (g₀ ((1 + y) / 64))`: below `-1 - 64 τ` the value
of `g₀` is at most `-5`, so the smoothed maximum is `y` there. -/
theorem bentSurroundReparam_eq_smoothedMax (hg₀ : Monotone g₀) (hτ : g₀ (-τ) = -5) {y : ℝ}
    (hy : -4 ≤ y) : bentSurroundReparam τ g₀ y = smoothedMax 1 y (g₀ ((1 + y) / 64)) := by
  rw [bentSurroundReparam_def]
  split_ifs with h
  · rfl
  · have := hg₀ (show (1 + y) / 64 ≤ -τ by linarith)
    exact (smoothedMax_eq_left one_pos (by linarith)).symm

/-- **The reparametrization at `-1`.** For `0 < τ` and `0 ≤ g₀ 0`,
`bentSurroundReparam τ g₀ (-1) = g₀ 0`. -/
theorem bentSurroundReparam_neg_one (hτ : 0 < τ) (hg₀ : 0 ≤ g₀ 0) :
    bentSurroundReparam τ g₀ (-1) = g₀ 0 := by
  have h : -1 - 64 * τ < -1 := by linarith
  simp only [bentSurroundReparam_def, h, ↓reduceIte, show (1 + -1 : ℝ) / 64 = 0 by norm_num]
  exact smoothedMax_eq_right one_pos (by linarith)

/-- **The reparametrization is a smooth order isomorphism.** For `τ < 3 / 64` and `g₀` smooth
and convex on `[-τ, ∞)` with `g₀ (-τ) = -5`, `bentSurroundReparam τ g₀` is an order isomorphism
`e` of `ℝ`, smooth with smooth inverse, with `1 ≤ e'`, `0 ≤ e''` and `0 < (e⁻¹)'` everywhere. -/
theorem exists_orderIso_bentSurroundReparam (hτ : τ < 3 / 64) (hg₀ : ContDiff ℝ ∞ g₀)
    (hconv : ConvexOn ℝ (Ici (-τ)) g₀) (hτg : g₀ (-τ) = -5) :
    ∃ e : ℝ ≃o ℝ, ⇑e = bentSurroundReparam τ g₀ ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ y, 1 ≤ deriv e y) ∧ (∀ y, 0 ≤ iteratedDeriv 2 e y) ∧ ∀ y, 0 < deriv e.symm y := by
  set g : ℝ → ℝ := fun y ↦ g₀ ((1 + y) / 64)
  have hg : ContDiff ℝ ∞ g := hg₀.comp ((contDiff_const.add contDiff_id).div_const _)
  have hgc : ConvexOn ℝ (Ici (-1 - 64 * τ)) g := by
    convert hconv.comp_affineMap
      (AffineMap.const ℝ ℝ (1 / 64 : ℝ) + (1 / 64 : ℝ) • AffineMap.id ℝ ℝ) using 1
    · ext y
      simp only [mem_Ici, mem_preimage, add_apply, AffineMap.const_apply,
        smul_apply, AffineMap.id_apply, smul_eq_mul]
      constructor <;> intro <;> linarith
    · ext y
      simp only [g, Function.comp_apply, add_apply, AffineMap.const_apply,
        smul_apply, AffineMap.id_apply, smul_eq_mul]
      ring_nf
  have hc : g (-1 - 64 * τ) + 1 < -1 - 64 * τ := by
    simp only [g, show (1 + (-1 - 64 * τ)) / 64 = -τ by ring, hτg]
    linarith
  obtain ⟨e, he, hed, hes, h1, hes', h2⟩ :=
    exists_orderIso_ite_smoothedMax one_pos hgc hg (by simp) hc
  exact ⟨e, he.trans bentSurroundReparam_eq.symm, hed, hes, h1, h2 (by simp), hes'⟩

variable (k m) in
/-- **The smoothed maximum inside the bent hypersurface.** For `γ` and `g₀ : ℝ → ℝ`, the
smoothed maximum, of width `1`, of the model handle function `64 t - s` and of
`g₀ ∘ bentSurroundLevel γ ∘ shape` on `ℂᵏ × ℂᵐ`. -/
def bentSurroundMax (γ : ℝ) (g₀ : ℝ → ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) : ℝ :=
  smoothedMax 1 (modelHandle k m 1 64 p) (g₀ (bentSurroundLevel γ (shape p)))

theorem bentSurroundMax_def (γ : ℝ) (g₀ : ℝ → ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    bentSurroundMax k m γ g₀ p =
      smoothedMax 1 (modelHandle k m 1 64 p) (g₀ (bentSurroundLevel γ (shape p))) :=
  (rfl)

theorem bentSurroundMax_eq (γ : ℝ) (g₀ : ℝ → ℝ) :
    bentSurroundMax k m γ g₀ =
      fun p ↦ smoothedMax 1 (modelHandle k m 1 64 p) (g₀ (bentSurroundLevel γ (shape p))) :=
  funext (bentSurroundMax_def γ g₀)

/-- **The smoothed maximum inside the bent hypersurface is a function of the shape**:
`bentSurroundMax k m γ g₀ = H ∘ shape` for `H (s, t) = smoothedMax 1 (64 t - s) (g₀ (ℓ (s, t)))`
and `ℓ = bentSurroundLevel γ`. -/
theorem bentSurroundMax_eq_comp_shape (γ : ℝ) (g₀ : ℝ → ℝ) :
    bentSurroundMax k m γ g₀ = (fun q : ℝ × ℝ ↦
      smoothedMax 1 (64 * q.2 - q.1) (g₀ (bentSurroundLevel γ q))) ∘ shape :=
  funext fun _ ↦ by
    simp only [Function.comp_apply, bentSurroundMax_def, modelHandle_def, one_mul]

/-- **The smoothed maximum inside the bent hypersurface is smooth**, for `γ ∈ (0, 1 / 100]` and
smooth `g₀`. -/
theorem contDiff_bentSurroundMax (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : ContDiff ℝ ∞ g₀) :
    ContDiff ℝ ∞ (bentSurroundMax k m γ g₀) := by
  rw [bentSurroundMax_eq]
  exact (contDiff_modelHandle 1 64).smoothedMax
    (hg₀.comp ((contDiff_bentSurroundLevel hγ).comp contDiff_shape)) 1

/-- **The model handle function where the function inside the bent hypersurface is not
positive.** For `γ ∈ (0, 1 / 100]` and `p` with `bentSurroundLevel γ (shape p) ≤ 0`,
`64 t - s ≤ 64 γ²` at `p`. -/
theorem modelHandle_le_of_bentSurroundLevel_nonpos (hγ : γ ∈ Ioc 0 (1 / 100))
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : bentSurroundLevel γ (shape p) ≤ 0) : modelHandle k m 1 64 p ≤ 64 * γ ^ 2 := by
  rw [modelHandle_def]
  rcases le_or_gt (γ ^ 2) (shape p).2 with ht | ht
  · rw [bentSurroundLevel_eq_standard hγ (.inl ht)] at hp
    nlinarith [pow_pos hγ.1 2]
  · nlinarith [shape_fst_nonneg p]

/-- **The smoothed maximum inside the bent hypersurface off the bend.** For `γ ∈ (0, 1 / 100]`,
`g₀` monotone with `g₀ (-τ) = -5`, and `p` with `s ≤ 4` and `γ² ≤ t` or `(1 + γ)² ≤ s`,
`bentSurroundMax k m γ g₀ p = bentSurroundReparam τ g₀ (64 t - s)`: there the function inside
the bent hypersurface is `(1 + 64 t - s) / 64`. -/
theorem bentSurroundMax_eq_bentSurroundReparam (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : Monotone g₀)
    (hτ : g₀ (-τ) = -5) {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hs : (shape p).1 ≤ 4) (hp : γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1) :
    bentSurroundMax k m γ g₀ p = bentSurroundReparam τ g₀ (modelHandle k m 1 64 p) := by
  have hq : γ ^ 2 ≤ (shape p).2 ∨ 1 + 16 * γ ^ 2 ≤ (shape p).1 :=
    hp.imp_right fun h ↦ le_trans (by nlinarith [hγ.1, hγ.2]) h
  have hΨ := neg_mul_shape_fst_le_modelHandle (a := 1) (b := 64) (by norm_num) p
  rw [bentSurroundReparam_eq_smoothedMax hg₀ hτ (by linarith), bentSurroundMax_def,
    bentSurroundLevel_eq_standard hγ hq, modelHandle_def]
  ring_nf

/-- **The surrounding function off the bend is the model handle function.** For
`γ ∈ (0, 1 / 100]`, `g₀` monotone with `g₀ (-τ) = -5`, `e` an order isomorphism of `ℝ` equal to
`bentSurroundReparam τ g₀`, and `p` with `s ≤ 4` and `γ² ≤ t` or `(1 + γ)² ≤ s`,
`e⁻¹ (bentSurroundMax k m γ g₀ p) = 64 t - s`. -/
theorem symm_bentSurroundMax_eq_modelHandle (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : Monotone g₀)
    (hτ : g₀ (-τ) = -5) {e : ℝ ≃o ℝ} (he : ⇑e = bentSurroundReparam τ g₀)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 4)
    (hp : γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1) :
    e.symm (bentSurroundMax k m γ g₀ p) = modelHandle k m 1 64 p := by
  rw [bentSurroundMax_eq_bentSurroundReparam hγ hg₀ hτ hs hp, ← he, OrderIso.symm_apply_apply]

/-- **The smoothed maximum inside the bent hypersurface below the collar.** For `g₀` monotone
with `g₀ (-τ) = -5` and `p` with `s ≤ 4` and `bentSurroundLevel γ (shape p) ≤ -τ`,
`bentSurroundMax k m γ g₀ p = 64 t - s`. -/
theorem bentSurroundMax_eq_modelHandle (hg₀ : Monotone g₀) (hτ : g₀ (-τ) = -5)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 4)
    (hp : bentSurroundLevel γ (shape p) ≤ -τ) :
    bentSurroundMax k m γ g₀ p = modelHandle k m 1 64 p := by
  have := hg₀ hp
  have := neg_mul_shape_fst_le_modelHandle (a := 1) (b := 64) (by norm_num) p
  rw [bentSurroundMax_def]
  exact smoothedMax_eq_left one_pos (by linarith)

/-- **The smoothed maximum inside the bent hypersurface near the axis.** For `γ ∈ (0, 1 / 100]`,
`τ ≤ r₀² / 2` with `r₀ = κ₀ δ` the radius of the cylinder of the bent leaf, `g₀` monotone with
`g₀ (-τ) = -5`, and `p` with `s ≤ 4` and `t < r₀² / 2`, `bentSurroundMax k m γ g₀ p = 64 t - s`.
-/
theorem bentSurroundMax_eq_modelHandle_of_lt (hγ : γ ∈ Ioc 0 (1 / 100))
    (hτ₀ : τ ≤ (axisTurnRadius * bentHandleScale γ) ^ 2 / 2) (hg₀ : Monotone g₀)
    (hτ : g₀ (-τ) = -5) {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hs : (shape p).1 ≤ 4) (ht : (shape p).2 < (axisTurnRadius * bentHandleScale γ) ^ 2 / 2) :
    bentSurroundMax k m γ g₀ p = modelHandle k m 1 64 p := by
  have h₀ := axisTurnRadius_mul_bentHandleScale_pos hγ
  have h₁ := axisTurnRadius_mul_bentHandleScale_lt hγ
  have ht' : (shape p).2 < γ ^ 2 / 2 := ht.trans_le (by gcongr)
  refine bentSurroundMax_eq_modelHandle hg₀ hτ hs ?_
  linarith [bentSurroundLevel_le hγ ht']

/-- **The smoothed maximum inside the bent hypersurface is below `g₀ 0` inside.** For
`γ ∈ (0, 1 / 100]`, `g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`, and `p` with
`bentSurroundLevel γ (shape p) < 0`, `bentSurroundMax k m γ g₀ p < g₀ 0`. -/
theorem bentSurroundMax_lt (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : StrictMono g₀)
    (h0 : g₀ 0 = 64 * γ ^ 2 + 2) {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : bentSurroundLevel γ (shape p) < 0) : bentSurroundMax k m γ g₀ p < g₀ 0 := by
  have hΨ := modelHandle_le_of_bentSurroundLevel_nonpos hγ hp.le
  have hg := hg₀ hp
  rw [bentSurroundMax_def]
  rcases le_or_gt (modelHandle k m 1 64 p + 1) (g₀ (bentSurroundLevel γ (shape p))) with h | h
  · rwa [smoothedMax_eq_right one_pos h]
  · have := smoothedMax_le_max_add one_pos (modelHandle k m 1 64 p)
      (g₀ (bentSurroundLevel γ (shape p)))
    have : max (modelHandle k m 1 64 p) (g₀ (bentSurroundLevel γ (shape p))) ≤
        modelHandle k m 1 64 p + 1 := max_le (by linarith) h.le
    linarith

/-- **The smoothed maximum inside the bent hypersurface is `g₀ ∘ bentSurroundLevel γ ∘ shape`
near its level `0`.** For `γ ∈ (0, 1 / 100]`, `g₀` continuous with `g₀ 0 = 64 γ² + 2`, and `p`
with `bentSurroundLevel γ (shape p) = 0`, `bentSurroundMax k m γ g₀` agrees with
`g₀ ∘ bentSurroundLevel γ ∘ shape` near `p`. -/
theorem bentSurroundMax_eventuallyEq_of_eq_zero (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Continuous g₀) (h0 : g₀ 0 = 64 * γ ^ 2 + 2)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : bentSurroundLevel γ (shape p) = 0) :
    bentSurroundMax k m γ g₀ =ᶠ[𝓝 p] g₀ ∘ bentSurroundLevel γ ∘ shape := by
  have hΨ := modelHandle_le_of_bentSurroundLevel_nonpos hγ hp.le
  rw [bentSurroundMax_eq]
  refine smoothedMax_eventuallyEq_right_of_continuousAt one_pos
    (contDiff_modelHandle (n := 0) 1 64).continuous.continuousAt
    (hg₀.comp ((contDiff_bentSurroundLevel hγ).continuous.comp continuous_shape)).continuousAt ?_
  simp only [hp, h0]
  linarith

/-- **The smoothed maximum inside the bent hypersurface is the model handle function below the
collar.** For `γ ∈ (0, 1 / 100]`, `g₀` continuous and strictly monotone with `g₀ (-τ) = -5`, and
`p` with `s ≤ 4` and `bentSurroundLevel γ (shape p) < -τ`, `bentSurroundMax k m γ g₀` agrees with
`modelHandle k m 1 64` near `p`. -/
theorem bentSurroundMax_eventuallyEq_modelHandle (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Continuous g₀) (hg₀' : StrictMono g₀) (hτ : g₀ (-τ) = -5)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 4)
    (hp : bentSurroundLevel γ (shape p) < -τ) :
    bentSurroundMax k m γ g₀ =ᶠ[𝓝 p] modelHandle k m 1 64 := by
  have := hg₀' hp
  have := neg_mul_shape_fst_le_modelHandle (a := 1) (b := 64) (by norm_num) p
  rw [bentSurroundMax_eq]
  refine smoothedMax_eventuallyEq_left_of_continuousAt one_pos
    (contDiff_modelHandle (n := 0) 1 64).continuous.continuousAt
    (hg₀.comp ((contDiff_bentSurroundLevel hγ).continuous.comp continuous_shape)).continuousAt ?_
  linarith

/-- The values of the smoothed maximum inside the bent hypersurface against `g₀ 0`, read off
the sign of the function inside the bent hypersurface. -/
private theorem bentSurroundMax_eq_iff_and_lt_iff (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : StrictMono g₀)
    (h0 : g₀ 0 = 64 * γ ^ 2 + 2) (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (bentSurroundMax k m γ g₀ p = g₀ 0 ↔ bentSurroundLevel γ (shape p) = 0) ∧
      (bentSurroundMax k m γ g₀ p < g₀ 0 ↔ bentSurroundLevel γ (shape p) < 0) := by
  rcases lt_trichotomy (bentSurroundLevel γ (shape p)) 0 with h | h | h
  · have := bentSurroundMax_lt hγ hg₀ h0 h
    exact ⟨iff_of_false this.ne h.ne, iff_of_true this h⟩
  · have : bentSurroundMax k m γ g₀ p = g₀ 0 := by
      rw [bentSurroundMax_def, h]
      exact smoothedMax_eq_right one_pos
        (by linarith [modelHandle_le_of_bentSurroundLevel_nonpos hγ h.le])
    exact ⟨iff_of_true this h, iff_of_false this.not_lt h.not_lt⟩
  · have : g₀ 0 < bentSurroundMax k m γ g₀ p :=
      (hg₀ h).trans_le (le_smoothedMax_right one_pos _ _)
    exact ⟨iff_of_false this.ne' h.ne', iff_of_false this.not_gt h.not_gt⟩

/-- **The smoothed maximum inside the bent hypersurface at `g₀ 0`.** For `γ ∈ (0, 1 / 100]` and
`g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`, `bentSurroundMax k m γ g₀ p = g₀ 0` exactly where
`bentSurroundLevel γ (shape p) = 0`. -/
theorem bentSurroundMax_eq_iff (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : StrictMono g₀)
    (h0 : g₀ 0 = 64 * γ ^ 2 + 2) (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    bentSurroundMax k m γ g₀ p = g₀ 0 ↔ bentSurroundLevel γ (shape p) = 0 :=
  (bentSurroundMax_eq_iff_and_lt_iff hγ hg₀ h0 p).1

/-- **The smoothed maximum inside the bent hypersurface below `g₀ 0`.** For
`γ ∈ (0, 1 / 100]` and `g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`,
`bentSurroundMax k m γ g₀ p < g₀ 0` exactly where `bentSurroundLevel γ (shape p) < 0`. -/
theorem bentSurroundMax_lt_iff (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : StrictMono g₀)
    (h0 : g₀ 0 = 64 * γ ^ 2 + 2) (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    bentSurroundMax k m γ g₀ p < g₀ 0 ↔ bentSurroundLevel γ (shape p) < 0 :=
  (bentSurroundMax_eq_iff_and_lt_iff hγ hg₀ h0 p).2

/-- **The level `-1` of the surrounding function inside the bent hypersurface.** For
`γ ∈ (0, 1 / 100]`, `0 < τ`, `g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`, and `e` an order
isomorphism of `ℝ` equal to `bentSurroundReparam τ g₀`,
`e⁻¹ (bentSurroundMax k m γ g₀ p) = -1` exactly where `bentSurroundLevel γ (shape p) = 0`. -/
theorem symm_bentSurroundMax_eq_neg_one_iff (hγ : γ ∈ Ioc 0 (1 / 100)) (hτ : 0 < τ)
    (hg₀ : StrictMono g₀) (h0 : g₀ 0 = 64 * γ ^ 2 + 2) {e : ℝ ≃o ℝ}
    (he : ⇑e = bentSurroundReparam τ g₀)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    e.symm (bentSurroundMax k m γ g₀ p) = -1 ↔ bentSurroundLevel γ (shape p) = 0 := by
  rw [OrderIso.symm_apply_eq, he, bentSurroundReparam_neg_one hτ (by rw [h0]; positivity)]
  exact bentSurroundMax_eq_iff hγ hg₀ h0 p

/-- **The sublevel `-1` of the surrounding function inside the bent hypersurface.** For
`γ ∈ (0, 1 / 100]`, `0 < τ`, `g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`, and `e` an order
isomorphism of `ℝ` equal to `bentSurroundReparam τ g₀`,
`e⁻¹ (bentSurroundMax k m γ g₀ p) < -1` exactly where `bentSurroundLevel γ (shape p) < 0`. -/
theorem symm_bentSurroundMax_lt_neg_one_iff (hγ : γ ∈ Ioc 0 (1 / 100)) (hτ : 0 < τ)
    (hg₀ : StrictMono g₀) (h0 : g₀ 0 = 64 * γ ^ 2 + 2) {e : ℝ ≃o ℝ}
    (he : ⇑e = bentSurroundReparam τ g₀)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    e.symm (bentSurroundMax k m γ g₀ p) < -1 ↔ bentSurroundLevel γ (shape p) < 0 := by
  rw [OrderIso.symm_apply_lt, he, bentSurroundReparam_neg_one hτ (by rw [h0]; positivity)]
  exact bentSurroundMax_lt_iff hγ hg₀ h0 p

/-- **The core lies inside the bent hypersurface.** For `γ ∈ (0, 1 / 100]`, the function inside
the bent hypersurface is negative on the model disc: there `t = 0`, below the cylinder. -/
theorem bentSurroundLevel_shape_modelDisc_neg (hγ : γ ∈ Ioc 0 (1 / 100))
    (x : EuclideanSpace ℝ (Fin k)) : bentSurroundLevel γ (shape (modelDisc k m x)) < 0 := by
  have h₀ := axisTurnRadius_mul_bentHandleScale_pos hγ
  have h := bentSurroundLevel_le hγ (q := shape (modelDisc k m x))
    (by simpa [shape_modelDisc] using half_pos (pow_pos hγ.1 2))
  rw [shape_modelDisc] at h ⊢
  nlinarith

/-- **The surrounding function is below `-1` on the core.** For `γ ∈ (0, 1 / 100]`, `0 < τ`,
`g₀` strictly monotone with `g₀ 0 = 64 γ² + 2`, and `e` an order isomorphism of `ℝ` equal to
`bentSurroundReparam τ g₀`, `e⁻¹ (bentSurroundMax k m γ g₀ (ι₀ x)) < -1` for every `x`. -/
theorem symm_bentSurroundMax_modelDisc_lt_neg_one (hγ : γ ∈ Ioc 0 (1 / 100)) (hτ : 0 < τ)
    (hg₀ : StrictMono g₀) (h0 : g₀ 0 = 64 * γ ^ 2 + 2) {e : ℝ ≃o ℝ}
    (he : ⇑e = bentSurroundReparam τ g₀) (x : EuclideanSpace ℝ (Fin k)) :
    e.symm (bentSurroundMax k m γ g₀ (modelDisc k m x)) < -1 :=
  (symm_bentSurroundMax_lt_neg_one_iff hγ hτ hg₀ h0 he _).2
    (bentSurroundLevel_shape_modelDisc_neg hγ x)

/-- **The smoothed maximum inside the bent hypersurface is differentiable**, for
`γ ∈ (0, 1 / 100]` and differentiable `g₀`. -/
theorem differentiable_bentSurroundMax (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : Differentiable ℝ g₀) :
    Differentiable ℝ (bentSurroundMax k m γ g₀) := by
  rw [bentSurroundMax_eq]
  exact ((contDiff_modelHandle (n := 1) 1 64).differentiable one_ne_zero).smoothedMax
    (hg₀.comp (((contDiff_bentSurroundLevel hγ).comp contDiff_shape).differentiable (by simp))) 1

/-- **The smoothed maximum inside the bent hypersurface does not increase in `s`, in the shape
plane.** For `γ ∈ (0, 1 / 100]` and `g₀` differentiable with `0 ≤ g₀'` everywhere, the
differential of `H (s, t) = smoothedMax 1 (64 t - s) (g₀ (bentSurroundLevel γ (s, t)))` at every
`q` is nonpositive on `(1, 0)`. -/
theorem fderiv_smoothedMax_bentSurroundLevel_apply_one_zero_nonpos (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Differentiable ℝ g₀) (hg₀' : ∀ y, 0 ≤ deriv g₀ y) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ smoothedMax 1 (64 * q.2 - q.1) (g₀ (bentSurroundLevel γ q))) q
      (1, 0) ≤ 0 := by
  have hL := ((contDiff_bentSurroundLevel hγ).differentiable (by simp) q).hasFDerivAt
  refine fderiv_smoothedMax_apply_nonpos
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 64).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
    ((hg₀ _).hasDerivAt.comp_hasFDerivAt q hL) ?_ ?_
  · simp
  · simpa only [smul_apply, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (hg₀' _)
      (fderiv_bentSurroundLevel_apply_one_zero_nonpos hγ q)

/-- **The smoothed maximum inside the bent hypersurface increases in `t` where `s ≤ 1`, in the
shape plane.** For `γ ∈ (0, 1 / 100]`, `g₀` differentiable with `0 < g₀'` everywhere, and `q`
with `q.1 ≤ 1`, the differential of
`H (s, t) = smoothedMax 1 (64 t - s) (g₀ (bentSurroundLevel γ (s, t)))` at `q` is positive on
`(0, 1)`. -/
theorem fderiv_smoothedMax_bentSurroundLevel_apply_zero_one_pos (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Differentiable ℝ g₀) (hg₀' : ∀ y, 0 < deriv g₀ y) {q : ℝ × ℝ} (hq : q.1 ≤ 1) :
    0 < fderiv ℝ (fun q : ℝ × ℝ ↦ smoothedMax 1 (64 * q.2 - q.1) (g₀ (bentSurroundLevel γ q)))
      q (0, 1) := by
  have hL := ((contDiff_bentSurroundLevel hγ).differentiable (by simp) q).hasFDerivAt
  refine fderiv_smoothedMax_apply_pos
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 64).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
    ((hg₀ _).hasDerivAt.comp_hasFDerivAt q hL) ?_ ?_
  · simp
  · simpa only [smul_apply, smul_eq_mul] using mul_pos (hg₀' _)
      (one_pos.trans_le (one_le_fderiv_bentSurroundLevel_apply_zero_one hγ hq))

/-- The function of the shape plane whose composite with `shape` is `bentSurroundMax k m γ g₀`
is differentiable, for `γ ∈ (0, 1 / 100]` and differentiable `g₀`. -/
theorem differentiable_smoothedMax_bentSurroundLevel (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Differentiable ℝ g₀) :
    Differentiable ℝ fun q : ℝ × ℝ ↦ smoothedMax 1 (64 * q.2 - q.1) (g₀ (bentSurroundLevel γ q)) :=
  ((differentiable_snd.const_mul 64).sub differentiable_fst).smoothedMax
    (hg₀.comp ((contDiff_bentSurroundLevel hγ).differentiable (by simp))) 1

/-- **The smoothed maximum inside the bent hypersurface does not increase along the real
part.** For `γ ∈ (0, 1 / 100]` and `g₀` differentiable with `0 ≤ g₀'` everywhere, the
differential of `bentSurroundMax k m γ g₀` at every `p` is nonpositive on the real part
`ι₀ (π₀ p)` of `p`. -/
theorem fderiv_bentSurroundMax_apply_modelDisc_modelDiscProj_nonpos (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Differentiable ℝ g₀) (hg₀' : ∀ y, 0 ≤ deriv g₀ y)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (bentSurroundMax k m γ g₀) p (modelDisc k m (modelDiscProj k m p)) ≤ 0 := by
  rw [bentSurroundMax_eq_comp_shape,
    fderiv_comp_shape_apply (differentiable_smoothedMax_bentSurroundLevel hγ hg₀ _),
    fderiv_shape_apply_modelDisc_modelDiscProj,
    show ((2 * (shape p).1, 0) : ℝ × ℝ) = (2 * (shape p).1) • ((1, 0) : ℝ × ℝ) by simp,
    map_smul, smul_eq_mul]
  have hs : 0 ≤ (shape p).1 := shape_fst_nonneg p
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (fderiv_smoothedMax_bentSurroundLevel_apply_one_zero_nonpos hγ hg₀ hg₀' _)

/-- **The smoothed maximum inside the bent hypersurface increases off the real part where
`s ≤ 1`.** For `γ ∈ (0, 1 / 100]`, `g₀` differentiable with `0 < g₀'` everywhere, and `p` with
`s ≤ 1` and `t > 0`, the differential of `bentSurroundMax k m γ g₀` at `p` is positive on
`p - ι₀ (π₀ p)`. -/
theorem fderiv_bentSurroundMax_apply_sub_modelDisc_modelDiscProj_pos (hγ : γ ∈ Ioc 0 (1 / 100))
    (hg₀ : Differentiable ℝ g₀) (hg₀' : ∀ y, 0 < deriv g₀ y)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 1)
    (ht : 0 < (shape p).2) :
    0 < fderiv ℝ (bentSurroundMax k m γ g₀) p (p - modelDisc k m (modelDiscProj k m p)) := by
  rw [bentSurroundMax_eq_comp_shape,
    fderiv_comp_shape_apply (differentiable_smoothedMax_bentSurroundLevel hγ hg₀ _),
    fderiv_shape_apply_sub_modelDisc_modelDiscProj,
    show ((0, 2 * (shape p).2) : ℝ × ℝ) = (2 * (shape p).2) • ((0, 1) : ℝ × ℝ) by simp,
    map_smul, smul_eq_mul]
  exact mul_pos (by positivity)
    (fderiv_smoothedMax_bentSurroundLevel_apply_zero_one_pos hγ hg₀ hg₀' hs)

/-- **The smoothed maximum inside the bent hypersurface has no critical point where the function
inside the bent hypersurface vanishes.** For `γ ∈ (0, 1 / 100]` and `g₀` differentiable with
`0 < g₀'` everywhere and `g₀ 0 = 64 γ² + 2`, the differential of `bentSurroundMax k m γ g₀`
does not vanish at any `p` where `bentSurroundLevel γ (shape p) = 0`. -/
theorem fderiv_bentSurroundMax_ne_zero (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : Differentiable ℝ g₀)
    (hg₀' : ∀ y, 0 < deriv g₀ y) (h0 : g₀ 0 = 64 * γ ^ 2 + 2)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hl : bentSurroundLevel γ (shape p) = 0) :
    fderiv ℝ (bentSurroundMax k m γ g₀) p ≠ 0 := by
  -- Near `p` the smoothed maximum is `g₀ ∘ bentHandleLevel γ ∘ shape`, whose derivative in `t`
  -- at `shape p` is `g₀' 0 > 0`, and `t > 0` there.
  have hev := bentSurroundLevel_eventuallyEq hγ (hl.trans_le (by positivity))
  have hHd : DifferentiableAt ℝ (bentHandleLevel γ) (shape p) :=
    (contDiff_bentHandleLevel hγ).differentiable (by simp) _
  rw [((bentSurroundMax_eventuallyEq_of_eq_zero hγ hg₀.continuous h0 hl).trans
    ((hev.fun_comp g₀).comp_tendsto continuous_shape.continuousAt)).fderiv_eq]
  have hH0 : bentHandleLevel γ (shape p) = 0 := hev.eq_of_nhds ▸ hl
  refine fderiv_comp_shape_ne_zero (H := g₀ ∘ bentHandleLevel γ)
    ((hg₀ _).comp _ hHd) ?_ ?_
  · rw [bentHandleLevel_eq_zero_iff] at hH0
    rw [← hH0]
    exact pow_pos (bentHandleLeaf_pos hγ _) 2
  · rw [fderiv_comp _ (hg₀ _) hHd, ContinuousLinearMap.comp_apply,
      fderiv_bentHandleLevel_apply hγ, hH0, mul_zero, sub_zero, fderiv_apply_one_eq_deriv]
    simpa using (hg₀' 0).ne'

/-- **The critical points of the smoothed maximum inside the bent hypersurface.** For
`γ ∈ (0, 1 / 100]`, `τ < r₀²` with `r₀ = κ₀ δ` the radius of the cylinder of the bent leaf, and
`g₀` differentiable with `0 < g₀'` everywhere and `g₀ (-τ) = -5`, every critical point `p` of
`bentSurroundMax k m γ g₀` with `s ≤ 4` at which `bentSurroundLevel γ (shape p) ≤ 0` is `0`. -/
theorem eq_zero_of_fderiv_bentSurroundMax_eq_zero (hγ : γ ∈ Ioc 0 (1 / 100))
    (hτr : τ < (axisTurnRadius * bentHandleScale γ) ^ 2) (hg₀ : Differentiable ℝ g₀)
    (hg₀' : ∀ y, 0 < deriv g₀ y) (hτg : g₀ (-τ) = -5)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 4)
    (hl : bentSurroundLevel γ (shape p) ≤ 0)
    (hd : fderiv ℝ (bentSurroundMax k m γ g₀) p = 0) : p = 0 := by
  -- Where `ℓ p < -τ`, the smoothed maximum is the model handle function near `p`, whose only
  -- critical point is `0`.
  rcases lt_or_ge (bentSurroundLevel γ (shape p)) (-τ) with hlτ | hlτ
  · rw [(bentSurroundMax_eventuallyEq_modelHandle hγ hg₀.continuous
      (strictMono_of_deriv_pos hg₀') hτg hs hlτ).fderiv_eq,
      ← TauCeti.mem_criticalPoints_iff_fderiv_eq_zero,
      criticalPoints_modelHandle one_pos (by norm_num)] at hd
    exact hd
  -- Otherwise it is `H ∘ shape` near `p`, where the derivative of `H` in `t` is a convex
  -- combination of `64` and of a value of `g₀'`, hence positive, and `t ≥ r₀² - τ > 0`.
  exfalso
  have hev := bentSurroundLevel_eventuallyEq hγ (hl.trans (by positivity))
  set H : ℝ × ℝ → ℝ := fun q ↦ smoothedMax 1 (64 * q.2 - 1 * q.1) (g₀ (bentHandleLevel γ q))
  have hF : bentSurroundMax k m γ g₀ =ᶠ[𝓝 p] H ∘ shape := by
    filter_upwards [hev.comp_tendsto continuous_shape.continuousAt] with x hx
    simp only [Function.comp_apply] at hx
    simp only [H, Function.comp_apply, bentSurroundMax_def, modelHandle_def, hx]
  have hHd : DifferentiableAt ℝ (bentHandleLevel γ) (shape p) :=
    (contDiff_bentHandleLevel hγ).differentiable (by simp) _
  have hf := ((hasFDerivAt_snd (𝕜 := ℝ) (p := shape p)).const_mul 64).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := shape p)).const_mul 1)
  have hg := (hg₀ _).hasDerivAt.comp_hasFDerivAt (shape p) hHd.hasFDerivAt
  refine absurd (hF.fderiv_eq.symm.trans hd)
    (fderiv_comp_shape_ne_zero (hf.differentiableAt.smoothedMax hg.differentiableAt 1) ?_ ?_)
  · have hb := hev.eq_of_nhds ▸ hlτ
    have hr := axisTurnRadius_mul_le_bentHandleLeaf hγ √(shape p).1
    have hr₀ := (axisTurnRadius_mul_bentHandleScale_pos hγ).le
    rw [bentHandleLevel_def] at hb
    nlinarith
  · refine (fderiv_smoothedMax_apply_pos (v := ((0 : ℝ), (1 : ℝ))) hf hg ?_ ?_).ne'
    · simp
    · simpa [fderiv_bentHandleLevel_apply hγ] using hg₀' (bentHandleLevel γ (shape p))

/-- **The level `-1` of the surrounding function inside the bent hypersurface is regular.** For
`γ ∈ (0, 1 / 100]`, `0 < τ`, `g₀` differentiable with `0 < g₀'` everywhere and
`g₀ 0 = 64 γ² + 2`, and `e` an order isomorphism of `ℝ` equal to `bentSurroundReparam τ g₀` whose
inverse has nowhere vanishing derivative, the differential of
`e⁻¹ ∘ bentSurroundMax k m γ g₀` does not vanish at any `p` where this function is `-1`. -/
theorem fderiv_symm_bentSurroundMax_ne_zero (hγ : γ ∈ Ioc 0 (1 / 100)) (hτ : 0 < τ)
    (hg₀ : Differentiable ℝ g₀) (hg₀' : ∀ y, 0 < deriv g₀ y) (h0 : g₀ 0 = 64 * γ ^ 2 + 2)
    {e : ℝ ≃o ℝ} (he : ⇑e = bentSurroundReparam τ g₀) (hes' : ∀ y, deriv e.symm y ≠ 0)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : e.symm (bentSurroundMax k m γ g₀ p) = -1) :
    fderiv ℝ (⇑e.symm ∘ bentSurroundMax k m γ g₀) p ≠ 0 :=
  (TauCeti.fderiv_scalar_comp_eq_zero_iff (differentiable_bentSurroundMax hγ hg₀ p)
    (hes' _)).not.2 (fderiv_bentSurroundMax_ne_zero hγ hg₀ hg₀' h0
      ((symm_bentSurroundMax_eq_neg_one_iff hγ hτ (strictMono_of_deriv_pos hg₀') h0 he p).1 hp))

/-- **The critical points of the surrounding function inside the bent hypersurface.** For
`γ ∈ (0, 1 / 100]`, `0 < τ < r₀²` with `r₀ = κ₀ δ` the radius of the cylinder of the bent leaf,
`g₀` differentiable with `0 < g₀'` everywhere, `g₀ (-τ) = -5` and `g₀ 0 = 64 γ² + 2`, and `e`
an order isomorphism of `ℝ` equal to `bentSurroundReparam τ g₀` whose inverse has nowhere
vanishing derivative, every critical point `p` of `e⁻¹ ∘ bentSurroundMax k m γ g₀`
with `s ≤ 4` at which this function is at most `-1` is `0`. -/
theorem eq_zero_of_fderiv_symm_bentSurroundMax_eq_zero (hγ : γ ∈ Ioc 0 (1 / 100)) (hτ : 0 < τ)
    (hτr : τ < (axisTurnRadius * bentHandleScale γ) ^ 2) (hg₀ : Differentiable ℝ g₀)
    (hg₀' : ∀ y, 0 < deriv g₀ y) (hτg : g₀ (-τ) = -5) (h0 : g₀ 0 = 64 * γ ^ 2 + 2)
    {e : ℝ ≃o ℝ} (he : ⇑e = bentSurroundReparam τ g₀) (hes' : ∀ y, deriv e.symm y ≠ 0)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 ≤ 4)
    (hp : e.symm (bentSurroundMax k m γ g₀ p) ≤ -1)
    (hd : fderiv ℝ (⇑e.symm ∘ bentSurroundMax k m γ g₀) p = 0) : p = 0 := by
  have hm := strictMono_of_deriv_pos hg₀'
  refine eq_zero_of_fderiv_bentSurroundMax_eq_zero hγ hτr hg₀ hg₀' hτg hs ?_
    ((TauCeti.fderiv_scalar_comp_eq_zero_iff (differentiable_bentSurroundMax hγ hg₀ p)
      (hes' _)).1 hd)
  rcases hp.lt_or_eq with h | h
  · exact ((symm_bentSurroundMax_lt_neg_one_iff hγ hτ hm h0 he p).1 h).le
  · exact ((symm_bentSurroundMax_eq_neg_one_iff hγ hτ hm h0 he p).1 h).le

end SmoothedMax

/-! ### The function inside the bent hypersurface, read on the manifold -/

section Manifold

open TauCeti Metric Manifold

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable {γ τ : ℝ} {g₀ : ℝ → ℝ} in
/-- **The smoothed maximum inside the bent hypersurface, read through a partial
diffeomorphism.** Let `γ ∈ (0, 1 / 100]`, let `g₀` be smooth and strictly increasing with
`g₀ (-τ) = -5`, and let `Φ` be a smooth partial diffeomorphism from `ℂᵏ × ℂᵐ` to `M`. Let `p`
in the source of `Φ` have `s ≤ 4`, let `Ψst ∘ Φ⁻¹` be strictly plurisubharmonic at `Φ p`, for
`Ψst = modelHandle k m 1 64`, and, if `-τ ≤ ℓ p` for `ℓ = bentSurroundLevel γ ∘ shape`, let also
`g₀ ∘ ℓ ∘ Φ⁻¹` be. Then `bentSurroundMax k m γ g₀ ∘ Φ⁻¹` is strictly plurisubharmonic at `Φ p`:
below the collar `ℓ ≥ -τ` it is `Ψst ∘ Φ⁻¹` near `Φ p`, and otherwise the smoothed maximum of the
two. -/
theorem isManifoldStrictlyPlurisubharmonicAt_bentSurroundMax_comp_symm
    (hγ : γ ∈ Ioc 0 (1 / 100)) (hg₀ : ContDiff ℝ ∞ g₀) (hg₀m : StrictMono g₀)
    (hτ : g₀ (-τ) = -5)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : p ∈ Φ.source)
    (hs : (shape p).1 ≤ 4)
    (hst : IsManifoldStrictlyPlurisubharmonicAt E (modelHandle k m 1 64 ∘ Φ.symm) (Φ p))
    (hg : -τ ≤ bentSurroundLevel γ (shape p) →
      IsManifoldStrictlyPlurisubharmonicAt E (g₀ ∘ bentSurroundLevel γ ∘ shape ∘ Φ.symm) (Φ p)) :
    IsManifoldStrictlyPlurisubharmonicAt E (bentSurroundMax k m γ g₀ ∘ Φ.symm) (Φ p) := by
  have hx : Φ p ∈ Φ.target := Φ.map_source hp
  have hcomp {f : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
      (hf : ContDiff ℝ ∞ f) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f ∘ Φ.symm) (Φ p) :=
    (hf.of_le (by simp)).contMDiff.contMDiffAt.comp _
      ((Φ.symm.contMDiffAt hx).of_le (by simp))
  rcases lt_or_ge (bentSurroundLevel γ (shape p)) (-τ) with hlt | hge
  · -- Below the collar, `bentSurroundMax = Ψst` near `p`.
    have hT : Tendsto Φ.symm (𝓝 (Φ p)) (𝓝 p) := by
      simpa only [ContinuousAt, Φ.left_inv hp] using (Φ.symm.contMDiffAt hx).continuousAt
    exact hst.congr_of_eventuallyEq
      ((bentSurroundMax_eventuallyEq_modelHandle hγ hg₀.continuous hg₀m hτ hs hlt).comp_tendsto hT)
  · -- On the collar, both pieces are strictly plurisubharmonic at `Φ p`.
    have hF : bentSurroundMax k m γ g₀ ∘ Φ.symm = fun y ↦ smoothedMax 1
        ((modelHandle k m 1 64 ∘ Φ.symm) y) ((g₀ ∘ bentSurroundLevel γ ∘ shape ∘ Φ.symm) y) :=
      funext fun y ↦ bentSurroundMax_def γ g₀ _
    rw [hF]
    exact hst.smoothedMax zero_le_one (hg hge) (hcomp (contDiff_modelHandle 1 64))
      (hcomp (hg₀.comp ((contDiff_bentSurroundLevel hγ).comp contDiff_shape)))

/-- **The function inside the bent hypersurface, read through a chart along the core.** Let
`Φ` be a smooth partial diffeomorphism from `ℂᵏ × ℂᵐ` to `M` that is holomorphic to order
`N ≥ 8` along the core (`IsHolomorphicToOrderAlongCore`). Then there is `γ₀ ∈ (0, 1 / 100]` such
that for `0 < γ < γ₀` the handle `H γ = {p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in the source of
`Φ`, and there are smooth `Ψ` on `ℂᵏ × ℂᵐ` and `g : ℝ → ℝ` with `g' > 0` and `g'' ≥ 0` such
that, with `Ψst = modelHandle k m 1 64` and `(s, t) = shape p`:
* `g ∘ Ψ ∘ Φ⁻¹` is strictly plurisubharmonic at `Φ p` for every `p ∈ H γ` with `Ψ p ≤ -1`;
* `Ψ = Ψst` where `s ≤ 4` and `γ² ≤ t` or `(1 + γ)² ≤ s`;
* the only critical point of `Ψ` in `H γ` at which `Ψ ≤ -1` is `0`;
* `Ψ < -1` on the image of the closed unit ball under `modelDisc k m`;
* the differential of `Ψ` at every `p` is nonpositive on the real part `ι₀ (π₀ p)` of `p`, and
  positive on `p - ι₀ (π₀ p)` where `s ≤ 1` and `t > 0`;
* there are a smooth `e` with `e' > 0` and `t₀ > 0` such that `Ψ = e ∘ Ψst` where `s ≤ 4` and
  `t < t₀`. -/
theorem exists_modelSurround_comp_modelChart_symm [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) 2 M] [IsManifold 𝓘(ℝ, E) ∞ M] {N : ℕ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 8 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) (1 / 100), ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∃ (Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ) (g : ℝ → ℝ),
        ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
        (∀ y, 0 ≤ iteratedDeriv 2 g y) ∧
        (∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → Ψ p ≤ -1 →
          IsManifoldStrictlyPlurisubharmonicAt E (g ∘ Ψ ∘ Φ.symm) (Φ p)) ∧
        (∀ p, (shape p).1 ≤ 4 → γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1 →
          Ψ p = modelHandle k m 1 64 p) ∧
        (∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → Ψ p ≤ -1 →
          fderiv ℝ Ψ p = 0 → p = 0) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Ψ (modelDisc k m x) < -1) ∧
        (∀ p, fderiv ℝ Ψ p (modelDisc k m (modelDiscProj k m p)) ≤ 0) ∧
        (∀ p, (shape p).1 ≤ 1 → 0 < (shape p).2 →
          0 < fderiv ℝ Ψ p (p - modelDisc k m (modelDiscProj k m p))) ∧
        ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ y, 0 < deriv e y) ∧ ∃ t₀ > 0, ∀ p,
          (shape p).1 ≤ 4 → (shape p).2 < t₀ → Ψ p = e (modelHandle k m 1 64 p) := by
  -- Step 1: the constants that do not depend on `γ`.
  obtain ⟨c, hc, hmargin⟩ := exists_isLeviPosLevelMarginAt_bentSurroundLevel
  obtain ⟨γ₁, hγ₁, hlev⟩ :=
    isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt Φ hΦ hc
      (N₀ := 6) (by omega)
  obtain ⟨γ₂, hγ₂, hst⟩ :=
    exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm Φ hΦ
      (by omega) (a := 1) (b := 64) (by norm_num) (by norm_num)
  refine ⟨min (min γ₁ γ₂) (1 / 100),
    ⟨lt_min (lt_min hγ₁.1 hγ₂.1) (by norm_num), min_le_right _ _⟩, fun γ hγ ↦ ?_⟩
  have hγ' : γ ∈ Ioc 0 (1 / 100) := ⟨hγ.1, hγ.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hHΦ, hlev⟩ :=
    hlev γ ⟨hγ.1, hγ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hstγ := (hst γ ⟨hγ.1, hγ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩).2 0
  refine ⟨hHΦ, ?_⟩
  set H := {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
    (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}
  have hs4 {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
      (hs : (shape p).1 ≤ (1 + γ) ^ 2) : (shape p).1 ≤ 4 :=
    hs.trans (by nlinarith [hγ'.1, hγ'.2])
  set ℓ := bentSurroundLevel γ ∘ shape (k := k) (m := m)
  have hℓ : ContDiff ℝ ∞ ℓ := (contDiff_bentSurroundLevel hγ').comp contDiff_shape
  -- Step 2: a convex function `exp (A ℓ)` read through `Φ` is strictly plurisubharmonic on the
  -- collar `|ℓ| ≤ τ₁` of the leaf in `H γ`.
  obtain ⟨A, hA, τ₁, hτ₁, hO⟩ :=
    exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact Φ
      (isCompact_setOfPred_shape_le _ _) hHΦ (hℓ.of_le (by simp)) fun p ⟨ht, hs⟩ hp0 ↦
      hlev p ht hs ℓ (hℓ.of_le (by simp)) (hmargin hγ' p hp0 ht hs)
  -- Step 3: the width `τ` of the collar.
  set r₀ := axisTurnRadius * bentHandleScale γ
  have hr₀ : 0 < r₀ := axisTurnRadius_mul_bentHandleScale_pos hγ'
  set τ := min (min (r₀ ^ 2 / 4) (1 / 64)) τ₁
  have hτ0 : 0 < τ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hτr : τ ≤ r₀ ^ 2 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ3 : τ < 3 / 64 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hττ₁ : τ ≤ τ₁ := min_le_right _ _
  -- Step 4: the convex function `g₀ = κ + l exp (A y)` with `g₀ (-τ) = -5` and
  -- `g₀ 0 = 64 γ² + 2`.
  have hE : Real.exp (A * -τ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  set l := (64 * γ ^ 2 + 7) / (1 - Real.exp (A * -τ))
  have hl : 0 < l := div_pos (by positivity) (by linarith)
  set κ := -5 - l * Real.exp (A * -τ) with hκdef
  set g₀ : ℝ → ℝ := fun y ↦ κ + l * Real.exp (A * y) with hg₀def
  have hg₀τ : g₀ (-τ) = -5 := by simp only [hg₀def, hκdef]; ring
  have hg₀0 : g₀ 0 = 64 * γ ^ 2 + 2 := by
    have hne : 1 - Real.exp (A * -τ) ≠ 0 := (sub_pos.2 hE).ne'
    have hl1 : l * (1 - Real.exp (A * -τ)) = 64 * γ ^ 2 + 7 := div_mul_cancel₀ _ hne
    simp only [hg₀def, hκdef, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hg₀s : ContDiff ℝ ∞ g₀ := by fun_prop
  have hg₀m : StrictMono g₀ := strictMono_const_add_mul_exp hl hA
  have hg₀d : ∀ y, 0 < deriv g₀ y := fun y ↦ by
    rw [hg₀def, deriv_const_add_mul_exp]
    positivity
  have hg₀D : Differentiable ℝ g₀ := hg₀s.differentiable (by simp)
  -- Step 5: the smoothed maximum `F` of `Ψst` and `g₀ ∘ ℓ`, and the reparametrization `e`.
  obtain ⟨e, he, hed, hes, h1, h2, hes'⟩ := exists_orderIso_bentSurroundReparam hτ3 hg₀s
    ((convexOn_const_add_mul_exp hl.le).subset (subset_univ _) (convex_Ici _)) hg₀τ
  set F := bentSurroundMax k m γ g₀ with hFdef
  have hes'' : ∀ y, deriv e.symm y ≠ 0 := fun y ↦ (hes' y).ne'
  have hdΨ (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      fderiv ℝ (⇑e.symm ∘ F) p v = deriv e.symm (F p) * fderiv ℝ F p v := by
    rw [fderiv_scalar_comp (hes.differentiable (by simp) _)
      (differentiable_bentSurroundMax hγ' hg₀D p), ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, mul_comm]
  refine ⟨⇑e.symm ∘ F, e, hes.comp (contDiff_bentSurroundMax hγ' hg₀s), hed,
    fun y ↦ one_pos.trans_le (h1 y), h2, fun p ht hs hp ↦ ?_,
    fun p hs hp ↦ symm_bentSurroundMax_eq_modelHandle hγ' hg₀m.monotone hg₀τ he hs hp,
    fun p _ hs hp hd ↦ eq_zero_of_fderiv_symm_bentSurroundMax_eq_zero hγ' hτ0
      (by nlinarith) hg₀D hg₀d hg₀τ hg₀0 he hes'' (hs4 hs) hp hd,
    fun x _ ↦ symm_bentSurroundMax_modelDisc_lt_neg_one hγ' hτ0 hg₀m hg₀0 he x,
    fun p ↦ by
      rw [hdΨ]
      exact mul_nonpos_of_nonneg_of_nonpos (hes' _).le
        (fderiv_bentSurroundMax_apply_modelDisc_modelDiscProj_nonpos hγ' hg₀D
          (fun y ↦ (hg₀d y).le) p),
    fun p hs ht ↦ by
      rw [hdΨ]
      exact mul_pos (hes' _)
        (fderiv_bentSurroundMax_apply_sub_modelDisc_modelDiscProj_pos hγ' hg₀D hg₀d hs ht),
    ⇑e.symm, hes, hes', r₀ ^ 2 / 2, by positivity, fun p hs ht ↦ ?_⟩
  swap
  · rw [Function.comp_apply, hFdef,
      bentSurroundMax_eq_modelHandle_of_lt hγ' (by linarith) hg₀m.monotone hg₀τ hs ht]
  -- Step 6: strict plurisubharmonicity, where `ℓ ≤ 0`; on the collar, `g₀ ∘ ℓ ∘ Φ⁻¹` is
  -- an increasing affine function of `exp (A ℓ) ∘ Φ⁻¹`.
  have hgF : ⇑e ∘ (⇑e.symm ∘ F) ∘ Φ.symm = F ∘ Φ.symm := funext fun _ ↦ e.apply_symm_apply _
  have hlp : ℓ p ≤ 0 := by
    rcases hp.lt_or_eq with h | h
    · exact ((symm_bentSurroundMax_lt_neg_one_iff hγ' hτ0 hg₀m hg₀0 he p).1 h).le
    · exact ((symm_bentSurroundMax_eq_neg_one_iff hγ' hτ0 hg₀m hg₀0 he p).1 h).le
  have hpΦ : p ∈ Φ.source := hHΦ ⟨ht, hs⟩
  rw [hgF]
  refine isManifoldStrictlyPlurisubharmonicAt_bentSurroundMax_comp_symm hγ' hg₀s hg₀m hg₀τ Φ hpΦ
    (hs4 hs) (by simpa using hstγ p ht hs) fun hge ↦ ?_
  have hx : Φ p ∈ Φ.target := Φ.map_source hpΦ
  have hℓp : ℓ p = bentSurroundLevel γ (shape p) := rfl
  have := (hO p ⟨ht, hs⟩ (abs_le.2 ⟨by linarith, by linarith⟩)).scalar_comp
    (φ := fun z ↦ κ + l * z) (by fun_prop)
    ((((by fun_prop : ContDiff ℝ ∞ fun y ↦ Real.exp (A * y)).comp hℓ).of_le
      (by simp)).contMDiff.contMDiffAt.comp _
      ((Φ.symm.contMDiffAt hx).of_le (by simp)))
    (by simp [hl]) (by simp [iteratedDeriv_succ])
  exact this

end Manifold

end SymplecticGeometry

end
