/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Derivatives of a field of linear maps applied to vectors

For a field `c : E → F →L[𝕜] G` of continuous linear maps, differentiable at `x`, and a fixed
vector `v`, the derivative at `x` of `y ↦ c y v` is the derivative of `c` at `x` flipped and
applied to `v` (Mathlib's `fderiv_clm_apply`). Since flipping preserves the operator norm, its norm
is at most `‖fderiv 𝕜 c x‖ * ‖v‖`. Tau Ceti's `TauCeti.fderiv_clm_apply_const_apply` gives the
pointwise form of the identity behind this bound. When `c` takes values in `𝕜`-linear maps and
is differentiated over a subfield `𝕜'`, such as complex-linear maps differentiated over `ℝ`,
`DifferentiableAt.fderiv_clm_apply_const_apply` gives that identity.

For a field `c` of continuous bilinear maps and maps `A`, `B`, all `C²` at `x`, with
`A x = 0` and `B x = 0`, the second derivative of `y ↦ c y (A y) (B y)` at `x` sees only the
terms of second order in `(A, B)`: it is `(u, v) ↦ c x (A' u) (B' v) + c x (A' v) (B' u)`, with
`A' = fderiv 𝕜 A x` and `B' = fderiv 𝕜 B x`. The derivatives of `c` drop out, since each is
multiplied by a value of `A` or `B` at `x`. The first derivative vanishes there as soon as `c`
and `A` are continuous and `B` is differentiable at `x`.

## Main results

* `SymplecticGeometry.norm_fderiv_clm_apply_const_le`: the bound
  `‖fderiv 𝕜 (fun y ↦ c y v) x‖ ≤ ‖fderiv 𝕜 c x‖ * ‖v‖`.
* `DifferentiableAt.fderiv_clm_apply_const_apply`: for `c` into `𝕜`-linear maps, differentiable
  over `𝕜'`, the `𝕜'`-derivative of `y ↦ c y v` in the direction `a` is `Dc(x) a v`.
* `SymplecticGeometry.hasFDerivAt_bilin_zero_of_eq_zero` and
  `SymplecticGeometry.fderiv_bilin_eq_zero_of_eq_zero`: the derivative of `y ↦ c y (A y) (B y)`
  vanishes at a common zero of `A` and `B`.
* `SymplecticGeometry.fderiv_fderiv_bilin_apply_of_eq_zero`: the second derivative of
  `y ↦ c y (A y) (B y)` at a common zero of `A` and `B`.
-/

public section

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If a field `c` of continuous linear maps is differentiable at `x`, then for each fixed vector
`v` the derivative at `x` of `y ↦ c y v` has norm at most `‖fderiv 𝕜 c x‖ * ‖v‖`. -/
theorem norm_fderiv_clm_apply_const_le {c : E → F →L[𝕜] G} {x : E}
    (hc : DifferentiableAt 𝕜 c x) (v : F) :
    ‖fderiv 𝕜 (fun y ↦ c y v) x‖ ≤ ‖fderiv 𝕜 c x‖ * ‖v‖ := by
  rw [fderiv_clm_apply hc (differentiableAt_const v), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ← ContinuousLinearMap.opNorm_flip (fderiv 𝕜 c x)]
  exact (fderiv 𝕜 c x).flip.le_opNorm v

section Bilin

open Topology

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- For a field `c` of continuous bilinear maps and maps `A` and `B` with `A x = 0` and
`B x = 0`, where `c` and `A` are continuous at `x` and `B` is differentiable at `x`, the map
`y ↦ c y (A y) (B y)` has derivative `0` at `x`. -/
theorem hasFDerivAt_bilin_zero_of_eq_zero {c : E → F →L[𝕜] G →L[𝕜] F'} {A : E → F}
    {B : E → G} {x : E} (hc : ContinuousAt c x) (hA : ContinuousAt A x)
    (hB : DifferentiableAt 𝕜 B x) (hA0 : A x = 0) (hB0 : B x = 0) :
    HasFDerivAt (fun y ↦ c y (A y) (B y)) (0 : E →L[𝕜] F') x := by
  have h := HasFDerivWithinAt.clm_apply_of_eq_zero (s := Set.univ)
    (hc.clm_apply hA).continuousWithinAt hB.hasFDerivAt.hasFDerivWithinAt hB0
  rwa [hasFDerivWithinAt_univ, hA0, map_zero, ContinuousLinearMap.zero_comp] at h

/-- For a field `c` of continuous bilinear maps and maps `A` and `B` with `A x = 0` and
`B x = 0`, where `c` and `A` are continuous at `x` and `B` is differentiable at `x`, the
derivative of `y ↦ c y (A y) (B y)` vanishes at `x`. -/
theorem fderiv_bilin_eq_zero_of_eq_zero {c : E → F →L[𝕜] G →L[𝕜] F'} {A : E → F} {B : E → G}
    {x : E} (hc : ContinuousAt c x) (hA : ContinuousAt A x) (hB : DifferentiableAt 𝕜 B x)
    (hA0 : A x = 0) (hB0 : B x = 0) :
    fderiv 𝕜 (fun y ↦ c y (A y) (B y)) x = 0 :=
  (hasFDerivAt_bilin_zero_of_eq_zero hc hA hB hA0 hB0).fderiv

/-- **The second derivative of a bilinear expression at a common zero.** For a field `c` of
continuous bilinear maps and maps `A` and `B`, all `C²` at `x`, with `A x = 0` and `B x = 0`, the
second derivative of `y ↦ c y (A y) (B y)` at `x` is
`(u, v) ↦ c x (A' u) (B' v) + c x (A' v) (B' u)`, where `A'` and `B'` are the derivatives of `A`
and `B` at `x`. -/
theorem fderiv_fderiv_bilin_apply_of_eq_zero {c : E → F →L[𝕜] G →L[𝕜] F'} {A : E → F}
    {B : E → G} {x : E} (hc : ContDiffAt 𝕜 2 c x) (hA : ContDiffAt 𝕜 2 A x)
    (hB : ContDiffAt 𝕜 2 B x) (hA0 : A x = 0) (hB0 : B x = 0) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ c y (A y) (B y)) x u v =
      c x (fderiv 𝕜 A x u) (fderiv 𝕜 B x v) + c x (fderiv 𝕜 A x v) (fderiv 𝕜 B x u) := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 c y ∧ DifferentiableAt 𝕜 A y ∧
      DifferentiableAt 𝕜 B y := by
    filter_upwards [hc.eventually (by simp), hA.eventually (by simp), hB.eventually (by simp)]
      with y hcy hAy hBy
    exact ⟨hcy.differentiableAt (by simp), hAy.differentiableAt (by simp),
      hBy.differentiableAt (by simp)⟩
  have hc' : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 c y v) x :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hA' : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 A y v) x :=
    ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hB' : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 B y v) x :=
    ((hB.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  -- Near `x`, the derivative in the direction `v` is given by the product rule.
  have heq : (fun y ↦ fderiv 𝕜 (fun y ↦ c y (A y) (B y)) y v) =ᶠ[𝓝 x] fun y ↦
      fderiv 𝕜 c y v (A y) (B y) + c y (fderiv 𝕜 A y v) (B y) + c y (A y) (fderiv 𝕜 B y v) :=
    hev.mono fun y ⟨hcy, hAy, hBy⟩ ↦ TauCeti.fderiv_bilin_apply hcy hAy hBy v
  have hcd := hc.differentiableAt (by simp)
  have hAd := hA.differentiableAt (by simp)
  have hBd := hB.differentiableAt (by simp)
  have hg : ContDiffAt 𝕜 2 (fun y ↦ c y (A y) (B y)) x := (hc.clm_apply hA).clm_apply hB
  rw [← TauCeti.fderiv_clm_apply_const_apply
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)),
    heq.fderiv_eq, fderiv_fun_add ((hc'.clm_apply hAd).clm_apply hBd |>.fun_add
      ((hcd.clm_apply hA').clm_apply hBd)) ((hcd.clm_apply hAd).clm_apply hB'),
    fderiv_fun_add ((hc'.clm_apply hAd).clm_apply hBd) ((hcd.clm_apply hA').clm_apply hBd)]
  simp only [add_apply, TauCeti.fderiv_bilin_apply hc' hAd hBd,
    TauCeti.fderiv_bilin_apply hcd hA' hBd, TauCeti.fderiv_bilin_apply hcd hAd hB',
    hA0, hB0, map_zero, zero_apply, zero_add, add_zero]
  abel

end Bilin

end SymplecticGeometry

/-- The derivative over `𝕜'` of `y ↦ T y v`, for a map `T` into `𝕜`-linear maps that is
differentiable over a subfield `𝕜'` of `𝕜`, is the derivative of `T` applied to `v`. -/
theorem DifferentiableAt.fderiv_clm_apply_const_apply {𝕜' 𝕜 V E W : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜' V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace 𝕜' W] [IsScalarTower 𝕜' 𝕜 W]
    {T : V → E →L[𝕜] W} {x : V} (hT : DifferentiableAt 𝕜' T x) (v : E) (a : V) :
    fderiv 𝕜' (fun y ↦ T y v) x a = fderiv 𝕜' T x a v := by
  have h := ((ContinuousLinearMap.apply 𝕜 W v).restrictScalars 𝕜').fderiv_comp_left hT
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply]

end
