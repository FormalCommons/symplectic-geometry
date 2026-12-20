/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Congruence and linear isometries for `ApproximatesLinearOn`

Mathlib's predicate `ApproximatesLinearOn f f' s c` says that
`‖f x - f y - f' (x - y)‖ ≤ c * ‖x - y‖` for all `x, y ∈ s`. This file adds three ways to move
such an estimate to another map:

* `ApproximatesLinearOn.congr`: replace `f` by a map that agrees with it on `s`;
* `ApproximatesLinearOn.linearIsometry_comp`: compose on the left with a linear isometry `e'`,
  which replaces `f'` by `e' ∘ f'`;
* `ApproximatesLinearOn.comp_linearIsometry`: compose on the right with a linear isometry `e`,
  which replaces `f'` by `f' ∘ e` and `s` by its preimage under `e`.

Since the constant `c` does not change, conjugating by linear isometry equivalences, such as
`LinearIsometryEquiv.prodComm` for `Prod.swap`, keeps the estimate.
-/

public section

open Set

namespace ApproximatesLinearOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {f g : E → F} {f' : E →L[𝕜] F} {s : Set E} {c : NNReal}

/-- A map that agrees on `s` with a map approximating `f'` on `s` approximates `f'` on `s`, with
the same constant. -/
theorem congr (hf : ApproximatesLinearOn f f' s c) (h : EqOn f g s) :
    ApproximatesLinearOn g f' s c := fun x hx y hy ↦ by
  rw [← h hx, ← h hy]
  exact hf _ hx _ hy

/-- Composing on the left with a linear isometry `e'` keeps the estimate: `e' ∘ f` approximates
`e' ∘ f'` on `s`, with the same constant. -/
theorem linearIsometry_comp (hf : ApproximatesLinearOn f f' s c) (e' : F →ₗᵢ[𝕜] H) :
    ApproximatesLinearOn (e' ∘ f) (e'.toContinuousLinearMap.comp f') s c := fun x hx y hy ↦ by
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← map_sub, e'.norm_map] using hf _ hx _ hy

/-- Composing on the right with a linear isometry `e` keeps the estimate: `f ∘ e` approximates
`f' ∘ e` on the preimage of `s` under `e`, with the same constant. -/
theorem comp_linearIsometry (hf : ApproximatesLinearOn f f' s c) (e : G →ₗᵢ[𝕜] E) :
    ApproximatesLinearOn (f ∘ e) (f'.comp e.toContinuousLinearMap) (e ⁻¹' s) c :=
  fun x hx y hy ↦ by
    have h := hf _ hx _ hy
    rw [← map_sub, e.norm_map] at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_sub] using h

end ApproximatesLinearOn

end
