/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of maps of locally constant norm

If a map `f` from a real normed space to a real inner product space has derivative `f'` at `x`
and `‖f‖` is constant near `x`, then `f' v` is orthogonal to `f x` for every `v`
(`HasFDerivAt.inner_apply_eq_zero_of_eventually_norm_eq`): differentiate `‖f‖ ^ 2`, whose
derivative is `2 ⟪f x, f' ·⟫` by Mathlib's `HasFDerivAt.norm_sq`. This is the form, for a map
between vector spaces, of Tau Ceti's `TauCeti.inner_mvfderiv_eq_zero_of_eventually_norm_eq` on
manifolds, whose proof it follows; it needs no manifold derivatives.
-/

public section

open Filter
open scoped InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- If `f` has derivative `f'` at `x` and `‖f y‖ = c` for `y` near `x`, then `f' v` is orthogonal
to `f x` for every `v`. -/
theorem HasFDerivAt.inner_apply_eq_zero_of_eventually_norm_eq {f : E → F} {f' : E →L[ℝ] F}
    {x : E} {c : ℝ} (hf : HasFDerivAt f f' x) (h : ∀ᶠ y in 𝓝 x, ‖f y‖ = c) (v : E) :
    ⟪f x, f' v⟫_ℝ = 0 := by
  have hc : (fun y ↦ ‖f y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ c ^ 2 := h.mono fun y hy ↦ congrArg (· ^ 2) hy
  have hv := congrArg (· v) (hf.norm_sq.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hc))
  simpa using hv

end
