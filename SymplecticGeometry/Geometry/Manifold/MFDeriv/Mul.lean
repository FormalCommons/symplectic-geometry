/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The derivative of a family of square roots of a constant

For a map `f : M → F'` from a manifold to a normed algebra whose square `f y * f y` is a constant
`c` near `x`, the derivative of `f` at `x` anticommutes with `f x`
(`HasMFDerivAt.apply_mul_eq_neg_mul_apply`): differentiating `f * f = c` by the product
rule gives `f' * f x + f x * f' = 0`. For `F' = E →L[𝕜] E`, whose product is composition, and
`c = -1`, this says that the derivative of a family of complex structures on `E`, such as an
almost complex structure read in a trivialization and moving with a parameter, anticommutes with
the structure.

`mul_mfderiv_add_mfderiv_mul_eq_zero` says the same for `mfderiv`, with no differentiability
hypothesis, since `mfderiv` is `0` where `f` is not differentiable.

These are the manifold analogues of Tau Ceti's `TauCeti.mul_fderiv_add_fderiv_mul_eq_zero`, for
maps on a normed space, and their proofs follow that one: Mathlib's product rule
`HasMFDerivAt.mul'` for maps into a normed algebra, with the uniqueness of derivatives, and for
the `mfderiv` form a case split on differentiability. On a manifold, such as a space of parameters
on which an almost complex structure depends, the derivative is `mfderiv`.
-/

public section

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedRing F'] [NormedAlgebra 𝕜 F']

/-- **The derivative of a square root of a constant anticommutes with it.** If `f : M → F'`,
into a normed algebra, has derivative `f'` at `x` and `f y * f y = c` for `y` near `x`, then
`f' v * f x = -(f x * f' v)` for every tangent vector `v` at `x`. For `F' = E →L[𝕜] E` and
`c = -1`, the derivative of a family of complex structures anticommutes with the structure. -/
theorem HasMFDerivAt.apply_mul_eq_neg_mul_apply {f : M → F'} {x : M} {c : F'}
    {f' : TangentSpace I x →L[𝕜] F'} (hf : HasMFDerivAt I 𝓘(𝕜, F') f x f')
    (h : ∀ᶠ y in 𝓝 x, f y * f y = c) (v : TangentSpace I x) :
    f' v * f x = -(f x * f' v) := by
  -- The product rule, and the derivative `0` of the constant `f * f`, are both derivatives
  -- of `f * f` at `x`.
  have hmul := hf.mul' hf
  have hc : HasMFDerivAt I 𝓘(𝕜, F') (f * f) x 0 :=
    (hasMFDerivAt_const c x).congr_of_eventuallyEq h
  have h0 := congrArg (fun L ↦ L v) (hmul.mfderiv.symm.trans hc.mfderiv)
  simp only [Pi.mul_apply, zero_apply] at h0
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h0)

/-- **The derivative of a square root of a constant anticommutes with it**, for `mfderiv`. If
`f : M → F'`, into a normed algebra, satisfies `f y * f y = c` for `y` near `x`, then
`f x * mfderiv f x v + mfderiv f x v * f x = 0` for every tangent vector `v` at `x`. No
differentiability is assumed: where `f` is not differentiable, `mfderiv` is `0`. -/
theorem mul_mfderiv_add_mfderiv_mul_eq_zero {f : M → F'} {x : M} {c : F'}
    (h : ∀ᶠ y in 𝓝 x, f y * f y = c) (v : TangentSpace I x) :
    f x * (show F' from mfderiv I 𝓘(𝕜, F') f x v) +
      (show F' from mfderiv I 𝓘(𝕜, F') f x v) * f x = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F') f x
  · exact (add_comm _ _).trans
      (eq_neg_iff_add_eq_zero.1 (hf.hasMFDerivAt.apply_mul_eq_neg_mul_apply h v))
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (congrArg₂ (· + ·) (mul_zero (f x)) (zero_mul (f x))).trans (add_zero 0)
