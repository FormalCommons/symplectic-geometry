/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic

/-!
# Derivatives of products and inverses

For functions `f g : E → 𝔸` from a normed space to a normed algebra, which need not be
commutative, this file bounds the operator norm of the second derivative of `y ↦ f y * g y` at a
point: `‖D²(f * g)(x)‖ ≤ ‖f x‖ ‖D²g(x)‖ + ‖D²f(x)‖ ‖g x‖ + 2 ‖Df(x)‖ ‖Dg(x)‖`
(`SymplecticGeometry.norm_fderiv_fderiv_mul_le`). This is the case `n = 2` of Tau Ceti's Leibniz
bound at a point, `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt`, for the
multiplication `ContinuousLinearMap.mul 𝕜 𝔸`, written for curried second derivatives with
`TauCeti.norm_fderiv_fderiv`. The bound on the first derivative is Tau Ceti's
`TauCeti.norm_fderiv_mul_le`.

It also bounds the derivative of the inverse of a function into a normed division algebra:
`‖D(f⁻¹)(x)‖ ≤ ‖(f x)⁻¹‖² ‖Df(x)‖` where `f x ≠ 0` (`SymplecticGeometry.norm_fderiv_inv_le`),
from Mathlib's `fderiv_inv'`.

Finally, a derivative within a set of a family whose square is constant on the set anticommutes
with the family, where derivatives within the set are unique
(`HasFDerivWithinAt.mul_apply_add_apply_mul_eq_zero`). It is the version within a set of Tau
Ceti's `TauCeti.mul_fderiv_add_fderiv_mul_eq_zero`, whose proof it adapts. For a family of
almost complex structures over a set of parameters on which derivatives within it are unique,
such as a convex set with nonempty interior like a simplex, it says that the derivatives of the
family anticommute with it.
-/

public section

open scoped Topology

namespace SymplecticGeometry

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f g : E → 𝔸} {x : E}

/-- **The second derivative of a product.** For `f` and `g` of class `C²` at `x`, the second
derivative of `y ↦ f y * g y` at `x` has norm at most
`‖f x‖ ‖D²g(x)‖ + ‖D²f(x)‖ ‖g x‖ + 2 ‖Df(x)‖ ‖Dg(x)‖`. -/
theorem norm_fderiv_fderiv_mul_le (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    ‖fderiv 𝕜 (fderiv 𝕜 (fun y ↦ f y * g y)) x‖ ≤
      ‖f x‖ * ‖fderiv 𝕜 (fderiv 𝕜 g) x‖ + ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ * ‖g x‖ +
        2 * (‖fderiv 𝕜 f x‖ * ‖fderiv 𝕜 g x‖) := by
  have h := (ContinuousLinearMap.mul 𝕜 𝔸).norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt
    hf hg (n := 2) le_rfl
  simp only [ContinuousLinearMap.mul_apply', Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, ← TauCeti.norm_fderiv_fderiv,
    Nat.cast_ofNat, Nat.cast_one, zero_add, one_mul, Nat.reduceAdd, Nat.reduceSub,
    Nat.sub_zero, Nat.add_one_sub_one] at h
  have hB := ContinuousLinearMap.opNorm_mul_le 𝕜 𝔸
  refine (h.trans (mul_le_of_le_one_left (by positivity) hB)).trans_eq ?_
  ring

/-- **The derivative of an inverse.** For `f` into a normed division algebra, differentiable at
`x` with `f x ≠ 0`, the derivative of `y ↦ (f y)⁻¹` at `x` has norm at most
`‖(f x)⁻¹‖² ‖Df(x)‖`. -/
theorem norm_fderiv_inv_le {R : Type*} [NormedDivisionRing R] [NormedAlgebra 𝕜 R] {f : E → R}
    (hf : DifferentiableAt 𝕜 f x) (hx : f x ≠ 0) :
    ‖fderiv 𝕜 (fun y ↦ (f y)⁻¹) x‖ ≤ ‖(f x)⁻¹‖ ^ 2 * ‖fderiv 𝕜 f x‖ := by
  rw [← Function.comp_def (Inv.inv : R → R), fderiv_comp x (differentiableAt_inv hx) hf,
    fderiv_inv' hx]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg, sq]
  gcongr
  exact ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _

end SymplecticGeometry

/-- **Derivatives of a family with constant square anticommute with it, within a set.** If
`f y * f y = c` for `y ∈ s` near `x ∈ s`, `f` has derivative `f'` within `s` at `x`, and
derivatives within `s` at `x` are unique, then `f x * f' v + f' v * f x = 0` for every `v`. -/
theorem HasFDerivWithinAt.mul_apply_add_apply_mul_eq_zero {𝕜 E 𝔸 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] {f : E → 𝔸} {f' : E →L[𝕜] 𝔸} {s : Set E} {x : E} {c : 𝔸}
    (hf : HasFDerivWithinAt f f' s x) (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s)
    (h : ∀ᶠ y in 𝓝[s] x, f y * f y = c) (v : E) :
    f x * f' v + f' v * f x = 0 := by
  -- The square has derivative `f x • f' + f' <• f x` by the product rule, and `0` since it is
  -- constant near `x` within `s`.
  have hc : HasFDerivWithinAt (fun y ↦ f y * f y) (0 : E →L[𝕜] 𝔸) s x :=
    (Filter.EventuallyEq.hasFDerivWithinAt_iff_of_mem (f₁ := fun _ ↦ c) h hx).2
      (hasFDerivWithinAt_const c x s)
  simpa using congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hs.eq (hf.mul' hf) hc)

end
