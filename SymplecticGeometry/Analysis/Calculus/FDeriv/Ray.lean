/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives along the rays through the origin

For a map `f : E → F` and a vector `x : E`, the restriction of `f` to the line through `0` and `x`
is `s ↦ f (s • x)`. If `f` has derivative `L` at `t • x`, this restriction has derivative `L x`
at `t` (`HasFDerivAt.hasDerivAt_comp_smul_const`), by the chain rule. Mathlib's
`HasFDerivAt.apply_self_eq_smul_of_eventuallyEq` and Tau Ceti's
`TauCeti.iteratedFDeriv_two_self_eq_smul_of_eventuallyEq` take the same step inside their proofs.

For a real function `τ : F → ℝ` on a real normed space, the same rule gives the derivative of
`s ↦ s * τ (s • u)` at `s`: it is `τ y + dτ_y y` for `y = s • u`
(`SymplecticGeometry.hasDerivAt_mul_apply_smul`). If `0 < τ y + dτ_y y` for every `y`, this
function is therefore strictly increasing on every line through `0`
(`SymplecticGeometry.strictMono_mul_apply_smul`), and comparing its values at `0` and `1` shows
that `τ` is positive (`SymplecticGeometry.pos_of_forall_add_fderiv_pos`). These facts serve the
radial rescalings `x ↦ τ x • x` of `SymplecticGeometry/Geometry/Manifold/Diffeomorph/Radial.lean`,
the reparametrization of a ball along its rays in Step 2 of the proof of Theorem 8.5 of
[CieliebakEliashberg2012].

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5.
-/

public section

section HasFDerivAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `f` has derivative `L` at `t • x`, then `s ↦ f (s • x)` has derivative `L x` at `t`. -/
theorem HasFDerivAt.hasDerivAt_comp_smul_const {f : E → F} {L : E →L[𝕜] F} {x : E} {t : 𝕜}
    (hf : HasFDerivAt f L (t • x)) : HasDerivAt (fun s : 𝕜 ↦ f (s • x)) (L x) t := by
  simpa [Function.comp_def] using hf.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)

end HasFDerivAt

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : F → ℝ}

/-- If `τ` is differentiable at `y = s • u`, the derivative of `s ↦ s * τ (s • u)` at `s` is
`τ y + dτ_y y`. -/
theorem hasDerivAt_mul_apply_smul {u : F} {s : ℝ} (hτ : DifferentiableAt ℝ τ (s • u)) :
    HasDerivAt (fun s : ℝ ↦ s * τ (s • u)) (τ (s • u) + fderiv ℝ τ (s • u) (s • u)) s := by
  convert (hasDerivAt_id' s).mul hτ.hasFDerivAt.hasDerivAt_comp_smul_const using 1
  simp [map_smul]

/-- If `0 < τ y + dτ_y y` for every `y`, then for each `u` the function `s ↦ s * τ (s • u)` is
strictly increasing: its derivative at `s` is `τ y + dτ_y y` with `y = s • u`. -/
theorem strictMono_mul_apply_smul (hτ : Differentiable ℝ τ)
    (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) (u : F) :
    StrictMono fun s : ℝ ↦ s * τ (s • u) :=
  strictMono_of_hasDerivAt_pos (fun _ ↦ hasDerivAt_mul_apply_smul (hτ _)) fun _ ↦ hd _

/-- If `τ` is differentiable and `0 < τ y + dτ_y y` for every `y`, then `τ` is positive. -/
theorem pos_of_forall_add_fderiv_pos (hτ : Differentiable ℝ τ)
    (hd : ∀ x, 0 < τ x + fderiv ℝ τ x x) (x : F) : 0 < τ x := by
  simpa using strictMono_mul_apply_smul hτ hd x zero_lt_one

end SymplecticGeometry

end
