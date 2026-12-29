/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.RCLike.Extend

/-!
# Kernel and modulus of the `𝕜`-linear extension of a real functional

Let `F` be a topological vector space over an `RCLike` field `𝕜`, `ℓ : StrongDual ℝ F` a real
functional and `λ = StrongDual.extendRCLike ℓ` its `𝕜`-linear extension, with real part `ℓ` and
imaginary part `-ℓ (I • ·)`. This file computes the modulus of `λ v` and the kernel of `λ` in
terms of `ℓ`, and splits each vector into a vector of that kernel and a multiple of a fixed vector
`n` with `λ n = 1`. Over `ℂ`, the kernel of `λ` is the set of complex tangencies of `ℓ`: the
vectors `v` with `ℓ v = 0` and `ℓ (I • v) = 0`.

The norm bounds on such a vector `n` are in
`SymplecticGeometry/Analysis/Normed/Module/RCLike/Extend.lean`.

## Main results

* `StrongDual.sq_norm_extendRCLike_apply`: `‖λ v‖ ^ 2 = ℓ v ^ 2 + ℓ (I • v) ^ 2`.
* `StrongDual.extendRCLike_apply_eq_zero_iff`: `λ v = 0` exactly when `ℓ v = 0` and
  `ℓ (I • v) = 0`.
* `StrongDual.extendRCLike_apply_sub_smul_eq_zero`: if `λ n = 1`, then `λ (v - λ v • n) = 0` for
  every `v`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2, on complex tangencies of hypersurfaces.
-/

public section

namespace StrongDual

variable {𝕜 F : Type*} [RCLike 𝕜] [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
  [ContinuousConstSMul 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The squared modulus of the `𝕜`-linear extension of a real functional `ℓ` at `v` is
`ℓ v ^ 2 + ℓ (I • v) ^ 2`. -/
theorem sq_norm_extendRCLike_apply (ℓ : StrongDual ℝ F) (v : F) :
    ‖(ℓ.extendRCLike : StrongDual 𝕜 F) v‖ ^ 2 = ℓ v ^ 2 + ℓ ((RCLike.I : 𝕜) • v) ^ 2 := by
  rw [RCLike.norm_sq_eq_def (K := 𝕜), re_extendRCLike_apply, im_extendRCLike_apply]
  ring

/-- The `𝕜`-linear extension of a real functional `ℓ` vanishes at `v` exactly when
`ℓ v = 0` and `ℓ (I • v) = 0`. -/
theorem extendRCLike_apply_eq_zero_iff (ℓ : StrongDual ℝ F) (v : F) :
    (ℓ.extendRCLike : StrongDual 𝕜 F) v = 0 ↔ ℓ v = 0 ∧ ℓ ((RCLike.I : 𝕜) • v) = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, sq_norm_extendRCLike_apply,
    add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- If the `𝕜`-linear extension `λ` of a real functional `ℓ` takes the value `1` at `n`, then
`λ (v - λ v • n) = 0` for every `v`. -/
theorem extendRCLike_apply_sub_smul_eq_zero (ℓ : StrongDual ℝ F) {n : F}
    (hn : (ℓ.extendRCLike : StrongDual 𝕜 F) n = 1) (v : F) :
    (ℓ.extendRCLike : StrongDual 𝕜 F) (v - (ℓ.extendRCLike : StrongDual 𝕜 F) v • n) = 0 := by
  rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

end StrongDual

end
