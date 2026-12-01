/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic

/-!
# Positivity of the Levi form on the complex tangencies of a level

For a real function `f` on a complex normed space `V` and a point `x`, the complex tangencies of
the level of `f` through `x` are the vectors `v` with `df_x v = 0` and `df_x (i v) = 0`. The
predicate `SymplecticGeometry.IsLeviPosLevelAt f x` says that the real part of the Levi form
`TauCeti.leviForm f x` is positive on each nonzero such `v`. Where `df_x ≠ 0` and `f` is `C²`,
this is the strict `i`-convexity of that level at `x`, read through the defining function `f`.

* `SymplecticGeometry.IsLeviPosLevelAt.congr_of_eventuallyEq`: it depends only on the germ of
  `f` at `x`, by Tau Ceti's `TauCeti.leviForm_congr_of_eventuallyEq`;
* `SymplecticGeometry.isLeviPosLevelAt_add_const_iff`,
  `SymplecticGeometry.isLeviPosLevelAt_const_add_iff`: it does not change when a constant is
  added to `f`;
* `TauCeti.IsStrictlyPlurisubharmonicAt.isLeviPosLevelAt`: a strictly plurisubharmonic function
  has it.

For a real covector `ℓ` on `V` with complex-linear extension `λ = StrongDual.extendRCLike ℓ`:

* `StrongDual.sq_norm_extendRCLike_apply`: `‖λ v‖ ^ 2 = ℓ v ^ 2 + ℓ (i v) ^ 2`;
* `StrongDual.extendRCLike_apply_eq_zero_iff`: the kernel of `λ` is the set of complex
  tangencies of `ℓ`;
* `StrongDual.exists_extendRCLike_apply_eq_one_norm_le`: if `ℓ ≠ 0`, some `n` has `λ n = 1` and
  `‖n‖ ≤ 2 / ‖ℓ‖`;
* `StrongDual.apply_sub_extendRCLike_smul_eq_zero`: for such `n`, `v - λ v • n` is a complex
  tangency of `ℓ`, which splits each vector into a complex tangency and a multiple of `n`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2, on the Levi form of a hypersurface.
-/

public section

namespace SymplecticGeometry

open Filter Topology TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℝ} {x : V}

/-- The Levi form of `f : V → ℝ` at `x` is **positive on the complex tangencies of the level** of
`f` through `x`: its real part is positive on each nonzero `v` with `df_x v = 0` and
`df_x (i v) = 0`. -/
def IsLeviPosLevelAt (f : V → ℝ) (x : V) : Prop :=
  ∀ v : V, v ≠ 0 → fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
    0 < (leviForm f x v v).re

theorem isLeviPosLevelAt_iff :
    IsLeviPosLevelAt f x ↔ ∀ v : V, v ≠ 0 → fderiv ℝ f x v = 0 →
      fderiv ℝ f x (Complex.I • v) = 0 → 0 < (leviForm f x v v).re :=
  Iff.rfl

/-- Positivity of the Levi form on the complex tangencies of the level through `x` passes to a
function that agrees with `f` near `x`. -/
theorem IsLeviPosLevelAt.congr_of_eventuallyEq (hf : IsLeviPosLevelAt f x) (h : g =ᶠ[𝓝 x] f) :
    IsLeviPosLevelAt g x := by
  rw [isLeviPosLevelAt_iff, h.fderiv_eq, leviForm_congr_of_eventuallyEq h]
  exact hf

/-- Adding a constant on the right does not change whether the Levi form is positive on the
complex tangencies of the level. -/
@[simp]
theorem isLeviPosLevelAt_add_const_iff (c : ℝ) :
    IsLeviPosLevelAt (fun y ↦ f y + c) x ↔ IsLeviPosLevelAt f x := by
  simp only [isLeviPosLevelAt_iff, fderiv_add_const, leviForm_add_const]

/-- Adding a constant on the left does not change whether the Levi form is positive on the
complex tangencies of the level. -/
@[simp]
theorem isLeviPosLevelAt_const_add_iff (c : ℝ) :
    IsLeviPosLevelAt (fun y ↦ c + f y) x ↔ IsLeviPosLevelAt f x := by
  simp only [isLeviPosLevelAt_iff, fderiv_const_add, leviForm_const_add]

/-- A strictly plurisubharmonic function has positive Levi form on the complex tangencies of its
level. -/
theorem _root_.TauCeti.IsStrictlyPlurisubharmonicAt.isLeviPosLevelAt
    (hf : IsStrictlyPlurisubharmonicAt f x) : IsLeviPosLevelAt f x :=
  isLeviPosLevelAt_iff.2 fun v hv _ _ ↦ isStrictlyPlurisubharmonicAt_iff.1 hf v hv

end SymplecticGeometry

/-! ### Splitting off the complex tangency of a real covector

For `ℓ : StrongDual ℝ V`, its complex-linear extension `λ = StrongDual.extendRCLike ℓ` has real
part `ℓ` and imaginary part `-ℓ (i ·)`, so its kernel is the set of complex tangencies of `ℓ`.
A vector `n` with `λ n = 1` splits each `v` as `(v - λ v • n) + λ v • n`, a complex tangency
plus a multiple of `n`, and `n` can be taken of norm at most `2 / ‖ℓ‖`. -/

namespace StrongDual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The squared modulus of the complex-linear extension of a real covector `ℓ` at `v` is
`ℓ v ^ 2 + ℓ (i v) ^ 2`. -/
theorem sq_norm_extendRCLike_apply (ℓ : StrongDual ℝ V) (v : V) :
    ‖(ℓ.extendRCLike : StrongDual ℂ V) v‖ ^ 2 = ℓ v ^ 2 + ℓ (Complex.I • v) ^ 2 := by
  rw [RCLike.norm_sq_eq_def (K := ℂ), re_extendRCLike_apply, im_extendRCLike_apply,
    RCLike.I_to_complex]
  ring

/-- The complex-linear extension of a real covector `ℓ` vanishes at `v` exactly when `v` is a
complex tangency of `ℓ`: `ℓ v = 0` and `ℓ (i v) = 0`. -/
theorem extendRCLike_apply_eq_zero_iff (ℓ : StrongDual ℝ V) (v : V) :
    (ℓ.extendRCLike : StrongDual ℂ V) v = 0 ↔ ℓ v = 0 ∧ ℓ (Complex.I • v) = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, sq_norm_extendRCLike_apply,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- A nonzero real covector `ℓ` has a vector `n` of norm at most `2 / ‖ℓ‖` on which its
complex-linear extension takes the value `1`. -/
theorem exists_extendRCLike_apply_eq_one_norm_le {ℓ : StrongDual ℝ V} (hℓ : ℓ ≠ 0) :
    ∃ n : V, (ℓ.extendRCLike : StrongDual ℂ V) n = 1 ∧ ‖n‖ ≤ 2 / ‖ℓ‖ := by
  set L : StrongDual ℂ V := ℓ.extendRCLike
  have hℓ' : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  obtain ⟨y, hy⟩ := L.exists_mul_lt_of_lt_opNorm (r := ‖ℓ‖ / 2) (by positivity)
    (by rw [norm_extendRCLike]; linarith)
  have hLy : 0 < ‖L y‖ := lt_of_le_of_lt (by positivity) hy
  refine ⟨(L y)⁻¹ • y, by simp [inv_mul_cancel₀ (norm_pos_iff.1 hLy)], ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ hLy, mul_div_assoc', le_div_iff₀ hℓ']
  linarith

/-- If the complex-linear extension `λ` of a real covector `ℓ` takes the value `1` at `n`, then
for every `v` the vector `v - λ v • n` is a complex tangency of `ℓ`. -/
theorem apply_sub_extendRCLike_smul_eq_zero (ℓ : StrongDual ℝ V) {n : V}
    (hn : (ℓ.extendRCLike : StrongDual ℂ V) n = 1) (v : V) :
    ℓ (v - (ℓ.extendRCLike : StrongDual ℂ V) v • n) = 0 ∧
      ℓ (Complex.I • (v - (ℓ.extendRCLike : StrongDual ℂ V) v • n)) = 0 := by
  rw [← extendRCLike_apply_eq_zero_iff, map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

end StrongDual

end
