/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Normed.Module.RCLike.Extend
import SymplecticGeometry.Analysis.RCLike.Extend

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
  has it;
* `TauCeti.exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le`: a vector `v` with `df_x v = 0`
  and `df_x (i v)` small is close to a complex tangency `v₀`, whose Levi diagonal exceeds that of
  `v` by at most a multiple of `‖D²f(x)‖ ‖v‖²`. The vector `v₀` is `v` minus a complex multiple
  of a vector at which the `ℂ`-linear extension of `df_x` is `1`
  (`StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le`).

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

/-- **A complex tangency near an almost tangent vector.** Let `ℓ = df_x`, and let `v` be a vector
with `ℓ v = 0` and `|ℓ (i v)| ≤ ‖ℓ‖ ε ‖v‖`, where `4 ε ≤ 1`. Then some complex tangency `v₀` of
the level of `f` through `x` has `‖v‖ / 2 ≤ ‖v₀‖`, and the real part of the Levi diagonal of `f`
at `x` drops by at most `5 ε ‖D²f(x)‖ ‖v‖² / 2` from `v₀` to `v`. -/
theorem _root_.TauCeti.exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le {v : V} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : 4 * ε ≤ 1) (hv : fderiv ℝ f x v = 0)
    (hIv : |fderiv ℝ f x (Complex.I • v)| ≤ ‖fderiv ℝ f x‖ * (ε * ‖v‖)) :
    ∃ v₀ : V, fderiv ℝ f x v₀ = 0 ∧ fderiv ℝ f x (Complex.I • v₀) = 0 ∧ ‖v‖ / 2 ≤ ‖v₀‖ ∧
      (leviForm f x v₀ v₀).re - 5 / 2 * ε * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 ≤
        (leviForm f x v v).re := by
  set ℓ := fderiv ℝ f x
  set n := ‖v‖
  have hn : 0 ≤ n := norm_nonneg v
  -- The `ℂ`-linear extension of `ℓ` is small at `v`, so `v` is near its kernel.
  have hlam : ‖(StrongDual.extendRCLike ℓ : StrongDual ℂ V) v‖ ≤ ‖ℓ‖ * (ε * n) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [StrongDual.sq_norm_extendRCLike_apply, hv, RCLike.I_to_complex, zero_pow two_ne_zero,
      zero_add]
    exact sq_le_sq.2 (hIv.trans (le_abs_self _))
  obtain ⟨v₀, hv₀, hvv₀⟩ :=
    StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le ℓ (by positivity) hlam
  rw [StrongDual.extendRCLike_apply_eq_zero_iff, RCLike.I_to_complex] at hv₀
  have h₁ := norm_sub_norm_le v (v - v₀)
  have h₂ := norm_sub_le v (v - v₀)
  rw [sub_sub_cancel] at h₁ h₂
  have hεn : 4 * ε * n ≤ n := by nlinarith
  refine ⟨v₀, hv₀.1, hv₀.2, by linarith, ?_⟩
  -- The move from `v₀` to `v`.
  have hmove := (abs_le.1 (abs_re_leviForm_apply_self_sub_apply_self_le f x v v₀)).1
  have h₃ : ‖fderiv ℝ (fderiv ℝ f) x‖ * (n + ‖v₀‖) * ‖v - v₀‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ * (5 / 2 * n) * (2 * (ε * n)) := by
    gcongr
    linarith
  linarith

end SymplecticGeometry

end
