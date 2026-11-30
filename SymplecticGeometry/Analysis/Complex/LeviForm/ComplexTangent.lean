/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex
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

end
