/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import SymplecticGeometry.Analysis.Calculus.ContDiff.Approximation

/-!
# Smooth paths of complex automorphisms, constant near their ends

For a finite-dimensional complex normed space `F`, any two invertible continuous linear maps
`g₀ g₁ : F →L[ℂ] F` are joined by a smooth curve `γ : ℝ → F →L[ℂ] F` of invertible maps that
is `g₀` for `t ≤ 0` and `g₁` for `1 ≤ t`
(`ContinuousLinearMap.exists_contDiff_isUnit_of_nonpos_of_one_le`). With `g₀ = 1`, this is the
path that corrects a frame along `[0, 1]` so that it closes up smoothly.

The group of units is path connected by Tau Ceti's
`TauCeti.instPathConnectedSpaceUnitsContinuousLinearMap`, and the units of the complete normed
ring `F →L[ℂ] F` form an open set (`Units.isOpen`), so
`JoinedIn.exists_contDiff_mem_of_nonpos_of_one_le` applies.
-/

public section

open scoped ContDiff

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Smooth paths of complex automorphisms.** Any two invertible continuous linear
endomorphisms `g₀`, `g₁` of a finite-dimensional complex normed space `F` are joined by a smooth
curve `γ : ℝ → F →L[ℂ] F` of invertible maps, with `γ t = g₀` for `t ≤ 0` and `γ t = g₁` for
`1 ≤ t`. This includes `F` of dimension zero. -/
theorem exists_contDiff_isUnit_of_nonpos_of_one_le (g₀ g₁ : (F →L[ℂ] F)ˣ) :
    ∃ γ : ℝ → F →L[ℂ] F, ContDiff ℝ ∞ γ ∧ (∀ t, IsUnit (γ t)) ∧
      (∀ t ≤ 0, γ t = g₀) ∧ ∀ t, 1 ≤ t → γ t = g₁ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have h : JoinedIn {x : F →L[ℂ] F | IsUnit x} (g₀ : F →L[ℂ] F) g₁ :=
    ⟨(PathConnectedSpace.somePath g₀ g₁).map Units.continuous_val,
      fun t ↦ Units.isUnit _⟩
  exact h.exists_contDiff_mem_of_nonpos_of_one_le Units.isOpen

end ContinuousLinearMap
