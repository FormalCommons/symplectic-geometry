/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Connected.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve

/-!
# Smooth curves of units, constant near their ends

Let `R` be a normed ring that is also a real normed space, in which geometric series of elements of
norm less than one are summable (for instance a complete `R`), and whose group of units is
preconnected. Then any two units `g₀ g₁ : Rˣ` are joined by a `C^n` curve `γ : ℝ → R` of units
that equals `g₀` for `t ≤ 0` and `g₁` for `1 ≤ t` (`Units.exists_contDiff_curve`).

The units form an open set (`Units.isOpen`), preconnected as the image of `Rˣ`, so this is the
library's `TauCeti.exists_contMDiff_curve_of_isOpen` in the model space `R`.

For a finite-dimensional complex normed space `F`, the units of `F →L[ℂ] F` are path connected by
Tau Ceti's `TauCeti.instPathConnectedSpaceUnitsContinuousLinearMap`, so the theorem applies to
`R = F →L[ℂ] F` by instance inference: smooth paths of complex automorphisms, constant near their
ends.
-/

public section

open scoped Manifold

namespace Units

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [HasSummableGeomSeries R]
  [PreconnectedSpace Rˣ]

/-- **Smooth curves of units.** In a normed ring `R` that is a real normed space, has summable
geometric series (for instance is complete) and has preconnected units, any two units `g₀`, `g₁`
are joined by a `C^n` curve `γ : ℝ → R` whose values are all units, with `γ t = g₀` for `t ≤ 0` and
`γ t = g₁` for `1 ≤ t`. -/
theorem exists_contDiff_curve {n : ℕ∞} (g₀ g₁ : Rˣ) :
    ∃ γ : ℝ → R, ContDiff ℝ n γ ∧ (∀ t, IsUnit (γ t)) ∧
      (∀ t ≤ 0, γ t = g₀) ∧ ∀ t, 1 ≤ t → γ t = g₁ := by
  have hc : IsPreconnected {x : R | IsUnit x} := by
    simpa [Set.range, IsUnit] using isPreconnected_range (Units.continuous_val (M := R))
  obtain ⟨γ, hγ, h₀, h₁, hU⟩ := TauCeti.exists_contMDiff_curve_of_isOpen (I := 𝓘(ℝ, R))
    (n := n) Units.isOpen hc g₀.isUnit g₁.isUnit
  exact ⟨γ, contMDiff_iff_contDiff.1 hγ, hU, h₀, h₁⟩

end Units
