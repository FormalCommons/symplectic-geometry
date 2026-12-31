/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic

/-!
# The cores of the cylinders of a trajectory domain

The points `0` and `∞` of each cylinder of a trajectory domain `D` are special points
(`SymplecticGeometry.Floer.TrajectoryDomain.zero_mem_specialPoints_cylinders`,
`SymplecticGeometry.Floer.TrajectoryDomain.infty_mem_specialPoints_cylinders`). So for `0 < ρ₀`
the core `D.core ρ₀ (D.cylinders i)` of `StableCurve.TreeCurve.core` misses both ends of the
cylinder, and lies in the compact annulus `ρ₀ ≤ ‖w‖ ≤ ρ₀⁻¹` of `ℂ`.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.core_cylinders_subset`: the core of a cylinder lies
  in a compact annulus of `ℂ`.
* `SymplecticGeometry.Floer.TrajectoryDomain.coe_zero_notMem_core_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.infty_notMem_core_cylinders`: it misses both ends.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public section

open Set Metric SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain) {ρ₀ : ℝ}

/-- **The core of a cylinder misses its end `0`**, for `0 < ρ₀`. -/
theorem coe_zero_notMem_core_cylinders (hρ₀ : 0 < ρ₀) (i : Fin (D.length + 1)) :
    ((0 : ℂ) : OnePoint ℂ) ∉ D.core ρ₀ (D.cylinders i) :=
  TreeCurve.notMem_core_of_mem_specialPoints hρ₀ (D.zero_mem_specialPoints_cylinders i)

/-- **The core of a cylinder misses its end `∞`**, for `0 < ρ₀`. -/
theorem infty_notMem_core_cylinders (hρ₀ : 0 < ρ₀) (i : Fin (D.length + 1)) :
    ∞ ∉ D.core ρ₀ (D.cylinders i) :=
  TreeCurve.notMem_core_of_mem_specialPoints hρ₀ (D.infty_mem_specialPoints_cylinders i)

/-- **The core of a cylinder lies in a compact annulus of `ℂ`**: since `0` and `∞` are special
points of every cylinder, for `0 < ρ₀` its core consists of finite points `w` with
`ρ₀ ≤ ‖w‖ ≤ ρ₀⁻¹`. -/
theorem core_cylinders_subset (hρ₀ : 0 < ρ₀) (i : Fin (D.length + 1)) :
    D.core ρ₀ (D.cylinders i) ⊆ ((↑) : ℂ → OnePoint ℂ) '' (closedBall 0 ρ₀⁻¹ \ ball 0 ρ₀) := by
  have hinf := D.infty_mem_specialPoints_cylinders i
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact absurd hz (D.infty_notMem_core_cylinders hρ₀ i)
  | coe w =>
    obtain ⟨h₁, h₂⟩ := TreeCurve.coe_mem_core_iff.1 hz
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      calc ‖w‖ = ρ₀⁻¹ * (ρ₀ * ‖w‖) := by field_simp
        _ ≤ ρ₀⁻¹ * 1 := by gcongr; exact h₂ hinf
        _ = ρ₀⁻¹ := mul_one _
    · simpa using h₁ 0 (D.zero_mem_specialPoints_cylinders i)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
