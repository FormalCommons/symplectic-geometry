/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization

/-!
# Solutions of the Floer equation on a manifold

Facts about solutions `u : ℝ × ℝ → M` of the Floer equation, written as the vanishing of Tau
Ceti's operator `TauCeti.SmoothTwoForm.floerOperator` for a family `J` of smooth almost complex
structures on `M` parametrized by the domain.

## Main results

* `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg_of_floerOperator_eq_zero`: at a point where
  `u` solves the Floer equation for a structure tamed by `ω`, the Floer energy density of `u` is
  nonnegative.

The proof follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`, with the Floer
equation written through `TauCeti.SmoothTwoForm.floerOperator`, which
`TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff` turns into complex linearity of the perturbed
derivative.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §8.1, for the energy of solutions of the Floer equation.
-/

public section

open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The energy density of a Floer solution is nonnegative.** If `u` is differentiable at `z`
and solves there the Floer equation for the family `J` of almost complex structures and the
perturbation `Ks ds + Kt dt`, and `ω` tames `J z`, then the Floer energy density of `u` at `z`
is nonnegative. -/
theorem floerEnergyDensity_nonneg_of_floerOperator_eq_zero {ω : SmoothTwoForm I M}
    {J : ℝ × ℝ → SmoothAlmostComplexStructure I M} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (htame : ω.Tames (J z)) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (h : ω.floerOperator (fun w y ↦ (J w).toEndomorphism y) Ks Kt u z = 0) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z := by
  have hω := htame.isNondegenerate
  refine ω.floerEnergyDensity_nonneg hω (hω.tames_iff.1 htame (u z)) ?_
  refine (ω.floerOperator_eq_zero_iff (fun w y ↦ (J w).almostComplexStructureAt y) _ _ hu).1 ?_
  convert h using 4 with w y
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]

end SmoothTwoForm

end TauCeti

end
