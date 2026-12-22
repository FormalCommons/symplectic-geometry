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

* `TauCeti.SmoothTwoForm.floerOperator_toEndomorphism_eq_zero_iff`: Floer's equation for a family
  of smooth almost complex structures is complex linearity of the perturbed derivative.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg_of_floerOperator_eq_zero`: at a point where
  `u` solves the Floer equation for a structure tamed by `ω`, the Floer energy density of `u` is
  nonnegative.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_zero_fun_const`: a constant map has zero area
  density.

The proof of the nonnegativity of the energy density follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`, with the Floer
equation written through `TauCeti.SmoothTwoForm.floerOperator`, which the first result turns
into complex linearity of the perturbed derivative.

The first result is Tau Ceti's `TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff` with the
structures given by their endomorphisms. The two families of endomorphisms agree only after
unfolding `SmoothAlmostComplexStructure.almostComplexStructureAt`, which this module does not
see, so the equation that a Floer trajectory satisfies does not elaborate against Tau Ceti's
lemma directly.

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

/-- **Floer's equation for a family of smooth almost complex structures.** At a point `z` where
`u` is differentiable, `u` solves Floer's equation for the family `J` of smooth almost complex
structures and the perturbation `Ks ds + Kt dt` exactly when its perturbed derivative at `z` is
complex linear for the structure `J z` at `u z`. This is Tau Ceti's
`TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff`, with the structures given by their
endomorphisms `SmoothAlmostComplexStructure.toEndomorphism`. -/
theorem floerOperator_toEndomorphism_eq_zero_iff (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → SmoothAlmostComplexStructure I M) (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) :
    ω.floerOperator (fun w y ↦ (J w).toEndomorphism y) Ks Kt u z = 0 ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J z).almostComplexStructureAt (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap := by
  have hJ : (fun w y ↦ ((J w).almostComplexStructureAt y).toLinearMap.toContinuousLinearMap) =
      fun w y ↦ (J w).toEndomorphism y := by
    funext w y
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
  rw [← hJ]
  exact ω.floerOperator_eq_zero_iff (fun w y ↦ (J w).almostComplexStructureAt y) _ _ hu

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
  exact (ω.floerOperator_toEndomorphism_eq_zero_iff J Ks Kt hu).1 h

omit [FiniteDimensional ℝ E] in
/-- A constant map has zero area density: its Floer energy density for the zero perturbation
vanishes. This is the case of the zero perturbation of Tau Ceti's
`TauCeti.SymplecticForm.floerEnergyDensity_fun_const`, for a form on a manifold. -/
theorem floerEnergyDensity_zero_fun_const (ω : SmoothTwoForm I M) (x : M) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ x) z = 0 := by
  rw [floerEnergyDensity_zero, mfderiv_const]
  -- `exact` rather than `rw`: `stdComplexLineReal` is typed in `ℝ × ℝ`, not `TangentSpace`.
  exact (congrArg₂ _ (zero_apply _) (zero_apply _)).trans (SmoothBundleForm.eval₂_zero_left _ _ _)

end SmoothTwoForm

end TauCeti

end
