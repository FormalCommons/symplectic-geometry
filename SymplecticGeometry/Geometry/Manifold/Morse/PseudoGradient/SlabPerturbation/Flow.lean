/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric

/-!
# The flow of a finite-dimensional family of perturbations of a vector field

Let `X₀` be a smooth vector field and `Y : ι → _` a finite family of smooth vector fields on a
compact Hausdorff manifold `M` modelled on a finite-dimensional space. The fields
`X₀ + ∑ i, s i • Y i`, for `s : ι → ℝ`, form a jointly smooth family
(`ContMDiff.add_sum_smul_param`), so their flow `(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x`
is smooth in all three variables, by `TauCeti.contMDiff_flowOf_param_of_compactSpace`; both are
in `SymplecticGeometry.Geometry.Manifold.Flow.Parametric`.

These perturbations are those of
`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`, which keep an
adapted pseudo-gradient adapted for small `s`. The flow of such a pseudo-gradient is its maximal
flow `flowOf` (`TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`, in
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow`), so the smoothness in the
parameter applies to it.

## Main declarations

* `TauCeti.contMDiff_flowOf_add_sum_smul`: on a compact manifold, the flow of the family is smooth
  in the parameter, the time and the point.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- **The flow of a finite family of perturbations is smooth in the parameter.** On a compact
Hausdorff manifold modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth
vector fields. Each field `X₀ + ∑ i, s i • Y i` is complete by
`isCompleteVectorField_of_compactSpace`, so its flow is defined everywhere; the flow
`(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is smooth on `(ι → ℝ) × ℝ × M`. -/
theorem contMDiff_flowOf_add_sum_smul {ι : Type*} [Fintype ι]
    {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun y : (ι → ℝ) × ℝ × M ↦ flowOf (X₀ + ∑ i, y.1 i • Y i) y.2.1 y.2.2) := by
  let v : (ι → ℝ) → (x : M) → TangentSpace 𝓘(ℝ, E) x := fun s ↦ X₀ + ∑ i, s i • Y i
  exact contMDiff_flowOf_param_of_compactSpace (v := v) le_top (hX₀.add_sum_smul_param hY)

end TauCeti

end
