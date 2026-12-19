/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# The flow of a finite-dimensional family of perturbations of a vector field

Let `X₀` be a smooth vector field and `Y : ι → _` a finite family of smooth vector fields on a
manifold `M`. The fields `X₀ + ∑ i, s i • Y i`, for `s : ι → ℝ`, depend linearly on the parameter
`s`, so they form a jointly smooth family indexed by `ι → ℝ`. When `M` is compact, Hausdorff and
modelled on a finite-dimensional space, each of them is complete, and Tau Ceti's theory of
parametric flows shows that the flow `(s, t, x) ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` is smooth in
all three variables.

These perturbations are those of
`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`, which keep an
adapted pseudo-gradient adapted for small `s`; the flow of such a pseudo-gradient
(`TauCeti.IsAdaptedPseudoGradient.flow`) is its maximal flow `flowOf`, so the smoothness in the
parameter applies to it.

## Main declarations

* `ContMDiff.add_sum_smul_param`: the family `X₀ + ∑ i, s i • Y i` is jointly smooth in `(s, x)`.
  It is Tau Ceti's `ContMDiff.add_clm_apply_param` for the linear map `s ↦ ∑ i, s i • Y i x`.
* `TauCeti.contMDiff_flowOf_add_sum_smul`: on a compact manifold, the flow of the family is smooth
  in the parameter, the time and the point. It applies Tau Ceti's
  `TauCeti.contMDiffAt_flowOf_param` at every point, the flows being defined everywhere by
  `TauCeti.isCompleteVectorField_of_compactSpace`.
* `TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`: the maximal flow of an adapted pseudo-gradient
  is its flow `TauCeti.IsAdaptedPseudoGradient.flow`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open scoped ContDiff Manifold

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω} {X₀ : (x : M) → TangentSpace I x}
  {Y : ι → (x : M) → TangentSpace I x}

/-- **A field perturbed by a finite family of fields is a smooth family.** If `X₀` and every
`Y i` are `C^n` vector fields, the fields `X₀ + ∑ i, s i • Y i` form a family that is jointly
`C^n` in the parameter `s : ι → ℝ` and the point. -/
theorem ContMDiff.add_sum_smul_param
    (hX₀ : ContMDiff I I.tangent n (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent n (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I.tangent n
      (fun z : (ι → ℝ) × M ↦ (⟨z.2, (X₀ + ∑ i, z.1 i • Y i) z.2⟩ : TangentBundle I M)) := by
  have h := hX₀.add_clm_apply_param (Λ := ι → ℝ)
    (W := fun x ↦ ∑ i, (ContinuousLinearMap.proj i).smulRight (Y i x))
    fun s ↦ by
      simpa using ContMDiff.sum_section fun i _ ↦ (hY i).const_smul_section (a := s i)
  convert h using 3 with z
  simp [Finset.sum_apply]

end Family

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- **The flow of a finite family of perturbations is smooth in the parameter.** On a compact
Hausdorff manifold modelled on a finite-dimensional space, let `X₀` and every `Y i` be smooth
vector fields. Then every field `X₀ + ∑ i, s i • Y i` is complete, and its flow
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
  have hv : ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      (fun z : (ι → ℝ) × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hX₀.add_sum_smul_param hY
  intro y
  have hc : IsCompleteVectorField (v y.1) :=
    isCompleteVectorField_of_compactSpace ((hv.apply_param y.1).of_le (mod_cast le_top))
  exact contMDiffAt_flowOf_param le_top hv (hc.mem_flowDomain y.2.1 y.2.2)

/-- The maximal flow `flowOf X` of an adapted pseudo-gradient `X` on a compact manifold is its
flow `hX.flow`. -/
theorem IsAdaptedPseudoGradient.flowOf_eq_flow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    flowOf X = ⇑hX.flow := by
  funext t x
  rw [hX.flow_apply, flowOf_apply]

end TauCeti

end
