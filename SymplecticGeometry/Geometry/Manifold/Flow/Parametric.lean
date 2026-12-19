/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Parametric
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Smooth families of vector fields and their flows

For a family `v a` of vector fields on `M`, indexed by the points `a` of a manifold `N` and
jointly `C^n` in `(a, x)` with `1 ≤ n`, Tau Ceti's `TauCeti.contMDiffAt_flowOf_param` shows that
the flow `(a, t, x) ↦ flowOf (v a) t x` is `C^n` at every point where `(t, x)` lies in the flow
domain of `v a`. When every field of the family is complete, that is every point, and this file
states the global form; on a compact manifold every `C¹` field is complete, by Tau Ceti's
`TauCeti.isCompleteVectorField_of_compactSpace`. These are the autonomous counterparts of
`TauCeti.contMDiff_timeDependentFlowOf_param_of_complete` in
`SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent`.

It also gives the simplest such family: a field perturbed by a finite family of fields,
`X₀ + ∑ i, s i • Y i` with parameter `s : ι → ℝ`.

## Main declarations

* `ContMDiff.add_sum_smul_param`: the family `X₀ + ∑ i, s i • Y i` is jointly `C^n` in `(s, x)`.
  It is Tau Ceti's `ContMDiff.add_clm_apply_param` for the linear map `s ↦ ∑ i, s i • Y i x`.
* `TauCeti.contMDiff_flowOf_param`: the flow of a jointly `C^n` family of complete fields is `C^n`
  in the parameter, the time and the point.
* `TauCeti.contMDiff_flowOf_param_of_compactSpace`: the same on a compact manifold, with no
  completeness hypothesis.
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

variable {E H M F H₁ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H₁] {J : ModelWithCorners ℝ F H₁}
  [TopologicalSpace N] [ChartedSpace H₁ N]
  [T2Space M] [BoundarylessManifold I M] [CompleteSpace E] [CompleteSpace F] [T2Space N]
  [BoundarylessManifold J N] [IsManifold I 1 M] [IsManifold J 1 N]
  {v : N → (x : M) → TangentSpace I x} {n : ℕ∞}

/-- **The flow of a smooth family of complete fields is smooth in the parameter.** If the family
`v` is jointly `C^n` in `(a, x)`, with `1 ≤ n`, and every field `v a` is complete, then the flow
`(a, t, x) ↦ flowOf (v a) t x` is `C^n` on `N × ℝ × M`. -/
theorem contMDiff_flowOf_param (hn : 1 ≤ n) [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hc : ∀ a, IsCompleteVectorField (v a)) :
    ContMDiff (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦ flowOf (v y.1) y.2.1 y.2.2) :=
  fun y ↦ contMDiffAt_flowOf_param hn hv ((hc y.1).mem_flowDomain y.2.1 y.2.2)

/-- **On a compact manifold, the flow of a smooth family is smooth in the parameter.** If `M` is
compact and the family `v` is jointly `C^n` in `(a, x)`, with `1 ≤ n`, then the flow
`(a, t, x) ↦ flowOf (v a) t x` is `C^n` on `N × ℝ × M`. Every field `v a` is complete by
`isCompleteVectorField_of_compactSpace`, so the flow is defined everywhere. -/
theorem contMDiff_flowOf_param_of_compactSpace [CompactSpace M] (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦ flowOf (v y.1) y.2.1 y.2.2) :=
  contMDiff_flowOf_param hn hv fun a ↦
    isCompleteVectorField_of_compactSpace ((hv.apply_param a).of_le (mod_cast hn))

end TauCeti

end
