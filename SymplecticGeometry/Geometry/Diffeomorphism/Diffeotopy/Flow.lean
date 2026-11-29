/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
import SymplecticGeometry.Analysis.ODE.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Flow diffeotopies

Facts about the diffeotopies that Tau Ceti builds from flows of vector fields: the final maps of
`TauCeti.globalFlowDiffeotopy` and its variants on a manifold, and, for Tau Ceti's
`TauCeti.compactlySupportedFlowDiffeotopy` of a compactly supported vector field `v : E → E` on a
finite-dimensional real normed space `E`, a bound on how far it moves a point and the quantities
it keeps.

## Main results

* `TauCeti.Diffeotopy.final_globalFlowDiffeotopy`: the final map of the diffeotopy running a
  complete vector field for duration `T` is the time-`T` map of its flow; likewise
  `final_globalFlowDiffeotopyAlong` for the motion along a time function `A`, which ends at the
  time-`A 1` map, and `final_compactlySupportedFlowDiffeotopy` for a compactly supported field.
* `SymplecticGeometry.norm_compactlySupportedFlowDiffeotopy_sub_le`: the compactly supported flow
  diffeotopy of a field of norm at most `M`, run for a duration `a ≥ 0`, moves each point by at
  most `a * t * M` at time `t`.
* `SymplecticGeometry.map_compactlySupportedFlowDiffeotopy`: a continuous linear map that kills
  a compactly supported field keeps its value along the flow diffeotopy of the field.
-/

public section

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SymplecticGeometry

variable [FiniteDimensional ℝ E]

/-- **Displacement of a compactly supported flow.** If a compactly supported `C^n` vector field
`v` on a finite-dimensional real normed space has norm at most `M` everywhere, then its flow
diffeotopy run for a duration `a ≥ 0` moves each point by at most `a * t * M` at time `t`. -/
theorem norm_compactlySupportedFlowDiffeotopy_sub_le {v : E → E}
    {K : Set E} {n : ℕ∞} (hn : 1 ≤ n)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (n : WithTop ℕ∞)
      (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hK : IsCompact K) (hzero : ∀ y ∉ K, v y = 0) {a M : ℝ} (ha : 0 ≤ a)
    (hM : ∀ y, ‖v y‖ ≤ M) (t : unitInterval) (x : E) :
    ‖TauCeti.compactlySupportedFlowDiffeotopy hn hv hK hzero a (t, x) - x‖ ≤ a * t * M := by
  have := ((TauCeti.isIntegralCurve_maximalIntegralCurve_of_isCompact
    (hv.of_le (m := 1) (by exact_mod_cast hn)) hK hzero x).isIntegralCurveOn _).norm_sub_le_mul
    (fun s _ ↦ hM _) (mul_nonneg ha t.property.1)
  rw [maximalIntegralCurve_zero_of_vectorSpace, sub_zero] at this
  rw [TauCeti.compactlySupportedFlowDiffeotopy_apply hn hv hK hzero a (t, x)]
  linarith

/-- **Quantities kept by a compactly supported flow.** If a continuous linear map `L` kills a
compactly supported `C^n` vector field `v` on a finite-dimensional real normed space, then the
flow diffeotopy of `v`, run for any duration `a`, keeps the value of `L`. -/
theorem map_compactlySupportedFlowDiffeotopy {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → E} {K : Set E} {n : ℕ∞} (hn : 1 ≤ n)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (n : WithTop ℕ∞)
      (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hK : IsCompact K) (hzero : ∀ y ∉ K, v y = 0) (a : ℝ) (L : E →L[ℝ] F)
    (hL : ∀ y, L (v y) = 0) (t : unitInterval) (x : E) :
    L (TauCeti.compactlySupportedFlowDiffeotopy hn hv hK hzero a (t, x)) = L x := by
  have := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.2
    ((TauCeti.isIntegralCurve_maximalIntegralCurve_of_isCompact (hv.of_le (m := 1)
      (by exact_mod_cast hn)) hK hzero x).isIntegralCurveOn univ)
    ).apply_eq_add_smul_of_mvfderiv_apply_eq (g := L) (c := 0) isPreconnected_univ
      (fun _ _ ↦ L.mdifferentiableAt)
      (fun s _ ↦ by simp only [mvfderiv_eq_fderiv, L.fderiv]; exact hL _) (mem_univ 0)
      (mem_univ (a * t))
  rw [maximalIntegralCurve_zero_of_vectorSpace, smul_zero, add_zero] at this
  rw [TauCeti.compactlySupportedFlowDiffeotopy_apply hn hv hK hzero a (t, x)]
  exact this

end SymplecticGeometry

namespace TauCeti.Diffeotopy

variable [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [BoundarylessManifold I M] {n : ℕ∞}
  [IsManifold I n M] [IsManifold I 1 M] {Y : (x : M) → TangentSpace I x}

/-- The final map of the motion of a complete `C^n` vector field `Y`, `1 ≤ n`, along a time
function `A` is the time-`A 1` map of the flow of `Y`. -/
@[simp]
theorem final_globalFlowDiffeotopyAlong (hn : 1 ≤ n)
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField Y) (A : ℝ → ℝ) (hA : ContDiff ℝ n A) (hA₀ : A 0 = 0) :
    ⇑(globalFlowDiffeotopyAlong hn hY hc A hA hA₀).final =
      globalFlow Y (hY.of_le (mod_cast hn)) hc (A 1) := by
  rw [final_def, timeSlice_globalFlowDiffeotopyAlong, Set.Icc.coe_one, flowOf_eq_globalFlow]

/-- The final map of the diffeotopy running a complete `C^n` vector field `Y`, `1 ≤ n`, for
duration `T` is the time-`T` map of the flow of `Y`. -/
@[simp]
theorem final_globalFlowDiffeotopy (hn : 1 ≤ n)
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField Y) (T : ℝ) :
    ⇑(globalFlowDiffeotopy hn hY hc T).final = globalFlow Y (hY.of_le (mod_cast hn)) hc T := by
  rw [globalFlowDiffeotopy_eq_globalFlowDiffeotopyAlong, final_globalFlowDiffeotopyAlong, mul_one]

/-- The final map of the diffeotopy running a compactly supported `C^n` vector field `Y`,
`1 ≤ n`, for duration `T` is the time-`T` map of the flow of `Y`, which is complete. -/
@[simp]
theorem final_compactlySupportedFlowDiffeotopy {K : Set M} (hn : 1 ≤ n)
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hK : IsCompact K) (hzero : ∀ x ∉ K, Y x = 0) (T : ℝ) :
    ⇑(compactlySupportedFlowDiffeotopy hn hY hK hzero T).final =
      globalFlow Y (hY.of_le (mod_cast hn))
        (isCompleteVectorField_of_isCompact_of_eq_zero_off (hY.of_le (mod_cast hn)) hK hzero)
        T := by
  rw [compactlySupportedFlowDiffeotopy_eq_globalFlowDiffeotopy hn hY hK hzero
    (isCompleteVectorField_of_isCompact_of_eq_zero_off (hY.of_le (mod_cast hn)) hK hzero),
    final_globalFlowDiffeotopy]

end TauCeti.Diffeotopy

end
