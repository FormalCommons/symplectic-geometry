/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# Forms of a given type form a closed set

For a continuous real-linear endomorphism `J` of `V`, the complex-valued `k`-forms on `V` of type
`(p,q)` for `J` (Tau Ceti's `ContinuousAlternatingMap.IsOfType`) form a closed subset of
`V [⋀^Fin k]→L[ℝ] F` (`ContinuousAlternatingMap.isClosed_setOf_isOfType`): the defining equation
`J.alternatingDerivation ω = ((p - q) * I) • ω` is, at each family of vectors, an equation
between continuous functions of `ω`.
-/

public section

open Complex Function

namespace ContinuousAlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] [T2Space F]

/-- The complex-valued `k`-forms of type `(p,q)` for `J` form a closed set. -/
theorem isClosed_setOf_isOfType (J : V →L[ℝ] V) (k p q : ℕ) :
    IsClosed {ω : V [⋀^Fin k]→L[ℝ] F | ω.IsOfType J p q} := by
  by_cases hpq : p + q = k
  · have h : {ω : V [⋀^Fin k]→L[ℝ] F | ω.IsOfType J p q} =
        ⋂ v : Fin k → V, {ω | ∑ i, ω (update v i (J (v i))) = (((p : ℂ) - q) * I) • ω v} := by
      ext ω
      simp [isOfType_iff, hpq, ContinuousAlternatingMap.ext_iff,
        ContinuousLinearMap.alternatingDerivation_apply]
    rw [h]
    exact isClosed_iInter fun v ↦ isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ continuous_eval_const _)
      ((continuous_eval_const v).const_smul _)
  · convert isClosed_empty using 1
    exact Set.eq_empty_of_forall_notMem fun ω h ↦ hpq h.add_eq

end ContinuousAlternatingMap
