/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Orientation

/-!
# Reindexing the complex orientation of a real bundle with a complex structure

Let `J` be a continuous complex structure on a real vector bundle `V` with finite-dimensional
model fibre `F` (Tau Ceti's `TauCeti.Bundle.ContinuousComplexStructure`). Tau Ceti's complex
orientation `J.orientation hk` of `V` is indexed by `Fin k` for any `k` with
`finrank ℝ F = k`. This file compares these orientations for different `k`.

That the Euler class of the complex bundle `J.Fiber` is the Euler class of `V` in the complex
orientation is Tau Ceti's
`TauCeti.Bundle.ContinuousComplexStructure.complexEulerClass_fiber_eq_eulerClass`.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.orientation_eq_reindex`: the complex orientation of
  `V` indexed by `Fin k` is the one indexed by `Fin (finrank ℝ F)`, reindexed along
  `Fin (finrank ℝ F) ≃ Fin k`.
-/

public section

open Bundle Module

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)

/-- The complex orientation of `V` for a given dimension `k` is that for `finrank ℝ F`,
reindexed along `Fin (finrank ℝ F) ≃ Fin k`. -/
theorem orientation_eq_reindex {k : ℕ} (hk : finrank ℝ F = k) :
    J.orientation hk = VectorBundleOrientation.reindex (finCongr hk) (J.orientation rfl) := by
  subst hk
  rw [finCongr_refl, VectorBundleOrientation.reindex_refl, Equiv.refl_apply]

end TauCeti.Bundle.ContinuousComplexStructure

end
