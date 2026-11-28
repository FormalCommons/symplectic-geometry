/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The exponential of an operator preserving a closed subspace

If a continuous linear operator `T` on a normed space maps a closed subspace `S` into itself,
then so does its exponential `NormedSpace.exp T`
(`ContinuousLinearMap.exp_apply_mem_of_forall_mem`). The operators preserving `S` form a closed
subalgebra, which contains every term of the exponential series of `T`, and so its sum. The proof
follows that of Mathlib's `NormedSpace.exp_mem`, with the series taken over `𝕜` instead of `ℚ`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The exponential preserves invariant closed subspaces.** If a continuous linear operator `T`
maps a closed subspace `S` into itself, then so does `NormedSpace.exp T`. -/
theorem exp_apply_mem_of_forall_mem {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E))
    {T : E →L[𝕜] E} (hT : ∀ v ∈ S, T v ∈ S) {v : E} (hv : v ∈ S) :
    NormedSpace.exp T v ∈ S := by
  -- The operators that map `S` into itself form a subalgebra.
  let A : Subalgebra 𝕜 (E →L[𝕜] E) :=
    { carrier := {U | ∀ w ∈ S, U w ∈ S}
      mul_mem' := fun hU hV w hw ↦ hU _ (hV w hw)
      one_mem' := fun w hw ↦ hw
      add_mem' := fun hU hV w hw ↦ S.add_mem (hU w hw) (hV w hw)
      zero_mem' := fun _ _ ↦ S.zero_mem
      algebraMap_mem' := fun r w hw ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        exact S.smul_mem r hw }
  -- It is closed, as an intersection of preimages of `S` under evaluations.
  have hA : IsClosed (A : Set (E →L[𝕜] E)) := by
    have : (A : Set (E →L[𝕜] E)) = ⋂ w ∈ S, (fun U : E →L[𝕜] E ↦ U w) ⁻¹' S := by
      ext U
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      -- Membership in `A` is, by its construction, the condition on the right.
      rfl
    rw [this]
    exact isClosed_biInter fun w _ ↦ hS.preimage (continuous_eval_const w)
  -- Each term `(n !)⁻¹ • T ^ n` of the exponential series lies in this closed subalgebra.
  have hexp : NormedSpace.exp T ∈ A := by
    rw [NormedSpace.exp_eq_tsum 𝕜]
    exact tsum_mem hA fun n ↦ A.smul_mem (A.pow_mem hT n) _
  exact hexp v hv

end ContinuousLinearMap

end
