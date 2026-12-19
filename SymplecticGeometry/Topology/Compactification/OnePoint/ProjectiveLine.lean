/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Möbius transformations of the projective line over an infinite field

Over an infinite field `K`, some element of `PSL(2, K)` sends any given finite set of points of
`OnePoint K` to points of `K` (`OnePoint.exists_psl_smul_ne_infty`): it is enough to send to `∞`
a point outside the set, which the transitivity of the action of `PSL(2, K)` on `OnePoint K` (in
Tau Ceti's `TauCeti.Topology.Compactification.OnePoint.ProjectiveLine`) allows.
-/

public section

open scoped MatrixGroups

namespace OnePoint

variable {K : Type*} [Field K] [DecidableEq K] [Infinite K]

/-- **A Möbius transformation sends finitely many given points to finite points.** -/
theorem exists_psl_smul_ne_infty (S : Finset (OnePoint K)) :
    ∃ g : PSL(2, K), ∀ z ∈ S, g • z ≠ ∞ := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset S
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, K) e ∞
  refine ⟨g, fun z hz h ↦ he ?_⟩
  rwa [← smul_left_cancel_iff g |>.1 (h.trans hg.symm)]

end OnePoint

end
