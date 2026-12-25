/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Intrinsic frontiers of products and intervals, and closures of intrinsic interiors

The intrinsic frontier of a product of two closed sets is the union of the products of the
frontier of one factor with the other factor
(`IsClosed.intrinsicFrontier_prod_eq`). It is the companion for frontiers of Mathlib's
`intrinsicInterior_prod_eq`, and follows from it since the intrinsic frontier of a closed set
is the set minus its intrinsic interior (Tau Ceti's `IsClosed.sdiff_intrinsicInterior`). The
intrinsic frontier of a nondegenerate closed real interval is its pair of endpoints
(`intrinsicFrontier_Icc`).

In a real topological vector space, a convex set with nonempty intrinsic interior has the same
closure as its intrinsic interior
(`Convex.closure_intrinsicInterior_eq_closure_of_nonempty_intrinsicInterior`). This is the
intrinsic version of Mathlib's `Convex.closure_interior_eq_closure_of_nonempty_interior`, proved
in the same way from
`Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior`. In finite
dimension the hypothesis can be dropped, since the intrinsic interior of a nonempty convex set is
nonempty (`Convex.closure_intrinsicInterior`).

## Main results

* `IsClosed.intrinsicFrontier_prod_eq`: the intrinsic frontier of `s ×ˢ t`, for closed `s`
  and `t`.
* `intrinsicFrontier_Icc`: the intrinsic frontier of `[a, b]` is `{a, b}` when `a < b`.
* `Convex.closure_intrinsicInterior_eq_closure_of_nonempty_intrinsicInterior`: the closure of
  the intrinsic interior of a convex set, when that interior is nonempty, is the closure of the
  set.
* `Convex.closure_intrinsicInterior`: the same in finite dimension, without that hypothesis.
-/

public section

open Set

variable {𝕜 V W P Q : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace P]
  [AddTorsor V P] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace Q] [AddTorsor W Q]
  {s : Set P} {t : Set Q}

/-- The intrinsic frontier of a product of closed sets `s` and `t` consists of the points whose
first coordinate is in the intrinsic frontier of `s` or whose second coordinate is in the
intrinsic frontier of `t`. -/
theorem IsClosed.intrinsicFrontier_prod_eq (hs : IsClosed s) (ht : IsClosed t) :
    intrinsicFrontier 𝕜 (s ×ˢ t) =
      intrinsicFrontier 𝕜 s ×ˢ t ∪ s ×ˢ intrinsicFrontier 𝕜 t := by
  rw [← (hs.prod ht).sdiff_intrinsicInterior, intrinsicInterior_prod_eq, prod_sdiff_prod,
    hs.sdiff_intrinsicInterior, ht.sdiff_intrinsicInterior, union_comm]

/-- The intrinsic frontier of a nondegenerate closed interval of `ℝ` is its pair of
endpoints. -/
theorem intrinsicFrontier_Icc {a b : ℝ} (hab : a < b) :
    intrinsicFrontier ℝ (Icc a b) = {a, b} := by
  rw [← isClosed_Icc.sdiff_intrinsicInterior, TauCeti.intrinsicInterior_Icc hab,
    Icc_sdiff_Ioo_same hab.le]

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {C : Set E}

/-- In a real topological vector space, a convex set with nonempty intrinsic interior has the
same closure as its intrinsic interior. -/
theorem Convex.closure_intrinsicInterior_eq_closure_of_nonempty_intrinsicInterior
    (hC : Convex ℝ C) (hne : (intrinsicInterior ℝ C).Nonempty) :
    closure (intrinsicInterior ℝ C) = closure C := by
  refine (closure_mono intrinsicInterior_subset).antisymm
    (closure_minimal (fun y hy => ?_) isClosed_closure)
  obtain ⟨x, hx⟩ := hne
  exact closure_mono
    (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hy))
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

end TopologicalVectorSpace

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Set E}

/-- In a finite-dimensional real normed space, the intrinsic interior of a convex set has the
same closure as the set. -/
theorem Convex.closure_intrinsicInterior (hC : Convex ℝ C) :
    closure (intrinsicInterior ℝ C) = closure C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  exact hC.closure_intrinsicInterior_eq_closure_of_nonempty_intrinsicInterior
    (hne.intrinsicInterior hC)

end FiniteDimensional

end
