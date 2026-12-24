/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Intrinsic frontiers of products and intervals

The intrinsic frontier of a product of two closed sets is the union of the products of the
frontier of one factor with the other factor
(`IsClosed.intrinsicFrontier_prod_eq`). It is the companion for frontiers of Mathlib's
`intrinsicInterior_prod_eq`, and follows from it since the intrinsic frontier of a closed set
is the set minus its intrinsic interior (Tau Ceti's `IsClosed.sdiff_intrinsicInterior`). The
intrinsic frontier of a nondegenerate closed real interval is its pair of endpoints
(`intrinsicFrontier_Icc`).

## Main results

* `IsClosed.intrinsicFrontier_prod_eq`: the intrinsic frontier of `s ×ˢ t`, for closed `s`
  and `t`.
* `intrinsicFrontier_Icc`: the intrinsic frontier of `[a, b]` is `{a, b}` when `a < b`.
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

end
