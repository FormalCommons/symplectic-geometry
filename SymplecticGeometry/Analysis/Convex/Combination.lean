/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Combination

/-!
# Convex hulls of horizontal copies of a set

The convex hull of the copy `{(x, c) | x ∈ s}` of a set `s` in a product `E × 𝕜` is the copy of
the convex hull of `s` (`convexHull_image_prodMk_left`). It is the case of Mathlib's
`convexHull_prod` where the second factor is a point.

## Main results

* `convexHull_image_prodMk_left`: `convexHull 𝕜 ((·, c) '' s) = convexHull 𝕜 s ×ˢ {c}`.
-/

public section

open Set

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- The convex hull of the copy of a set `s` at height `c` in `E × 𝕜` is the copy of the convex
hull of `s`. -/
theorem convexHull_image_prodMk_left (s : Set E) (c : 𝕜) :
    convexHull 𝕜 ((fun x => (x, c)) '' s) = convexHull 𝕜 s ×ˢ {c} := by
  rw [← prod_singleton, convexHull_prod, convexHull_singleton]
