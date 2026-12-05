/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen

/-!
# A convex function minus the identity

A consequence of the maximum principle for convex functions
(`ConvexOn.le_max_of_mem_Icc`) on a linearly ordered field `𝕜`: if `g : 𝕜 → 𝕜` is convex on a
set containing `a` and `b`, and `g - id` is bounded by `c` at `a` and at `b`, then it is bounded
by `c` on all of `[a, b]`.

## Main results

* `ConvexOn.sub_id_le_of_mem_Icc` and `ConvexOn.sub_id_lt_of_mem_Icc`: the non-strict and the
  strict bound.
-/

public section

open Set

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {s : Set 𝕜}
  {g : 𝕜 → 𝕜} {a b c y : 𝕜}

/-- If `g` is convex on a set `s` containing `a` and `b`, with `g a - a ≤ c` and `g b - b ≤ c`,
then `g y - y ≤ c` for every `y ∈ [a, b]`. -/
theorem ConvexOn.sub_id_le_of_mem_Icc (hg : ConvexOn 𝕜 s g) (has : a ∈ s) (hbs : b ∈ s)
    (ha : g a - a ≤ c) (hb : g b - b ≤ c) (hy : y ∈ Icc a b) : g y - y ≤ c := by
  -- `g - id` is convex on `s`, so it is bounded on `[a, b]` by its values at the ends.
  have h := (hg.sub (concaveOn_id hg.1)).le_max_of_mem_Icc has hbs hy
  simp only [Pi.sub_apply, id] at h
  exact h.trans (max_le ha hb)

/-- If `g` is convex on a set `s` containing `a` and `b`, with `g a - a < c` and `g b - b < c`,
then `g y - y < c` for every `y ∈ [a, b]`. -/
theorem ConvexOn.sub_id_lt_of_mem_Icc (hg : ConvexOn 𝕜 s g) (has : a ∈ s) (hbs : b ∈ s)
    (ha : g a - a < c) (hb : g b - b < c) (hy : y ∈ Icc a b) : g y - y < c :=
  (hg.sub_id_le_of_mem_Icc has hbs (le_max_left _ _) (le_max_right _ _) hy).trans_lt
    (max_lt ha hb)
