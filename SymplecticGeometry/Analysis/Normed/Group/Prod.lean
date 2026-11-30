/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Norms of pairs

Swapping the components of a pair does not change its norm (`Prod.norm_swap`), since Mathlib's
norm on `E × F` is the sup norm. For the same reason, if the first component of a pair has at most
half the norm of the pair, then the norm of the pair is that of its second component
(`Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le`). If it has less than half the norm of the pair,
then the second component is nonzero (`Prod.snd_ne_zero_of_two_mul_norm_fst_lt`).

A nonzero pair `v = (v₁, v₂)` in a product of normed groups has `0 < ‖v₁‖² + ‖v₂‖²`
(`Prod.norm_fst_sq_add_norm_snd_sq_pos`): the right side is the square of the `L²` norm of `v`,
whereas Mathlib's norm on `E × F` is the sup norm.
-/

public section

/-- Swapping the components of a pair does not change its norm. -/
@[simp]
theorem Prod.norm_swap {E F : Type*} [Norm E] [Norm F] (x : E × F) : ‖x.swap‖ = ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]

/-- If twice the norm of the first component of a pair is at most the norm of the pair, then the
norm of the pair is the norm of its second component. -/
theorem Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {p : E × F} (h : 2 * ‖p.1‖ ≤ ‖p‖) : ‖p‖ = ‖p.2‖ := by
  rw [Prod.norm_def] at h ⊢
  refine max_eq_right ?_
  rcases le_total ‖p.1‖ ‖p.2‖ with h' | h'
  · exact h'
  · rw [max_eq_left h'] at h
    linarith [norm_nonneg p.2]

/-- If twice the norm of the first component of a pair is less than the norm of the pair, then the
second component of the pair is nonzero. -/
theorem Prod.snd_ne_zero_of_two_mul_norm_fst_lt {E F : Type*} [SeminormedAddGroup E]
    [NormedAddGroup F] {p : E × F} (h : 2 * ‖p.1‖ < ‖p‖) : p.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le h.le]
  exact ((mul_nonneg zero_le_two (norm_nonneg _)).trans_lt h).ne'

/-- A nonzero pair `v` has `0 < ‖v.1‖² + ‖v.2‖²`. -/
theorem Prod.norm_fst_sq_add_norm_snd_sq_pos {E F : Type*} [NormedAddGroup E] [NormedAddGroup F]
    {v : E × F} (hv : v ≠ 0) : 0 < ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  by_contra! h
  have h₁ : ‖v.1‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.1]
  have h₂ : ‖v.2‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.2]
  exact hv (Prod.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂))

end
