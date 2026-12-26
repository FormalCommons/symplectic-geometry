/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

/-!
# Norms of pairs

Swapping the components of a pair does not change its norm (`Prod.norm_swap`), since Mathlib's
norm on `E × F` is the sup norm. For the same reason, if the first component of a pair has at most
half the norm of the pair, then the norm of the pair is that of its second component
(`Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le`), which is then at most twice the norm of the
second component (`Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le`).
When the second factor is a normed group, the first component of a nonzero pair is nonzero as
soon as the norm of the pair is at most a multiple of the norm of its first component, such as
twice it (`Prod.fst_ne_zero_of_norm_le_mul_norm_fst`); this applies in particular when the
second component is nonzero.
If the norm of the first component is less than the norm of the pair, then the second component is
nonzero (`Prod.snd_ne_zero_of_norm_fst_lt`).

A nonzero pair `v = (v₁, v₂)` in a product of normed groups has `0 < ‖v₁‖² + ‖v₂‖²`
(`Prod.norm_fst_sq_add_norm_snd_sq_pos`): the right side is the square of the `L²` norm of `v`,
whereas Mathlib's norm on `E × F` is the sup norm.

A point `(x, 0)` lies in the box `closedBall 0 r ×ˢ closedBall 0 r` exactly when `‖x‖ ≤ r`
(`Prod.mk_zero_mem_closedBall_prod_iff`), and likewise a point `(0, y)` exactly when `‖y‖ ≤ r`
(`Prod.zero_mk_mem_closedBall_prod_iff`). These are the norm forms of the pseudometric lemmas
`Metric.mk_mem_closedBall_prod_closedBall_iff_left` and
`Metric.mk_mem_closedBall_prod_closedBall_iff_right`.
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

/-- If the norm of the first component of a pair is less than the norm of the pair, then the
second component of the pair is nonzero. -/
theorem Prod.snd_ne_zero_of_norm_fst_lt {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {p : E × F} (h : ‖p.1‖ < ‖p‖) : p.2 ≠ 0 := by
  rintro h0
  rw [Prod.norm_def, h0, norm_zero, max_eq_left (norm_nonneg _)] at h
  exact lt_irrefl _ h

/-- If twice the norm of the first component of a pair is at most the norm of the pair, then the
norm of the pair is at most twice the norm of its second component. -/
theorem Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le {E F : Type*}
    [SeminormedAddGroup E] [SeminormedAddGroup F] {p : E × F} (h : 2 * ‖p.1‖ ≤ ‖p‖) :
    ‖p‖ ≤ 2 * ‖p.2‖ := by
  rw [Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le h]
  linarith [norm_nonneg p.2]

/-- If the norm of a nonzero pair `p` is at most `c * ‖p.1‖`, then the first component of `p` is
nonzero. -/
theorem Prod.fst_ne_zero_of_norm_le_mul_norm_fst {E F : Type*} [SeminormedAddGroup E]
    [NormedAddGroup F] {p : E × F} {c : ℝ} (hp : p ≠ 0) (h : ‖p‖ ≤ c * ‖p.1‖) : p.1 ≠ 0 := by
  intro h₁
  rw [h₁, norm_zero, mul_zero] at h
  exact hp (Prod.ext h₁ (norm_le_zero_iff.1 ((norm_snd_le p).trans h)))

/-- A nonzero pair `v` has `0 < ‖v.1‖² + ‖v.2‖²`. -/
theorem Prod.norm_fst_sq_add_norm_snd_sq_pos {E F : Type*} [NormedAddGroup E] [NormedAddGroup F]
    {v : E × F} (hv : v ≠ 0) : 0 < ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  by_contra! h
  have h₁ : ‖v.1‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.1]
  have h₂ : ‖v.2‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.2]
  exact hv (Prod.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂))

/-- A point `(x, 0)` lies in the box `closedBall 0 r ×ˢ closedBall 0 r` exactly when
`‖x‖ ≤ r`. -/
theorem Prod.mk_zero_mem_closedBall_prod_iff {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {x : E} {r : ℝ} :
    (x, (0 : F)) ∈ Metric.closedBall (0 : E) r ×ˢ Metric.closedBall (0 : F) r ↔ ‖x‖ ≤ r := by
  rw [Metric.mk_mem_closedBall_prod_closedBall_iff_left, dist_zero_right]

/-- A point `(0, y)` lies in the box `closedBall 0 r ×ˢ closedBall 0 r` exactly when
`‖y‖ ≤ r`. -/
theorem Prod.zero_mk_mem_closedBall_prod_iff {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {y : F} {r : ℝ} :
    ((0 : E), y) ∈ Metric.closedBall (0 : E) r ×ˢ Metric.closedBall (0 : F) r ↔ ‖y‖ ≤ r := by
  rw [Metric.mk_mem_closedBall_prod_closedBall_iff_right, dist_zero_right]

end
