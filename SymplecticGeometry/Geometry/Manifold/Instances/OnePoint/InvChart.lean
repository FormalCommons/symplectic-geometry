/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Analysis.Normed.Field.Inversion

/-!
# The chart at `∞` of the projective line: topology

Tau Ceti's chart `OnePoint.invChart` of `OnePoint 𝕜` reads `∞` as `0` and a finite point `z ≠ 0`
as `z⁻¹`. This file records topological facts about its inverse, with few imports: it is an open
embedding of `𝕜`; for `0 < r` the closed ball of radius `r` in the affine chart and the closed
ball of radius `r⁻¹` in the chart at `∞` cover `OnePoint 𝕜`; and the closed ball of radius `r`
in the affine chart meets no image of the open ball of radius `r⁻¹` in the chart at `∞`, so
that injective families of points of these two balls are jointly injective. It also records
that the chart at `∞` undoes its inverse everywhere, the formula `invChart.symm w⁻¹ = w` for
`w ≠ 0`, which these facts use, the criterion `w * z = 1` for `invChart.symm w` to be the point
`z` of the affine chart, the criterion `w = 0` for it to be `∞`, and that the chart at `∞` takes
points that tend to `∞` to points that tend to `0`.

## Main results

* `OnePoint.invChart_symm_inv`: for `w ≠ 0`, the inverse of the chart at `∞` maps `w⁻¹` to `w`.
* `OnePoint.invChart_symm_eq_coe_iff`: the inverse of the chart at `∞` maps `w` to the point `z`
  of the affine chart exactly when `w * z = 1`.
* `OnePoint.invChart_symm_eq_infty_iff`: the inverse of the chart at `∞` maps `w` to `∞` exactly
  when `w = 0`.
* `OnePoint.isOpenEmbedding_invChart_symm`: the inverse of the chart at `∞` is an open embedding,
  so it is continuous (`OnePoint.continuous_invChart_symm`).
* `OnePoint.invChart_invChart_symm`: the chart at `∞` undoes its inverse at every point of `𝕜`.
* `OnePoint.image_coe_closedBall_union_image_invChart_symm_closedBall`: the two closed balls of
  reciprocal radii, one in each chart, cover `OnePoint 𝕜`.
* `OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt`: no point of the closed ball of radius
  `r` of the affine chart is the image of a point of the open ball of radius `r⁻¹` of the chart
  at `∞`.
* `OnePoint.coe_ne_invChart_symm_of_ne_inv`: a point `c` of the affine chart is the image of a
  point `w` of the chart at `∞` only if `w ≠ 0` and `c = w⁻¹`.
* `OnePoint.injective_sumElim_coe_invChart_symm`: so injective families of points of these two
  balls give together an injective family of points of `OnePoint 𝕜`.
* `OnePoint.tendsto_invChart_of_tendsto_infty`: points that tend to `∞`, read in the chart at
  `∞`, tend to `0`.
-/

public section

namespace OnePoint

open Filter Metric Set Topology TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- For `w ≠ 0`, the inverse of the chart `OnePoint.invChart` at `∞` maps `w⁻¹` to the point `w`
of the affine chart. -/
theorem invChart_symm_inv {w : 𝕜} (hw : w ≠ 0) : invChart.symm w⁻¹ = (w : OnePoint 𝕜) := by
  rw [invChart_symm_of_ne_zero (inv_ne_zero hw), inv_inv]

/-- The inverse of the chart `OnePoint.invChart` at `∞` maps `w` to the point `z` of the affine
chart exactly when `w * z = 1`: it maps `0` to `∞`, and `w ≠ 0` to `w⁻¹`. -/
theorem invChart_symm_eq_coe_iff {w z : 𝕜} : invChart.symm w = (z : OnePoint 𝕜) ↔ w * z = 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [invChart_symm_of_ne_zero hw, coe_eq_coe]
    exact ⟨fun h ↦ h ▸ mul_inv_cancel₀ hw, inv_eq_of_mul_eq_one_right⟩

/-- The inverse of the chart `OnePoint.invChart` at `∞` maps `w` to `∞` exactly when `w = 0`: it
maps `0` to `∞`, and `w ≠ 0` to the point `w⁻¹` of the affine chart. -/
@[simp]
theorem invChart_symm_eq_infty_iff {w : 𝕜} : invChart.symm w = (∞ : OnePoint 𝕜) ↔ w = 0 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ h ▸ invChart_symm_zero⟩
  exact coe_ne_infty _ ((invChart_symm_of_ne_zero hw).symm.trans h)

/-- The inverse of the chart `OnePoint.invChart` at `∞` is an open embedding of `𝕜` into
`OnePoint 𝕜`. -/
theorem isOpenEmbedding_invChart_symm :
    IsOpenEmbedding (invChart.symm : 𝕜 → OnePoint 𝕜) :=
  invChart.symm.isOpenEmbedding (by rw [OpenPartialHomeomorph.symm_source, invChart_target])

/-- The inverse of the chart `OnePoint.invChart` at `∞` is continuous on all of `𝕜`. -/
@[fun_prop]
theorem continuous_invChart_symm : Continuous (invChart.symm : 𝕜 → OnePoint 𝕜) :=
  isOpenEmbedding_invChart_symm.continuous

/-- The chart `OnePoint.invChart` at `∞` undoes its inverse at every point of `𝕜`, since its
target is all of `𝕜`. (`simp` proves it from `OpenPartialHomeomorph.right_inv` and
`OnePoint.invChart_target`.) -/
theorem invChart_invChart_symm (w : 𝕜) : invChart (invChart.symm w) = w :=
  invChart.right_inv (by rw [invChart_target]; exact mem_univ w)

/-- **The two charts cover the projective line by closed balls.** For `0 < r`, every point of
`OnePoint 𝕜` is a point `c` of the affine chart with `‖c‖ ≤ r`, or the image under
`OnePoint.invChart.symm` of a point `w` with `‖w‖ ≤ r⁻¹`. -/
theorem image_coe_closedBall_union_image_invChart_symm_closedBall {r : ℝ} (hr : 0 < r) :
    ((↑) : 𝕜 → OnePoint 𝕜) '' closedBall 0 r ∪ invChart.symm '' closedBall 0 r⁻¹ = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  induction p using OnePoint.rec with
  | infty => exact Or.inr ⟨0, mem_closedBall_self (inv_pos.2 hr).le, invChart_symm_zero⟩
  | coe c =>
    by_cases hc : ‖c‖ ≤ r
    · exact Or.inl ⟨c, mem_closedBall_zero_iff.2 hc, rfl⟩
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc (by simpa using hr.le)
      refine Or.inr ⟨c⁻¹, ?_, invChart_symm_inv hc0⟩
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_anti₀ hr (not_le.1 hc).le

/-- A point `c` of the affine chart is not the image under `OnePoint.invChart.symm` of a point
`w` of the chart at `∞` unless `w ≠ 0` and `c = w⁻¹`, since equality means `w * c = 1`
(`OnePoint.invChart_symm_eq_coe_iff`). -/
theorem coe_ne_invChart_symm_of_ne_inv {c w : 𝕜} (h : w ≠ 0 → c ≠ w⁻¹) :
    (c : OnePoint 𝕜) ≠ invChart.symm w := fun e ↦
  have hwc := invChart_symm_eq_coe_iff.1 e.symm
  h (left_ne_zero_of_mul_eq_one hwc) (eq_inv_of_mul_eq_one_right hwc)

/-- **The closed ball of the affine chart misses the open ball of reciprocal radius of the chart
at `∞`.** A point `c` with `‖c‖ ≤ r` of the affine chart is not the image under
`OnePoint.invChart.symm` of a point `w` with `‖w‖ < r⁻¹`: the image of `0` is `∞`, and inversion
maps the other points of that ball outside the closed ball of radius `r`
(`TauCeti.mapsTo_inv_ball_diff_singleton_compl_closedBall`). -/
theorem coe_ne_invChart_symm_of_norm_le_of_norm_lt {c w : 𝕜} {r : ℝ} (hc : ‖c‖ ≤ r)
    (hw : ‖w‖ < r⁻¹) : (c : OnePoint 𝕜) ≠ invChart.symm w :=
  coe_ne_invChart_symm_of_ne_inv fun hw0 e ↦ mapsTo_inv_ball_diff_singleton_compl_closedBall r
    ⟨mem_ball_zero_iff.2 hw, hw0⟩ (mem_closedBall_zero_iff.2 (e ▸ hc :))

/-- **Points of reciprocal balls of the two charts are distinct.** If `c` is an injective family
of points of the affine chart with `‖c a‖ ≤ r` and `w` an injective family of points of the
chart at `∞` with `‖w b‖ < r⁻¹`, then the points `c a` and `OnePoint.invChart.symm (w b)` of
`OnePoint 𝕜`, together, form an injective family. -/
theorem injective_sumElim_coe_invChart_symm {α β : Type*} {c : α → 𝕜} {w : β → 𝕜} {r : ℝ}
    (hc : Function.Injective c) (hw : Function.Injective w) (hcr : ∀ a, ‖c a‖ ≤ r)
    (hwr : ∀ b, ‖w b‖ < r⁻¹) :
    Function.Injective (Sum.elim (fun a ↦ (c a : OnePoint 𝕜)) fun b ↦ invChart.symm (w b)) :=
  (coe_injective.comp hc).sumElim (isOpenEmbedding_invChart_symm.injective.comp hw)
    fun a b ↦ coe_ne_invChart_symm_of_norm_le_of_norm_lt (hcr a) (hwr b)

/-- **The chart at `∞` near `∞`.** If the points `y ν` of `OnePoint 𝕜` tend to `∞` along `l`,
then the points `OnePoint.invChart (y ν)` of the chart at `∞` tend to `0`. -/
theorem tendsto_invChart_of_tendsto_infty {α : Type*} {l : Filter α} {y : α → OnePoint 𝕜}
    (hy : Tendsto y l (𝓝 ∞)) : Tendsto (fun ν ↦ invChart (y ν)) l (𝓝 0) := by
  have h := (invChart.continuousAt (by simp : (∞ : OnePoint 𝕜) ∈ invChart.source)).tendsto.comp hy
  rwa [invChart_infty] at h

end OnePoint

end
