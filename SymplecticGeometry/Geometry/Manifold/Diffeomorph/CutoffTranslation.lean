/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Analysis.Normed.Group.Lipschitz

/-!
# Translating finitely many points by a cut-off

Let `E` be a real normed space with smooth bump functions, `χ : ContDiffBump (0 : E)` a bump of
radii `χ.rIn < χ.rOut`, `a : ι → E` finitely many centres whose open balls of radius `χ.rOut` are
pairwise disjoint, and `d : ι → E` displacements. The map
`z ↦ z + Σ i, χ (z - a i) • d i` translates the closed ball of radius `χ.rIn` about each `a i` by
`d i`, and fixes every point outside the balls of radius `χ.rOut`.

If `χ` is `L`-Lipschitz, the displacement field `cutoffDisplacement χ a d` is
`L * Σ i, ‖d i‖`-Lipschitz. Under the smallness condition `L * Σ i, ‖d i‖ < 1 / 2`, which defines
an open set of `d` (`isOpen_setOf_mul_sum_norm_lt`), it is `2⁻¹`-Lipschitz, with the same constant
for every such `d`, and on a Banach space the map is the `C^n` diffeomorphism
`LipschitzWith.idAddDiffeomorph` of Tau Ceti (`cutoffTranslation`); each `‖d i‖` is then less than
`(χ.rOut - χ.rIn) / 2`. A Lipschitz constant of `χ` exists in finite dimension by
`ContDiff.lipschitzWith_of_hasCompactSupport`.

The construction is the one of Tau Ceti's `TauCeti.exists_diffeomorph_family_apply_eq_add`, a
bump times a translation made a diffeomorphism through `LipschitzWith.idAddDiffeomorph`, here
with finitely many centres and without the cut-off in the displacement.

## Main definitions

* `SymplecticGeometry.cutoffDisplacement χ a d`: the map `z ↦ Σ i, χ (z - a i) • d i`.
* `SymplecticGeometry.cutoffTranslation`: the diffeomorphism `z ↦ z + cutoffDisplacement χ a d z`
  of `E` for small `d`.

## Main results

* `SymplecticGeometry.lipschitzWith_cutoffDisplacement`: the Lipschitz constant of the
  displacement field.
* `SymplecticGeometry.cutoffTranslation_apply_add`, `cutoffTranslation_apply_center`: the
  translation by `d i` near `a i`, and `a i ↦ a i + d i`.
* `SymplecticGeometry.cutoffTranslation_apply_of_notMem`,
  `cutoffTranslation_eventuallyEq_id`: the identity off the balls of radius `χ.rOut`.
* The matching statements for the inverse, `cutoffTranslation_symm_*`.
-/

public section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {ι : Type*} [Fintype ι]

/-- The displacement field `z ↦ Σ i, χ (z - a i) • d i` of the cut-off translation of the
centres `a i` by `d i`. -/
noncomputable def cutoffDisplacement (χ : ContDiffBump (0 : E)) (a d : ι → E) (z : E) : E :=
  ∑ i, χ (z - a i) • d i

variable (χ : ContDiffBump (0 : E)) (a d : ι → E)

theorem cutoffDisplacement_apply (z : E) :
    cutoffDisplacement χ a d z = ∑ i, χ (z - a i) • d i :=
  (rfl)

theorem contDiff_cutoffDisplacement {n : ℕ∞} : ContDiff ℝ n (cutoffDisplacement χ a d) := by
  have : cutoffDisplacement χ a d = fun z ↦ ∑ i, χ (z - a i) • d i :=
    funext (cutoffDisplacement_apply χ a d)
  rw [this]
  refine ContDiff.sum fun i _ ↦ ContDiff.smul ?_ contDiff_const
  exact χ.contDiff.comp (contDiff_id.sub contDiff_const)

/-- If `χ` is `L`-Lipschitz, the displacement field is `L * Σ i, ‖d i‖`-Lipschitz. -/
theorem lipschitzWith_cutoffDisplacement {L : ℝ≥0} (hL : LipschitzWith L χ) :
    LipschitzWith (L * ∑ i, ‖d i‖₊) (cutoffDisplacement χ a d) := by
  have : cutoffDisplacement χ a d = fun z ↦ ∑ i, χ (z - a i) • d i :=
    funext (cutoffDisplacement_apply χ a d)
  rw [this, Finset.mul_sum]
  refine LipschitzWith.fun_sum fun i _ ↦ ?_
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
    mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using hL.dist_le_mul (z - a i) (w - a i)

/-- Under the smallness condition `L * Σ i, ‖d i‖ < 1 / 2`, the displacement field is
`2⁻¹`-Lipschitz. -/
theorem lipschitzWith_inv_two_cutoffDisplacement {L : ℝ≥0} (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) : LipschitzWith 2⁻¹ (cutoffDisplacement χ a d) := by
  refine (lipschitzWith_cutoffDisplacement χ a d hL).weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sum]
  simpa using hd.le

omit [NormedSpace ℝ E] [HasContDiffBump E] in
/-- The smallness condition `L * Σ i, ‖d i‖ < 1 / 2` defines an open set of displacements. -/
theorem isOpen_setOf_mul_sum_norm_lt (L : ℝ) :
    IsOpen {d : ι → E | L * ∑ i, ‖d i‖ < 1 / 2} :=
  isOpen_lt (by fun_prop) continuous_const

omit [Fintype ι] in
/-- A Lipschitz constant `L` of a bump `χ` is at least `1 / (χ.rOut - χ.rIn)` in a nontrivial
space: `χ` falls from `1` to `0` over a segment of length `χ.rOut - χ.rIn`. -/
theorem _root_.ContDiffBump.one_le_mul_sub_of_lipschitzWith [Nontrivial E] {L : ℝ≥0}
    (hL : LipschitzWith L χ) : 1 ≤ L * (χ.rOut - χ.rIn) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have h1 : χ (χ.rIn • v) = 1 :=
    χ.one_of_mem_closedBall (by simp [norm_smul, hv, abs_of_pos χ.rIn_pos])
  have h0 : χ (χ.rOut • v) = 0 :=
    χ.zero_of_le_dist (by simp [norm_smul, hv, abs_of_pos χ.rOut_pos])
  have := hL.dist_le_mul (χ.rIn • v) (χ.rOut • v)
  rw [h1, h0, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm χ.rIn,
    abs_of_pos (sub_pos.2 χ.rIn_lt_rOut)] at this
  simpa using this

/-- Under the smallness condition, each displacement is shorter than `(χ.rOut - χ.rIn) / 2`. -/
theorem norm_lt_of_mul_sum_norm_lt {L : ℝ≥0} (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) (i : ι) : ‖d i‖ < (χ.rOut - χ.rIn) / 2 := by
  have hr := sub_pos.2 χ.rIn_lt_rOut
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (d i) 0, norm_zero]
    positivity
  have h1 := χ.one_le_mul_sub_of_lipschitzWith hL
  have hi : L * ‖d i‖ < 1 / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (d j)) (Finset.mem_univ i)) L.coe_nonneg) hd
  nlinarith [norm_nonneg (d i)]

variable {χ a d}

/-- On the closed ball of radius `χ.rIn` about `a i`, the displacement field is `d i`. -/
theorem cutoffDisplacement_eq_of_mem_closedBall
    (ha : Pairwise (Disjoint on fun i ↦ ball (a i) χ.rOut)) {i : ι} {z : E}
    (hz : z ∈ closedBall (a i) χ.rIn) : cutoffDisplacement χ a d z = d i := by
  rw [cutoffDisplacement_apply, Finset.sum_eq_single i]
  · rw [χ.one_of_mem_closedBall (by simpa [dist_eq_norm] using hz), one_smul]
  · intro j _ hji
    have hzi : z ∈ ball (a i) χ.rOut := closedBall_subset_ball χ.rIn_lt_rOut hz
    have hzj : z ∉ ball (a j) χ.rOut := fun h ↦ (ha hji).notMem_of_mem_right hzi h
    rw [χ.zero_of_le_dist (by simpa [mem_ball, dist_eq_norm] using hzj), zero_smul]
  · simp

/-- Outside the open balls of radius `χ.rOut` about the centres, the displacement field
vanishes. -/
theorem cutoffDisplacement_eq_zero {z : E} (hz : z ∉ ⋃ i, ball (a i) χ.rOut) :
    cutoffDisplacement χ a d z = 0 := by
  rw [cutoffDisplacement_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : z ∉ ball (a i) χ.rOut := fun h ↦ hz (mem_iUnion_of_mem i h)
  rw [χ.zero_of_le_dist (by simpa [mem_ball, dist_eq_norm] using this), zero_smul]

/-- Near each point outside the closed balls of radius `χ.rOut` about the centres, the
displacement field vanishes. -/
theorem cutoffDisplacement_eventuallyEq_zero {p : E} (hp : p ∉ ⋃ i, closedBall (a i) χ.rOut) :
    cutoffDisplacement χ a d =ᶠ[𝓝 p] 0 := by
  have hc : IsClosed (⋃ i, closedBall (a i) χ.rOut) := isClosed_iUnion_of_finite fun _ ↦
    isClosed_closedBall
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with z hz
  refine cutoffDisplacement_eq_zero fun h ↦ hz ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion_of_mem i (ball_subset_closedBall hi)

variable [CompleteSpace E] {L : ℝ≥0} {n : ℕ∞}

variable (χ a d) in
/-- The cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` of the centres `a i` by `d i`, for
`χ` `L`-Lipschitz and `L * Σ i, ‖d i‖ < 1 / 2`: a `C^n` diffeomorphism of `E`, `1 ≤ n`, given by
`LipschitzWith.idAddDiffeomorph` with the constant `2⁻¹` for every such `d`. -/
noncomputable def cutoffTranslation (hL : LipschitzWith L χ) (hd : L * ∑ i, ‖d i‖ < 1 / 2)
    (hn : 1 ≤ n) :
    E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
  (lipschitzWith_inv_two_cutoffDisplacement χ a d hL hd).idAddDiffeomorph (by norm_num)
    (contDiff_cutoffDisplacement χ a d) (by exact_mod_cast hn)

theorem cutoffTranslation_def (hL : LipschitzWith L χ) (hd : L * ∑ i, ‖d i‖ < 1 / 2)
    (hn : 1 ≤ n) :
    cutoffTranslation χ a d hL hd hn =
      (lipschitzWith_inv_two_cutoffDisplacement χ a d hL hd).idAddDiffeomorph (by norm_num)
        (contDiff_cutoffDisplacement χ a d) (by exact_mod_cast hn) :=
  (rfl)

theorem cutoffTranslation_apply (hL : LipschitzWith L χ) (hd : L * ∑ i, ‖d i‖ < 1 / 2)
    (hn : 1 ≤ n) (z : E) :
    cutoffTranslation χ a d hL hd hn z = z + ∑ i, χ (z - a i) • d i := by
  simp only [cutoffTranslation_def, LipschitzWith.coe_idAddDiffeomorph, cutoffDisplacement_apply]

variable (hL : LipschitzWith L χ) (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n)
include hL hd hn

/-- On the closed ball of radius `χ.rIn` about `a i`, the cut-off translation is the
translation by `d i`. -/
theorem cutoffTranslation_apply_add (ha : Pairwise (Disjoint on fun i ↦ ball (a i) χ.rOut))
    {i : ι} {z : E} (hz : z ∈ closedBall (a i) χ.rIn) :
    cutoffTranslation χ a d hL hd hn z = z + d i := by
  rw [cutoffTranslation_apply, ← cutoffDisplacement_apply,
    cutoffDisplacement_eq_of_mem_closedBall ha hz]

/-- The cut-off translation carries each centre `a i` to `a i + d i`. -/
theorem cutoffTranslation_apply_center (ha : Pairwise (Disjoint on fun i ↦ ball (a i) χ.rOut))
    (i : ι) : cutoffTranslation χ a d hL hd hn (a i) = a i + d i :=
  cutoffTranslation_apply_add hL hd hn ha (mem_closedBall_self χ.rIn_pos.le)

/-- The cut-off translation fixes each point outside the open balls of radius `χ.rOut`. -/
theorem cutoffTranslation_apply_of_notMem {z : E} (hz : z ∉ ⋃ i, ball (a i) χ.rOut) :
    cutoffTranslation χ a d hL hd hn z = z := by
  rw [cutoffTranslation_apply, ← cutoffDisplacement_apply, cutoffDisplacement_eq_zero hz,
    add_zero]

/-- Near each point outside the closed balls of radius `χ.rOut`, the cut-off translation is the
identity. -/
theorem cutoffTranslation_eventuallyEq_id {p : E} (hp : p ∉ ⋃ i, closedBall (a i) χ.rOut) :
    cutoffTranslation χ a d hL hd hn =ᶠ[𝓝 p] id := by
  filter_upwards [cutoffDisplacement_eventuallyEq_zero (d := d) hp] with z hz
  rw [cutoffTranslation_apply, ← cutoffDisplacement_apply, hz, Pi.zero_apply, add_zero, id]

/-- The inverse of the cut-off translation is the translation by `-d i` on the closed ball of
radius `χ.rIn` about `a i + d i`. -/
theorem cutoffTranslation_symm_apply_add
    (ha : Pairwise (Disjoint on fun i ↦ ball (a i) χ.rOut)) {i : ι} {z : E}
    (hz : z ∈ closedBall (a i) χ.rIn) :
    (cutoffTranslation χ a d hL hd hn).symm (z + d i) = z := by
  rw [← cutoffTranslation_apply_add hL hd hn ha hz, Diffeomorph.symm_apply_apply]

/-- The inverse of the cut-off translation carries `a i + d i` to `a i`. -/
theorem cutoffTranslation_symm_apply_center
    (ha : Pairwise (Disjoint on fun i ↦ ball (a i) χ.rOut)) (i : ι) :
    (cutoffTranslation χ a d hL hd hn).symm (a i + d i) = a i :=
  cutoffTranslation_symm_apply_add hL hd hn ha (mem_closedBall_self χ.rIn_pos.le)

/-- The inverse of the cut-off translation fixes each point outside the open balls of radius
`χ.rOut`. -/
theorem cutoffTranslation_symm_apply_of_notMem {z : E} (hz : z ∉ ⋃ i, ball (a i) χ.rOut) :
    (cutoffTranslation χ a d hL hd hn).symm z = z := by
  conv_lhs => rw [← cutoffTranslation_apply_of_notMem hL hd hn hz]
  exact Diffeomorph.symm_apply_apply _ _

/-- Near each point outside the closed balls of radius `χ.rOut`, the inverse of the cut-off
translation is the identity. -/
theorem cutoffTranslation_symm_eventuallyEq_id {p : E}
    (hp : p ∉ ⋃ i, closedBall (a i) χ.rOut) :
    (cutoffTranslation χ a d hL hd hn).symm =ᶠ[𝓝 p] id := by
  filter_upwards [cutoffTranslation_eventuallyEq_id hL hd hn hp] with z hz
  rw [id_eq] at hz
  conv_lhs => rw [← hz]
  exact Diffeomorph.symm_apply_apply _ _

end SymplecticGeometry

end
