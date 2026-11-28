/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The least norm of a right inverse

For a continuous linear map `f : E →L[𝕜] F`, `ContinuousLinearMap.rightInverseNorm f` is the
infimum of `‖g‖` over the continuous linear right inverses `g : F →L[𝕜] E` of `f`, that is, over
the `g` with `f ∘L g = id`. It is `0` when `f` has no right inverse (Mathlib's
`Metric.infDist_empty`). Its reciprocal measures how surjective `f` is, quantitatively: for
finite-dimensional `E` and `F` over `ℝ` and `c > 0`, `c ≤ (rightInverseNorm f)⁻¹` exactly when
`f` has a right inverse of norm at most `c⁻¹`.

## Main definitions and results

* `ContinuousLinearMap.rightInverseNorm`: the least norm of a right inverse.
* `ContinuousLinearMap.exists_rightInverse_norm_eq`: in finite dimension, a map with a right
  inverse has one of norm `rightInverseNorm f`.
* `ContinuousLinearMap.le_inv_rightInverseNorm_iff`: `c ≤ (rightInverseNorm f)⁻¹` exactly when `f`
  has a right inverse of norm at most `c⁻¹`.
* `ContinuousLinearMap.exists_rightInverse_add_norm_le`: if `g` is a right inverse of `f` and
  `‖h‖ * ‖g‖ < 1`, then `f + h` has a right inverse of norm at most `‖g‖ / (1 - ‖h‖ * ‖g‖)`.
* `ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le`: hence
  `(rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹`, and
  `abs_inv_rightInverseNorm_add_sub_le`: `(rightInverseNorm ·)⁻¹` is `1`-Lipschitz.

The perturbation is the Neumann series: `(f + h) ∘L g = 1 + h ∘L g` is a unit of `F →L[𝕜] F`
(Mathlib's `Units.oneSub`), and `g ∘L (1 + h ∘L g)⁻¹` is a right inverse of `f + h`; this follows
the proof of the library's `ContinuousLinearEquiv.addOfNormLt`, for right inverses in place of
inverses.
-/

public section

open Metric

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **least norm of a right inverse** of `f : E →L[𝕜] F`: the infimum of `‖g‖` over the
continuous linear maps `g : F →L[𝕜] E` with `f ∘L g = id`, and `0` if there is none. -/
noncomputable def rightInverseNorm (f : E →L[𝕜] F) : ℝ :=
  infDist 0 {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F}

theorem rightInverseNorm_def (f : E →L[𝕜] F) :
    rightInverseNorm f = infDist 0 {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F} :=
  (rfl)

theorem rightInverseNorm_nonneg (f : E →L[𝕜] F) : 0 ≤ rightInverseNorm f :=
  infDist_nonneg

/-- The least norm of a right inverse is at most the norm of each right inverse. -/
theorem rightInverseNorm_le {f : E →L[𝕜] F} {g : F →L[𝕜] E}
    (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) : rightInverseNorm f ≤ ‖g‖ := by
  rw [rightInverseNorm_def, ← dist_zero_left]
  exact infDist_le_dist_of_mem hg

/-- A map without a right inverse has `rightInverseNorm f = 0`. -/
theorem rightInverseNorm_eq_zero_of_forall_ne {f : E →L[𝕜] F}
    (hf : ∀ g : F →L[𝕜] E, f ∘L g ≠ ContinuousLinearMap.id 𝕜 F) : rightInverseNorm f = 0 := by
  have he : {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F} = ∅ :=
    Set.eq_empty_of_forall_notMem hf
  rw [rightInverseNorm_def, he, infDist_empty]

theorem isClosed_setOf_comp_eq_id (f : E →L[𝕜] F) :
    IsClosed {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F} :=
  isClosed_eq (compL 𝕜 F E F f).continuous continuous_const

/-- **The least norm of a right inverse is attained**, for finite-dimensional real spaces: a map
with a right inverse has one of norm `rightInverseNorm f`. -/
theorem exists_rightInverse_norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E →L[ℝ] F} (hf : ∃ g : F →L[ℝ] E, f ∘L g = ContinuousLinearMap.id ℝ F) :
    ∃ g : F →L[ℝ] E, f ∘L g = ContinuousLinearMap.id ℝ F ∧ ‖g‖ = rightInverseNorm f := by
  obtain ⟨g, hg, he⟩ := (isClosed_setOf_comp_eq_id f).exists_infDist_eq_dist hf 0
  exact ⟨g, hg, by rw [rightInverseNorm_def, he, dist_zero_left]⟩

/-- On a nontrivial target, a map with a right inverse has `0 < rightInverseNorm f`, in finite
dimension. -/
theorem rightInverseNorm_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] {f : E →L[ℝ] F} (hf : ∃ g : F →L[ℝ] E, f ∘L g = ContinuousLinearMap.id ℝ F) :
    0 < rightInverseNorm f := by
  obtain ⟨g, hg, he⟩ := exists_rightInverse_norm_eq hf
  rw [← he, norm_pos_iff]
  rintro rfl
  rw [comp_zero] at hg
  exact zero_ne_one hg

/-- **Right inverses of bounded norm.** For finite-dimensional real spaces, a nontrivial target
and `c > 0`, `c` is at most the reciprocal of `rightInverseNorm f` exactly when `f` has a right
inverse of norm at most `c⁻¹`. -/
theorem le_inv_rightInverseNorm_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] {f : E →L[ℝ] F} {c : ℝ} (hc : 0 < c) :
    c ≤ (rightInverseNorm f)⁻¹ ↔
      ∃ g : F →L[ℝ] E, f ∘L g = ContinuousLinearMap.id ℝ F ∧ ‖g‖ ≤ c⁻¹ := by
  by_cases hf : ∃ g : F →L[ℝ] E, f ∘L g = ContinuousLinearMap.id ℝ F
  · have hpos := rightInverseNorm_pos hf
    rw [le_inv_comm₀ hc hpos]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := exists_rightInverse_norm_eq hf
      exact ⟨g, hg, he.trans_le h⟩
    · rintro ⟨g, hg, hgc⟩
      exact (rightInverseNorm_le hg).trans hgc
  · push Not at hf
    rw [rightInverseNorm_eq_zero_of_forall_ne hf, inv_zero]
    exact iff_of_false hc.not_ge fun ⟨g, hg, _⟩ ↦ hf g hg

/-- **Small perturbations keep a right inverse.** If `g` is a right inverse of `f`, `F` is
complete and `‖h‖ * ‖g‖ < 1`, then `f + h` has a right inverse of norm at most
`‖g‖ / (1 - ‖h‖ * ‖g‖)`. -/
theorem exists_rightInverse_add_norm_le [CompleteSpace F] {f h : E →L[𝕜] F} {g : F →L[𝕜] E}
    (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) (hhg : ‖h‖ * ‖g‖ < 1) :
    ∃ g' : F →L[𝕜] E, (f + h) ∘L g' = ContinuousLinearMap.id 𝕜 F ∧
      ‖g'‖ ≤ ‖g‖ / (1 - ‖h‖ * ‖g‖) := by
  have ht : ‖-(h ∘L g)‖ ≤ ‖h‖ * ‖g‖ := by
    rw [norm_neg]
    exact opNorm_comp_le h g
  set u := Units.oneSub (-(h ∘L g)) (ht.trans_lt hhg)
  have hu : (u : F →L[𝕜] F) = (f + h) ∘L g := by
    rw [Units.val_oneSub, sub_neg_eq_add, add_comp, hg, one_def]
  refine ⟨g ∘L (↑u⁻¹ : F →L[𝕜] F), ?_, ?_⟩
  · rw [← comp_assoc, ← hu]
    exact u.mul_inv
  · have hinv : ‖(↑u⁻¹ : F →L[𝕜] F)‖ ≤ (1 - ‖h‖ * ‖g‖)⁻¹ := by
      refine (tsum_geometric_le_of_norm_lt_one _ (ht.trans_lt hhg)).trans ?_
      have h1 : ‖(1 : F →L[𝕜] F)‖ ≤ 1 := norm_id_le
      have h2 : (1 - ‖-(h ∘L g)‖)⁻¹ ≤ (1 - ‖h‖ * ‖g‖)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      linarith
    calc ‖g ∘L (↑u⁻¹ : F →L[𝕜] F)‖ ≤ ‖g‖ * ‖(↑u⁻¹ : F →L[𝕜] F)‖ := opNorm_comp_le _ _
      _ ≤ ‖g‖ * (1 - ‖h‖ * ‖g‖)⁻¹ := by gcongr
      _ = _ := (div_eq_mul_inv _ _).symm

/-- **The reciprocal of the least norm of a right inverse is stable.** For finite-dimensional
real spaces and a nontrivial target, adding `h` to `f` lowers `(rightInverseNorm f)⁻¹` by at most
`‖h‖`. -/
theorem inv_rightInverseNorm_sub_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] (f h : E →L[ℝ] F) :
    (rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹ := by
  set c := (rightInverseNorm f)⁻¹
  rcases le_or_gt c ‖h‖ with hch | hch
  · exact (sub_nonpos.2 hch).trans (inv_nonneg.2 (rightInverseNorm_nonneg _))
  have hc : 0 < c := (norm_nonneg h).trans_lt hch
  obtain ⟨g, hg, hgc⟩ := (le_inv_rightInverseNorm_iff hc).1 le_rfl
  have hhg : ‖h‖ * ‖g‖ < 1 := by
    calc ‖h‖ * ‖g‖ ≤ ‖h‖ * c⁻¹ := by gcongr
      _ < c * c⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  obtain ⟨g', hg', hg'n⟩ := exists_rightInverse_add_norm_le hg hhg
  refine (le_inv_rightInverseNorm_iff (sub_pos.2 hch)).2 ⟨g', hg', hg'n.trans ?_⟩
  have h1 : 0 < 1 - ‖h‖ * ‖g‖ := sub_pos.2 hhg
  rw [div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hch)]
  have : ‖g‖ * c ≤ 1 := by
    calc ‖g‖ * c ≤ c⁻¹ * c := by gcongr
      _ = 1 := inv_mul_cancel₀ hc.ne'
  nlinarith [norm_nonneg h, norm_nonneg g]

/-- `(rightInverseNorm ·)⁻¹` is `1`-Lipschitz, for finite-dimensional real spaces and a
nontrivial target. -/
theorem abs_inv_rightInverseNorm_add_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (f h : E →L[ℝ] F) :
    |(rightInverseNorm (f + h))⁻¹ - (rightInverseNorm f)⁻¹| ≤ ‖h‖ := by
  have h₁ := inv_rightInverseNorm_sub_norm_le f h
  have h₂ := inv_rightInverseNorm_sub_norm_le (f + h) (-h)
  rw [add_neg_cancel_right, norm_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

end ContinuousLinearMap

end
