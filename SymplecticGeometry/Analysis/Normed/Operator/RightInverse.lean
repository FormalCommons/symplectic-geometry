/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The least norm of a right inverse

For a continuous linear map `f : E →L[𝕜] F`, `ContinuousLinearMap.rightInverseNorm f` is the
infimum of `‖g‖` over the continuous linear right inverses `g : F →L[𝕜] E` of `f`, that is, over
the `g` with `f ∘L g = id`. It is `0` when `f` has no right inverse (Mathlib's
`Metric.infDist_empty`), and also when `F` is trivial, since then `0` is a right inverse. Its
reciprocal measures how surjective `f` is, quantitatively: for finite-dimensional `E` and `F` over
a proper field, a nontrivial `F` and `c > 0`, `c ≤ (rightInverseNorm f)⁻¹` exactly when `f` has a
right inverse of norm at most `c⁻¹`.

## Main definitions and results

* `ContinuousLinearMap.rightInverseNorm`: the least norm of a right inverse.
* `ContinuousLinearMap.inv_norm_le_rightInverseNorm`: on a nontrivial target, a map with a right
  inverse has `‖f‖⁻¹ ≤ rightInverseNorm f`.
* `ContinuousLinearMap.exists_rightInverse_norm_eq`: in finite dimension, a map with a right
  inverse has one of norm `rightInverseNorm f`.
* `ContinuousLinearMap.le_inv_rightInverseNorm_iff`: `c ≤ (rightInverseNorm f)⁻¹` exactly when `f`
  has a right inverse of norm at most `c⁻¹`.
* `ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le`:
  `(rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹`, and
  `ContinuousLinearMap.abs_inv_rightInverseNorm_add_sub_le`: `(rightInverseNorm ·)⁻¹` is
  `1`-Lipschitz.

The stability comes from Tau Ceti's
`ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_lt`: a right inverse `g` of `f` is
an approximate right inverse of `f + h`, since `(f + h) ∘L g - id = h ∘L g`, and that lemma
corrects it to an exact one.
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

/-- On a trivial target, `0` is a right inverse, so `rightInverseNorm f = 0`. -/
theorem rightInverseNorm_eq_zero_of_subsingleton [Subsingleton F] (f : E →L[𝕜] F) :
    rightInverseNorm f = 0 :=
  le_antisymm ((rightInverseNorm_le (g := 0) (Subsingleton.elim _ _)).trans_eq norm_zero)
    (rightInverseNorm_nonneg f)

theorem isClosed_setOf_comp_eq_id (f : E →L[𝕜] F) :
    IsClosed {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F} :=
  isClosed_eq (compL 𝕜 F E F f).continuous continuous_const

/-- **A right inverse has norm at least the reciprocal of the norm of the map**, on a nontrivial
target: if `f` has a right inverse, then `‖f‖⁻¹ ≤ rightInverseNorm f`. -/
theorem inv_norm_le_rightInverseNorm [Nontrivial F] {f : E →L[𝕜] F}
    (hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F) :
    ‖f‖⁻¹ ≤ rightInverseNorm f := by
  rw [rightInverseNorm_def]
  obtain ⟨g₀, hg₀⟩ := hf
  refine (le_infDist ⟨g₀, hg₀⟩).2 fun g (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) ↦ ?_
  rw [dist_zero_left]
  rcases (norm_nonneg f).eq_or_lt with hf0 | hf0
  · rw [← hf0, inv_zero]
    exact norm_nonneg g
  rw [inv_le_iff_one_le_mul₀' hf0, ← norm_id (𝕜 := 𝕜) (E := F), ← hg]
  exact opNorm_comp_le f g

/-- On a nontrivial target, a map with a right inverse has `0 < rightInverseNorm f`. -/
theorem rightInverseNorm_pos [Nontrivial F] {f : E →L[𝕜] F}
    (hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F) :
    0 < rightInverseNorm f := by
  refine (inv_pos.2 (norm_pos_iff.2 ?_)).trans_le (inv_norm_le_rightInverseNorm hf)
  rintro rfl
  obtain ⟨g, hg⟩ := hf
  rw [zero_comp] at hg
  have h1 := norm_id (𝕜 := 𝕜) (E := F)
  rw [← hg, norm_zero] at h1
  exact zero_ne_one h1

section FiniteDimensional

variable [ProperSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- **The least norm of a right inverse is attained**, for finite-dimensional spaces over a
proper field: a map with a right inverse has one of norm `rightInverseNorm f`. -/
theorem exists_rightInverse_norm_eq {f : E →L[𝕜] F}
    (hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F) :
    ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F ∧ ‖g‖ = rightInverseNorm f := by
  have := FiniteDimensional.proper 𝕜 (F →L[𝕜] E)
  obtain ⟨g, hg, he⟩ := (isClosed_setOf_comp_eq_id f).exists_infDist_eq_dist hf 0
  exact ⟨g, hg, by rw [rightInverseNorm_def, he, dist_zero_left]⟩

/-- **Right inverses of bounded norm.** For finite-dimensional spaces over a proper field, a
nontrivial target and `c > 0`, `c` is at most the reciprocal of `rightInverseNorm f` exactly when
`f` has a right inverse of norm at most `c⁻¹`. -/
theorem le_inv_rightInverseNorm_iff [Nontrivial F] {f : E →L[𝕜] F} {c : ℝ} (hc : 0 < c) :
    c ≤ (rightInverseNorm f)⁻¹ ↔
      ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F ∧ ‖g‖ ≤ c⁻¹ := by
  by_cases hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F
  · rw [le_inv_comm₀ hc (rightInverseNorm_pos hf)]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := exists_rightInverse_norm_eq hf
      exact ⟨g, hg, he.trans_le h⟩
    · rintro ⟨g, hg, hgc⟩
      exact (rightInverseNorm_le hg).trans hgc
  · push Not at hf
    rw [rightInverseNorm_eq_zero_of_forall_ne hf, inv_zero]
    exact iff_of_false hc.not_ge fun ⟨g, hg, _⟩ ↦ hf g hg

/-- **The reciprocal of the least norm of a right inverse is stable.** For finite-dimensional
spaces over a proper field, adding `h` to `f` lowers `(rightInverseNorm f)⁻¹` by at most
`‖h‖`. -/
theorem inv_rightInverseNorm_sub_norm_le (f h : E →L[𝕜] F) :
    (rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹ := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [rightInverseNorm_eq_zero_of_subsingleton, rightInverseNorm_eq_zero_of_subsingleton,
      inv_zero, sub_nonpos]
    exact norm_nonneg h
  have := FiniteDimensional.completeSpace 𝕜 F
  set c := (rightInverseNorm f)⁻¹
  rcases le_or_gt c ‖h‖ with hch | hch
  · exact (sub_nonpos.2 hch).trans (inv_nonneg.2 (rightInverseNorm_nonneg _))
  have hc : 0 < c := (norm_nonneg h).trans_lt hch
  obtain ⟨g, hg, hgc⟩ := (le_inv_rightInverseNorm_iff hc).1 le_rfl
  -- `g` is an approximate right inverse of `f + h`.
  have hd : (f + h) ∘L g - ContinuousLinearMap.id 𝕜 F = h ∘L g := by
    rw [add_comp, hg, add_sub_cancel_left]
  have hhg : ‖h‖ * ‖g‖ < 1 := by
    calc ‖h‖ * ‖g‖ ≤ ‖h‖ * c⁻¹ := by gcongr
      _ < c * c⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hd' : ‖(f + h) ∘L g - ContinuousLinearMap.id 𝕜 F‖ ≤ ‖h‖ * ‖g‖ := by
    rw [hd]
    exact opNorm_comp_le h g
  obtain ⟨g', hg', hg'n⟩ :=
    (f + h).exists_rightInverse_of_norm_comp_sub_id_lt g (hd'.trans_lt hhg)
  refine (le_inv_rightInverseNorm_iff (sub_pos.2 hch)).2 ⟨g', hg', hg'n.trans ?_⟩
  have h1 : 0 < 1 - ‖h‖ * ‖g‖ := sub_pos.2 hhg
  calc ‖g‖ * (1 - ‖(f + h) ∘L g - ContinuousLinearMap.id 𝕜 F‖)⁻¹
      ≤ ‖g‖ * (1 - ‖h‖ * ‖g‖)⁻¹ := by gcongr
    _ ≤ (c - ‖h‖)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hch)]
      have : ‖g‖ * c ≤ 1 := by
        calc ‖g‖ * c ≤ c⁻¹ * c := by gcongr
          _ = 1 := inv_mul_cancel₀ hc.ne'
      nlinarith [norm_nonneg h, norm_nonneg g]

/-- `(rightInverseNorm ·)⁻¹` is `1`-Lipschitz, for finite-dimensional spaces over a proper
field. -/
theorem abs_inv_rightInverseNorm_add_sub_le (f h : E →L[𝕜] F) :
    |(rightInverseNorm (f + h))⁻¹ - (rightInverseNorm f)⁻¹| ≤ ‖h‖ := by
  have h₁ := inv_rightInverseNorm_sub_norm_le f h
  have h₂ := inv_rightInverseNorm_sub_norm_le (f + h) (-h)
  rw [add_neg_cancel_right, norm_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

end FiniteDimensional

end ContinuousLinearMap

end
