/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SymplecticGeometry.Analysis.Normed.Operator.SmulAddSmulRight
import TauCeti.Analysis.Normed.Operator.Basic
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
* `ContinuousLinearMap.le_rightInverseNorm`: a lower bound on the norms of all right inverses of a
  map that has one is a lower bound on `rightInverseNorm f`.
* `ContinuousLinearMap.inv_norm_le_rightInverseNorm`: on a nontrivial target, a map with a right
  inverse has `‖f‖⁻¹ ≤ rightInverseNorm f`.
* `ContinuousLinearMap.exists_rightInverse_norm_eq`: in finite dimension, a map with a right
  inverse has one of norm `rightInverseNorm f`.
* `ContinuousLinearMap.inv_norm_le_inv_rightInverseNorm`: a right inverse `g` of `f` has
  `‖g‖⁻¹ ≤ (rightInverseNorm f)⁻¹`, and
  `ContinuousLinearMap.le_inv_rightInverseNorm_of_norm_le`: on a nontrivial target, a right
  inverse of norm at most `c⁻¹` gives `c ≤ (rightInverseNorm f)⁻¹`.
* `ContinuousLinearMap.inv_rightInverseNorm_comp_le`: composing `f` with `A` on the source and a
  continuous linear equivalence `C` on the target multiplies `(rightInverseNorm f)⁻¹` by at most
  `‖A‖ ‖C‖`, and `ContinuousLinearMap.inv_rightInverseNorm_smul`: scaling `f` by `c` multiplies
  it by `‖c‖`. `ContinuousLinearMap.inv_rightInverseNorm_linearIsometryEquiv_comp_le` and
  `ContinuousLinearMap.rightInverseNorm_linearIsometryEquiv_comp`: composing `f` with a linear
  isometry equivalence on the target does not change `rightInverseNorm f`.
* `ContinuousLinearMap.le_inv_rightInverseNorm_iff`: in finite dimension,
  `c ≤ (rightInverseNorm f)⁻¹` exactly when `f` has a right inverse of norm at most `c⁻¹`, and
  `ContinuousLinearMap.le_inv_rightInverseNorm_iff_forall_mul_norm_le`: when `E` and `F` also
  have the same dimension, exactly when `c * ‖v‖ ≤ ‖f v‖` for every `v`.
* `ContinuousLinearMap.inv_norm_sub_norm_le_inv_rightInverseNorm_add`: for a complete target and a
  right inverse `g` of `f`, `‖g‖⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹`.
* `ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le`: for a complete target,
  `(rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹`, and
  `ContinuousLinearMap.abs_inv_rightInverseNorm_add_sub_le`:
  `|(rightInverseNorm (f + h))⁻¹ - (rightInverseNorm f)⁻¹| ≤ ‖h‖`.
* `ContinuousLinearMap.lipschitzWith_inv_rightInverseNorm`: for a complete target,
  `(rightInverseNorm ·)⁻¹` is `1`-Lipschitz, hence continuous
  (`ContinuousLinearMap.continuous_inv_rightInverseNorm`).
* `ContinuousLinearMap.maxNormInvRightInverseNorm`: `max ‖a‖ (rightInverseNorm f)⁻¹` for
  `a : F`, with `ContinuousLinearMap.le_maxNormInvRightInverseNorm_iff`: in finite dimension,
  with `E` and `F` of the same dimension and `F` nontrivial, `c` is at most it exactly when
  `‖a‖ < c` implies `c * ‖v‖ ≤ ‖f v‖` for every `v`, and its forward direction
  `ContinuousLinearMap.mul_norm_le_of_le_maxNormInvRightInverseNorm` for any target;
  `ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le`: for a complete target, adding
  `b` to `a` and `h` to `f` moves it by at most `max ‖b‖ ‖h‖`; and
  `ContinuousLinearMap.exists_div_le_maxNormInvRightInverseNorm_smul_add_smulRight`: in finite
  dimension, scaling `a` and `f` by `γ` with `r ≤ ‖γ‖` and adding to `f` a rank-one map
  `e.smulRight a` with `‖e‖ ≤ K` lowers it by at most a factor that depends only on `r` and
  `K`.

The stability comes from Tau Ceti's
`ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_lt`: a right inverse `g` of `f` is
an approximate right inverse of `f + h`, since `(f + h) ∘L g - id = h ∘L g`, and that lemma
corrects it to an exact one. Letting `‖g‖` tend to `rightInverseNorm f` gives the stability for
every complete target, without the infimum being attained.
-/

public section

open Filter Metric Topology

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

/-- **A lower bound on every right inverse bounds the least norm from below.** If `f` has a right
inverse and every right inverse `g` of `f` has `c ≤ ‖g‖`, then `c ≤ rightInverseNorm f`. -/
theorem le_rightInverseNorm {f : E →L[𝕜] F} {c : ℝ}
    (hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F)
    (h : ∀ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F → c ≤ ‖g‖) :
    c ≤ rightInverseNorm f := by
  obtain ⟨g₀, hg₀⟩ := hf
  rw [rightInverseNorm_def]
  exact (le_infDist ⟨g₀, hg₀⟩).2 fun g hg ↦ by rw [dist_zero_left]; exact h g hg

/-- **A right inverse has norm at least the reciprocal of the norm of the map**, on a nontrivial
target: if `f` has a right inverse, then `‖f‖⁻¹ ≤ rightInverseNorm f`. -/
theorem inv_norm_le_rightInverseNorm [Nontrivial F] {f : E →L[𝕜] F}
    (hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F) :
    ‖f‖⁻¹ ≤ rightInverseNorm f := by
  refine le_rightInverseNorm hf fun g hg ↦ ?_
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

/-- **A right inverse bounds the reciprocal from below.** If `g` is a right inverse of `f`, then
`‖g‖⁻¹ ≤ (rightInverseNorm f)⁻¹`. -/
theorem inv_norm_le_inv_rightInverseNorm {f : E →L[𝕜] F} {g : F →L[𝕜] E}
    (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) : ‖g‖⁻¹ ≤ (rightInverseNorm f)⁻¹ := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [opNorm_subsingleton g, inv_zero]
    exact inv_nonneg.2 (rightInverseNorm_nonneg f)
  exact inv_anti₀ (rightInverseNorm_pos ⟨g, hg⟩) (rightInverseNorm_le hg)

/-- **A right inverse of norm at most `c⁻¹` bounds the reciprocal from below.** On a nontrivial
target, if `f` has a right inverse `g` with `‖g‖ ≤ c⁻¹`, then `c ≤ (rightInverseNorm f)⁻¹`. -/
theorem le_inv_rightInverseNorm_of_norm_le [Nontrivial F] {f : E →L[𝕜] F} {g : F →L[𝕜] E}
    {c : ℝ} (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) (hgc : ‖g‖ ≤ c⁻¹) :
    c ≤ (rightInverseNorm f)⁻¹ := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (inv_nonneg.2 (rightInverseNorm_nonneg f))
  have hgpos : 0 < ‖g‖ := (rightInverseNorm_pos ⟨g, hg⟩).trans_le (rightInverseNorm_le hg)
  exact ((le_inv_comm₀ hc hgpos).2 hgc).trans (inv_norm_le_inv_rightInverseNorm hg)

/-- **Right inverses under a change of source and of target.** For `A : E' →L[𝕜] E` and a
continuous linear equivalence `C : F ≃L[𝕜] F'`, the reciprocal of the least norm of a right
inverse of `C ∘L f ∘L A` is at most `‖A‖ ‖C‖` times that of `f`: a right inverse `h` of
`C ∘L f ∘L A` gives the right inverse `A ∘L h ∘L C` of `f`. -/
theorem inv_rightInverseNorm_comp_le {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] (C : F ≃L[𝕜] F') (f : E →L[𝕜] F)
    (A : E' →L[𝕜] E) :
    (rightInverseNorm ((C : F →L[𝕜] F') ∘L f ∘L A))⁻¹ ≤
      ‖A‖ * ‖(C : F →L[𝕜] F')‖ * (rightInverseNorm f)⁻¹ := by
  set f' := (C : F →L[𝕜] F') ∘L f ∘L A
  have hR : 0 ≤ ‖A‖ * ‖(C : F →L[𝕜] F')‖ * (rightInverseNorm f)⁻¹ := by
    have := rightInverseNorm_nonneg f
    positivity
  rcases subsingleton_or_nontrivial F with hF | hF
  · have : Subsingleton F' := C.symm.toEquiv.subsingleton
    rwa [rightInverseNorm_eq_zero_of_subsingleton, inv_zero]
  by_cases hf' : ∃ h : F' →L[𝕜] E', f' ∘L h = ContinuousLinearMap.id 𝕜 F'
  swap
  · push Not at hf'
    rwa [rightInverseNorm_eq_zero_of_forall_ne hf', inv_zero]
  set K := ‖A‖ * ‖(C : F →L[𝕜] F')‖
  -- Each right inverse `h` of `f'` gives the right inverse `A ∘L h ∘L C` of `f`.
  have hg {h : F' →L[𝕜] E'} (hh : f' ∘L h = ContinuousLinearMap.id 𝕜 F') :
      f ∘L (A ∘L h ∘L (C : F →L[𝕜] F')) = ContinuousLinearMap.id 𝕜 F := by
    ext v
    have := congrArg (fun g : F' →L[𝕜] F' ↦ C.symm (g (C v))) hh
    simpa [f'] using this
  have hle {h : F' →L[𝕜] E'} (hh : f' ∘L h = ContinuousLinearMap.id 𝕜 F') :
      rightInverseNorm f ≤ K * ‖h‖ :=
    (rightInverseNorm_le (hg hh)).trans <| (opNorm_comp_le _ _).trans <| by
      calc ‖A‖ * ‖h ∘L (C : F →L[𝕜] F')‖ ≤ ‖A‖ * (‖h‖ * ‖(C : F →L[𝕜] F')‖) := by
            gcongr; exact opNorm_comp_le _ _
        _ = K * ‖h‖ := by ring
  obtain ⟨h₀, hh₀⟩ := hf'
  have hpos : 0 < rightInverseNorm f := rightInverseNorm_pos ⟨_, hg hh₀⟩
  have hK : 0 < K := by
    by_contra hK
    have := (hle hh₀).trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hK) (norm_nonneg h₀))
    exact hpos.not_ge this
  have h' : rightInverseNorm f / K ≤ rightInverseNorm f' :=
    le_rightInverseNorm ⟨h₀, hh₀⟩ fun h hh ↦ (div_le_iff₀' hK).2 (hle hh)
  calc (rightInverseNorm f')⁻¹ ≤ (rightInverseNorm f / K)⁻¹ :=
        inv_anti₀ (div_pos hpos hK) h'
    _ = K * (rightInverseNorm f)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- Composing with a linear isometry equivalence `C : F ≃ₗᵢ[𝕜] F'` on the target does not increase
the reciprocal of the least norm of a right inverse:
`(rightInverseNorm (C ∘L f))⁻¹ ≤ (rightInverseNorm f)⁻¹`. -/
theorem inv_rightInverseNorm_linearIsometryEquiv_comp_le {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] (C : F ≃ₗᵢ[𝕜] F') (f : E →L[𝕜] F) :
    (rightInverseNorm ((C.toContinuousLinearEquiv : F →L[𝕜] F') ∘L f))⁻¹ ≤
      (rightInverseNorm f)⁻¹ := by
  have h := inv_rightInverseNorm_comp_le C.toContinuousLinearEquiv f (ContinuousLinearMap.id 𝕜 E)
  rw [comp_id] at h
  refine h.trans (mul_le_of_le_one_left (inv_nonneg.2 (rightInverseNorm_nonneg f)) ?_)
  exact (mul_le_mul norm_id_le C.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **Right inverses under a linear isometry of the target.** For a linear isometry equivalence
`C : F ≃ₗᵢ[𝕜] F'`, the least norm of a right inverse of `C ∘L f` is that of `f`. -/
theorem rightInverseNorm_linearIsometryEquiv_comp {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] (C : F ≃ₗᵢ[𝕜] F') (f : E →L[𝕜] F) :
    rightInverseNorm ((C.toContinuousLinearEquiv : F →L[𝕜] F') ∘L f) = rightInverseNorm f := by
  have h := inv_rightInverseNorm_linearIsometryEquiv_comp_le C.symm
    ((C.toContinuousLinearEquiv : F →L[𝕜] F') ∘L f)
  have hf : (C.symm.toContinuousLinearEquiv : F' →L[𝕜] F) ∘L
      (C.toContinuousLinearEquiv : F →L[𝕜] F') ∘L f = f := by
    ext; simp
  rw [hf] at h
  exact inv_inj.1 (le_antisymm (inv_rightInverseNorm_linearIsometryEquiv_comp_le C f) h)

/-- **Scaling a map scales the reciprocal of the least norm of a right inverse**:
`(rightInverseNorm (c • f))⁻¹ = ‖c‖ * (rightInverseNorm f)⁻¹`. -/
theorem inv_rightInverseNorm_smul (c : 𝕜) (f : E →L[𝕜] F) :
    (rightInverseNorm (c • f))⁻¹ = ‖c‖ * (rightInverseNorm f)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, zero_mul]
    rcases subsingleton_or_nontrivial F with hF | hF
    · rw [rightInverseNorm_eq_zero_of_subsingleton, inv_zero]
    refine inv_eq_zero.2 (rightInverseNorm_eq_zero_of_forall_ne fun g hg ↦ ?_)
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    rw [zero_comp] at hg
    exact hy (by simpa using congrArg (· y) hg.symm)
  -- Multiplication by `a ≠ 0` is a continuous linear equivalence of norm at most `‖a‖`.
  have key (a : 𝕜) (ha : a ≠ 0) (g : E →L[𝕜] F) :
      (rightInverseNorm (a • g))⁻¹ ≤ ‖a‖ * (rightInverseNorm g)⁻¹ := by
    set C : F ≃L[𝕜] F := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
    have hC : ‖(C : F →L[𝕜] F)‖ ≤ ‖a‖ :=
      opNorm_le_bound _ (norm_nonneg a) fun v ↦ by simp [C, norm_smul]
    have hg : a • g = (C : F →L[𝕜] F) ∘L g ∘L ContinuousLinearMap.id 𝕜 E := by
      ext v
      simp [C]
    rw [hg]
    refine (inv_rightInverseNorm_comp_le C g _).trans ?_
    have := inv_nonneg.2 (rightInverseNorm_nonneg g)
    have := norm_id_le (𝕜 := 𝕜) (E := E)
    calc _ ≤ 1 * ‖a‖ * (rightInverseNorm g)⁻¹ := by gcongr
      _ = _ := by rw [one_mul]
  refine le_antisymm (key c hc f) ?_
  have h := key c⁻¹ (inv_ne_zero hc) (c • f)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  calc ‖c‖ * (rightInverseNorm f)⁻¹ ≤ ‖c‖ * (‖c‖⁻¹ * (rightInverseNorm (c • f))⁻¹) := by gcongr
    _ = _ := by field_simp

section CompleteSpace

variable [CompleteSpace F]

/-- **A right inverse of `f` bounds the right inverses of `f + h`.** For a complete target, if
`g` is a right inverse of `f`, then `‖g‖⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹`. -/
theorem inv_norm_sub_norm_le_inv_rightInverseNorm_add {f : E →L[𝕜] F} {g : F →L[𝕜] E}
    (hg : f ∘L g = ContinuousLinearMap.id 𝕜 F) (h : E →L[𝕜] F) :
    ‖g‖⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹ := by
  have hR := inv_nonneg.2 (rightInverseNorm_nonneg (f + h))
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [opNorm_subsingleton g, inv_zero, zero_sub]
    exact (neg_nonpos.2 (norm_nonneg h)).trans hR
  have hgpos : 0 < ‖g‖ := (rightInverseNorm_pos ⟨g, hg⟩).trans_le (rightInverseNorm_le hg)
  rcases le_or_gt 1 (‖h‖ * ‖g‖) with hhg | hhg
  · refine (sub_nonpos.2 ?_).trans hR
    rwa [inv_le_iff_one_le_mul₀ hgpos]
  -- `g` is an approximate right inverse of `f + h`.
  have hd : ‖(f + h) ∘L g - ContinuousLinearMap.id 𝕜 F‖ ≤ ‖h‖ * ‖g‖ := by
    rw [add_comp, hg, add_sub_cancel_left]
    exact opNorm_comp_le h g
  obtain ⟨g', hg', hg'n⟩ :=
    (f + h).exists_rightInverse_of_norm_comp_sub_id_lt g (hd.trans_lt hhg)
  have he : ‖g‖⁻¹ - ‖h‖ = (1 - ‖h‖ * ‖g‖) / ‖g‖ := by
    field_simp [hgpos.ne']
  refine le_inv_rightInverseNorm_of_norm_le hg' (hg'n.trans ?_)
  rw [he, inv_div, div_eq_mul_inv]
  gcongr

/-- **The reciprocal of the least norm of a right inverse is stable.** For a complete target,
adding `h` to `f` lowers `(rightInverseNorm f)⁻¹` by at most `‖h‖`. -/
theorem inv_rightInverseNorm_sub_norm_le (f h : E →L[𝕜] F) :
    (rightInverseNorm f)⁻¹ - ‖h‖ ≤ (rightInverseNorm (f + h))⁻¹ := by
  have hR := inv_nonneg.2 (rightInverseNorm_nonneg (f + h))
  rcases (rightInverseNorm_nonneg f).eq_or_lt with hr | hr
  · rw [← hr, inv_zero, zero_sub]
    exact (neg_nonpos.2 (norm_nonneg h)).trans hR
  have hne : {g : F →L[𝕜] E | f ∘L g = ContinuousLinearMap.id 𝕜 F}.Nonempty := by
    by_contra hne
    exact hr.ne' (rightInverseNorm_eq_zero_of_forall_ne fun g hg ↦ hne ⟨g, hg⟩)
  -- `‖g‖⁻¹ - ‖h‖` is a lower bound for each right inverse `g` of `f`; `‖g‖` comes as close to
  -- `rightInverseNorm f` from above as we like.
  have ht : Tendsto (fun s : ℝ ↦ s⁻¹ - ‖h‖) (𝓝[>] (rightInverseNorm f))
      (𝓝 ((rightInverseNorm f)⁻¹ - ‖h‖)) :=
    ((continuousAt_inv₀ hr.ne').sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : rightInverseNorm f < s)
  rw [rightInverseNorm_def, infDist_lt_iff hne] at hs
  obtain ⟨g, hg, hgs⟩ := hs
  rw [dist_zero_left] at hgs
  have hgpos : 0 < ‖g‖ := hr.trans_le (rightInverseNorm_le hg)
  exact (sub_le_sub_right (inv_anti₀ hgpos hgs.le) _).trans
    (inv_norm_sub_norm_le_inv_rightInverseNorm_add hg h)

/-- For a complete target, adding `h` to `f` changes `(rightInverseNorm f)⁻¹` by at most `‖h‖`:
`|(rightInverseNorm (f + h))⁻¹ - (rightInverseNorm f)⁻¹| ≤ ‖h‖`. -/
theorem abs_inv_rightInverseNorm_add_sub_le (f h : E →L[𝕜] F) :
    |(rightInverseNorm (f + h))⁻¹ - (rightInverseNorm f)⁻¹| ≤ ‖h‖ := by
  have h₁ := inv_rightInverseNorm_sub_norm_le f h
  have h₂ := inv_rightInverseNorm_sub_norm_le (f + h) (-h)
  rw [add_neg_cancel_right, norm_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

/-- For a complete target, `f ↦ (rightInverseNorm f)⁻¹` is `1`-Lipschitz. -/
theorem lipschitzWith_inv_rightInverseNorm :
    LipschitzWith 1 fun f : E →L[𝕜] F ↦ (rightInverseNorm f)⁻¹ :=
  LipschitzWith.mk_one fun f g ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_inv_rightInverseNorm_add_sub_le g (f - g)

/-- For a complete target, `f ↦ (rightInverseNorm f)⁻¹` is continuous. -/
theorem continuous_inv_rightInverseNorm :
    Continuous fun f : E →L[𝕜] F ↦ (rightInverseNorm f)⁻¹ :=
  lipschitzWith_inv_rightInverseNorm.continuous

end CompleteSpace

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
`f` has a right inverse of norm at most `c⁻¹`. The reverse implication needs no finite dimension:
it is `le_inv_rightInverseNorm_of_norm_le`. -/
theorem le_inv_rightInverseNorm_iff [Nontrivial F] {f : E →L[𝕜] F} {c : ℝ} (hc : 0 < c) :
    c ≤ (rightInverseNorm f)⁻¹ ↔
      ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F ∧ ‖g‖ ≤ c⁻¹ := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hgc⟩ ↦ le_inv_rightInverseNorm_of_norm_le hg hgc⟩
  by_cases hf : ∃ g : F →L[𝕜] E, f ∘L g = ContinuousLinearMap.id 𝕜 F
  · obtain ⟨g, hg, he⟩ := exists_rightInverse_norm_eq hf
    rw [le_inv_comm₀ hc (rightInverseNorm_pos hf)] at h
    exact ⟨g, hg, he.trans_le h⟩
  · push Not at hf
    rw [rightInverseNorm_eq_zero_of_forall_ne hf, inv_zero] at h
    exact absurd h hc.not_ge

/-- **Right inverses and lower bounds.** For finite-dimensional spaces of the same dimension over
a proper field and a nontrivial target, `c` is at most the reciprocal of `rightInverseNorm f`
exactly when `f` is bounded below by `c`: `c * ‖v‖ ≤ ‖f v‖` for every `v`. For `c ≤ 0` both
sides hold. -/
theorem le_inv_rightInverseNorm_iff_forall_mul_norm_le [Nontrivial F]
    (hEF : Module.finrank 𝕜 E = Module.finrank 𝕜 F) {f : E →L[𝕜] F} {c : ℝ} :
    c ≤ (rightInverseNorm f)⁻¹ ↔ ∀ v, c * ‖v‖ ≤ ‖f v‖ := by
  rcases le_or_gt c 0 with hc | hc
  · exact iff_of_true (hc.trans (inv_nonneg.2 (rightInverseNorm_nonneg f))) fun v ↦
      (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg v)).trans (norm_nonneg _)
  rw [le_inv_rightInverseNorm_iff hc]
  constructor
  · rintro ⟨g, hg, hgc⟩ v
    have hfg (w : F) : f (g w) = w := by
      simpa using congr($hg w)
    have hinj : Function.Injective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).2 fun w ↦ ⟨g w, hfg w⟩
    have hgf : g (f v) = v := hinj (hfg (f v))
    calc c * ‖v‖ = c * ‖g (f v)‖ := by rw [hgf]
      _ ≤ c * (c⁻¹ * ‖f v‖) := by
        gcongr
        exact g.le_of_opNorm_le hgc _
      _ = ‖f v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · intro h
    have hle (v : E) : ‖v‖ ≤ c⁻¹ * ‖f v‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h v
    have hsurj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1
        (injective_of_forall_norm_le hle)
    have hf := isInvertible_of_surjective_of_forall_norm_le hsurj hle
    refine ⟨f.inverse, ext fun w ↦ ?_, opNorm_le_bound _ (inv_nonneg.2 hc.le)
      (norm_inverse_apply_le_of_forall_norm_le hsurj hle)⟩
    rw [comp_apply, hf.self_apply_inverse, id_apply]

end FiniteDimensional

/-! ### A value and a right inverse norm -/

/-- For a vector `a : F` and a map `f : E →L[𝕜] F`, the larger of `‖a‖` and the reciprocal of
the least norm of a right inverse of `f`. It is large when `a` is far from `0` or when `f` has a
right inverse of small norm. Taking for `a` the value and for `f` the derivative of a map at a
point, it measures how transversally the map meets `0` there. -/
noncomputable def maxNormInvRightInverseNorm (a : F) (f : E →L[𝕜] F) : ℝ :=
  max ‖a‖ (rightInverseNorm f)⁻¹

theorem maxNormInvRightInverseNorm_def (a : F) (f : E →L[𝕜] F) :
    maxNormInvRightInverseNorm a f = max ‖a‖ (rightInverseNorm f)⁻¹ :=
  (rfl)

theorem norm_le_maxNormInvRightInverseNorm (a : F) (f : E →L[𝕜] F) :
    ‖a‖ ≤ maxNormInvRightInverseNorm a f := by
  rw [maxNormInvRightInverseNorm_def]
  exact le_max_left _ _

theorem inv_rightInverseNorm_le_maxNormInvRightInverseNorm (a : F) (f : E →L[𝕜] F) :
    (rightInverseNorm f)⁻¹ ≤ maxNormInvRightInverseNorm a f := by
  rw [maxNormInvRightInverseNorm_def]
  exact le_max_right _ _

theorem maxNormInvRightInverseNorm_nonneg (a : F) (f : E →L[𝕜] F) :
    0 ≤ maxNormInvRightInverseNorm a f :=
  (norm_nonneg a).trans (norm_le_maxNormInvRightInverseNorm a f)

/-- On a trivial target `maxNormInvRightInverseNorm a f` is `0`: then `a = 0`, and `0` is a right
inverse of `f`. -/
theorem maxNormInvRightInverseNorm_of_subsingleton [Subsingleton F] (a : F) (f : E →L[𝕜] F) :
    maxNormInvRightInverseNorm a f = 0 := by
  rw [maxNormInvRightInverseNorm_def, Subsingleton.elim a 0, norm_zero,
    rightInverseNorm_eq_zero_of_subsingleton, inv_zero, max_self]

/-- **`maxNormInvRightInverseNorm` is stable.** For a complete target, adding `b` to `a` and `h`
to `f` changes `maxNormInvRightInverseNorm a f` by at most the larger of `‖b‖` and `‖h‖`. -/
theorem abs_maxNormInvRightInverseNorm_add_sub_le [CompleteSpace F] (a b : F)
    (f h : E →L[𝕜] F) :
    |maxNormInvRightInverseNorm (a + b) (f + h) - maxNormInvRightInverseNorm a f| ≤
      max ‖b‖ ‖h‖ := by
  rw [maxNormInvRightInverseNorm_def, maxNormInvRightInverseNorm_def]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ?_ ?_)
  · simpa using abs_norm_sub_norm_le (a + b) a
  · exact abs_inv_rightInverseNorm_add_sub_le f h

/-- **`maxNormInvRightInverseNorm` and lower bounds.** For finite-dimensional spaces of the same
dimension over a proper field and a nontrivial target, `c` is at most
`maxNormInvRightInverseNorm a f` exactly when, if `‖a‖ < c`, `f` is bounded below by `c`:
`c * ‖v‖ ≤ ‖f v‖` for every `v`. -/
theorem le_maxNormInvRightInverseNorm_iff [ProperSpace 𝕜] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] [Nontrivial F] (hEF : Module.finrank 𝕜 E = Module.finrank 𝕜 F)
    {a : F} {f : E →L[𝕜] F} {c : ℝ} :
    c ≤ maxNormInvRightInverseNorm a f ↔ (‖a‖ < c → ∀ v, c * ‖v‖ ≤ ‖f v‖) := by
  rw [maxNormInvRightInverseNorm_def, le_max_iff,
    le_inv_rightInverseNorm_iff_forall_mul_norm_le hEF, ← not_lt, or_iff_not_imp_left, not_not]

/-- **A lower bound from `maxNormInvRightInverseNorm`.** For finite-dimensional spaces of the
same dimension over a proper field, if `c ≤ maxNormInvRightInverseNorm a f` and `‖a‖ < c`, then
`c * ‖v‖ ≤ ‖f v‖` for every `v`. Unlike `le_maxNormInvRightInverseNorm_iff`, this needs no
nontrivial target: on a trivial one the quantity is `0`, so the hypotheses cannot both hold. -/
theorem mul_norm_le_of_le_maxNormInvRightInverseNorm [ProperSpace 𝕜] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (hEF : Module.finrank 𝕜 E = Module.finrank 𝕜 F) {a : F}
    {f : E →L[𝕜] F} {c : ℝ} (h : c ≤ maxNormInvRightInverseNorm a f) (ha : ‖a‖ < c) (v : E) :
    c * ‖v‖ ≤ ‖f v‖ := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [maxNormInvRightInverseNorm_of_subsingleton] at h
    exact absurd (ha.trans_le h) (norm_nonneg a).not_gt
  · exact (le_maxNormInvRightInverseNorm_iff hEF).1 h ha v

/-- **`maxNormInvRightInverseNorm` under a scaling and a rank-one error.** Let `F` be a normed
space over a normed `𝕜`-algebra `𝕜'`, and `E` and `F` finite-dimensional of the same dimension
over a proper field `𝕜`. For `r > 0` and `K` there is `C ≥ 1` such that, for all `a` and `f`,
every `γ : 𝕜'` with `r ≤ ‖γ‖` and every `e : E →L[𝕜] 𝕜'` with `‖e‖ ≤ K`, a lower bound `θ` on
`maxNormInvRightInverseNorm a f` gives the lower bound `θ / C` on
`maxNormInvRightInverseNorm (γ • a) (γ • f + e.smulRight a)`. The proof takes
`C = max 1 ((r + max K 0) / r ^ 2)`. -/
theorem exists_div_le_maxNormInvRightInverseNorm_smul_add_smulRight [ProperSpace 𝕜]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    (hEF : Module.finrank 𝕜 E = Module.finrank 𝕜 F) {r : ℝ} (hr : 0 < r) (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : F} {f : E →L[𝕜] F} {γ : 𝕜'} {e : E →L[𝕜] 𝕜'} {θ : ℝ},
      r ≤ ‖γ‖ → ‖e‖ ≤ K → θ ≤ maxNormInvRightInverseNorm a f →
      θ / C ≤ maxNormInvRightInverseNorm (γ • a) (γ • f + e.smulRight a) := by
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  refine ⟨max 1 ((r + K') / r ^ 2), le_max_left _ _, fun {a f γ e θ} hγ he hθ ↦ ?_⟩
  set C := max 1 ((r + K') / r ^ 2)
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · exact (div_nonpos_of_nonpos_of_nonneg hθ0 hC.le).trans
      (maxNormInvRightInverseNorm_nonneg _ _)
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [maxNormInvRightInverseNorm_of_subsingleton] at hθ
    linarith
  rw [le_maxNormInvRightInverseNorm_iff hEF] at hθ ⊢
  intro hsmall v
  set θ' := θ / C
  -- By the choice of `C`, `θ' (r + K') ≤ r ^ 2 θ`.
  have hθ' : θ' * (r + K') ≤ r ^ 2 * θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    have := (div_le_iff₀ (by positivity)).1 (le_max_right 1 ((r + K') / r ^ 2))
    nlinarith
  -- Since `‖γ • a‖ < θ'` and `θ' ≤ θ r ≤ θ ‖γ‖`, also `‖a‖ < θ`, so `f` is bounded below by `θ`.
  have ha : ‖a‖ * r < θ' := (mul_le_mul_of_nonneg_left hγ (norm_nonneg a)).trans_lt
    (by rwa [norm_smul, mul_comm] at hsmall)
  have hθr : θ' ≤ θ * r := by
    have : 0 ≤ θ' := by positivity
    exact le_of_mul_le_mul_right (by nlinarith : θ' * r ≤ θ * r * r) hr
  exact mul_norm_le_norm_smul_add_smulRight_apply hr hγ (he.trans (le_max_left _ _)) hθ'
    hsmall.le (hθ (lt_of_mul_lt_mul_right (ha.trans_le hθr) hr.le) v)

end ContinuousLinearMap

end
