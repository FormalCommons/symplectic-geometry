/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# A real bilinear form compared with `Im ⟪·, ·⟫` on a complex inner product space

Let `F` be a complex Hilbert space, such as a finite-dimensional complex inner product space, and
`σ` a continuous real bilinear form on `F`. By the Riesz representation theorem for the real inner
product `Re ⟪·, ·⟫`, there is a unique real-linear operator
`K = SymplecticGeometry.imInnerDeviation σ` with

`σ v w = Im ⟪v + K v, w⟫`,

which measures how far `σ` is from the form `Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). It is
defined for every `σ`, and depends continuously, indeed affinely, on `σ`.

Suppose now that `σ` is alternating and that its part invariant under multiplication by `i` is
`Im ⟪·, ·⟫`, that is, `σ v w + σ (i v) (i w) = 2 Im ⟪v, w⟫`. Then `K` is anti-linear, and skew
for `Re ⟪·, ·⟫`. So `Q = -K ∘ K` (`SymplecticGeometry.imInnerDeviationSq`) is complex linear, and
it is a positive operator, with `⟪Q v, v⟫ = ‖K v‖²`.

## Main definitions and results

* `SymplecticGeometry.imInnerDeviation`: the operator `K`, characterized by
  `SymplecticGeometry.im_inner_add_imInnerDeviation_apply` and
  `SymplecticGeometry.eq_imInnerDeviation_iff`; it depends continuously on `σ`
  (`SymplecticGeometry.continuous_imInnerDeviation`), and it vanishes exactly when `σ` is
  `Im ⟪·, ·⟫` (`SymplecticGeometry.imInnerDeviation_eq_zero_iff`); it is affine in `σ`
  (`SymplecticGeometry.imInnerDeviation_add`, `SymplecticGeometry.imInnerDeviation_smul`).
* `SymplecticGeometry.imInnerDeviation_apply_I_smul`,
  `SymplecticGeometry.imInnerDeviation_apply_smul`:
  `K` is anti-linear when the `i`-invariant part of `σ` is `Im ⟪·, ·⟫`, through
  `SymplecticGeometry.apply_I_smul_left_eq_apply_I_smul_right_sub`;
  `SymplecticGeometry.re_inner_imInnerDeviation_apply`: if moreover `σ` is alternating, `K` is
  skew for `Re ⟪·, ·⟫`.
* `SymplecticGeometry.im_inner_imInnerDeviation_apply_eq_im_inner_apply_imInnerDeviation`: if `σ`
  is alternating, `K` is self-adjoint for `Im ⟪·, ·⟫`.
* `SymplecticGeometry.imInnerDeviationSq`: the complex-linear operator `Q = -K ∘ K`, with
  `SymplecticGeometry.inner_imInnerDeviationSq_apply_self`,
  `SymplecticGeometry.isPositive_imInnerDeviationSq`,
  `SymplecticGeometry.isSelfAdjoint_imInnerDeviationSq` and
  `SymplecticGeometry.imInnerDeviationSq_nonneg`; it depends continuously on `σ`
  (`SymplecticGeometry.continuousWithinAt_imInnerDeviationSq`).

## Implementation notes

The real inner product `Re ⟪·, ·⟫` is Mathlib's `InnerProductSpace.complexToReal`, which is not a
global instance; it is made a local instance here to apply Mathlib's
`InnerProductSpace.continuousLinearMapOfBilin` over `ℝ`, which gives the operator `B` with
`σ v w = Re ⟪B v, w⟫`; then `K = -(i B) - 1`, and its continuity in `σ` is that of `B`, Tau Ceti's
`InnerProductSpace.continuous_continuousLinearMapOfBilin`. The statements use `Re ⟪·, ·⟫` and
`Im ⟪·, ·⟫` of the complex inner product only.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

namespace SymplecticGeometry

open Complex TauCeti
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The real-linear operator `K` that compares a continuous real bilinear form `σ` on a complex
Hilbert space with `Im ⟪·, ·⟫`: it is characterized by `σ v w = Im ⟪v + K v, w⟫` for all `v` and
`w` (`SymplecticGeometry.eq_imInnerDeviation_iff`). If `σ v w = Re ⟪B v, w⟫`, then
`K = -(i B) - 1`. -/
noncomputable def imInnerDeviation (σ : F →L[ℝ] F →L[ℝ] ℝ) : F →L[ℝ] F :=
  -(I • InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) σ) - 1

lemma imInnerDeviation_def (σ : F →L[ℝ] F →L[ℝ] ℝ) :
    imInnerDeviation σ = -(I • InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) σ) - 1 :=
  (rfl)

/-- The operator `K = imInnerDeviation σ` satisfies `Im ⟪v + K v, w⟫ = σ v w`. -/
theorem im_inner_add_imInnerDeviation_apply (σ : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    (⟪v + imInnerDeviation σ v, w⟫_ℂ).im = σ v w := by
  simp only [imInnerDeviation_def, sub_apply, neg_apply, smul_apply, one_apply_eq_self,
    add_sub_cancel, inner_neg_left, inner_smul_left, conj_I, neg_mul, neg_neg, mul_im, I_re,
    zero_mul, I_im, one_mul, zero_add]
  rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

/-- The operator `K = imInnerDeviation σ` satisfies `Im ⟪K v, w⟫ = σ v w - Im ⟪v, w⟫`. -/
theorem im_inner_imInnerDeviation_apply (σ : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    (⟪imInnerDeviation σ v, w⟫_ℂ).im = σ v w - (⟪v, w⟫_ℂ).im := by
  rw [← im_inner_add_imInnerDeviation_apply σ v w, inner_add_left, add_im]
  ring

/-- `imInnerDeviation σ` is the only operator `T` with `Im ⟪v + T v, w⟫ = σ v w`. -/
theorem eq_imInnerDeviation_iff {σ : F →L[ℝ] F →L[ℝ] ℝ} {T : F →L[ℝ] F} :
    T = imInnerDeviation σ ↔ ∀ v w, (⟪v + T v, w⟫_ℂ).im = σ v w := by
  refine ⟨fun h ↦ h ▸ im_inner_add_imInnerDeviation_apply σ, fun h ↦ ?_⟩
  ext v
  refine (imInnerSymplecticForm F).eq_of_forall_apply_eq fun w ↦ ?_
  rw [imInnerSymplecticForm_apply, imInnerSymplecticForm_apply, im_inner_imInnerDeviation_apply,
    ← h, inner_add_left, add_im]
  ring

/-- The operator `imInnerDeviation σ` depends continuously on the form `σ`. -/
theorem continuous_imInnerDeviation :
    Continuous (imInnerDeviation : (F →L[ℝ] F →L[ℝ] ℝ) → F →L[ℝ] F) := by
  rw [funext imInnerDeviation_def]
  exact ((InnerProductSpace.continuous_continuousLinearMapOfBilin (𝕜 := ℝ)).const_smul I).neg.sub
    continuous_const

/-- The operator `imInnerDeviation σ` vanishes exactly when `σ` is the form `Im ⟪·, ·⟫`. -/
theorem imInnerDeviation_eq_zero_iff {σ : F →L[ℝ] F →L[ℝ] ℝ} :
    imInnerDeviation σ = 0 ↔ ∀ v w, σ v w = imInnerSymplecticForm F v w := by
  rw [eq_comm, eq_imInnerDeviation_iff]
  refine forall₂_congr fun v w ↦ ?_
  simp [eq_comm]

/-- The operator `imInnerDeviation σ` is affine in `σ`: `K (σ + τ) = K σ + K τ + 1`. -/
theorem imInnerDeviation_add (σ τ : F →L[ℝ] F →L[ℝ] ℝ) :
    imInnerDeviation (σ + τ) = imInnerDeviation σ + imInnerDeviation τ + 1 := by
  refine (eq_imInnerDeviation_iff.2 fun v w ↦ ?_).symm
  simp only [add_apply, one_apply_eq_self, inner_add_left, add_im,
    im_inner_imInnerDeviation_apply]
  ring

/-- The operator `imInnerDeviation σ` is affine in `σ`: `K (c • σ) = c • K σ + (c - 1) • 1`. -/
theorem imInnerDeviation_smul (c : ℝ) (σ : F →L[ℝ] F →L[ℝ] ℝ) :
    imInnerDeviation (c • σ) = c • imInnerDeviation σ + (c - 1) • 1 := by
  refine (eq_imInnerDeviation_iff.2 fun v w ↦ ?_).symm
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, add_im, ← Complex.coe_smul,
    inner_smul_left, conj_ofReal, im_ofReal_mul, im_inner_imInnerDeviation_apply]
  ring

variable {σ : F →L[ℝ] F →L[ℝ] ℝ}

omit [CompleteSpace F] in
/-- If the part of `σ` invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`σ (i v) w = σ v (i w) - 2 Re ⟪v, w⟫`. -/
theorem apply_I_smul_left_eq_apply_I_smul_right_sub
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im)
    (v w : F) : σ (I • v) w = σ v (I • w) - 2 * (⟪v, w⟫_ℂ).re := by
  have := h v (-(I • w))
  simp only [map_neg, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg, inner_neg_right,
    inner_smul_right, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add] at this
  linarith

/-- If the part of `σ` invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`K = imInnerDeviation σ` anti-commutes with multiplication by `i`. -/
theorem imInnerDeviation_apply_I_smul
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im)
    (v : F) : imInnerDeviation σ (I • v) = -(I • imInnerDeviation σ v) := by
  refine (imInnerSymplecticForm F).eq_of_forall_apply_eq fun w ↦ ?_
  simp only [imInnerSymplecticForm_apply]
  have e₁ : (⟪-(I • imInnerDeviation σ v), w⟫_ℂ).im = (⟪imInnerDeviation σ v, w⟫_ℂ).re := by
    simp [inner_smul_left]
  have e₂ : (⟪I • v, w⟫_ℂ).im = -(⟪v, w⟫_ℂ).re := by simp [inner_smul_left]
  have key (x y : F) : (⟪x, y⟫_ℂ).re = (⟪x, I • y⟫_ℂ).im := by
    simpa [real_inner_eq_re_inner] using
      (imInnerSymplecticForm_apply_ofComplexModule_eq_inner x y).symm
  have e₃ := key (imInnerDeviation σ v) w
  have e₄ := key v w
  rw [e₁, e₃, im_inner_imInnerDeviation_apply, im_inner_imInnerDeviation_apply, e₂,
    apply_I_smul_left_eq_apply_I_smul_right_sub h, ← e₄]
  ring

/-- If the part of `σ` invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`K = imInnerDeviation σ` is anti-linear: `K (c • v) = conj c • K v`. -/
theorem imInnerDeviation_apply_smul
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im)
    (c : ℂ) (v : F) : imInnerDeviation σ (c • v) = conj c • imInnerDeviation σ v := by
  have hc : conj c = (c.re : ℂ) - c.im * I := by apply Complex.ext <;> simp
  conv_lhs => rw [← re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [map_add, map_smul, map_smul, imInnerDeviation_apply_I_smul h, hc, sub_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul, smul_neg, sub_eq_add_neg]

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`K = imInnerDeviation σ` is skew for the real inner product `Re ⟪·, ·⟫`. -/
theorem re_inner_imInnerDeviation_apply (hσ : ∀ v, σ v v = 0)
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im) (v w : F) :
    (⟪imInnerDeviation σ v, w⟫_ℂ).re = -(⟪v, imInnerDeviation σ w⟫_ℂ).re := by
  have hanti : σ w (I • v) = -σ (I • v) w :=
    (LinearMap.IsAlt.neg (B := σ.toLinearMap₁₂) hσ (I • v) w).symm
  have key (x y : F) : (⟪x, y⟫_ℂ).re = (⟪x, I • y⟫_ℂ).im := by
    simpa [real_inner_eq_re_inner] using
      (imInnerSymplecticForm_apply_ofComplexModule_eq_inner x y).symm
  have e₁ := key (imInnerDeviation σ v) w
  have e₂ := key (imInnerDeviation σ w) v
  have e₃ := im_inner_imInnerDeviation_apply σ v (I • w)
  have e₄ := im_inner_imInnerDeviation_apply σ w (I • v)
  have e₅ := key v w
  have e₆ := key w v
  have e₇ := apply_I_smul_left_eq_apply_I_smul_right_sub h v w
  have e₈ : (⟪v, imInnerDeviation σ w⟫_ℂ).re = (⟪imInnerDeviation σ w, v⟫_ℂ).re := by
    rw [← inner_conj_symm, conj_re]
  have e₉ : (⟪w, v⟫_ℂ).re = (⟪v, w⟫_ℂ).re := by
    rw [← inner_conj_symm, conj_re]
  linarith

/-- If `σ` is alternating, `K = imInnerDeviation σ` is self-adjoint for `Im ⟪·, ·⟫`. -/
theorem im_inner_imInnerDeviation_apply_eq_im_inner_apply_imInnerDeviation
    (hσ : ∀ v, σ v v = 0) (v w : F) :
    (⟪imInnerDeviation σ v, w⟫_ℂ).im = (⟪v, imInnerDeviation σ w⟫_ℂ).im := by
  have hanti : σ w v = -σ v w := (LinearMap.IsAlt.neg (B := σ.toLinearMap₁₂) hσ v w).symm
  rw [← inner_conj_symm v, conj_im, im_inner_imInnerDeviation_apply,
    im_inner_imInnerDeviation_apply, hanti, ← inner_conj_symm w v, conj_im]
  ring

/-- If the part of `σ` invariant under multiplication by `i` is `Im ⟪·, ·⟫`, the operator
`Q = -K ∘ K`, for `K = imInnerDeviation σ`, as a complex-linear operator. -/
noncomputable def imInnerDeviationSq (σ : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im) : F →L[ℂ] F where
  toFun v := -imInnerDeviation σ (imInnerDeviation σ v)
  map_add' v w := by simp [add_comm]
  map_smul' c v := by simp [imInnerDeviation_apply_smul h]
  cont := ((imInnerDeviation σ).continuous.comp (imInnerDeviation σ).continuous).neg

variable (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im)

@[simp]
theorem imInnerDeviationSq_apply (v : F) :
    imInnerDeviationSq σ h v = -imInnerDeviation σ (imInnerDeviation σ v) :=
  (rfl)

/-- As a real-linear operator, `imInnerDeviationSq σ h` is `-K ∘ K` for `K = imInnerDeviation σ`. -/
theorem restrictScalars_imInnerDeviationSq :
    (imInnerDeviationSq σ h).restrictScalars ℝ = -(imInnerDeviation σ ∘L imInnerDeviation σ) := by
  ext v
  simp

/-- The operator `Q = imInnerDeviationSq (σ x) (h x)` depends continuously on `x` within `s` at
`x₀` if `σ` does. -/
theorem continuousWithinAt_imInnerDeviationSq {X : Type*} [TopologicalSpace X]
    {σ : X → F →L[ℝ] F →L[ℝ] ℝ}
    (h : ∀ x v w, σ x v w + σ x (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im) {s : Set X} {x₀ : X}
    (hσc : ContinuousWithinAt σ s x₀) :
    ContinuousWithinAt (fun x ↦ imInnerDeviationSq (σ x) (h x)) s x₀ := by
  have hK := continuous_imInnerDeviation.continuousAt.comp_continuousWithinAt hσc
  refine (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).isometry.isEmbedding.isInducing
    |>.continuousWithinAt_iff.2 ?_
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalarsIsometry,
    restrictScalars_imInnerDeviationSq]
  exact (hK.clm_comp hK).neg

/-- The operators `K = imInnerDeviation σ` and `Q = -K ∘ K` commute. -/
theorem imInnerDeviation_imInnerDeviationSq_apply (v : F) :
    imInnerDeviation σ (imInnerDeviationSq σ h v) =
      imInnerDeviationSq σ h (imInnerDeviation σ v) := by
  simp

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`⟪Q v, v⟫ = ‖K v‖²` for `K = imInnerDeviation σ` and `Q = -K ∘ K`. -/
theorem inner_imInnerDeviationSq_apply_self (hσ : ∀ v, σ v v = 0) (v : F) :
    ⟪imInnerDeviationSq σ h v, v⟫_ℂ = ((‖imInnerDeviation σ v‖ ^ 2 : ℝ) : ℂ) := by
  set K := imInnerDeviation σ
  refine Complex.ext ?_ ?_
  · rw [imInnerDeviationSq_apply, inner_neg_left, neg_re, re_inner_imInnerDeviation_apply hσ h,
      neg_neg, ofReal_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  · have e₁ : (⟪K (K v), v⟫_ℂ).im = (⟪I • K (K v), v⟫_ℂ).re := by simp [inner_smul_left]
    have e₂ : I • K (K v) = -K (I • K v) := by rw [imInnerDeviation_apply_I_smul h, neg_neg]
    rw [imInnerDeviationSq_apply, inner_neg_left, neg_im, e₁, e₂, inner_neg_left, neg_re,
      re_inner_imInnerDeviation_apply hσ h, neg_neg]
    simp only [inner_smul_left, conj_I, mul_re, neg_re, I_re, neg_im, I_im, neg_one_mul,
      ofReal_im]
    rw [← RCLike.im_to_complex, inner_self_im]
    ring

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`Q = -K ∘ K`, for `K = imInnerDeviation σ`, is a positive operator. -/
theorem isPositive_imInnerDeviationSq (hσ : ∀ v, σ v v = 0) :
    (imInnerDeviationSq σ h).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun v ↦ ?_
  rw [inner_imInnerDeviationSq_apply_self h hσ]
  simp only [RCLike.re_to_complex, ofReal_re]
  exact ⟨trivial, by positivity⟩

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`Q = -K ∘ K`, for `K = imInnerDeviation σ`, is self-adjoint. -/
theorem isSelfAdjoint_imInnerDeviationSq (hσ : ∀ v, σ v v = 0) :
    IsSelfAdjoint (imInnerDeviationSq σ h) :=
  (isPositive_imInnerDeviationSq h hσ).isSelfAdjoint

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, then
`Q = -K ∘ K`, for `K = imInnerDeviation σ`, is nonnegative in the C⋆-algebra `F →L[ℂ] F`. -/
theorem imInnerDeviationSq_nonneg (hσ : ∀ v, σ v v = 0) : 0 ≤ imInnerDeviationSq σ h :=
  (isPositive_imInnerDeviationSq h hσ).nonneg

end SymplecticGeometry

end
