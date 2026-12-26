/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import SymplecticGeometry.LinearAlgebra.Symplectic.ImInnerDeviation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# A canonical correction of a form whose `i`-invariant part is `Im ⟪·, ·⟫`

Let `F` be a complex Hilbert space, such as a finite-dimensional complex inner product space, and
`σ` a continuous real alternating form on `F` whose part invariant under multiplication by `i` is
`Im ⟪·, ·⟫`. Write `σ v w = Im ⟪v + K v, w⟫` with `K = SymplecticGeometry.imInnerDeviation σ`,
which is anti-linear, and `Q = -K ∘ K` (`SymplecticGeometry.imInnerDeviationSq`), a positive
complex-linear operator. This file builds, by the continuous functional calculus of `Q`, a
real-linear isomorphism `B` of `F`, determined by `σ` alone, such that

`σ (B v) (B w) = Im ⟪v, w⟫`,

and with `B = 1` when `σ` is `Im ⟪·, ·⟫`. Namely, with `ρ = √(1 + q)`,

`B = a(Q) + b(Q) ∘ K`, where `a(q) = √(ρ + 1) / (√2 ρ)` and `b(q) = -1 / (√2 ρ √(ρ + 1))`.

So `B` is an inverse square root of `1 + K` that commutes with it. Since
`K` commutes with every real function of `Q` and `K ∘ K = -Q`, the identity `B ∘ B ∘ (1 + K) = 1`
reduces to scalar identities between `a`, `b` and `q`. Since `1 + K` and `B` are self-adjoint for
`Im ⟪·, ·⟫`, it follows that `σ (B v) (B w) = Im ⟪B (1 + K) B v, w⟫ = Im ⟪v, w⟫`.

## Main definitions and results

* `SymplecticGeometry.imInnerCorrection`: the operator `B` above, as a real-linear operator,
  defined for every `σ` whose `i`-invariant part is `Im ⟪·, ·⟫`.
* `SymplecticGeometry.imInnerCorrection_mul_mul_one_add`: `B ∘ B ∘ (1 + K) = 1`.
* `SymplecticGeometry.imInnerCorrectionEquiv`: `B` as a real-linear isomorphism, for alternating
  `σ`.
* `SymplecticGeometry.apply_imInnerCorrection_apply`: `σ (B v) (B w) = Im ⟪v, w⟫`.
* `SymplecticGeometry.imInnerCorrection_eq_one`: `B = 1` when `σ` is `Im ⟪·, ·⟫`.
* `SymplecticGeometry.continuousWithinAt_imInnerCorrection`, with its `ContinuousOn` and
  `Continuous` forms: `B` depends continuously on `σ`, along a family of alternating forms. The
  proof applies Mathlib's `ContinuousWithinAt.cfc` to `Q`, whose spectrum stays in a compact
  interval `[0, C]` near a given form.

## Implementation notes

The functions of `Q` live in the C⋆-algebra `F →L[ℂ] F`, and are seen as real-linear operators
through `ContinuousLinearMap.restrictScalars`; the identities are computed in the ring
`F →L[ℝ] F`, to which Tau Ceti's star-algebra hom `ContinuousLinearMap.restrictScalarsStarAlgHom`
carries those of `F →L[ℂ] F`. The operator `K` is anti-linear, so it is not in `F →L[ℂ] F`, and
Mathlib's `Commute.cfc` does not apply to it. Instead, Tau Ceti's
`ContinuousLinearMap.restrictScalars_cfc` identifies a function of `Q`, seen in `F →L[ℝ] F`, with
the same function of `Q` computed there, and Mathlib's `Commute.cfc_real` applies in that
C⋆-algebra.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

open Complex TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {σ : F →L[ℝ] F →L[ℝ] ℝ} (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im)

/-- The operator `B = a(Q) + b(Q) ∘ K` that corrects a form `σ` whose part invariant under
multiplication by `i` is `Im ⟪·, ·⟫`, where `K = imInnerDeviation σ`, `Q = -K ∘ K`,
`ρ = √(1 + q)`, `a(q) = √(ρ + 1) / (√2 ρ)` and `b(q) = -1 / (√2 ρ √(ρ + 1))`. If `σ` is
alternating, `B` is a real-linear isomorphism with `σ (B v) (B w) = Im ⟪v, w⟫`
(`SymplecticGeometry.apply_imInnerCorrection_apply`). -/
noncomputable def imInnerCorrection (σ : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, σ v w + σ (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im) : F →L[ℝ] F :=
  (cfc (fun q : ℝ ↦ √(√(1 + q) + 1) / (√2 * √(1 + q))) (imInnerDeviationSq σ h)).restrictScalars ℝ +
    (cfc (fun q : ℝ ↦ -1 / (√2 * √(1 + q) * √(√(1 + q) + 1)))
      (imInnerDeviationSq σ h)).restrictScalars ℝ * imInnerDeviation σ

lemma imInnerCorrection_def :
    imInnerCorrection σ h =
      (cfc (fun q : ℝ ↦ √(√(1 + q) + 1) / (√2 * √(1 + q)))
        (imInnerDeviationSq σ h)).restrictScalars ℝ +
      (cfc (fun q : ℝ ↦ -1 / (√2 * √(1 + q) * √(√(1 + q) + 1)))
        (imInnerDeviationSq σ h)).restrictScalars ℝ * imInnerDeviation σ :=
  (rfl)

/-- The operator `K = imInnerDeviation σ` commutes with `cfc f Q` for `Q = -K ∘ K` and every real
function `f`. -/
theorem commute_imInnerDeviation_restrictScalars_cfc (f : ℝ → ℝ) :
    Commute (imInnerDeviation σ) ((cfc f (imInnerDeviationSq σ h)).restrictScalars ℝ) := by
  have e := ContinuousLinearMap.restrictScalars_cfc (𝕜 := ℂ) f (imInnerDeviationSq σ h)
  let := InnerProductSpace.rclikeToReal ℂ F
  rw [e, restrictScalars_imInnerDeviationSq, ← ContinuousLinearMap.mul_def]
  exact (((Commute.refl _).mul_right (Commute.refl _)).neg_right.symm.cfc_real f).symm

/-- The operator `B = imInnerCorrection σ h` commutes with `K = imInnerDeviation σ`. -/
theorem commute_imInnerCorrection_imInnerDeviation :
    Commute (imInnerCorrection σ h) (imInnerDeviation σ) := by
  rw [imInnerCorrection_def]
  exact ((commute_imInnerDeviation_restrictScalars_cfc h _).symm.add_left
    ((commute_imInnerDeviation_restrictScalars_cfc h _).symm.mul_left (Commute.refl _)))

/-- The scalar identities behind `B ∘ B ∘ (1 + K) = 1`, in terms of `ρ = √(1 + q)`,
`s = √(ρ + 1)` and `t = √2`. -/
private theorem coeff_identities {q ρ s t : ℝ} (hρ : ρ ^ 2 = 1 + q) (hs : s ^ 2 = ρ + 1)
    (ht : t ^ 2 = 2) (hρ0 : ρ ≠ 0) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    s / (t * ρ) * (s / (t * ρ)) - -1 / (t * ρ * s) * (-1 / (t * ρ * s)) * q -
      s / (t * ρ) * (-1 / (t * ρ * s)) * q - s / (t * ρ) * (-1 / (t * ρ * s)) * q = 1 ∧
    s / (t * ρ) * (s / (t * ρ)) - -1 / (t * ρ * s) * (-1 / (t * ρ * s)) * q +
      s / (t * ρ) * (-1 / (t * ρ * s)) + s / (t * ρ) * (-1 / (t * ρ * s)) = 0 := by
  obtain rfl : q = ρ ^ 2 - 1 := by linarith
  constructor
  · field_simp
    linear_combination (s ^ 2 + ρ - 1) * hs - ρ ^ 2 * s ^ 2 * ht
  · field_simp
    linear_combination (s ^ 2 + ρ - 1) * hs

/-- If `A`, `B` and `K` commute pairwise in a ring, `(A + B K)² (1 + K)` splits into a part without
`K` and a multiple of `K`. -/
private theorem mul_mul_one_add_eq {R : Type*} [Ring R] {A B K : R} (hAB : Commute A B)
    (hKA : Commute K A) (hKB : Commute K B) :
    (A + B * K) * (A + B * K) * (1 + K) =
      (A * A + B * B * (K * K) + A * B * (K * K) + A * B * (K * K)) +
        (A * A + B * B * (K * K) + A * B + A * B) * K := by
  have h1 : B * K * A = A * B * K := by
    rw [mul_assoc, hKA.eq, ← mul_assoc, ← hAB.eq]
  have h2 : B * K * (B * K) = B * B * (K * K) := by
    rw [mul_assoc, ← mul_assoc K, hKB.eq, mul_assoc, ← mul_assoc]
  have h3 : A * (B * K) = A * B * K := (mul_assoc _ _ _).symm
  simp only [add_mul, mul_add, mul_one, h1, h2, h3]
  noncomm_ring

/-- The two coefficient functions of `SymplecticGeometry.imInnerCorrection` are continuous on
`[0, ∞)`. -/
private theorem continuousOn_coeffs :
    ContinuousOn (fun q : ℝ ↦ √(√(1 + q) + 1) / (√2 * √(1 + q))) (Set.Ici 0) ∧
      ContinuousOn (fun q : ℝ ↦ -1 / (√2 * √(1 + q) * √(√(1 + q) + 1))) (Set.Ici 0) := by
  have hρ (q : ℝ) (hq : q ∈ Set.Ici 0) : 0 < √(1 + q) := Real.sqrt_pos.2 (by grind)
  have hs (q : ℝ) (hq : q ∈ Set.Ici 0) : 0 < √(√(1 + q) + 1) :=
    Real.sqrt_pos.2 (by linarith [hρ q hq])
  refine ⟨.div (by fun_prop) (by fun_prop) fun q hq ↦ ?_,
    .div (by fun_prop) (by fun_prop) fun q hq ↦ ?_⟩
  · have := hρ q hq
    positivity
  · have := hρ q hq
    have := hs q hq
    positivity

/-- The operator `B = imInnerCorrection σ h` is the identity when `σ` is `Im ⟪·, ·⟫`. -/
theorem imInnerCorrection_eq_one (h₀ : ∀ v w, σ v w = imInnerSymplecticForm F v w) :
    imInnerCorrection σ h = 1 := by
  have hK : imInnerDeviation σ = 0 := imInnerDeviation_eq_zero_iff.2 h₀
  have hQ : imInnerDeviationSq σ h = algebraMap ℝ _ 0 := by
    ext v
    simp [hK]
  rw [imInnerCorrection_def, hQ, hK, mul_zero, add_zero, cfc_algebraMap]
  norm_num [Real.sqrt_one]
  let := InnerProductSpace.rclikeToReal ℂ F
  simpa only [ContinuousLinearMap.restrictScalarsStarAlgHom_apply] using
    map_one (ContinuousLinearMap.restrictScalarsStarAlgHom ℂ F)

variable (hσ : ∀ v, σ v v = 0)
include hσ

/-- If `B = a(Q) + b(Q) ∘ K` for functions `a` and `b` that satisfy the two scalar identities
`a² - b² q - 2 a b q = 1` and `a² - b² q + 2 a b = 0` on the spectrum of `Q = -K ∘ K`, then
`B ∘ B ∘ (1 + K) = 1`. -/
private theorem mul_mul_one_add_eq_one {a b : ℝ → ℝ}
    (ha : ContinuousOn a (spectrum ℝ (imInnerDeviationSq σ h)))
    (hb : ContinuousOn b (spectrum ℝ (imInnerDeviationSq σ h)))
    (h₁ : ∀ q ∈ spectrum ℝ (imInnerDeviationSq σ h),
      a q * a q - b q * b q * q - a q * b q * q - a q * b q * q = 1)
    (h₂ : ∀ q ∈ spectrum ℝ (imInnerDeviationSq σ h),
      a q * a q - b q * b q * q + a q * b q + a q * b q = 0) :
    ((cfc a (imInnerDeviationSq σ h)).restrictScalars ℝ +
        (cfc b (imInnerDeviationSq σ h)).restrictScalars ℝ * imInnerDeviation σ) *
      ((cfc a (imInnerDeviationSq σ h)).restrictScalars ℝ +
        (cfc b (imInnerDeviationSq σ h)).restrictScalars ℝ * imInnerDeviation σ) *
      (1 + imInnerDeviation σ) = 1 := by
  set Q := imInnerDeviationSq σ h
  have hQ : IsSelfAdjoint Q := isSelfAdjoint_imInnerDeviationSq h hσ
  have e₁ : cfc a Q * cfc a Q - cfc b Q * cfc b Q * Q - cfc a Q * cfc b Q * Q -
      cfc a Q * cfc b Q * Q = 1 := by
    have := cfc_congr (a := Q) h₁
    rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_sub _ _ _ (by fun_prop) (by fun_prop),
      cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_mul a b Q ha hb,
      cfc_id' ℝ Q, cfc_const_one ℝ Q] at this
  have e₂ : cfc a Q * cfc a Q - cfc b Q * cfc b Q * Q + cfc a Q * cfc b Q +
      cfc a Q * cfc b Q = 0 := by
    have := cfc_congr (a := Q) h₂
    rwa [cfc_add (a := Q) _ _ (by fun_prop) (by fun_prop),
      cfc_add (a := Q) _ _ (by fun_prop) (by fun_prop),
      cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_mul a b Q ha hb, cfc_id' ℝ Q, cfc_const_zero ℝ Q] at this
  have hKK : imInnerDeviation σ * imInnerDeviation σ = -Q.restrictScalars ℝ := by
    rw [restrictScalars_imInnerDeviationSq, neg_neg, ContinuousLinearMap.mul_def]
  have hAB : Commute ((cfc a Q).restrictScalars ℝ) ((cfc b Q).restrictScalars ℝ) := by
    let := InnerProductSpace.rclikeToReal ℂ F
    simpa only [ContinuousLinearMap.restrictScalarsStarAlgHom_apply] using
      (cfc_commute_cfc a b Q).map (ContinuousLinearMap.restrictScalarsStarAlgHom ℂ F)
  rw [mul_mul_one_add_eq hAB
    (commute_imInnerDeviation_restrictScalars_cfc h a)
    (commute_imInnerDeviation_restrictScalars_cfc h b), hKK]
  let := InnerProductSpace.rclikeToReal ℂ F
  have e₁' := congrArg (ContinuousLinearMap.restrictScalarsStarAlgHom ℂ F) e₁
  have e₂' := congrArg (ContinuousLinearMap.restrictScalarsStarAlgHom ℂ F) e₂
  simp only [map_sub, map_add, map_mul, map_one, map_zero,
    ContinuousLinearMap.restrictScalarsStarAlgHom_apply] at e₁' e₂'
  simp only [mul_neg, ← sub_eq_add_neg, e₁', e₂', zero_mul, add_zero]

/-- `B ∘ B ∘ (1 + K) = 1` for `B = imInnerCorrection σ h` and `K = imInnerDeviation σ`, if `σ` is
alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`. -/
theorem imInnerCorrection_mul_mul_one_add :
    imInnerCorrection σ h * imInnerCorrection σ h * (1 + imInnerDeviation σ) = 1 := by
  have hspec : spectrum ℝ (imInnerDeviationSq σ h) ⊆ Set.Ici 0 := fun q hq ↦
    spectrum_nonneg_of_nonneg (imInnerDeviationSq_nonneg h hσ) hq
  have key (q : ℝ) (hq : q ∈ spectrum ℝ (imInnerDeviationSq σ h)) := by
    have hq : 0 ≤ q := hspec hq
    have hρ : 0 < √(1 + q) := Real.sqrt_pos.2 (by linarith)
    exact coeff_identities (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
      (Real.sq_sqrt (by norm_num)) hρ.ne' (Real.sqrt_pos.2 (by linarith)).ne' (by positivity)
  rw [imInnerCorrection_def]
  exact mul_mul_one_add_eq_one h hσ (continuousOn_coeffs.1.mono hspec)
    (continuousOn_coeffs.2.mono hspec) (fun q hq ↦ (key q hq).1) fun q hq ↦ (key q hq).2

/-- If `σ` is alternating, `B = imInnerCorrection σ h` is self-adjoint for `Im ⟪·, ·⟫`. -/
theorem im_inner_imInnerCorrection_apply (v w : F) :
    (⟪imInnerCorrection σ h v, w⟫_ℂ).im = (⟪v, imInnerCorrection σ h w⟫_ℂ).im := by
  have hsymm (f : ℝ → ℝ) (x y : F) :
      ⟪cfc f (imInnerDeviationSq σ h) x, y⟫_ℂ = ⟪x, cfc f (imInnerDeviationSq σ h) y⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 IsSelfAdjoint.cfc).apply_clm x y
  have hcomm := DFunLike.congr_fun
    (commute_imInnerDeviation_restrictScalars_cfc h
      (fun q : ℝ ↦ -1 / (√2 * √(1 + q) * √(√(1 + q) + 1)))).eq w
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars'] at hcomm
  simp only [imInnerCorrection_def, add_apply, mul_apply_eq_comp,
    ContinuousLinearMap.coe_restrictScalars', inner_add_left, inner_add_right, add_im, hsymm,
    im_inner_imInnerDeviation_apply_eq_im_inner_apply_imInnerDeviation hσ, hcomm]

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, the
operator `B = imInnerCorrection σ h` carries `σ` to `Im ⟪·, ·⟫`: `σ (B v) (B w) = Im ⟪v, w⟫`. -/
theorem apply_imInnerCorrection_apply (v w : F) :
    σ (imInnerCorrection σ h v) (imInnerCorrection σ h w) = (⟪v, w⟫_ℂ).im := by
  have key : imInnerCorrection σ h (imInnerCorrection σ h v +
      imInnerDeviation σ (imInnerCorrection σ h v)) = v := by
    have := DFunLike.congr_fun (imInnerCorrection_mul_mul_one_add h hσ) v
    have hBK := DFunLike.congr_fun (commute_imInnerCorrection_imInnerDeviation h).eq v
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self, map_add] at this hBK
    rwa [map_add, ← hBK]
  calc σ (imInnerCorrection σ h v) (imInnerCorrection σ h w)
    _ = (⟪imInnerCorrection σ h v + imInnerDeviation σ (imInnerCorrection σ h v),
          imInnerCorrection σ h w⟫_ℂ).im := (im_inner_add_imInnerDeviation_apply σ _ _).symm
    _ = (⟪imInnerCorrection σ h (imInnerCorrection σ h v +
          imInnerDeviation σ (imInnerCorrection σ h v)), w⟫_ℂ).im :=
        (im_inner_imInnerCorrection_apply h hσ _ _).symm
    _ = (⟪v, w⟫_ℂ).im := by rw [key]

omit hσ in
/-- The operator `B = imInnerCorrection σ h` commutes with `1 + K`, for `K = imInnerDeviation σ`. -/
theorem commute_imInnerCorrection_one_add :
    Commute (imInnerCorrection σ h) (1 + imInnerDeviation σ) :=
  (Commute.one_right _).add_right (commute_imInnerCorrection_imInnerDeviation h)

/-- If `σ` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫`, the
operator `B = imInnerCorrection σ h` as a real-linear isomorphism of `F`, with inverse
`B ∘ (1 + K)` for `K = imInnerDeviation σ`. -/
noncomputable def imInnerCorrectionEquiv : F ≃L[ℝ] F :=
  .ofContinuousLinearMap (imInnerCorrection σ h) (imInnerCorrection σ h * (1 + imInnerDeviation σ))
    (by rw [← ContinuousLinearMap.mul_def, ← mul_assoc, imInnerCorrection_mul_mul_one_add h hσ,
      ContinuousLinearMap.one_def])
    (by rw [← ContinuousLinearMap.mul_def, mul_assoc,
      ← (commute_imInnerCorrection_one_add h).eq, ← mul_assoc,
      imInnerCorrection_mul_mul_one_add h hσ, ContinuousLinearMap.one_def])

@[simp]
theorem coe_imInnerCorrectionEquiv :
    (imInnerCorrectionEquiv h hσ : F →L[ℝ] F) = imInnerCorrection σ h :=
  (rfl)

@[simp]
theorem imInnerCorrectionEquiv_apply (v : F) :
    imInnerCorrectionEquiv h hσ v = imInnerCorrection σ h v :=
  (rfl)

@[simp]
theorem coe_imInnerCorrectionEquiv_symm :
    ((imInnerCorrectionEquiv h hσ).symm : F →L[ℝ] F) =
      imInnerCorrection σ h * (1 + imInnerDeviation σ) :=
  (rfl)

@[simp]
theorem imInnerCorrectionEquiv_symm_apply (v : F) :
    (imInnerCorrectionEquiv h hσ).symm v =
      imInnerCorrection σ h (v + imInnerDeviation σ v) :=
  (rfl)

/-- The isomorphism `imInnerCorrectionEquiv h hσ` is the identity when `σ` is `Im ⟪·, ·⟫`. -/
theorem imInnerCorrectionEquiv_eq_refl (h₀ : ∀ v w, σ v w = imInnerSymplecticForm F v w) :
    imInnerCorrectionEquiv h hσ = ContinuousLinearEquiv.refl ℝ F := by
  ext v
  simp [imInnerCorrection_eq_one h h₀]

/-! ### Continuity in the form -/

section Continuity

omit hσ

open Filter Topology

variable {X : Type*} [TopologicalSpace X] {σ : X → F →L[ℝ] F →L[ℝ] ℝ}
  (h : ∀ x v w, σ x v w + σ x (I • v) (I • w) = 2 * (⟪v, w⟫_ℂ).im) {s : Set X} {x₀ : X}

/-- The operator `Q = imInnerDeviationSq (σ x) (h x)` depends continuously on `x` within `s` at
`x₀` if `σ` does. -/
theorem continuousWithinAt_imInnerDeviationSq (hσc : ContinuousWithinAt σ s x₀) :
    ContinuousWithinAt (fun x ↦ imInnerDeviationSq (σ x) (h x)) s x₀ := by
  have hK := continuous_imInnerDeviation.continuousAt.comp_continuousWithinAt hσc
  refine (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).isometry.isEmbedding.isInducing
    |>.continuousWithinAt_iff.2 ?_
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalarsIsometry,
    restrictScalars_imInnerDeviationSq]
  exact (hK.clm_comp hK).neg

/-- If `σ x` is alternating and its part invariant under multiplication by `i` is `Im ⟪·, ·⟫` for
`x` near `x₀` in `s`, and `σ` is continuous within `s` at `x₀ ∈ s`, then so is the correction
`x ↦ imInnerCorrection (σ x) (h x)`. -/
theorem continuousWithinAt_imInnerCorrection (hx₀ : x₀ ∈ s) (hσc : ContinuousWithinAt σ s x₀)
    (hσ : ∀ᶠ x in 𝓝[s] x₀, ∀ v, σ x v v = 0) :
    ContinuousWithinAt (fun x ↦ imInnerCorrection (σ x) (h x)) s x₀ := by
  have hK := continuous_imInnerDeviation.continuousAt.comp_continuousWithinAt hσc
  have hQ := continuousWithinAt_imInnerDeviationSq h hσc
  set C := ‖imInnerDeviationSq (σ x₀) (h x₀)‖ + 1
  have hspec : ∀ᶠ x in 𝓝[s] x₀, spectrum ℝ (imInnerDeviationSq (σ x) (h x)) ⊆ Set.Icc 0 C := by
    filter_upwards [hσ, hQ.norm.eventually_lt_const (lt_add_one _)] with x hσx hx q hq
    refine ⟨spectrum_nonneg_of_nonneg (imInnerDeviationSq_nonneg (h x) hσx) hq, ?_⟩
    exact (le_abs_self q).trans ((spectrum.norm_le_norm_of_mem hq).trans hx.le)
  have hsa : ∀ᶠ x in 𝓝[s] x₀, IsSelfAdjoint (imInnerDeviationSq (σ x) (h x)) := by
    filter_upwards [hσ] with x hσx using isSelfAdjoint_imInnerDeviationSq (h x) hσx
  have hcfc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
      ContinuousWithinAt (fun x ↦ (cfc f (imInnerDeviationSq (σ x) (h x))).restrictScalars ℝ)
        s x₀ :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).continuous.continuousAt
      |>.comp_continuousWithinAt
        (hQ.cfc isCompact_Icc f hx₀ hspec hsa (hf.mono Set.Icc_subset_Ici_self))
  simp only [imInnerCorrection_def]
  exact (hcfc continuousOn_coeffs.1).add ((hcfc continuousOn_coeffs.2).mul hK)

/-- If `σ` is continuous on `s` and `σ x` is alternating, with `i`-invariant part `Im ⟪·, ·⟫`, for
every `x ∈ s`, then `x ↦ imInnerCorrection (σ x) (h x)` is continuous on `s`. -/
theorem continuousOn_imInnerCorrection (hσc : ContinuousOn σ s) (hσ : ∀ x ∈ s, ∀ v, σ x v v = 0) :
    ContinuousOn (fun x ↦ imInnerCorrection (σ x) (h x)) s := fun x hx ↦
  continuousWithinAt_imInnerCorrection h hx (hσc x hx) (eventually_nhdsWithin_of_forall hσ)

/-- If `σ` is continuous and `σ x` is alternating, with `i`-invariant part `Im ⟪·, ·⟫`, for every
`x`, then `x ↦ imInnerCorrection (σ x) (h x)` is continuous. -/
theorem continuous_imInnerCorrection (hσc : Continuous σ) (hσ : ∀ x v, σ x v v = 0) :
    Continuous (fun x ↦ imInnerCorrection (σ x) (h x)) := by
  rw [← continuousOn_univ] at hσc ⊢
  exact continuousOn_imInnerCorrection h hσc fun x _ ↦ hσ x

/-- If `σ` is continuous and `σ x` is alternating, with `i`-invariant part `Im ⟪·, ·⟫`, for every
`x`, then the isomorphism `imInnerCorrectionEquiv (h x) (hσ x)`, read in `F →L[ℝ] F`, depends
continuously on `x`. -/
theorem continuous_imInnerCorrectionEquiv (hσc : Continuous σ) (hσ : ∀ x v, σ x v v = 0) :
    Continuous (fun x ↦ (imInnerCorrectionEquiv (h x) (hσ x) : F →L[ℝ] F)) := by
  simpa only [coe_imInnerCorrectionEquiv] using continuous_imInnerCorrection h hσc hσ

end Continuity

end SymplecticGeometry

end
