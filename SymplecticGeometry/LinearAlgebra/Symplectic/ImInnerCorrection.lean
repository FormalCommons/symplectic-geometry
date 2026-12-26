/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import SymplecticGeometry.LinearAlgebra.Symplectic.ImInnerDeviation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.StarOrder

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

* `ContinuousLinearMap.commute_restrictScalars_cfc`: a real-linear operator that commutes with a
  complex-linear operator `T` commutes with `cfc f T` for every real function `f`. It applies to
  anti-linear operators such as `K`, which are not in the C⋆-algebra `F →L[ℂ] F`.
* `SymplecticGeometry.imInnerCorrection`: the operator `B` above, as a real-linear operator,
  defined for every `σ` whose `i`-invariant part is `Im ⟪·, ·⟫`.
* `SymplecticGeometry.imInnerCorrection_mul_mul_one_add`: `B ∘ B ∘ (1 + K) = 1`.
* `SymplecticGeometry.imInnerCorrectionEquiv`: `B` as a real-linear isomorphism, for alternating
  `σ`.
* `SymplecticGeometry.apply_imInnerCorrection_apply`: `σ (B v) (B w) = Im ⟪v, w⟫`.
* `SymplecticGeometry.imInnerCorrection_eq_one`: `B = 1` when `σ` is `Im ⟪·, ·⟫`.

## Implementation notes

The functions of `Q` live in the C⋆-algebra `F →L[ℂ] F`, and are seen as real-linear operators
through `ContinuousLinearMap.restrictScalars`; the identities are computed in the ring
`F →L[ℝ] F`. The proof of `ContinuousLinearMap.commute_restrictScalars_cfc` adapts that of
Mathlib's `Commute.cfcHom`, an induction over `ContinuousMap.induction_on_of_compact`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

open Complex TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E]

/-- Restricting scalars of continuous linear endomorphisms respects composition. -/
theorem restrictScalars_mul [NormedSpace ℂ E] (S T : E →L[ℂ] E) :
    (S * T).restrictScalars ℝ = S.restrictScalars ℝ * T.restrictScalars ℝ :=
  (rfl)

/-- Restricting scalars of continuous linear endomorphisms sends the identity to the identity. -/
@[simp]
theorem restrictScalars_one [NormedSpace ℂ E] : (1 : E →L[ℂ] E).restrictScalars ℝ = 1 :=
  (rfl)

variable [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A real-linear operator `L` that commutes with a complex-linear operator `T` commutes with
`cfc f T` for every real function `f`. -/
theorem commute_restrictScalars_cfc {L : E →L[ℝ] E} {T : E →L[ℂ] E}
    (hL : Commute L (T.restrictScalars ℝ)) (f : ℝ → ℝ) :
    Commute L ((cfc f T).restrictScalars ℝ) := by
  refine cfc_cases (fun S ↦ Commute L (S.restrictScalars ℝ)) T f (by simp) fun _ hT ↦ ?_
  generalize (⟨_, _⟩ : C(spectrum ℝ T, ℝ)) = g
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    -- as in Mathlib's `Commute.cfcHom`: a constant function is `algebraMap` by definition
    have hr : (ContinuousMap.const _ r : C(spectrum ℝ T, ℝ)) = algebraMap ℝ _ r := rfl
    have : (algebraMap ℝ (E →L[ℂ] E) r).restrictScalars ℝ = algebraMap ℝ (E →L[ℝ] E) r := by
      ext; simp [Algebra.algebraMap_eq_smul_one]
    rw [hr, AlgHomClass.commutes, this]
    exact (Algebra.commute_algebraMap_left r L).symm
  | id => rwa [cfcHom_id hT]
  | star_id => rwa [star_trivial, cfcHom_id hT]
  | add f g hf hg =>
    rw [map_add, restrictScalars_add]
    exact hf.add_right hg
  | mul f g hf hg =>
    rw [map_mul, restrictScalars_mul]
    exact hf.mul_right hg
  | frequently f hf =>
    have hc : Continuous fun g : C(spectrum ℝ T, ℝ) ↦ (cfcHom hT g).restrictScalars ℝ :=
      (restrictScalarsL ℂ E E ℝ ℝ).continuous.comp (cfcHom_continuous hT)
    rw [commute_iff_eq, ← Set.mem_ofPred (p := fun S : E →L[ℝ] E ↦ L * S = S * L),
      ← (isClosed_eq (by fun_prop) (by fun_prop)).closure_eq]
    exact mem_closure_of_frequently_of_tendsto hf (hc.tendsto f)

end ContinuousLinearMap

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
  refine ContinuousLinearMap.commute_restrictScalars_cfc ?_ f
  rw [restrictScalars_imInnerDeviationSq, ← ContinuousLinearMap.mul_def]
  exact (Commute.refl _).mul_right (Commute.refl _) |>.neg_right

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
    simpa [Commute, SemiconjBy, ← ContinuousLinearMap.restrictScalars_mul] using
      congrArg (ContinuousLinearMap.restrictScalars ℝ) (cfc_commute_cfc a b Q).eq
  rw [mul_mul_one_add_eq hAB
    (commute_imInnerDeviation_restrictScalars_cfc h a)
    (commute_imInnerDeviation_restrictScalars_cfc h b), hKK]
  have e₁' := congrArg (ContinuousLinearMap.restrictScalars ℝ) e₁
  have e₂' := congrArg (ContinuousLinearMap.restrictScalars ℝ) e₂
  simp only [ContinuousLinearMap.restrictScalars_sub, ContinuousLinearMap.restrictScalars_add,
    ContinuousLinearMap.restrictScalars_mul, ContinuousLinearMap.restrictScalars_one,
    ContinuousLinearMap.restrictScalars_zero] at e₁' e₂'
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

/-- If `σ` is alternating, `K = imInnerDeviation σ` is self-adjoint for `Im ⟪·, ·⟫`. -/
theorem im_inner_imInnerDeviation_apply_eq_im_inner_apply_imInnerDeviation (v w : F) :
    (⟪imInnerDeviation σ v, w⟫_ℂ).im = (⟪v, imInnerDeviation σ w⟫_ℂ).im := by
  have hanti : σ w v = -σ v w := by
    have := hσ (v + w)
    simp [hσ] at this
    linarith
  rw [← inner_conj_symm v, conj_im, im_inner_imInnerDeviation_apply,
    im_inner_imInnerDeviation_apply, hanti, ← inner_conj_symm w v, conj_im]
  ring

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

/-- The isomorphism `imInnerCorrectionEquiv h hσ` is the identity when `σ` is `Im ⟪·, ·⟫`. -/
theorem imInnerCorrectionEquiv_eq_refl (h₀ : ∀ v w, σ v w = imInnerSymplecticForm F v w) :
    imInnerCorrectionEquiv h hσ = ContinuousLinearEquiv.refl ℝ F := by
  ext v
  simp [imInnerCorrection_eq_one h h₀]

end SymplecticGeometry

end
