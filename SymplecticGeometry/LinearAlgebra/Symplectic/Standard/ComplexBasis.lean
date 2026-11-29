/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Lp.PiLp

/-!
# Complex-linear functionals on the standard space and the vectors `e_i`

Write `e_i = TauCeti.complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` in
`StdSpace ι`. For the standard structure `J₀ = SymplecticGeometry.stdComplexStructure ι` the
vectors `e_i` form a complex basis, and so do they for a real-linear map `J` close enough to
`J₀`. This file records what that gives for real-linear maps `ℓ` that are complex linear for
`J` and multiplication by `i` in the sense of `TauCeti.IsComplexLinear`, that is
`ℓ (J v) = i • ℓ v`.

## Main results

* `SymplecticGeometry.complexToRealEuclideanIsometry_eq_sum`: the image of `w` under
  `complexToRealEuclideanIsometry ι` is `∑ᵢ (re wᵢ • e_i + im wᵢ • J₀ e_i)`.
* `SymplecticGeometry.mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single`: for a
  map `ℓ` that is complex linear for `J`, `(1 - ‖J - J₀‖) * ‖ℓ‖` is at most the `L²` norm of the
  vector `(ℓ e_i)ᵢ`.
* `SymplecticGeometry.mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single_add`:
  if `J ∘L J = -1`, the same bound holds for every real-linear map `L` up to the error term
  `(1 + √(card ι)) / 2 * ‖L ∘L J - i • L‖`, which measures how far `L` is from complex linear.
* `SymplecticGeometry.eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero`:
  if `‖J - J₀‖ < 1`, a map that is complex linear for `J` and vanishes on every `e_i` is zero.
* `SymplecticGeometry.norm_eq_norm_toLp_apply_complexToRealEuclideanIsometry_single`: the
  operator norm of a functional `ℓ : StdSpace ι →L[ℝ] ℂ` that is complex linear for `J₀` is the
  Euclidean norm of the vector `(ℓ e_i)ᵢ`.
* If `J ∘L J = -1` and `‖J - J₀‖ < 1`, the complex-linear part of a real-linear map `L` for `J`
  and multiplication by `i` is zero exactly when the vector of its values on the `e_i` is:
`toLp_complexLinearPartContinuousLinearMap_apply_complexToRealEuclideanIsometry_single_eq_zero_iff`.
* `SymplecticGeometry.stdFrameCoords`: the real-linear map sending `ℓ : StdSpace ι →L[ℝ] ℂ` to the
  vector `(ℓ e_i)ᵢ` of `EuclideanSpace ℂ ι`, with `SymplecticGeometry.norm_stdFrameCoords_le`.
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of `w : EuclideanSpace ℂ ι` in `StdSpace ι` is `∑ᵢ (re wᵢ • e_i + im wᵢ • J₀ e_i)`,
for `e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem complexToRealEuclideanIsometry_eq_sum (w : EuclideanSpace ℂ ι) :
    complexToRealEuclideanIsometry ι w = ∑ i,
      ((w i).re • complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1) +
        (w i).im • stdComplexStructure ι
          (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))) := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : w i • EuclideanSpace.single i (1 : ℂ) =
      (w i).re • EuclideanSpace.single i (1 : ℂ) +
        (w i).im • (Complex.I • EuclideanSpace.single i (1 : ℂ)) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (w i)]
  rw [hc, map_add, map_smul, map_smul, stdComplexStructure_complexToRealEuclideanIsometry]

/-- **A lower bound on a complex-linear functional by its values on the `e_i`.** Let `J` be a
real-linear map and `ℓ` a real-linear map to a complex normed space `F` that is complex linear
for `J` and multiplication by `i`, so `ℓ (J v) = i • ℓ v`. Then
`(1 - ‖J - J₀‖) * ‖ℓ‖` is at most the `L²` norm of the vector `(ℓ e_i)ᵢ`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    {ℓ : StdSpace ι →L[ℝ] F}
    (hℓ : IsComplexLinear (J : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule F).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] F)) :
    (1 - ‖J - LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖) * ‖ℓ‖ ≤
      ‖(WithLp.toLp 2 fun i ↦ ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :
        PiLp 2 fun _ : ι ↦ F)‖ := by
  have hℓJ (v : StdSpace ι) : ℓ (J v) = Complex.I • ℓ v := by
    simpa [AlmostComplexStructure.ofComplexModule_apply] using hℓ.apply v
  set T := LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap - J with hT
  set a : ι → F := fun i ↦ ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))
  -- The vector of imaginary parts of the coordinates of `w`.
  set imPart : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun w ↦ WithLp.toLp 2 fun i ↦ ((w i).im : ℂ)
  have hkey (w : EuclideanSpace ℂ ι) : ℓ (complexToRealEuclideanIsometry ι w) =
      ∑ i, w i • a i + ℓ (T (complexToRealEuclideanIsometry ι (imPart w))) := by
    rw [complexToRealEuclideanIsometry_eq_sum, complexToRealEuclideanIsometry_eq_sum]
    simp only [map_sum, map_add, map_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [imPart, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
      hT, sub_apply, map_sub, hℓJ, LinearMap.coe_toContinuousLinearMap', a]
    rw [← Complex.re_smul_add_im_smul (w i) (a i), smul_sub]
    abel
  have himPart (w : EuclideanSpace ℂ ι) : ‖imPart w‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [imPart, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hle : ‖ℓ‖ ≤ ‖(WithLp.toLp 2 a : PiLp 2 fun _ : ι ↦ F)‖ + ‖ℓ‖ * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    obtain ⟨w, rfl⟩ := (complexToRealEuclideanIsometry ι).surjective v
    rw [hkey, LinearIsometryEquiv.norm_map]
    calc ‖∑ i, w i • a i + ℓ (T (complexToRealEuclideanIsometry ι (imPart w)))‖
        ≤ ‖∑ i, w i • a i‖ + ‖ℓ (T (complexToRealEuclideanIsometry ι (imPart w)))‖ :=
          norm_add_le _ _
      _ ≤ ‖w‖ * ‖(WithLp.toLp 2 a : PiLp 2 fun _ : ι ↦ F)‖ +
            ‖ℓ‖ * (‖T‖ * ‖complexToRealEuclideanIsometry ι (imPart w)‖) := by
          gcongr
          · exact EuclideanSpace.norm_sum_smul_le w a
          · exact ℓ.le_opNorm_of_le (T.le_opNorm _)
      _ ≤ ‖w‖ * ‖(WithLp.toLp 2 a : PiLp 2 fun _ : ι ↦ F)‖ + ‖ℓ‖ * (‖T‖ * ‖w‖) := by
          rw [LinearIsometryEquiv.norm_map]; gcongr; exact himPart w
      _ = _ := by ring
  rw [norm_sub_rev]
  linarith

/-- **A lower bound on an approximately complex-linear map by its values on the `e_i`.** Let `J`
be a real-linear map with `J ∘L J = -1`, and `L` a real-linear map to a complex normed space `F`.
Then `(1 - ‖J - J₀‖) * ‖L‖` is at most the `L²` norm of the vector `(L e_i)ᵢ` plus
`(1 + √(card ι)) / 2` times `‖L ∘L J - i • L‖`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single_add {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJJ : J ∘L J = -1) (L : StdSpace ι →L[ℝ] F) :
    (1 - ‖J - LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖) * ‖L‖ ≤
      ‖(WithLp.toLp 2 fun i ↦ L (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :
        PiLp 2 fun _ : ι ↦ F)‖ +
        (1 + √(Fintype.card ι)) / 2 * ‖L ∘L J - Complex.I • L‖ := by
  set δ := ‖J - LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖
  set e : ι → StdSpace ι := fun i ↦ complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)
  set L' := complexLinearPartContinuousLinearMap J (Complex.smulIEquiv F : F →L[ℝ] F) L
  set A := complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv F : F →L[ℝ] F) L
  have hLA : L' + A = L :=
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply _ _ L
  -- The antilinear part is `½ i • (L ∘L J - i • L)`.
  have hA : ‖A‖ = 2⁻¹ * ‖L ∘L J - Complex.I • L‖ := by
    have hAi : A = (2⁻¹ : ℝ) • Complex.I • (L ∘L J - Complex.I • L) :=
      (complexAntilinearPartContinuousLinearMap_smulIEquiv_eq J L).trans <| by
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [hAi, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by norm_num)]
  have hA' : ‖(WithLp.toLp 2 fun i ↦ A (e i) : PiLp 2 fun _ : ι ↦ F)‖ ≤
      √(Fintype.card ι) * ‖A‖ := by
    have h : ∀ i, ‖A (e i)‖ ≤ ‖A‖ := fun i ↦ A.unit_le_opNorm _
      (by rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one])
    simpa [dist_zero_right] using (PiLp.dist_le_sqrt_card_mul_dist_ofLp
      (WithLp.toLp 2 fun i ↦ A (e i) : PiLp 2 fun _ : ι ↦ F) 0).trans (by
        gcongr; simpa [dist_zero_right] using (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 h)
  have hL' : (1 - δ) * ‖L'‖ ≤ ‖(WithLp.toLp 2 fun i ↦ L' (e i) : PiLp 2 fun _ : ι ↦ F)‖ :=
    mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single
      (isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJJ L)
  have hvec : (WithLp.toLp 2 fun i ↦ L' (e i) : PiLp 2 fun _ : ι ↦ F) =
      (WithLp.toLp 2 fun i ↦ L (e i)) - WithLp.toLp 2 fun i ↦ A (e i) := by
    rw [← WithLp.toLp_sub]
    congr 1
    ext i
    simp [← hLA]
  rw [hvec] at hL'
  have hsub := norm_sub_le (WithLp.toLp 2 fun i ↦ L (e i) : PiLp 2 fun _ : ι ↦ F)
    (WithLp.toLp 2 fun i ↦ A (e i))
  have hnorm : ‖L‖ ≤ ‖L'‖ + ‖A‖ := hLA ▸ norm_add_le L' A
  rcases le_or_gt δ 1 with hδ | hδ
  · have hδ0 : 0 ≤ δ := norm_nonneg _
    have := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.2 hδ)
    have := mul_nonneg hδ0 (norm_nonneg A)
    calc (1 - δ) * ‖L‖
        ≤ ‖(WithLp.toLp 2 fun i ↦ L (e i) : PiLp 2 fun _ : ι ↦ F)‖ + √(Fintype.card ι) * ‖A‖
          + ‖A‖ := by linarith
      _ = _ := by rw [hA]; ring
  · have : (1 - δ) * ‖L‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    have : 0 ≤ (1 + √(Fintype.card ι : ℝ)) / 2 * ‖L ∘L J - Complex.I • L‖ := by positivity
    linarith [norm_nonneg (WithLp.toLp 2 fun i ↦ L (e i) : PiLp 2 fun _ : ι ↦ F)]

/-- **The vectors `e_i` span for a structure near `J₀`.** Let `J` be a real-linear map with
`‖J - J₀‖ < 1`, and `ℓ` a real-linear map to a complex normed space that is complex linear for
`J` and multiplication by `i`, so `ℓ (J v) = i • ℓ v`. If `ℓ` vanishes on every
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`, then `ℓ = 0`. -/
theorem eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJ : ‖J - LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ < 1)
    {ℓ : StdSpace ι →L[ℝ] F}
    (hℓ : IsComplexLinear (J : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule F).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] F))
    (h : ∀ i, ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) = 0) :
    ℓ = 0 := by
  have hb := mul_norm_le_norm_toLp_apply_complexToRealEuclideanIsometry_single hℓ
  simp only [h, ← Pi.zero_def, WithLp.toLp_zero, norm_zero] at hb
  rw [← norm_le_zero_iff]
  nlinarith [norm_nonneg ℓ]

/-- **The norm of a complex-linear functional on `StdSpace ι`.** If `ℓ : StdSpace ι →L[ℝ] ℂ` is
complex linear for `J₀` and multiplication by `i`, so `ℓ (J₀ v) = i * ℓ v`, then its operator
norm is the Euclidean norm of the vector `(ℓ e_i)ᵢ`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem norm_eq_norm_toLp_apply_complexToRealEuclideanIsometry_single
    {ℓ : StdSpace ι →L[ℝ] ℂ}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ)) :
    ‖ℓ‖ = ‖(WithLp.toLp 2 fun i ↦
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) : EuclideanSpace ℂ ι)‖ := by
  have hℓJ (v : StdSpace ι) : ℓ (stdComplexStructure ι v) = Complex.I * ℓ v := by
    simpa [AlmostComplexStructure.ofComplexModule_apply] using hℓ.apply v
  set a : ι → ℂ := fun i ↦ ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))
  set b : EuclideanSpace ℂ ι := WithLp.toLp 2 (star a)
  have hcomp : ℓ.comp ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv :
      EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) = (innerSL ℂ b).restrictScalars ℝ := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [complexToRealEuclideanIsometry_eq_sum]
    simp only [map_sum, map_add, map_smul, hℓJ, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply, PiLp.inner_apply, b, Pi.star_apply, RCLike.inner_apply,
      starRingEnd_apply, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (w i)]
    ring
  rw [← ℓ.opNorm_comp_linearIsometryEquiv (complexToRealEuclideanIsometry ι), hcomp,
    ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm, PiLp.norm_toLp_star]

/-- **The complex-linear part of a map vanishes exactly when it does on the `e_i`.** Let `J` be
a real-linear map with `J ∘L J = -1` and `‖J - J₀‖ < 1`, and `L` a real-linear map to a complex
normed space `F`. The complex-linear part `ℓ` of `L` for `J` and multiplication by `i` is zero
if and only if the vector `(ℓ e_i)ᵢ` is zero, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem
  toLp_complexLinearPartContinuousLinearMap_apply_complexToRealEuclideanIsometry_single_eq_zero_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJJ : J ∘L J = -1)
    (hJ : ‖J - LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ < 1)
    (L : StdSpace ι →L[ℝ] F) :
    (WithLp.toLp 2 fun i ↦ complexLinearPartContinuousLinearMap J
        (Complex.smulIEquiv F : F →L[ℝ] F) L
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :
        PiLp 2 fun _ : ι ↦ F) = 0 ↔
      complexLinearPartContinuousLinearMap J (Complex.smulIEquiv F : F →L[ℝ] F) L = 0 := by
  refine ⟨fun h ↦ eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero hJ
    (isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJJ L)
    fun i ↦ by simpa using congrArg (· i) h, fun h ↦ ?_⟩
  ext i
  simp [h]

variable (ι) in
/-- **The coordinates of a functional on the vectors `e_i`.** The continuous real-linear map
sending `ℓ : StdSpace ι →L[ℝ] ℂ` to the vector `(ℓ e_i)ᵢ` of `EuclideanSpace ℂ ι`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
noncomputable def stdFrameCoords : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).symm : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι).comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℂ
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))

theorem stdFrameCoords_apply (ℓ : StdSpace ι →L[ℝ] ℂ) :
    stdFrameCoords ι ℓ = WithLp.toLp 2 fun i ↦
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :=
  (rfl)

@[simp]
theorem stdFrameCoords_apply_apply (ℓ : StdSpace ι →L[ℝ] ℂ) (i : ι) :
    stdFrameCoords ι ℓ i = ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [stdFrameCoords_apply, PiLp.toLp_apply]

variable (ι) in
/-- The coordinates on the vectors `e_i` have operator norm at most `√(card ι)`: each coordinate
of `stdFrameCoords ι ℓ` has norm at most `‖ℓ‖`, since each `e_i` is a unit vector. -/
theorem norm_stdFrameCoords_le : ‖stdFrameCoords ι‖ ≤ √(Fintype.card ι) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ℓ ↦
    EuclideanSpace.norm_le_sqrt_card_mul_of_norm_apply_le fun i ↦ ?_
  rw [stdFrameCoords_apply_apply]
  exact ℓ.unit_le_opNorm _ (by rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one])

end SymplecticGeometry

end
