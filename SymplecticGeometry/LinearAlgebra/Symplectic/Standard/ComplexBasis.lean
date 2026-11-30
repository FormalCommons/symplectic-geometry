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
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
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
* `SymplecticGeometry.norm_complexToRealEuclideanIsometry_single_one`: each `e_i` has norm one.
* `SymplecticGeometry.apply_eq_sum_complexToRealEuclidean_symm_smul_of_isComplexLinear`: a map
  `ℓ` that is complex linear for `J₀` sends `a` to `∑ᵢ wᵢ • ℓ e_i`, for `w` the complex
  coordinates `(complexToRealEuclidean ι).symm a` of `a`.
* `SymplecticGeometry.toLinearMap₂'_complexToRealEuclidean_symm_of_isComplexLinear`: for a
  real-bilinear form `Φ` that is complex linear in its first argument, the complex bilinear form
  of the matrix `(Φ e_j e_i)ᵢⱼ` at the complex coordinates of `x` and `y` is `∑ᵢ (w x)ᵢ Φ y e_i`.
* `SymplecticGeometry.stdFrameCoords`: the real-linear map sending `ℓ : StdSpace ι →L[ℝ] F`, for
  a real normed space `F`, to the vector `(ℓ e_i)ᵢ` of `PiLp 2 fun _ : ι ↦ F`, with
  `SymplecticGeometry.norm_stdFrameCoords_le` and its pointwise form
  `SymplecticGeometry.norm_stdFrameCoords_apply_le`; for a complex normed `F` it is complex linear
  for multiplication by `i` on both sides (`SymplecticGeometry.isComplexLinear_stdFrameCoords`).
* `SymplecticGeometry.mul_norm_le_norm_stdFrameCoords`: for a map `ℓ` to a complex normed space
  that is complex linear for `J`, `(1 - ‖J - J₀‖) * ‖ℓ‖` is at most `‖stdFrameCoords ι F ℓ‖`.
* `SymplecticGeometry.mul_norm_le_norm_stdFrameCoords_add`: if `J ∘L J = -1`, the same bound
  holds for every real-linear map `L` up to the error term
  `(1 + √(card ι)) / 2 * ‖L ∘L J - i • L‖`, which measures how far `L` is from complex linear.
* `SymplecticGeometry.eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero`:
  if `‖J - J₀‖ < 1`, a map that is complex linear for `J` and vanishes on every `e_i` is zero.
* `SymplecticGeometry.stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff`: if
  `J ∘L J = -1` and `‖J - J₀‖ < 1`, the complex-linear part of a real-linear map `L` for `J` and
  multiplication by `i` is zero exactly when its coordinates on the `e_i` are.
* `SymplecticGeometry.norm_stdFrameCoords_of_isComplexLinear`: for `ℓ : StdSpace ι →L[ℝ] ℂ`
  complex linear for `J₀`, the Euclidean norm of `stdFrameCoords ι ℂ ℓ` is the operator norm of
  `ℓ`.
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
  rw [← Complex.re_smul_add_im_smul, map_add, map_smul, map_smul,
    stdComplexStructure_complexToRealEuclideanIsometry]

/-- The vectors `e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of
`StdSpace ι` have norm one. -/
theorem norm_complexToRealEuclideanIsometry_single_one (i : ι) :
    ‖complexToRealEuclideanIsometry ι (EuclideanSpace.single i (1 : ℂ))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]

/-- **A complex-linear map through its values on the `e_i`.** If a real-linear map
`ℓ : StdSpace ι →ₗ[ℝ] F`, for a complex module `F`, is complex linear for `J₀` and multiplication
by `i`, so `ℓ (J₀ v) = i • ℓ v`, then `ℓ a = ∑ᵢ wᵢ • ℓ e_i`, for
`w = (complexToRealEuclidean ι).symm a` the complex coordinates of `a` and
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem apply_eq_sum_complexToRealEuclidean_symm_smul_of_isComplexLinear {F : Type*}
    [AddCommGroup F] [Module ℂ F] {ℓ : StdSpace ι →ₗ[ℝ] F}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule F).toLinearMap ℓ)
    (a : StdSpace ι) :
    ℓ a = ∑ i, (complexToRealEuclidean ι).symm a i •
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  have hℓJ (v : StdSpace ι) : ℓ (stdComplexStructure ι v) = Complex.I • ℓ v := by
    simpa [AlmostComplexStructure.ofComplexModule_apply] using hℓ.apply v
  conv_lhs => rw [← (complexToRealEuclideanIsometry ι).apply_symm_apply a,
    complexToRealEuclideanIsometry_eq_sum]
  simp only [map_sum, map_add, map_smul, hℓJ, complexToRealEuclideanIsometry_symm_apply,
    PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im ((complexToRealEuclidean ι).symm a i)]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- **A bilinear form through its matrix on the `e_i`.** Let `Φ` be a real-bilinear form on
`StdSpace ι` that is complex linear in its first argument, for `J₀` and multiplication by `i` on
`StdSpace ι →L[ℝ] ℂ`, and let `M` be the complex matrix with entries `M i j = Φ e_j e_i`. Then the
complex bilinear form of `M` at the complex coordinates `w x` and `w y` of `x` and `y`, for
`w = (complexToRealEuclidean ι).symm`, is `∑ᵢ (w x)ᵢ Φ y e_i`. -/
theorem toLinearMap₂'_complexToRealEuclidean_symm_of_isComplexLinear
    {Φ : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ}
    (hΦ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule (StdSpace ι →L[ℝ] ℂ)).toLinearMap
      (Φ : StdSpace ι →ₗ[ℝ] StdSpace ι →L[ℝ] ℂ)) (x y : StdSpace ι) :
    Matrix.toLinearMap₂' ℂ (Matrix.of fun i j ↦
        Φ (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1))
          (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))
        ((complexToRealEuclidean ι).symm x) ((complexToRealEuclidean ι).symm y) =
      ∑ i, (complexToRealEuclidean ι).symm x i *
        Φ y (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- For each `i`, the form `y ↦ Φ y e_i` is complex linear, so it is expanded on the `e_j`.
  have h := apply_eq_sum_complexToRealEuclidean_symm_smul_of_isComplexLinear
    (ℓ := (ContinuousLinearMap.apply ℝ ℂ
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))).toLinearMap ∘ₗ
        (Φ : StdSpace ι →ₗ[ℝ] StdSpace ι →L[ℝ] ℂ))
    (isComplexLinear_of_apply fun v ↦ by
      simpa [AlmostComplexStructure.ofComplexModule_apply] using
        congr($(hΦ.apply v) (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))) y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply, smul_eq_mul] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, smul_eq_mul, smul_eq_mul]

section frameCoords

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (ι F) in
/-- **The coordinates of a map on the vectors `e_i`.** The continuous real-linear map sending
`ℓ : StdSpace ι →L[ℝ] F` to the vector `(ℓ e_i)ᵢ` of `PiLp 2 fun _ : ι ↦ F`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. For `F = ℂ` the target is
`EuclideanSpace ℂ ι`. -/
noncomputable def stdFrameCoords : (StdSpace ι →L[ℝ] F) →L[ℝ] PiLp 2 fun _ : ι ↦ F :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ F).symm :
      (ι → F) →L[ℝ] PiLp 2 fun _ : ι ↦ F).comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ F
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))

theorem stdFrameCoords_apply (ℓ : StdSpace ι →L[ℝ] F) :
    stdFrameCoords ι F ℓ = WithLp.toLp 2 fun i ↦
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :=
  (rfl)

@[simp]
theorem stdFrameCoords_apply_apply (ℓ : StdSpace ι →L[ℝ] F) (i : ι) :
    stdFrameCoords ι F ℓ i =
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [stdFrameCoords_apply, PiLp.toLp_apply]

/-- For a complex normed target, the coordinates on the vectors `e_i` commute with complex
scalars, acting on maps by multiplication of their values. -/
@[simp]
theorem stdFrameCoords_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (c : ℂ)
    (ℓ : StdSpace ι →L[ℝ] G) : stdFrameCoords ι G (c • ℓ) = c • stdFrameCoords ι G ℓ := by
  ext i
  simp

variable (ι) in
/-- For a complex normed target, the coordinates on the vectors `e_i` are complex linear for
multiplication by `i` on the maps `StdSpace ι →L[ℝ] G` and on `PiLp 2 fun _ : ι ↦ G`. -/
theorem isComplexLinear_stdFrameCoords (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] :
    IsComplexLinear
      ((Complex.smulIEquiv (StdSpace ι →L[ℝ] G) :
          (StdSpace ι →L[ℝ] G) →L[ℝ] StdSpace ι →L[ℝ] G) :
        (StdSpace ι →L[ℝ] G) →ₗ[ℝ] StdSpace ι →L[ℝ] G)
      ((Complex.smulIEquiv (PiLp 2 fun _ : ι ↦ G) :
          (PiLp 2 fun _ : ι ↦ G) →L[ℝ] PiLp 2 fun _ : ι ↦ G) :
        (PiLp 2 fun _ : ι ↦ G) →ₗ[ℝ] PiLp 2 fun _ : ι ↦ G)
      (stdFrameCoords ι G : (StdSpace ι →L[ℝ] G) →ₗ[ℝ] PiLp 2 fun _ : ι ↦ G) :=
  isComplexLinear_of_apply fun ℓ ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
      Complex.smulIEquiv_apply, stdFrameCoords_smul]

variable (ι F) in
/-- The coordinates on the vectors `e_i` have operator norm at most `√(card ι)`: each coordinate
of `stdFrameCoords ι F ℓ` has norm at most `‖ℓ‖`, since each `e_i` is a unit vector. -/
theorem norm_stdFrameCoords_le : ‖stdFrameCoords ι F‖ ≤ √(Fintype.card ι) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ℓ ↦
    PiLp.norm_le_sqrt_card_mul_of_norm_apply_le fun i ↦ ?_
  rw [stdFrameCoords_apply_apply]
  exact ℓ.unit_le_opNorm _ (by rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one])

/-- The `L²` norm of the vector `stdFrameCoords ι F ℓ = (ℓ e_i)ᵢ` is at most `√(card ι) * ‖ℓ‖`. -/
theorem norm_stdFrameCoords_apply_le (ℓ : StdSpace ι →L[ℝ] F) :
    ‖stdFrameCoords ι F ℓ‖ ≤ √(Fintype.card ι) * ‖ℓ‖ :=
  (stdFrameCoords ι F).le_of_opNorm_le (norm_stdFrameCoords_le ι F) ℓ

end frameCoords

/-- **A lower bound on a complex-linear functional by its values on the `e_i`.** Let `J` be a
real-linear map and `ℓ` a real-linear map to a complex normed space `F` that is complex linear
for `J` and multiplication by `i`, so `ℓ (J v) = i • ℓ v`. Then
`(1 - ‖J - J₀‖) * ‖ℓ‖` is at most the `L²` norm of the vector `stdFrameCoords ι F ℓ = (ℓ e_i)ᵢ`,
for `e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem mul_norm_le_norm_stdFrameCoords {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    {ℓ : StdSpace ι →L[ℝ] F}
    (hℓ : IsComplexLinear (J : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule F).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] F)) :
    (1 - ‖J - stdComplexStructureCLM ι‖) * ‖ℓ‖ ≤ ‖stdFrameCoords ι F ℓ‖ := by
  have hℓJ (v : StdSpace ι) : ℓ (J v) = Complex.I • ℓ v := by
    simpa [AlmostComplexStructure.ofComplexModule_apply] using hℓ.apply v
  set T := stdComplexStructureCLM ι - J with hT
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
      hT, sub_apply, map_sub, hℓJ, stdComplexStructureCLM_apply, a]
    rw [← Complex.re_smul_add_im_smul (w i) (a i), smul_sub]
    abel
  have himPart (w : EuclideanSpace ℂ ι) : ‖imPart w‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [imPart, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  rw [stdFrameCoords_apply]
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
Then `(1 - ‖J - J₀‖) * ‖L‖` is at most the `L²` norm of the vector
`stdFrameCoords ι F L = (L e_i)ᵢ` plus `(1 + √(card ι)) / 2` times `‖L ∘L J - i • L‖`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem mul_norm_le_norm_stdFrameCoords_add {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJJ : J ∘L J = -1) (L : StdSpace ι →L[ℝ] F) :
    (1 - ‖J - stdComplexStructureCLM ι‖) * ‖L‖ ≤
      ‖stdFrameCoords ι F L‖ + (1 + √(Fintype.card ι)) / 2 * ‖L ∘L J - Complex.I • L‖ := by
  set δ := ‖J - stdComplexStructureCLM ι‖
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
  have hA' : ‖stdFrameCoords ι F A‖ ≤ √(Fintype.card ι) * ‖A‖ :=
    norm_stdFrameCoords_apply_le A
  have hL' : (1 - δ) * ‖L'‖ ≤ ‖stdFrameCoords ι F L'‖ :=
    mul_norm_le_norm_stdFrameCoords
      (isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJJ L)
  have hvec : stdFrameCoords ι F L' = stdFrameCoords ι F L - stdFrameCoords ι F A := by
    rw [← map_sub, ← hLA, add_sub_cancel_right]
  rw [hvec] at hL'
  have hsub := norm_sub_le (stdFrameCoords ι F L) (stdFrameCoords ι F A)
  have hnorm : ‖L‖ ≤ ‖L'‖ + ‖A‖ := hLA ▸ norm_add_le L' A
  rcases le_or_gt δ 1 with hδ | hδ
  · have hδ0 : 0 ≤ δ := norm_nonneg _
    have := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.2 hδ)
    have := mul_nonneg hδ0 (norm_nonneg A)
    calc (1 - δ) * ‖L‖
        ≤ ‖stdFrameCoords ι F L‖ + √(Fintype.card ι) * ‖A‖ + ‖A‖ := by linarith
      _ = _ := by rw [hA]; ring
  · have : (1 - δ) * ‖L‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    have : 0 ≤ (1 + √(Fintype.card ι : ℝ)) / 2 * ‖L ∘L J - Complex.I • L‖ := by positivity
    linarith [norm_nonneg (stdFrameCoords ι F L)]

/-- **The vectors `e_i` span for a structure near `J₀`.** Let `J` be a real-linear map with
`‖J - J₀‖ < 1`, and `ℓ` a real-linear map to a complex normed space that is complex linear for
`J` and multiplication by `i`, so `ℓ (J v) = i • ℓ v`. If `ℓ` vanishes on every
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`, then `ℓ = 0`. -/
theorem eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJ : ‖J - stdComplexStructureCLM ι‖ < 1)
    {ℓ : StdSpace ι →L[ℝ] F}
    (hℓ : IsComplexLinear (J : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule F).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] F))
    (h : ∀ i, ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) = 0) :
    ℓ = 0 := by
  have hb := mul_norm_le_norm_stdFrameCoords hℓ
  simp only [stdFrameCoords_apply, h, ← Pi.zero_def, WithLp.toLp_zero, norm_zero] at hb
  rw [← norm_le_zero_iff]
  nlinarith [norm_nonneg ℓ]

/-- **The complex-linear part of a map vanishes exactly when it does on the `e_i`.** Let `J` be
a real-linear map with `J ∘L J = -1` and `‖J - J₀‖ < 1`, and `L` a real-linear map to a complex
normed space `F`. The complex-linear part `ℓ` of `L` for `J` and multiplication by `i` is zero
if and only if the vector `stdFrameCoords ι F ℓ = (ℓ e_i)ᵢ` is zero, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {J : StdSpace ι →L[ℝ] StdSpace ι}
    (hJJ : J ∘L J = -1)
    (hJ : ‖J - stdComplexStructureCLM ι‖ < 1)
    (L : StdSpace ι →L[ℝ] F) :
    stdFrameCoords ι F
        (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv F : F →L[ℝ] F) L) = 0 ↔
      complexLinearPartContinuousLinearMap J (Complex.smulIEquiv F : F →L[ℝ] F) L = 0 := by
  refine ⟨fun h ↦ eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero hJ
    (isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJJ L)
    fun i ↦ by simpa using congrArg (· i) h, fun h ↦ ?_⟩
  rw [h, map_zero]

/-- **The norm of a complex-linear functional on `StdSpace ι`.** If `ℓ : StdSpace ι →L[ℝ] ℂ` is
complex linear for `J₀` and multiplication by `i`, so `ℓ (J₀ v) = i * ℓ v`, then the Euclidean
norm of its coordinates `stdFrameCoords ι ℂ ℓ = (ℓ e_i)ᵢ` on the vectors
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` is its operator norm. -/
theorem norm_stdFrameCoords_of_isComplexLinear {ℓ : StdSpace ι →L[ℝ] ℂ}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ)) :
    ‖stdFrameCoords ι ℂ ℓ‖ = ‖ℓ‖ := by
  set a : ι → ℂ := fun i ↦ ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))
  set b : EuclideanSpace ℂ ι := WithLp.toLp 2 (star a)
  have hcomp : ℓ.comp ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv :
      EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) = (innerSL ℂ b).restrictScalars ℝ := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← ContinuousLinearMap.coe_coe ℓ,
      apply_eq_sum_complexToRealEuclidean_symm_smul_of_isComplexLinear hℓ]
    simp [a, b, PiLp.inner_apply]
  rw [← ℓ.opNorm_comp_linearIsometryEquiv (complexToRealEuclideanIsometry ι), hcomp,
    ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm, PiLp.norm_toLp_star,
    stdFrameCoords_apply]

end SymplecticGeometry

end
