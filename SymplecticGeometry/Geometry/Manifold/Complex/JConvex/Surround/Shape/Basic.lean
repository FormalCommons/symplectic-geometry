/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

import SymplecticGeometry.Algebra.Order.Ring.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import SymplecticGeometry.Analysis.Complex.LeviForm.Prod
import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# The model of the J-convex surrounding

This file sets up the model in which Cieliebak and Eliashberg compute the shapes of `i`-convex
hypersurfaces near an attached disc. The ambient space is
`V = EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)`, a complex manifold modelled on
itself, with points written `p = (x + i y, w)`.

The handles around the model disc are in
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle`, and the model handle
function and the model level in
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel`.

## The model disc

The disc is the inclusion `ι₀ : ℝᵏ → V`, `x ↦ (x, 0)`, of the real points of the first factor,
that is the locus `y = 0`, `w = 0`.

* `SymplecticGeometry.modelDisc k m`: the inclusion `ι₀`, as a real continuous linear map
  (`SymplecticGeometry.modelDisc_apply`), which preserves norms
  (`SymplecticGeometry.norm_modelDisc`);
* `SymplecticGeometry.modelDiscProj k m`: the projection `π₀ : V → ℝᵏ`, `(x + i y, w) ↦ x`, a
  real continuous linear left inverse of `ι₀` (`SymplecticGeometry.leftInverse_modelDiscProj`),
  built from Tau Ceti's real part `EuclideanSpace.reCLM`. Its kernel, the vectors whose
  first component has purely imaginary coordinates (`SymplecticGeometry.mem_ker_modelDiscProj`),
  is a complement of the image of `ι₀`, by Tau Ceti's `LinearMap.bijective_comp_iff`
  (`SymplecticGeometry.isCompl_range_modelDisc_ker_modelDiscProj`);
* `SymplecticGeometry.modelImProj k m`: the projection `(x + i y, w) ↦ y`, built from Tau Ceti's
  imaginary part `EuclideanSpace.imCLM`. Neither projection increases the norm of the first
  factor (`SymplecticGeometry.norm_modelDiscProj_le`, `SymplecticGeometry.norm_modelImProj_le`),
  by Tau Ceti's `EuclideanSpace.norm_reCLM_le` and `EuclideanSpace.norm_imCLM_le`. The kernel of
  `π₀` is `iℝᵏ × 0 ⊔ 0 × ℂᵐ`
  (`SymplecticGeometry.ker_modelDiscProj_eq_map_range_modelDisc_sup_ker_fst`), and
  `ℝᵏ × 0 ⊔ iℝᵏ × 0` is a complement of `0 × ℂᵐ`
  (`SymplecticGeometry.isCompl_range_modelDisc_sup_map_range_modelDisc_ker_fst`);
* `SymplecticGeometry.isSmoothEmbedding_modelDisc`: `ι₀` is a smooth embedding, by Tau Ceti's
  `ContinuousLinearMap.isSmoothEmbedding_of_injective`;
* `SymplecticGeometry.mfderiv_modelDisc`: its differential at every point is `ι₀` itself;
* `SymplecticGeometry.isTotallyReal_range_modelDisc`: its image `ℝᵏ × 0` is totally real for
  multiplication by `i` (Tau Ceti's `TauCeti.IsTotallyReal`), as the product of Tau Ceti's
  totally real `TauCeti.realSubspace` with the zero subspace (`TauCeti.IsTotallyReal.prod`);
* `SymplecticGeometry.isTotallyReal_range_mfderiv_modelDisc`: hence its tangent images are
  totally real for the complex structure of `V`.

When `m ≠ 0` the image has less than half the real dimension of `V`, so `ι₀` is not
a totally real embedding in Tau Ceti's stronger sense `TauCeti.IsTotallyRealEmbedding`, and the
weak form above is the one the surrounding uses.

## Shape functions

On `V`, the *shape coordinates* are `s = |x|²` and `t = |y|² + |w|²`. Functions of `(s, t)` are
the model functions with which the `J`-convex surrounding of a totally real disc is built: the
model disc is the locus `t = 0`. This part computes their Levi forms and gives a criterion for
the strict plurisubharmonicity of `f(s) + g(t)`.

* `SymplecticGeometry.shape p`: the pair `(s p, t p)`, with `s + t = ‖p.1‖² + ‖p.2‖²`
  (`SymplecticGeometry.shape_fst_add_shape_snd`);
* `SymplecticGeometry.isProperMap_shape`: the shape map is proper, by the same identity; its fibre
  over `(r, 0)` is the sphere `ι₀ (sphere 0 √r)`
  (`SymplecticGeometry.preimage_shape_singleton_mk_zero`);
* `SymplecticGeometry.leviForm_shape_fst_apply`, `SymplecticGeometry.leviForm_shape_snd_apply`:
  the Levi forms of `s` and `t` are `⟪v₁, w₁⟫ / 2` and `⟪v₁, w₁⟫ / 2 + ⟪v₂, w₂⟫`. So the Levi form
  of `t` is positive definite (`SymplecticGeometry.re_leviForm_shape_snd_apply_self`), so `t` is
  strictly plurisubharmonic (`SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape_snd`), and
  its differential vanishes only where
  `t = 0` (`SymplecticGeometry.fderiv_shape_snd_ne_zero`).
* `SymplecticGeometry.re_leviForm_comp_shape_apply_self`: for `h` of class `C²`, the Levi form of
  `h ∘ shape` on `v` in terms of the partial derivatives of `h` and of
  `σ = ∑ⱼ xⱼ v₁ⱼ` and `τ = ⟪w, v₂⟫ - i ∑ⱼ yⱼ v₁ⱼ`, which are the Wirtinger derivatives
  `∂s v` and `∂t v`.
* `SymplecticGeometry.fderiv_comp_shape_ne_zero`: where `t > 0` and `∂ₜh ≠ 0`, the differential
  of `h ∘ shape` does not vanish; `SymplecticGeometry.fderiv_comp_shape_ne_zero_of_fst` is the
  same where `s > 0` and `∂ₛh ≠ 0`.
* Bounds on derivatives, for the norm of `ℂᵏ × ℂᵐ` that is the maximum of the norms of the
  factors. Since `s = ‖π₀ p‖²` and `t = ‖y‖² + ‖w‖²`, Tau Ceti's
  `TauCeti.fderiv_norm_sq_sub_comp` and `TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply` give
  their first derivatives `2 ⟪π₀ p, π₀ v⟫` and `2 (⟪y, Im v₁⟫ + ⟪w, v₂⟫)`
  (`SymplecticGeometry.fderiv_shape_fst_apply_eq_inner`,
  `SymplecticGeometry.fderiv_shape_snd_apply_eq_inner`) and their second derivatives, the
  constant forms `SymplecticGeometry.fderiv_fderiv_shape_fst_apply` and
  `SymplecticGeometry.fderiv_fderiv_shape_snd_apply`;
  `SymplecticGeometry.fderiv_fderiv_shape_apply` splits that of `shape` into them. The norms
  are `‖ds‖ ≤ 2 √s`, `‖dt‖ ≤ 2 √(2 t)`, `‖d²s‖ ≤ 2` and `‖d²t‖ ≤ 4`
  (`SymplecticGeometry.norm_fderiv_shape_fst_le`,
  `SymplecticGeometry.norm_fderiv_shape_snd_le`,
  `SymplecticGeometry.norm_fderiv_fderiv_shape_fst_le`,
  `SymplecticGeometry.norm_fderiv_fderiv_shape_snd_le`). For `h ∘ shape` they give
  `SymplecticGeometry.norm_fderiv_comp_shape_le`, `‖d(h ∘ shape)‖ ≤ 3 (√s |∂ₛh| + √t |∂ₜh|)`,
  its converse up to a constant `SymplecticGeometry.two_mul_max_le_norm_fderiv_comp_shape`, and
  `SymplecticGeometry.norm_fderiv_fderiv_comp_shape_le`, a bound on `‖d²(h ∘ shape)‖` by the first
  and second partial derivatives of `h`. The upper bounds are the cases `φ = shape` of
  `SymplecticGeometry.norm_fderiv_comp_le_of_norm_fderiv_fst_snd_le` and
  `SymplecticGeometry.norm_fderiv_fderiv_comp_le_of_norm_fderiv_fst_snd_le`.
* `SymplecticGeometry.re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero`: on a complex
  tangency `v` of a level of `h ∘ shape` at which `∂ₜh ≠ 0`, `τ = c σ` for the real `c` with
  `∂ₛh + c ∂ₜh = 0`, so that the real part of the Levi form is a multiple of `|σ|²` plus terms
  in `|v₁|²` and `|v₂|²`, and `|σ|²` has the Cauchy–Schwarz bounds `|σ|² ≤ s |v₁|²` and
  `(t + c² s) |σ|² ≤ s t |v|²`.
* `SymplecticGeometry.fderiv_fderiv_comp_shape_apply_of_fderiv_eq_zero`: with `∂ₜh ≠ 0` and
  `∂ₛh + c ∂ₜh = 0`, on the kernel of `d(h ∘ shape)` the second derivative of `h ∘ shape` is
  `∂ₜh (d²t - c d²s) + (∂ₛₛh + 2 c ∂ₛₜh + c² ∂ₜₜh) ds ⊗ ds`, by
  `SymplecticGeometry.fderiv_fderiv_comp_apply_fst_snd`, since `dt = c ds` there; and
  `SymplecticGeometry.abs_fderiv_fderiv_comp_shape_apply_le_of_fderiv_eq_zero`, the bound it gives
  through the norms of `ds`, `d²s` and `d²t` above.
* `SymplecticGeometry.isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul`: if `dφ = c dG` with
  `c > 0` at a zero of `G` where `d(G ∘ shape) ≠ 0`, and `φ` is constant near there on the zeros
  of `G`, then the positivity of the Levi form on the complex tangencies of the level passes from
  `G ∘ shape` to `φ ∘ shape`, by
  `SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_shape`: with `u⁻ = min u 0`, if
  `f' + g' + 2 f''⁻ s + 2 g''⁻ t > 0` and, when `m ≠ 0`, `g' + 2 g''⁻ t > 0`, then
  `f(s) + g(t)` is strictly plurisubharmonic. The flat form is
  `SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape`. Its case `t - f(s)`, strictly
  plurisubharmonic where `f' + 2 max(f'', 0) s < 1`, is
  `SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape_snd_sub`, and its case `g(t) - s`,
  strictly plurisubharmonic where `g' + 2 min(g'', 0) t > 1`, is
  `SymplecticGeometry.isStrictlyPlurisubharmonicAt_sub_shape_fst`.

The Levi form of `h ∘ shape` comes from `TauCeti.re_leviForm_comp_prodMk_apply_self` and the Levi
forms of `s` and `t`, which Tau Ceti's `TauCeti.leviForm_re_sq_comp_apply` and
`TauCeti.leviForm_norm_sq_comp_apply` give. The criterion follows from it by the Cauchy–Schwarz
bounds `|σ|² ≤ s |v₁|²` and `|τ|² ≤ t (|v₁|² + |v₂|²)`; the second is a case of
`SymplecticGeometry.norm_ofReal_mul_add_ofReal_mul_sq_le`, the bound
`|c₁ σ + c₂ τ|² ≤ (c₁² s + c₂² t) |v|²` for real `c₁`, `c₂`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 4 (shapes of `i`-convex hypersurfaces).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace SymplecticGeometry

open TauCeti

variable (k m : ℕ)

/-- The model disc `ι₀ : ℝᵏ → ℂᵏ × ℂᵐ`, `x ↦ (x, 0)`: the inclusion of the real points of the
first factor, as a real continuous linear map. -/
def modelDisc :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
  ContinuousLinearMap.inl ℝ _ _ ∘L EuclideanSpace.ofRealCLM

variable {k m}

/-- The model disc is the real inclusion `ofRealCLM` followed by the inclusion of the first
factor. -/
theorem modelDisc_def :
    modelDisc k m = ContinuousLinearMap.inl ℝ _ _ ∘L EuclideanSpace.ofRealCLM :=
  (rfl)

/-- The model disc sends `x` to the point with coordinates `(x j : ℂ)` in the first factor and
`0` in the second. -/
theorem modelDisc_apply (x : EuclideanSpace ℝ (Fin k)) :
    modelDisc k m x = (WithLp.toLp 2 fun j ↦ (x j : ℂ), 0) := by
  ext j <;> simp [modelDisc_def]

/-- The `j`-th coordinate of the first component of `ι₀ x` is `x j`. -/
@[simp]
theorem modelDisc_apply_fst_apply (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    (modelDisc k m x).1 j = x j := by
  simp [modelDisc_apply]

/-- The second component of `ι₀ x` is `0`. -/
@[simp]
theorem modelDisc_apply_snd (x : EuclideanSpace ℝ (Fin k)) : (modelDisc k m x).2 = 0 := by
  simp [modelDisc_apply]

/-- The model disc `ι₀` preserves norms: `‖ι₀ x‖ = ‖x‖`. -/
@[simp]
theorem norm_modelDisc (x : EuclideanSpace ℝ (Fin k)) : ‖modelDisc k m x‖ = ‖x‖ := by
  simp [modelDisc_def]

/-- In the real coordinates `(x, y)` of `ℂᵏ`, the first component of `ι₀ x` is `(x, 0)`. -/
@[simp]
theorem complexEuclideanEquivRealProd_modelDisc_fst (x : EuclideanSpace ℝ (Fin k)) :
    complexEuclideanEquivRealProd (Fin k) (modelDisc k m x).1 = (x, 0) := by
  simp [modelDisc_def, EuclideanSpace.ofRealCLM_eq_complexEuclideanEquivRealProd_symm]

variable (k m) in
/-- The projection `π₀ : ℂᵏ × ℂᵐ → ℝᵏ`, `(z, w) ↦ Re z`, onto the core: the real part of the first
factor, as a real continuous linear map. It is a left inverse of the model disc
(`SymplecticGeometry.leftInverse_modelDiscProj`). -/
def modelDiscProj :
    EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.reCLM ∘L ContinuousLinearMap.fst ℝ _ _

/-- The projection `π₀` is the first projection followed by the real part `reCLM`. -/
theorem modelDiscProj_def :
    modelDiscProj k m = EuclideanSpace.reCLM ∘L ContinuousLinearMap.fst ℝ _ _ :=
  (rfl)

/-- The projection `π₀` sends `(z, w)` to the real parts of the coordinates of `z`. -/
@[simp]
theorem modelDiscProj_apply (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelDiscProj k m p = WithLp.toLp 2 fun j ↦ (p.1 j).re := by
  ext j
  simp [modelDiscProj_def]

/-- The projection `π₀` sends `(z, w)` to the first component of `z` in the real coordinates
`(x, y)` of `ℂᵏ`. -/
theorem modelDiscProj_apply_eq_complexEuclideanEquivRealProd
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelDiscProj k m p = (complexEuclideanEquivRealProd (Fin k) p.1).1 := by
  simp [modelDiscProj_def, complexEuclideanEquivRealProd_apply]

variable (k m) in
/-- The projection `(z, w) ↦ Im z` of `ℂᵏ × ℂᵐ` onto `ℝᵏ`, as a real continuous linear map: the
imaginary part of the first factor, as `SymplecticGeometry.modelDiscProj` is its real part. -/
def modelImProj :
    EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.imCLM ∘L ContinuousLinearMap.fst ℝ _ _

/-- The projection `(z, w) ↦ Im z` is the first projection followed by the imaginary part
`imCLM`. -/
theorem modelImProj_def :
    modelImProj k m = EuclideanSpace.imCLM ∘L ContinuousLinearMap.fst ℝ _ _ :=
  (rfl)

/-- The projection `(z, w) ↦ Im z` sends `p` to the imaginary parts of the coordinates of `p.1`. -/
@[simp]
theorem modelImProj_apply (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelImProj k m p = WithLp.toLp 2 fun j ↦ (p.1 j).im := by
  ext j
  simp [modelImProj_def]

/-- The projection `(z, w) ↦ Im z` sends `(z, w)` to the second component of `z` in the real
coordinates `(x, y)` of `ℂᵏ`. -/
theorem modelImProj_apply_eq_complexEuclideanEquivRealProd
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelImProj k m p = (complexEuclideanEquivRealProd (Fin k) p.1).2 := by
  simp [modelImProj_def, complexEuclideanEquivRealProd_apply]

/-- The projection `π₀` does not increase norms: `‖π₀ v‖ ≤ ‖v₁‖`. -/
theorem norm_modelDiscProj_le (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖modelDiscProj k m v‖ ≤ ‖v.1‖ := by
  simpa [modelDiscProj_def] using EuclideanSpace.norm_reCLM_le v.1

/-- The projection `(z, w) ↦ Im z` does not increase the norm of `z`. -/
theorem norm_modelImProj_le (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖modelImProj k m v‖ ≤ ‖v.1‖ := by
  simpa [modelImProj_def] using EuclideanSpace.norm_imCLM_le v.1

/-- The first component of `p - ι₀ (π₀ p)` has the norm of `Im p₁`. -/
theorem norm_fst_sub_modelDisc_modelDiscProj
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖(p - modelDisc k m (modelDiscProj k m p)).1‖ = ‖modelImProj k m p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.norm_def, Complex.normSq_apply, ← sq, Real.sq_sqrt (sq_nonneg _)]

/-- The projection `π₀` is a left inverse of the model disc: `π₀ (ι₀ x) = x`. -/
theorem leftInverse_modelDiscProj : Function.LeftInverse (modelDiscProj k m) (modelDisc k m) :=
  fun x ↦ by ext j; simp

/-- The projection `π₀` composed with the model disc `ι₀` is the identity of `ℝᵏ`. -/
@[simp]
theorem modelDiscProj_comp_modelDisc :
    (modelDiscProj k m).comp (modelDisc k m) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext leftInverse_modelDiscProj

/-- The model disc is injective, since `π₀` is a left inverse of it. -/
theorem modelDisc_injective : Function.Injective (modelDisc k m) :=
  leftInverse_modelDiscProj.injective

/-- The image of the model disc is the product of the real subspace `ℝᵏ ⊆ ℂᵏ` with `0`. -/
theorem range_modelDisc :
    LinearMap.range (modelDisc k m).toLinearMap = (realSubspace (Fin k)).prod ⊥ := by
  ext ⟨z, w⟩
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
    mem_realSubspace, Submodule.mem_bot]
  constructor
  · rintro ⟨x, hx⟩
    rw [modelDisc_apply, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp
  · rintro ⟨hz, rfl⟩
    refine ⟨modelDiscProj k m (z, 0), ?_⟩
    rw [modelDisc_apply]
    ext j
    · apply Complex.ext <;> simp [hz j]
    · simp

/-- A vector lies in the kernel of `π₀` exactly when the coordinates of its first component are
purely imaginary. -/
theorem mem_ker_modelDiscProj {v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    v ∈ LinearMap.ker (modelDiscProj k m).toLinearMap ↔ ∀ j, (v.1 j).re = 0 := by
  simp [funext_iff]

/-- Every vector `v = (x + i y, w)` of `ℂᵏ × ℂᵐ` is `ι₀ x + i • ι₀ y + (0, w)`, where
`x = π₀ v` and `y = modelImProj k m v`. -/
theorem modelDisc_modelDiscProj_add_I_smul_modelDisc_modelImProj_add
    (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelDisc k m (modelDiscProj k m v) +
        Complex.I • modelDisc k m (modelImProj k m v) + (0, v.2) = v := by
  ext j
  · apply Complex.ext <;> simp [modelDisc_apply]
  · simp

/-- The kernel of `π₀`, the vectors `(i y, w)`, is a complement of the image `ℝᵏ × 0` of the
model disc. -/
theorem isCompl_range_modelDisc_ker_modelDiscProj :
    IsCompl (LinearMap.range (modelDisc k m).toLinearMap)
      (LinearMap.ker (modelDiscProj k m).toLinearMap) :=
  (LinearMap.bijective_comp_iff.1 (by
    simpa [← ContinuousLinearMap.coe_comp] using Function.bijective_id)).2.1

/-- The kernel of `π₀`, the vectors `(i y, w)`, is the sum of the image `iℝᵏ × 0` of the model
disc under multiplication by `i` and the factor `0 × ℂᵐ`. -/
theorem ker_modelDiscProj_eq_map_range_modelDisc_sup_ker_fst :
    LinearMap.ker (modelDiscProj k m).toLinearMap =
      (LinearMap.range (modelDisc k m).toLinearMap).map
          ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
            Complex.I).restrictScalars ℝ) ⊔
        LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin m))) := by
  refine le_antisymm (fun v hv ↦ ?_) (sup_le ?_ fun v hv ↦ ?_)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    rw [← modelDisc_modelDiscProj_add_I_smul_modelDisc_modelImProj_add v, hv, map_zero, zero_add]
    exact Submodule.add_mem_sup (Submodule.mem_map.2
      ⟨_, LinearMap.mem_range_self _ (modelImProj k m v), by simp⟩) (by simp)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [mem_ker_modelDiscProj]
    intro j
    simp [modelDisc_apply]
  · rw [LinearMap.mem_ker, LinearMap.fst_apply] at hv
    rw [mem_ker_modelDiscProj, hv]
    intro _
    simp

/-- The image `ℝᵏ × 0` of the model disc and its image `iℝᵏ × 0` under multiplication by `i`
together span a complement of the factor `0 × ℂᵐ`. -/
theorem isCompl_range_modelDisc_sup_map_range_modelDisc_ker_fst :
    IsCompl (LinearMap.range (modelDisc k m).toLinearMap ⊔
        (LinearMap.range (modelDisc k m).toLinearMap).map
          ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
            Complex.I).restrictScalars ℝ))
      (LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin m)))) := by
  rw [range_modelDisc, LinearMap.lsmul_restrictScalars_prodMap, LinearMap.prodMap_map_prod,
    Submodule.map_bot, Submodule.prod_sup_prod, isMaximalTotallyReal_realSubspace.sup_eq_top,
    bot_sup_eq, LinearMap.ker_fst]
  convert Submodule.isCompl_fst_snd ℝ (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin m))
    using 2
  ext ⟨x, y⟩
  simp

/-- The model disc is a smooth embedding, of any regularity. -/
theorem isSmoothEmbedding_modelDisc (n : WithTop ℕ∞) :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) n (modelDisc k m) :=
  (modelDisc k m).isSmoothEmbedding_of_injective modelDisc_injective

/-- The differential of the linear map `ι₀` is `ι₀` at every point. -/
theorem mfderiv_modelDisc (x : EuclideanSpace ℝ (Fin k)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x =
      modelDisc k m :=
  (modelDisc k m).mfderiv_eq

/-- The image of the model disc is totally real for multiplication by `i` on `ℂᵏ × ℂᵐ`. -/
theorem isTotallyReal_range_modelDisc :
    IsTotallyReal ((LinearMap.lsmul ℂ
        (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) Complex.I).restrictScalars ℝ)
      (LinearMap.range (modelDisc k m).toLinearMap) := by
  rw [range_modelDisc, LinearMap.lsmul_restrictScalars_prodMap]
  exact isMaximalTotallyReal_realSubspace.isTotallyReal.prod (IsTotallyReal.bot _)

/-- The tangent images of the model disc are totally real for the complex structure of
`ℂᵏ × ℂᵐ`, multiplication by `i`. -/
theorem isTotallyReal_range_mfderiv_modelDisc (x : EuclideanSpace ℝ (Fin k)) :
    IsTotallyReal
      ((SmoothAlmostComplexStructure.ofComplexManifold
        (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
        (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))).toEndomorphism
          (modelDisc k m x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m)
          x).toLinearMap) := by
  rw [mfderiv_modelDisc, SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
  exact isTotallyReal_range_modelDisc

section Shape

open Complex ComplexConjugate
open scoped InnerProductSpace

/-- The **shape coordinates** on `ℂᵏ × ℂᵐ`: at `p = (x + i y, w)`, the pair `(s, t)` with
`s = |x|²` and `t = |y|² + |w|²`. -/
def shape (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) : ℝ × ℝ :=
  (∑ j, (p.1 j).re ^ 2, ∑ j, (p.1 j).im ^ 2 + ‖p.2‖ ^ 2)

theorem shape_def (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    shape p = (∑ j, (p.1 j).re ^ 2, ∑ j, (p.1 j).im ^ 2 + ‖p.2‖ ^ 2) :=
  (rfl)

@[simp]
theorem shape_fst (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).1 = ∑ j, (p.1 j).re ^ 2 := by
  rw [shape_def]

@[simp]
theorem shape_snd (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).2 = ∑ j, (p.1 j).im ^ 2 + ‖p.2‖ ^ 2 := by
  rw [shape_def]

/-- The shape coordinates vanish at the origin: `shape 0 = (0, 0)`. -/
@[simp]
theorem shape_zero : shape (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) = 0 := by
  ext <;> simp

theorem shape_fst_nonneg (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    0 ≤ (shape p).1 := by
  rw [shape_fst]
  positivity

theorem shape_snd_nonneg (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    0 ≤ (shape p).2 := by
  rw [shape_snd]
  positivity

/-- On the core the shape coordinates are `s = |x|²` and `t = 0`:
`shape (ι₀ x) = (‖x‖², 0)`. -/
@[simp]
theorem shape_modelDisc (x : EuclideanSpace ℝ (Fin k)) :
    shape (modelDisc k m x) = (‖x‖ ^ 2, 0) := by
  ext <;> simp [EuclideanSpace.real_norm_sq_eq]

/-- The two shape coordinates add up to the sum of the squared norms of the two factors:
`s + t = ‖z‖² + ‖w‖²` at `p = (z, w)`. -/
theorem shape_fst_add_shape_snd (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).1 + (shape p).2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [shape_fst, shape_snd, EuclideanSpace.norm_sq_eq p.1, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- For the norm of `ℂᵏ × ℂᵐ` that is the maximum of the norms of the factors, `‖p‖²` is at
most `s + t`. -/
theorem sq_norm_le_shape_fst_add_shape_snd
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖p‖ ^ 2 ≤ (shape p).1 + (shape p).2 := by
  rw [shape_fst_add_shape_snd, Prod.norm_def]
  rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg ‖p.1‖,
    sq_nonneg ‖p.2‖]

/-- For the norm of `ℂᵏ × ℂᵐ` that is the maximum of the norms of the factors, the shape
coordinate `t` is at most `2 ‖p‖²`. -/
theorem shape_snd_le_two_mul_sq_norm
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).2 ≤ 2 * ‖p‖ ^ 2 := by
  have h := shape_fst_add_shape_snd p
  have h1 := norm_fst_le p
  have h2 := norm_snd_le p
  nlinarith [shape_fst_nonneg p, norm_nonneg p.1, norm_nonneg p.2]

/-- The complex-linear functional `(z, w) ↦ c * z j` on `ℂᵏ × ℂᵐ`. -/
private def coordCLM (c : ℂ) (j : Fin k) :
    EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ :=
  c • (EuclideanSpace.proj j ∘L ContinuousLinearMap.fst ℂ _ _)

private theorem coordCLM_apply (c : ℂ) (j : Fin k)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    coordCLM c j p = c * p.1 j := by
  simp [coordCLM]

private theorem shape_fst_eq :
    (fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦ (shape p).1) =
      ∑ j, fun p ↦ (coordCLM 1 j p).re ^ 2 := by
  funext p
  simp [coordCLM_apply]

private theorem shape_snd_eq :
    (fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦ (shape p).2) =
      (∑ j, fun p ↦ (coordCLM (-I) j p).re ^ 2) +
        fun p ↦ ‖ContinuousLinearMap.snd ℂ _ _ p‖ ^ 2 := by
  funext p
  simp [coordCLM_apply]

private theorem contDiff_coordCLM_re_sq {n : WithTop ℕ∞} (c : ℂ) (j : Fin k) :
    ContDiff ℝ n fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (coordCLM c j p).re ^ 2 :=
  ((reCLM.contDiff.comp ((coordCLM c j).restrictScalars ℝ).contDiff).pow 2)

private theorem contDiff_norm_sq_snd {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      ‖ContinuousLinearMap.snd ℂ _ _ p‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp contDiff_snd

private theorem contDiff_sum_coordCLM_re_sq {n : WithTop ℕ∞} (c : ℂ) :
    ContDiff ℝ n (∑ j, fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (coordCLM c j p).re ^ 2) := by
  rw [Finset.sum_fn]
  exact ContDiff.sum fun j _ ↦ contDiff_coordCLM_re_sq c j

/-- The shape coordinates are smooth. -/
@[fun_prop]
theorem contDiff_shape {n : WithTop ℕ∞} :
    ContDiff ℝ n (shape : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ × ℝ) := by
  have h1 : ContDiff ℝ n fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape p).1 := by
    rw [shape_fst_eq]
    exact contDiff_sum_coordCLM_re_sq 1
  have h2 : ContDiff ℝ n fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape p).2 := by
    rw [shape_snd_eq]
    exact (contDiff_sum_coordCLM_re_sq (-I)).add contDiff_norm_sq_snd
  exact h1.prodMk h2

/-- The shape coordinates are continuous. -/
@[fun_prop]
theorem continuous_shape :
    Continuous (shape : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ × ℝ) :=
  (contDiff_shape (n := 0)).continuous

open Filter Set Topology in
/-- Near `p`, the shape coordinates tend to `shape p` within the closed quadrant. -/
theorem tendsto_shape_nhdsWithin (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    Tendsto shape (𝓝 p) (𝓝[Ici 0 ×ˢ Ici 0] shape p) :=
  tendsto_nhdsWithin_iff.2 ⟨continuous_shape.tendsto p,
    .of_forall fun x ↦ ⟨shape_fst_nonneg x, shape_snd_nonneg x⟩⟩

/-- The Levi form of `s = |x|²` on `ℂᵏ × ℂᵐ` is `⟪v₁, w₁⟫ / 2`. -/
theorem leviForm_shape_fst_apply (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    leviForm (fun q ↦ (shape q).1) p v w = ⟪v.1, w.1⟫_ℂ / 2 := by
  rw [shape_fst_eq, leviForm_sum _ fun j _ ↦ (contDiff_coordCLM_re_sq 1 j).contDiffAt]
  simp only [LinearMap.sum_apply, leviForm_re_sq_comp_apply]
  simp [coordCLM_apply, PiLp.inner_apply, Finset.sum_div]

/-- The Levi form of `t = |y|² + |w|²` on `ℂᵏ × ℂᵐ` is `⟪v₁, w₁⟫ / 2 + ⟪v₂, w₂⟫`. -/
theorem leviForm_shape_snd_apply (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    leviForm (fun q ↦ (shape q).2) p v w = ⟪v.1, w.1⟫_ℂ / 2 + ⟪v.2, w.2⟫_ℂ := by
  rw [shape_snd_eq, leviForm_add (contDiff_sum_coordCLM_re_sq (-I)).contDiffAt
    contDiff_norm_sq_snd.contDiffAt,
    leviForm_sum _ fun j _ ↦ (contDiff_coordCLM_re_sq (-I) j).contDiffAt]
  simp only [LinearMap.add_apply, LinearMap.sum_apply,
    leviForm_re_sq_comp_apply, leviForm_norm_sq_comp_apply]
  simp only [coordCLM_apply, PiLp.inner_apply, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, map_mul, map_neg, conj_I]
  linear_combination (-(w.1 j * conj (v.1 j)) / 2) * I_sq

/-- The real part of the Levi form of `t = |y|² + |w|²` on `(v, v)` is `|v₁|² / 2 + |v₂|²`. -/
theorem re_leviForm_shape_snd_apply_self
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (leviForm (fun q ↦ (shape q).2) p v v).re = ‖v.1‖ ^ 2 / 2 + ‖v.2‖ ^ 2 := by
  rw [leviForm_shape_snd_apply, add_re, div_ofNat_re, ← RCLike.re_to_complex,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- `t = |y|² + |w|²` is strictly plurisubharmonic at every point `p`: its Levi form is positive
definite. -/
theorem isStrictlyPlurisubharmonicAt_shape_snd
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsStrictlyPlurisubharmonicAt (fun q ↦ (shape q).2) p := by
  refine isStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_
  rw [re_leviForm_shape_snd_apply_self]
  by_contra hn
  refine hv (Prod.ext (norm_eq_zero.1 ?_) (norm_eq_zero.1 ?_)) <;>
    nlinarith [norm_nonneg v.1, norm_nonneg v.2]

/-- The differential of `s = |x|²` at `p = (x + i y, w)` is `v ↦ 2 ∑ⱼ xⱼ Re v₁ⱼ`. -/
theorem fderiv_shape_fst_apply (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fun q ↦ (shape q).1) p v = 2 * ∑ j, (p.1 j).re * (v.1 j).re := by
  have h (j : Fin k) : HasFDerivAt (fun q ↦ (coordCLM (m := m) 1 j q).re ^ 2)
      ((2 * (coordCLM 1 j p).re) • (reCLM.restrictScalars ℝ ∘L (coordCLM 1 j).restrictScalars ℝ))
      p := by
    simpa using ((reCLM.restrictScalars ℝ ∘L (coordCLM (m := m) 1 j).restrictScalars ℝ)
      |>.hasFDerivAt (x := p)).pow 2
  rw [shape_fst_eq, (HasFDerivAt.sum fun j _ ↦ h j).fderiv]
  simp [coordCLM_apply, Finset.mul_sum, mul_assoc]

/-- The differential of `t = |y|² + |w|²` at `p = (x + i y, w)` is
`v ↦ 2 (∑ⱼ yⱼ Im v₁ⱼ + Re ⟪w, v₂⟫)`. -/
theorem fderiv_shape_snd_apply (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fun q ↦ (shape q).2) p v =
      2 * (∑ j, (p.1 j).im * (v.1 j).im + (⟪p.2, v.2⟫_ℂ).re) := by
  have h (j : Fin k) : HasFDerivAt (fun q ↦ (coordCLM (m := m) (-I) j q).re ^ 2)
      ((2 * (coordCLM (-I) j p).re) •
        (reCLM.restrictScalars ℝ ∘L (coordCLM (-I) j).restrictScalars ℝ)) p := by
    simpa using ((reCLM.restrictScalars ℝ ∘L (coordCLM (m := m) (-I) j).restrictScalars ℝ)
      |>.hasFDerivAt (x := p)).pow 2
  have h₂ : HasFDerivAt (fun q ↦ ‖ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin m)) q‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ p.2 ∘L ContinuousLinearMap.snd ℝ _ _)) p := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq
  rw [shape_snd_eq, ((HasFDerivAt.sum fun j _ ↦ h j).add h₂).fderiv]
  simp [coordCLM_apply, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum, mul_add, mul_assoc]

/-- On `p` itself, the differentials of `s` and `t` at `p` take the values `2 s` and `2 t`. -/
theorem fderiv_shape_apply_self (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (fderiv ℝ (fun q ↦ (shape q).1) p p, fderiv ℝ (fun q ↦ (shape q).2) p p) =
      (2 * (shape p).1, 2 * (shape p).2) := by
  rw [fderiv_shape_fst_apply, fderiv_shape_snd_apply, shape_fst, shape_snd,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simp only [← sq]

/-- The differential of `t = |y|² + |w|²` at `p` is nonzero where `t p ≠ 0`: it takes the value
`2 t p` on `p`. -/
theorem fderiv_shape_snd_ne_zero {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : (shape p).2 ≠ 0) : fderiv ℝ (fun q ↦ (shape q).2) p ≠ 0 := by
  intro h0
  have h := (Prod.mk.inj (fderiv_shape_apply_self p)).2
  rw [h0, zero_apply] at h
  exact hp (by linarith)

/-- The differential of `shape` at `p` is the pair of the differentials of `s` and of `t`. -/
theorem fderiv_shape_apply (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ shape p v =
      (fderiv ℝ (fun q ↦ (shape q).1) p v, fderiv ℝ (fun q ↦ (shape q).2) p v) := by
  have hd : DifferentiableAt ℝ shape p := (contDiff_shape (n := 1)).differentiable one_ne_zero p
  rw [fderiv.fst hd, fderiv.snd hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The chain rule for a function of the shape coordinates: for `H : ℝ × ℝ → ℝ` differentiable
at `shape p`, the differential of `H ∘ shape` at `p` is `v ↦ dH (ds_p v, dt_p v)`. -/
theorem fderiv_comp_shape_apply {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : DifferentiableAt ℝ H (shape p))
    (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (H ∘ shape) p v =
      fderiv ℝ H (shape p) (fderiv ℝ (fun q ↦ (shape q).1) p v,
        fderiv ℝ (fun q ↦ (shape q).2) p v) := by
  rw [fderiv_comp p hH ((contDiff_shape (n := 1)).differentiable one_ne_zero p),
    ContinuousLinearMap.comp_apply, fderiv_shape_apply]

/-- On the real part `ι₀ (π₀ p)` of `p`, the differentials of `s` and `t` at `p` take the values
`2 s` and `0`. -/
theorem fderiv_shape_apply_modelDisc_modelDiscProj
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (fderiv ℝ (fun q ↦ (shape q).1) p (modelDisc k m (modelDiscProj k m p)),
      fderiv ℝ (fun q ↦ (shape q).2) p (modelDisc k m (modelDiscProj k m p))) =
      (2 * (shape p).1, 0) := by
  rw [fderiv_shape_fst_apply, fderiv_shape_snd_apply, shape_fst]
  simp [modelDisc_apply_fst_apply, modelDisc_apply_snd, modelDiscProj_apply, ← sq]

/-- Off the real part, on `p - ι₀ (π₀ p)`, the differentials of `s` and `t` at `p` take the
values `0` and `2 t`. -/
theorem fderiv_shape_apply_sub_modelDisc_modelDiscProj
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (fderiv ℝ (fun q ↦ (shape q).1) p (p - modelDisc k m (modelDiscProj k m p)),
      fderiv ℝ (fun q ↦ (shape q).2) p (p - modelDisc k m (modelDiscProj k m p))) =
      (0, 2 * (shape p).2) := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (fderiv_shape_apply_modelDisc_modelDiscProj p)
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj (fderiv_shape_apply_self p)
  rw [map_sub, map_sub, h₁, h₂, h₃, h₄, sub_self, sub_zero]

/-- Over a point with `t > 0`, the differential of `H ∘ shape` does not vanish where `∂H/∂t` does
not: on `p` and on its real part `ι₀ (π₀ p)` the derivative `ds` takes the same value and `dt`
the values `2 t` and `0`. -/
theorem fderiv_comp_shape_ne_zero {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : DifferentiableAt ℝ H (shape p)) (ht : 0 < (shape p).2)
    (hHt : fderiv ℝ H (shape p) (0, 1) ≠ 0) : fderiv ℝ (H ∘ shape) p ≠ 0 := by
  intro h0
  have h1 := fderiv_comp_shape_apply hH p
  have h2 := fderiv_comp_shape_apply hH (modelDisc k m (modelDiscProj k m p))
  rw [h0, zero_apply, fderiv_shape_apply_modelDisc_modelDiscProj,
    ContinuousLinearMap.apply_mk_eq_smul_add_smul, zero_smul, add_zero, smul_eq_mul] at h2
  rw [h0, zero_apply, fderiv_shape_apply_self, ContinuousLinearMap.apply_mk_eq_smul_add_smul,
    smul_eq_mul, smul_eq_mul] at h1
  exact hHt (by nlinarith)

/-- Over a point with `s > 0`, the differential of `H ∘ shape` does not vanish where `∂H/∂s` does
not: on the real part `ι₀ (π₀ p)` of `p` the derivative `ds` takes the value `2 s` and `dt` the
value `0`. -/
theorem fderiv_comp_shape_ne_zero_of_fst {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : DifferentiableAt ℝ H (shape p)) (hs : 0 < (shape p).1)
    (hHs : fderiv ℝ H (shape p) (1, 0) ≠ 0) : fderiv ℝ (H ∘ shape) p ≠ 0 := by
  intro h0
  have h := fderiv_comp_shape_apply hH (modelDisc k m (modelDiscProj k m p))
  rw [h0, zero_apply, fderiv_shape_apply_modelDisc_modelDiscProj,
    ContinuousLinearMap.apply_mk_eq_smul_add_smul, zero_smul, add_zero, smul_eq_mul] at h
  exact hHs (by nlinarith)

/-- The square of the norm of `π₀ p` is the shape coordinate `s`. -/
theorem norm_modelDiscProj_sq (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖modelDiscProj k m p‖ ^ 2 = (shape p).1 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The shape coordinate `s` is at most `‖p‖²`. -/
theorem shape_fst_le_sq_norm (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).1 ≤ ‖p‖ ^ 2 := by
  rw [← norm_modelDiscProj_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_modelDiscProj_le p).trans (norm_fst_le p)) 2

/-- The squares of the norms of `Im p₁` and of `p₂` add up to `t`. -/
theorem norm_modelImProj_sq_add_norm_snd_sq
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖modelImProj k m p‖ ^ 2 + ‖p.2‖ ^ 2 = (shape p).2 := by
  simp [EuclideanSpace.real_norm_sq_eq, modelImProj_apply]

/-- The square of the norm of `p - ι₀ (π₀ p)` is at most the shape coordinate `t`. -/
theorem norm_sub_modelDisc_modelDiscProj_sq_le
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖p - modelDisc k m (modelDiscProj k m p)‖ ^ 2 ≤ (shape p).2 := by
  rw [← norm_modelImProj_sq_add_norm_snd_sq, ← norm_fst_sub_modelDisc_modelDiscProj,
    Prod.norm_def]
  simp only [Prod.snd_sub, modelDisc_apply_snd, sub_zero]
  rcases le_total ‖(p - modelDisc k m (modelDiscProj k m p)).1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [norm_nonneg (p - modelDisc k m (modelDiscProj k m p)).1]
  · rw [max_eq_left h]; nlinarith [norm_nonneg p.2]

/-- The shape coordinate `t` is at most twice the square of the norm of `p - ι₀ (π₀ p)`. -/
theorem shape_snd_le_two_mul_norm_sub_modelDisc_modelDiscProj_sq
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape p).2 ≤ 2 * ‖p - modelDisc k m (modelDiscProj k m p)‖ ^ 2 := by
  rw [← norm_modelImProj_sq_add_norm_snd_sq, ← norm_fst_sub_modelDisc_modelDiscProj]
  have h₁ := norm_fst_le (p - modelDisc k m (modelDiscProj k m p))
  have h₂ := norm_snd_le (p - modelDisc k m (modelDiscProj k m p))
  simp only [Prod.snd_sub, modelDisc_apply_snd, sub_zero] at h₂
  nlinarith [norm_nonneg (p - modelDisc k m (modelDiscProj k m p)).1, norm_nonneg p.2]

open Metric in
/-- **The shape map is proper**: the preimage of a compact set is closed, and bounded since
`s + t = ‖z‖² + ‖w‖²` at `p = (z, w)`. -/
theorem isProperMap_shape : IsProperMap (shape (k := k) (m := m)) := by
  have hs : Continuous (shape (k := k) (m := m)) := (contDiff_shape (n := 0)).continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hs, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall 0 √(2 * R)).of_isClosed_subset (hK.isClosed.preimage hs)
    fun p hp ↦ ?_
  have h := hR hp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
    Real.norm_eq_abs] at h
  have hsum := shape_fst_add_shape_snd p
  have h₁ := (abs_le.1 h.1).2
  have h₂ := (abs_le.1 h.2).2
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p.2‖]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p.1‖])⟩

open Metric Set in
/-- **The fibre of the shape coordinates over `(r, 0)`**, for `0 ≤ r`, is the image under the
core `ι₀` of the sphere of radius `√r`: `t = 0` means `p = ι₀ (π₀ p)`, and then `s = ‖π₀ p‖²`. -/
theorem preimage_shape_singleton_mk_zero {r : ℝ} (hr : 0 ≤ r) :
    shape ⁻¹' {(r, 0)} = modelDisc k m '' sphere 0 √r := by
  ext q
  simp only [mem_preimage, mem_singleton_iff, mem_image, mem_sphere_zero_iff_norm]
  constructor
  · intro hq
    refine ⟨modelDiscProj k m q, ?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), norm_modelDiscProj_sq, hq]
    · have h := norm_sub_modelDisc_modelDiscProj_sq_le q
      rw [hq] at h
      have : ‖q - modelDisc k m (modelDiscProj k m q)‖ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
      exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  · rintro ⟨x, hx, rfl⟩
    rw [shape_modelDisc, hx, Real.sq_sqrt hr]

/-- The differential of `s = |x|²` at `p` is `v ↦ 2 ⟪π₀ p, π₀ v⟫`. -/
theorem fderiv_shape_fst_apply_eq_inner
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fun q ↦ (shape q).1) p v = 2 * ⟪modelDiscProj k m p, modelDiscProj k m v⟫_ℝ := by
  have h := fderiv_norm_sq_sub_comp (a := (0 : EuclideanSpace ℝ (Fin k)))
    ((modelDiscProj k m).differentiableAt (x := p))
  simp only [sub_zero, norm_modelDiscProj_sq, ContinuousLinearMap.fderiv] at h
  rw [h]
  simp [-modelDiscProj_apply]

/-- The differential of `t = |y|² + |w|²` at `p` is `v ↦ 2 (⟪Im p₁, Im v₁⟫ + ⟪p₂, v₂⟫)`. -/
theorem fderiv_shape_snd_apply_eq_inner
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fun q ↦ (shape q).2) p v =
      2 * (⟪modelImProj k m p, modelImProj k m v⟫_ℝ + ⟪p.2, v.2⟫_ℝ) := by
  have h₁ := fderiv_norm_sq_sub_comp (a := (0 : EuclideanSpace ℝ (Fin k)))
    ((modelImProj k m).differentiableAt (x := p))
  have h₂ := fderiv_norm_sq_sub_comp (a := (0 : EuclideanSpace ℂ (Fin m)))
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin m))).differentiableAt (x := p))
  simp only [sub_zero, ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_snd', fderiv_snd]
    at h₁ h₂
  have d₁ : ContDiff ℝ 2 fun q ↦ ‖modelImProj k m q‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (modelImProj k m).contDiff
  have d₂ : ContDiff ℝ 2 fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦ ‖q.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  simp_rw [← norm_modelImProj_sq_add_norm_snd_sq]
  rw [fderiv_fun_add (d₁.differentiable (by norm_num) p) (d₂.differentiable (by norm_num) p),
    add_apply, h₁, h₂]
  simp [-modelImProj_apply, mul_add]

/-- The second derivative of `s = |x|²` on `ℂᵏ × ℂᵐ`, at any point, is
`(v, w) ↦ 2 ⟪π₀ v, π₀ w⟫`. -/
theorem fderiv_fderiv_shape_fst_apply
    (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p v w =
      2 * ⟪modelDiscProj k m v, modelDiscProj k m w⟫_ℝ := by
  have h := fderiv_fderiv_norm_sq_sub_comp_apply (a := (0 : EuclideanSpace ℝ (Fin k)))
    ((modelDiscProj k m).contDiff.contDiffAt (x := p)) v w
  simpa only [sub_zero, norm_modelDiscProj_sq, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv_fderiv, Pi.zero_apply, zero_apply, inner_zero_right,
    add_zero] using h

/-- The second derivative of `t = |y|² + |w|²` on `ℂᵏ × ℂᵐ`, at any point, is
`(v, w) ↦ 2 (⟪Im v₁, Im w₁⟫ + ⟪v₂, w₂⟫)`. -/
theorem fderiv_fderiv_shape_snd_apply
    (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p v w =
      2 * (⟪modelImProj k m v, modelImProj k m w⟫_ℝ + ⟪v.2, w.2⟫_ℝ) := by
  have h₁ := fderiv_fderiv_norm_sq_sub_comp_apply (a := (0 : EuclideanSpace ℝ (Fin k)))
    ((modelImProj k m).contDiff.contDiffAt (x := p)) v w
  have h₂ := fderiv_fderiv_norm_sq_sub_comp_apply (a := (0 : EuclideanSpace ℂ (Fin m)))
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin m))).contDiff.contDiffAt (x := p)) v w
  simp only [sub_zero, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv_fderiv,
    Pi.zero_apply, zero_apply, inner_zero_right, add_zero] at h₁ h₂
  simp only [ContinuousLinearMap.coe_snd'] at h₂
  have d₁ : ContDiff ℝ 2 fun q ↦ ‖modelImProj k m q‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (modelImProj k m).contDiff
  have d₂ : ContDiff ℝ 2 fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦ ‖q.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  simp_rw [← norm_modelImProj_sq_add_norm_snd_sq]
  rw [← Pi.add_def, fderiv_fderiv_add d₁.contDiffAt d₂.contDiffAt, add_apply, add_apply,
    h₁, h₂, mul_add]

/-- The second derivative of `shape` at `p` is the pair of the second derivatives of `s` and `t`. -/
theorem fderiv_fderiv_shape_apply (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fderiv ℝ shape) p v w =
      (fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p v w,
        fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p v w) :=
  fderiv_fderiv_prodMk_apply contDiff_shape.contDiffAt.fst contDiff_shape.contDiffAt.snd v w

/-- For the norm of `ℂᵏ × ℂᵐ`, the maximum of the norms of the factors, the differential of `s` at
`p` has norm at most `2 √s`. -/
theorem norm_fderiv_shape_fst_le (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖fderiv ℝ (fun q ↦ (shape q).1) p‖ ≤ 2 * √(shape p).1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_shape_fst_apply_eq_inner, ← norm_modelDiscProj_sq,
    Real.sqrt_sq (norm_nonneg _), norm_mul, Real.norm_ofNat, mul_assoc]
  gcongr
  exact (norm_inner_le_norm _ _).trans (by
    gcongr; exact (norm_modelDiscProj_le v).trans (norm_fst_le v))

/-- For the norm of `ℂᵏ × ℂᵐ`, the maximum of the norms of the factors, the differential of `t` at
`p` has norm at most `2 √(2 t)`. -/
theorem norm_fderiv_shape_snd_le (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖fderiv ℝ (fun q ↦ (shape q).2) p‖ ≤ 2 * √(2 * (shape p).2) := by
  have hsq : ‖modelImProj k m p‖ + ‖p.2‖ ≤ √(2 * (shape p).2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [← norm_modelImProj_sq_add_norm_snd_sq]
    nlinarith [sq_nonneg (‖modelImProj k m p‖ - ‖p.2‖)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_shape_snd_apply_eq_inner, norm_mul, Real.norm_ofNat, mul_assoc]
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (modelImProj k m p) (modelImProj k m v)
  have h2 := norm_inner_le_norm (𝕜 := ℝ) p.2 v.2
  have h3 := mul_le_mul_of_nonneg_left ((norm_modelImProj_le v).trans (norm_fst_le v))
    (norm_nonneg (modelImProj k m p))
  have h4 := mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg p.2)
  have h5 := mul_le_mul_of_nonneg_right hsq (norm_nonneg v)
  have h6 := norm_add_le ⟪modelImProj k m p, modelImProj k m v⟫_ℝ ⟪p.2, v.2⟫_ℝ
  gcongr
  nlinarith

/-- For the norm of `ℂᵏ × ℂᵐ`, the maximum of the norms of the factors, the second derivative of
`s` has norm at most `2`. -/
theorem norm_fderiv_fderiv_shape_fst_le (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun v w ↦ ?_
  rw [fderiv_fderiv_shape_fst_apply, norm_mul, Real.norm_ofNat, mul_assoc]
  gcongr
  exact (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_modelDiscProj_le v).trans (norm_fst_le v))
    ((norm_modelDiscProj_le w).trans (norm_fst_le w)) (norm_nonneg _) (norm_nonneg _))

/-- For the norm of `ℂᵏ × ℂᵐ`, the maximum of the norms of the factors, the second derivative of
`t` has norm at most `4`. -/
theorem norm_fderiv_fderiv_shape_snd_le (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun v w ↦ ?_
  rw [fderiv_fderiv_shape_snd_apply, norm_mul, Real.norm_ofNat]
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (modelImProj k m v) (modelImProj k m w)
  have h2 := norm_inner_le_norm (𝕜 := ℝ) v.2 w.2
  have h5 := mul_le_mul ((norm_modelImProj_le v).trans (norm_fst_le v))
    ((norm_modelImProj_le w).trans (norm_fst_le w)) (norm_nonneg _) (norm_nonneg _)
  have h6 := mul_le_mul (norm_snd_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _)
  have h7 := norm_add_le ⟪modelImProj k m v, modelImProj k m w⟫_ℝ ⟪v.2, w.2⟫_ℝ
  nlinarith

/-- **An upper bound on the differential of a function of the shape coordinates.** For
`H : ℝ × ℝ → ℝ` differentiable at `(s, t) = shape p`, with partial derivatives `Hₛ`, `Hₜ`
there, the differential of `H ∘ shape` at `p` has norm at most `3 (√s |Hₛ| + √t |Hₜ|)`, for the
norm of `ℂᵏ × ℂᵐ` that is the maximum of the norms of the factors. -/
theorem norm_fderiv_comp_shape_le {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : DifferentiableAt ℝ H (shape p)) :
    ‖fderiv ℝ (H ∘ shape) p‖ ≤
      3 * (√(shape p).1 * |fderiv ℝ H (shape p) (1, 0)| +
        √(shape p).2 * |fderiv ℝ H (shape p) (0, 1)|) := by
  have h := norm_fderiv_comp_le_of_norm_fderiv_fst_snd_le hH
    ((contDiff_shape (n := 1)).differentiable one_ne_zero p) (norm_fderiv_shape_fst_le p)
    (norm_fderiv_shape_snd_le p)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.sqrt_mul (by norm_num)] at h
  have h2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs := mul_nonneg (Real.sqrt_nonneg (shape p).1) (abs_nonneg (fderiv ℝ H (shape p) (1, 0)))
  have ht := mul_nonneg (Real.sqrt_nonneg (shape p).2) (abs_nonneg (fderiv ℝ H (shape p) (0, 1)))
  nlinarith [mul_le_mul_of_nonneg_right h2 ht]

/-- **A lower bound on the differential of a function of the shape coordinates.** For
`H : ℝ × ℝ → ℝ` differentiable at `(s, t) = shape p`, with partial derivatives `Hₛ`, `Hₜ`
there, the differential of `H ∘ shape` at `p` has norm at least `2 max (√s |Hₛ|) (√t |Hₜ|)`:
on `(x, 0)` and `(i y, w)`, of norms at most `√s` and `√t`, it takes the values `2 s Hₛ` and
`2 t Hₜ`. -/
theorem two_mul_max_le_norm_fderiv_comp_shape {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : DifferentiableAt ℝ H (shape p)) :
    2 * max (√(shape p).1 * |fderiv ℝ H (shape p) (1, 0)|)
        (√(shape p).2 * |fderiv ℝ H (shape p) (0, 1)|) ≤ ‖fderiv ℝ (H ∘ shape) p‖ := by
  -- A vector `u` of norm at most `√x` on which the differential is `2 x c` gives `2 √x |c|`.
  have key (x c : ℝ) (hx : 0 ≤ x) (u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (hu : ‖u‖ ≤ √x) (h : fderiv ℝ (H ∘ shape) p u = 2 * x * c) :
      2 * (√x * |c|) ≤ ‖fderiv ℝ (H ∘ shape) p‖ := by
    rcases (Real.sqrt_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    refine le_of_mul_le_mul_right ?_ hpos
    have h1 := (fderiv ℝ (H ∘ shape) p).le_opNorm u
    rw [h, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg hx,
      ← Real.mul_self_sqrt hx] at h1
    nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (fderiv ℝ (H ∘ shape) p))]
  have hs := shape_fst_nonneg p
  have ht := shape_snd_nonneg p
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine max_le (key _ _ hs (modelDisc k m (modelDiscProj k m p)) ?_ ?_)
    (key _ _ ht (p - modelDisc k m (modelDiscProj k m p)) ?_ ?_)
  · rw [norm_modelDisc, ← norm_modelDiscProj_sq, Real.sqrt_sq (norm_nonneg _)]
  · rw [fderiv_comp_shape_apply hH, fderiv_shape_apply_modelDisc_modelDiscProj,
      ContinuousLinearMap.apply_mk_eq_smul_add_smul, zero_smul, add_zero, smul_eq_mul]
  · exact Real.le_sqrt_of_sq_le (norm_sub_modelDisc_modelDiscProj_sq_le p)
  · rw [fderiv_comp_shape_apply hH, fderiv_shape_apply_sub_modelDisc_modelDiscProj,
      ContinuousLinearMap.apply_mk_eq_smul_add_smul, zero_smul, zero_add, smul_eq_mul]

/-- **A bound on the second derivative of a function of the shape coordinates.** For
`H : ℝ × ℝ → ℝ` of class `C²` at `(s, t) = shape p`, with first partial derivatives `Hₛ`, `Hₜ`
and second partial derivatives `Hₛₛ`, `Hₛₜ`, `Hₜₜ` there, the second derivative of
`H ∘ shape` at `p` has norm at most
`4 (|Hₛ| + |Hₜ|) + 8 (s |Hₛₛ| + 2 √(s t) |Hₛₜ| + t |Hₜₜ|)`, for the norm of `ℂᵏ × ℂᵐ` that is
the maximum of the norms of the factors. -/
theorem norm_fderiv_fderiv_comp_shape_le {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : ContDiffAt ℝ 2 H (shape p)) :
    ‖fderiv ℝ (fderiv ℝ (H ∘ shape)) p‖ ≤
      4 * (|fderiv ℝ H (shape p) (1, 0)| + |fderiv ℝ H (shape p) (0, 1)|) +
        8 * ((shape p).1 * |fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0)| +
          2 * √((shape p).1 * (shape p).2) * |fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1)| +
          (shape p).2 * |fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)|) := by
  have hs := shape_fst_nonneg p
  have ht := shape_snd_nonneg p
  have h := norm_fderiv_fderiv_comp_le_of_norm_fderiv_fst_snd_le hH contDiff_shape.contDiffAt
    (norm_fderiv_shape_fst_le p) (norm_fderiv_shape_snd_le p) (norm_fderiv_fderiv_shape_fst_le p)
    (norm_fderiv_fderiv_shape_snd_le p)
  simp only [Real.norm_eq_abs] at h
  rw [mul_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [Real.sqrt_mul hs]
  have h2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hst := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (shape p).1)
    (Real.sqrt_nonneg (shape p).2)) (abs_nonneg (fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1)))
  nlinarith [mul_le_mul_of_nonneg_right h2 hst, abs_nonneg (fderiv ℝ H (shape p) (1, 0)),
    abs_nonneg (fderiv ℝ H (shape p) (0, 1)),
    mul_nonneg hs (abs_nonneg (fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0))),
    mul_nonneg ht (abs_nonneg (fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)))]

/-- **The Levi form of a function of the shape coordinates.** Let `h : ℝ × ℝ → ℝ` be `C²` at
`(s, t) = shape p`, with `p = (x + i y, w)`, and write `hₛ`, `hₜ` for its first and `hₛₛ`, `hₛₜ`,
`hₜₜ` for its second partial derivatives there. For `v = (v₁, v₂)`, put `σ = ∑ⱼ xⱼ v₁ⱼ` and
`τ = ⟪w, v₂⟫ - i ∑ⱼ yⱼ v₁ⱼ`. Then the real part of the Levi form of `h ∘ shape` at `p` on `v` is
`hₛ |v₁|² / 2 + hₜ (|v₁|² / 2 + |v₂|²) + hₛₛ |σ|² + 2 hₛₜ Re (conj σ τ) + hₜₜ |τ|²`. -/
theorem re_leviForm_comp_shape_apply_self {h : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hh : ContDiffAt ℝ 2 h (shape p))
    (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (leviForm (h ∘ shape) p v v).re =
      fderiv ℝ h (shape p) (1, 0) * (‖v.1‖ ^ 2 / 2) +
        fderiv ℝ h (shape p) (0, 1) * (‖v.1‖ ^ 2 / 2 + ‖v.2‖ ^ 2) +
        fderiv ℝ (fderiv ℝ h) (shape p) (1, 0) (1, 0) * ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2 +
        2 * fderiv ℝ (fderiv ℝ h) (shape p) (1, 0) (0, 1) *
          (conj (∑ j, ((p.1 j).re : ℂ) * v.1 j) *
            (⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j)).re +
        fderiv ℝ (fderiv ℝ h) (shape p) (0, 1) (0, 1) *
          ‖⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j‖ ^ 2 := by
  have hcomp : h ∘ shape = fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      h ((shape q).1, (shape q).2) := by
    funext q
    simp only [Function.comp_apply, Prod.mk.eta]
  -- The second derivative of `h` is symmetric, so on `(a, b)` it is `a² hₛₛ + 2 a b hₛₜ + b² hₜₜ`.
  have hsymm := hh.isSymmSndFDerivAt (by simp)
  have hB (a b : ℝ) : fderiv ℝ (fderiv ℝ h) (shape p) (a, b) (a, b) =
      a ^ 2 * fderiv ℝ (fderiv ℝ h) (shape p) (1, 0) (1, 0) +
        2 * a * b * fderiv ℝ (fderiv ℝ h) (shape p) (1, 0) (0, 1) +
        b ^ 2 * fderiv ℝ (fderiv ℝ h) (shape p) (0, 1) (0, 1) := by
    rw [ContinuousLinearMap.apply_mk_apply_mk_eq_smul_add_smul_add_smul (hsymm (0, 1) (1, 0))]
    simp only [smul_eq_mul]
    ring
  have hre {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hcomp, re_leviForm_comp_prodMk_apply_self (by rwa [Prod.mk.eta])
    (contDiff_shape.fst.contDiffAt) (contDiff_shape.snd.contDiffAt) v]
  simp only [Prod.mk.eta, leviForm_shape_fst_apply, leviForm_shape_snd_apply]
  rw [hB (fderiv ℝ (fun q ↦ (shape q).1) p v),
    hB (fderiv ℝ (fun q ↦ (shape q).1) p (I • v)),
    fderiv_shape_fst_apply, fderiv_shape_fst_apply, fderiv_shape_snd_apply,
    fderiv_shape_snd_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, inner_smul_right,
    hre, Complex.sq_norm, normSq_apply, mul_re, mul_im, sub_re, sub_im,
    conj_re, conj_im, re_sum, im_sum, ofReal_re, ofReal_im, I_re, I_im, add_re, div_ofNat_re,
    zero_mul, one_mul, zero_sub, sub_zero, mul_neg, Finset.sum_neg_distrib]
  ring_nf

/-- The bound `|σ|² ≤ s |v₁|²` for `σ = ∑ⱼ xⱼ v₁ⱼ`, by Cauchy–Schwarz. -/
theorem norm_sum_re_mul_sq_le (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2 ≤ (shape p).1 * ‖v.1‖ ^ 2 := by
  let X := (modelDisc k m (modelDiscProj k m p)).1
  have hX : ⟪X, v.1⟫_ℂ = ∑ j, ((p.1 j).re : ℂ) * v.1 j := by
    simp [X, PiLp.inner_apply, mul_comm]
  have hXn : ‖X‖ ^ 2 = (shape p).1 := by
    simp [X, EuclideanSpace.norm_sq_eq]
  rw [← hX, ← hXn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm X v.1) 2

/-- The Cauchy–Schwarz bound `|c₁ σ + c₂ τ|² ≤ (c₁² s + c₂² t) |v|²` for real `c₁`, `c₂`, where
`σ = ∑ⱼ xⱼ v₁ⱼ` and `τ = ⟪w, v₂⟫ - i ∑ⱼ yⱼ v₁ⱼ` at `p = (x + i y, w)`: the combination is the
inner product of `v` with `(c₁ x + i c₂ y, c₂ w)`, whose real and imaginary parts are
orthogonal. -/
theorem norm_ofReal_mul_add_ofReal_mul_sq_le (c₁ c₂ : ℝ)
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖(c₁ : ℂ) * ∑ j, ((p.1 j).re : ℂ) * v.1 j +
        (c₂ : ℂ) * (⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j)‖ ^ 2 ≤
      (c₁ ^ 2 * (shape p).1 + c₂ ^ 2 * (shape p).2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  let Y : EuclideanSpace ℂ (Fin k) :=
    WithLp.toLp 2 fun j ↦ (c₁ : ℂ) * ((p.1 j).re : ℂ) + I * ((c₂ : ℂ) * ((p.1 j).im : ℂ))
  let X : WithLp 2 (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    WithLp.toLp 2 (Y, (c₂ : ℂ) • p.2)
  let u : WithLp 2 (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) := WithLp.toLp 2 v
  have hX : ⟪X, u⟫_ℂ = (c₁ : ℂ) * ∑ j, ((p.1 j).re : ℂ) * v.1 j +
      (c₂ : ℂ) * (⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j) := by
    simp only [X, Y, u, WithLp.prod_inner_apply, PiLp.inner_apply, inner_smul_left,
      RCLike.inner_apply, map_add, map_mul, conj_ofReal, conj_I, Finset.mul_sum, mul_sub]
    have e : ∑ j, v.1 j * ((c₁ : ℂ) * ((p.1 j).re : ℂ) + -I * ((c₂ : ℂ) * ((p.1 j).im : ℂ))) =
        ∑ j, (c₁ : ℂ) * (((p.1 j).re : ℂ) * v.1 j) -
          ∑ j, (c₂ : ℂ) * (I * (((p.1 j).im : ℂ) * v.1 j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    ring
  have hXn : ‖X‖ ^ 2 = c₁ ^ 2 * (shape p).1 + c₂ ^ 2 * (shape p).2 := by
    simp only [X, Y, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, norm_smul,
      shape_fst, shape_snd, Complex.sq_norm, normSq_apply, mul_pow, Finset.mul_sum, mul_add,
      WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
      Complex.norm_real]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hun : ‖u‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    simp [u, WithLp.prod_norm_sq_eq_of_L2]
  rw [← hX, ← hXn, ← hun, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm X u) 2

/-- On the vectors `v` with `α ds_p v + β dt_p v = 0` and `α ds_p (i v) + β dt_p (i v) = 0`, the
combination `α σ + β τ` vanishes, where `σ = ∑ⱼ xⱼ v₁ⱼ` and `τ = ⟪w, v₂⟫ - i ∑ⱼ yⱼ v₁ⱼ` at
`p = (x + i y, w)`: the two hypotheses are twice its real part and minus twice its imaginary
part. -/
theorem ofReal_mul_add_ofReal_mul_eq_zero_of_fderiv_shape {α β : ℝ}
    {p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (h₁ : α * fderiv ℝ (fun q ↦ (shape q).1) p v + β * fderiv ℝ (fun q ↦ (shape q).2) p v = 0)
    (h₂ : α * fderiv ℝ (fun q ↦ (shape q).1) p (I • v) +
      β * fderiv ℝ (fun q ↦ (shape q).2) p (I • v) = 0) :
    (α : ℂ) * ∑ j, ((p.1 j).re : ℂ) * v.1 j +
      (β : ℂ) * (⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j) = 0 := by
  rw [fderiv_shape_fst_apply, fderiv_shape_snd_apply] at h₁ h₂
  simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, inner_smul_right,
    mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, mul_neg, Finset.sum_neg_distrib,
    zero_add] at h₂
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, re_sum, ofReal_im, zero_mul, sub_zero, im_sum, mul_im,
      add_zero, sub_re, I_re, I_im, one_mul, zero_sub, sub_neg_eq_add, sub_im, zero_add, zero_re]
    linear_combination h₁ / 2
  · simp only [add_im, mul_im, ofReal_re, im_sum, ofReal_im, zero_mul, add_zero, re_sum, mul_re,
      sub_zero, sub_im, I_re, I_im, one_mul, zero_add, sub_re, zero_sub, sub_neg_eq_add, zero_im]
    linear_combination -h₂ / 2

/-- **The Levi form of a function of the shape coordinates on a complex tangency.** Let `H` be
`C²` at `(s, t) = shape p`, with `p = (x + i y, w)`, and write `Hₛ`, `Hₜ` for its first and
`Hₛₛ`, `Hₛₜ`, `Hₜₜ` for its second partial derivatives there. Let `Hₜ ≠ 0` and `Hₛ + c Hₜ = 0`,
and let `v` satisfy `d(H ∘ shape)_p v = 0` and `d(H ∘ shape)_p (i v) = 0`. With
`σ = ∑ⱼ xⱼ v₁ⱼ` and `τ = ⟪w, v₂⟫ - i ∑ⱼ yⱼ v₁ⱼ`, then `τ = c σ`, the real part of the Levi form
of `H ∘ shape` at `p` on `v` is
`Hₛ |v₁|² / 2 + Hₜ (|v₁|² / 2 + |v₂|²) + (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) |σ|²`, and `|σ|²` satisfies
the Cauchy–Schwarz bounds `|σ|² ≤ s |v₁|²` and `(t + c² s) |σ|² ≤ s t (|v₁|² + |v₂|²)`. -/
theorem re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero {H : ℝ × ℝ → ℝ}
    {p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hH : ContDiffAt ℝ 2 H (shape p))
    {c : ℝ} (hβ : fderiv ℝ H (shape p) (0, 1) ≠ 0)
    (hc : fderiv ℝ H (shape p) (1, 0) + c * fderiv ℝ H (shape p) (0, 1) = 0)
    (hv₁ : fderiv ℝ (H ∘ shape) p v = 0) (hv₂ : fderiv ℝ (H ∘ shape) p (I • v) = 0) :
    ⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j = (c : ℂ) * ∑ j, ((p.1 j).re : ℂ) * v.1 j ∧
      (leviForm (H ∘ shape) p v v).re =
        fderiv ℝ H (shape p) (1, 0) * (‖v.1‖ ^ 2 / 2) +
          fderiv ℝ H (shape p) (0, 1) * (‖v.1‖ ^ 2 / 2 + ‖v.2‖ ^ 2) +
          (fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
            2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
            c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)) *
            ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2 ∧
      ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2 ≤ (shape p).1 * ‖v.1‖ ^ 2 ∧
      ((shape p).2 + c ^ 2 * (shape p).1) * ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2 ≤
        (shape p).1 * (shape p).2 * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  set σ := ∑ j, ((p.1 j).re : ℂ) * v.1 j with hσ
  set τ := ⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j with hτ
  set α := fderiv ℝ H (shape p) (1, 0)
  set β := fderiv ℝ H (shape p) (0, 1)
  have hlin (a b : ℝ) : fderiv ℝ H (shape p) (a, b) = α * a + β * b := by
    rw [ContinuousLinearMap.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hd : DifferentiableAt ℝ H (shape p) := hH.differentiableAt (by norm_num)
  rw [fderiv_comp_shape_apply hd, hlin] at hv₁ hv₂
  -- The tangency gives `α σ + β τ = 0`, and `α = -c β`.
  have h := ofReal_mul_add_ofReal_mul_eq_zero_of_fderiv_shape hv₁ hv₂
  have hc' : (α : ℂ) + (c : ℂ) * (β : ℂ) = 0 := by exact_mod_cast hc
  have hτσ : τ = (c : ℂ) * σ := by
    have h0 : (β : ℂ) * (τ - (c : ℂ) * σ) = 0 := by linear_combination h - σ * hc'
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd (ofReal_eq_zero.1 h0) hβ
    · exact sub_eq_zero.1 h0
  refine ⟨hτσ, ?_, norm_sum_re_mul_sq_le p v, ?_⟩
  · rw [re_leviForm_comp_shape_apply_self hH v, ← hσ, ← hτ, hτσ]
    have e₁ : (conj σ * ((c : ℂ) * σ)).re = c * ‖σ‖ ^ 2 := by
      rw [mul_left_comm, mul_comm (conj σ), Complex.mul_conj, ← ofReal_mul, ofReal_re,
        Complex.normSq_eq_norm_sq]
    have e₂ : ‖(c : ℂ) * σ‖ ^ 2 = c ^ 2 * ‖σ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [e₁, e₂]
    ring
  · -- Cauchy–Schwarz for `t σ + c s τ = (t + c² s) σ`.
    have hCS := norm_ofReal_mul_add_ofReal_mul_sq_le (shape p).2 (c * (shape p).1) p v
    rw [← hσ, ← hτ, hτσ] at hCS
    have e : ((shape p).2 : ℂ) * σ + ((c * (shape p).1 : ℝ) : ℂ) * ((c : ℂ) * σ) =
        (((shape p).2 + c ^ 2 * (shape p).1 : ℝ) : ℂ) * σ := by
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hCS
    have hs := shape_fst_nonneg p
    have ht := shape_snd_nonneg p
    have hq : 0 ≤ (shape p).2 + c ^ 2 * (shape p).1 := by positivity
    rcases hq.eq_or_lt with hq | hq
    · rw [← hq, zero_mul]
      positivity
    · refine le_of_mul_le_mul_left ?_ hq
      calc ((shape p).2 + c ^ 2 * (shape p).1) * (((shape p).2 + c ^ 2 * (shape p).1) * ‖σ‖ ^ 2)
          = ((shape p).2 + c ^ 2 * (shape p).1) ^ 2 * ‖σ‖ ^ 2 := by ring
        _ ≤ ((shape p).2 ^ 2 * (shape p).1 + (c * (shape p).1) ^ 2 * (shape p).2) *
            (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := hCS
        _ = ((shape p).2 + c ^ 2 * (shape p).1) *
            ((shape p).1 * (shape p).2 * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by ring

/-- **The second derivative of a function of the shape coordinates along a level.** Let `H` be
`C²` at `(s, t) = shape p`, with first partial derivatives `Hₛ`, `Hₜ` and second partial
derivatives `Hₛₛ`, `Hₛₜ`, `Hₜₜ` there, and let `Hₜ ≠ 0` and `Hₛ + c Hₜ = 0`. Here the suffix
`_of_fderiv_eq_zero` says that `y` and `z` lie in the kernel of `d(H ∘ shape)_p`, not that `p`
is a critical point. For such `y`, `z`, with `ds`, `dt` and `d²s`, `d²t` the first and second
derivatives of `s` and `t` at `p`,
`d²(H ∘ shape)_p (y, z) = Hₜ (d²t (y, z) - c d²s (y, z)) + (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) ds y ds z`. -/
theorem fderiv_fderiv_comp_shape_apply_of_fderiv_eq_zero {H : ℝ × ℝ → ℝ}
    {p y z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : ContDiffAt ℝ 2 H (shape p)) {c : ℝ} (hβ : fderiv ℝ H (shape p) (0, 1) ≠ 0)
    (hc : fderiv ℝ H (shape p) (1, 0) + c * fderiv ℝ H (shape p) (0, 1) = 0)
    (hy : fderiv ℝ (H ∘ shape) p y = 0) (hz : fderiv ℝ (H ∘ shape) p z = 0) :
    fderiv ℝ (fderiv ℝ (H ∘ shape)) p y z =
      fderiv ℝ H (shape p) (0, 1) * (fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p y z -
          c * fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p y z) +
        (fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
          2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
          c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)) *
          fderiv ℝ (fun q ↦ (shape q).1) p y * fderiv ℝ (fun q ↦ (shape q).1) p z := by
  set α := fderiv ℝ H (shape p) (1, 0)
  set β := fderiv ℝ H (shape p) (0, 1)
  have hlin (a b : ℝ) : fderiv ℝ H (shape p) (a, b) = α * a + β * b := by
    rw [ContinuousLinearMap.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul]
    ring
  -- On the kernel, `dt = c ds`, since `α = -c β` and `β ≠ 0`.
  have hker {u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
      (hu : fderiv ℝ (H ∘ shape) p u = 0) :
      fderiv ℝ (fun q ↦ (shape q).2) p u = c * fderiv ℝ (fun q ↦ (shape q).1) p u := by
    rw [fderiv_comp_shape_apply (hH.differentiableAt (by norm_num)), hlin] at hu
    have h0 : β * (fderiv ℝ (fun q ↦ (shape q).2) p u -
        c * fderiv ℝ (fun q ↦ (shape q).1) p u) = 0 := by
      linear_combination hu - fderiv ℝ (fun q ↦ (shape q).1) p u * hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hβ)
  rw [fderiv_fderiv_comp_apply_fst_snd hH (by simp) contDiff_shape.contDiffAt, hker hy,
    hker hz]
  simp only [smul_eq_mul]
  linear_combination fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p y z * hc

/-- **A bound on the second derivative of a function of the shape coordinates along a level.**
Let `H` be `C²` at `(s, t) = shape p`, with first partial derivatives `Hₛ`, `Hₜ` and second
partial derivatives `Hₛₛ`, `Hₛₜ`, `Hₜₜ` there, and let `Hₜ ≠ 0` and `Hₛ + c Hₜ = 0`. For `y`, `z`
in the kernel of `d(H ∘ shape)_p` (the meaning of the suffix `_of_fderiv_eq_zero` here),
`|d²(H ∘ shape)_p (y, z)| ≤ (4 |Hₜ| + 2 |Hₛ| + 4 s |Hₛₛ + 2 c Hₛₜ + c² Hₜₜ|) ‖y‖ ‖z‖`, for the
norm of `ℂᵏ × ℂᵐ` that is the maximum of the norms of the factors. -/
theorem abs_fderiv_fderiv_comp_shape_apply_le_of_fderiv_eq_zero {H : ℝ × ℝ → ℝ}
    {p y z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hH : ContDiffAt ℝ 2 H (shape p)) {c : ℝ} (hβ : fderiv ℝ H (shape p) (0, 1) ≠ 0)
    (hc : fderiv ℝ H (shape p) (1, 0) + c * fderiv ℝ H (shape p) (0, 1) = 0)
    (hy : fderiv ℝ (H ∘ shape) p y = 0) (hz : fderiv ℝ (H ∘ shape) p z = 0) :
    |fderiv ℝ (fderiv ℝ (H ∘ shape)) p y z| ≤
      (4 * |fderiv ℝ H (shape p) (0, 1)| + 2 * |fderiv ℝ H (shape p) (1, 0)| +
        4 * (shape p).1 * |fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
          2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
          c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)|) * ‖y‖ * ‖z‖ := by
  rw [fderiv_fderiv_comp_shape_apply_of_fderiv_eq_zero hH hβ hc hy hz]
  set κ := fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
    2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
    c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)
  have hα : |fderiv ℝ H (shape p) (1, 0)| = |c| * |fderiv ℝ H (shape p) (0, 1)| := by
    rw [← abs_mul, eq_neg_of_add_eq_zero_left hc, abs_neg]
  have hs := shape_fst_nonneg p
  have h1 := (fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p).le_of_opNorm₂_le_of_le
    (norm_fderiv_fderiv_shape_snd_le p) (le_refl ‖y‖) (le_refl ‖z‖)
  have h2 := (fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p).le_of_opNorm₂_le_of_le
    (norm_fderiv_fderiv_shape_fst_le p) (le_refl ‖y‖) (le_refl ‖z‖)
  have h3 := (fderiv ℝ (fun q ↦ (shape q).1) p).le_of_opNorm_le (norm_fderiv_shape_fst_le p) y
  have h4 := (fderiv ℝ (fun q ↦ (shape q).1) p).le_of_opNorm_le (norm_fderiv_shape_fst_le p) z
  simp only [Real.norm_eq_abs] at h1 h2 h3 h4
  have h34 := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
  have e : 2 * √(shape p).1 * ‖y‖ * (2 * √(shape p).1 * ‖z‖) =
      4 * (shape p).1 * (‖y‖ * ‖z‖) := by
    rw [show 2 * √(shape p).1 * ‖y‖ * (2 * √(shape p).1 * ‖z‖) =
      4 * (√(shape p).1 * √(shape p).1) * (‖y‖ * ‖z‖) by ring, Real.mul_self_sqrt hs]
  rw [e] at h34
  calc _ ≤ |fderiv ℝ H (shape p) (0, 1)| *
          (|fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).2)) p y z| +
            |c| * |fderiv ℝ (fderiv ℝ (fun q ↦ (shape q).1)) p y z|) +
        |κ| * (|fderiv ℝ (fun q ↦ (shape q).1) p y| *
          |fderiv ℝ (fun q ↦ (shape q).1) p z|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, mul_assoc, abs_mul, abs_mul]
        gcongr
        exact (abs_sub _ _).trans (by rw [abs_mul])
    _ ≤ |fderiv ℝ H (shape p) (0, 1)| * (4 * ‖y‖ * ‖z‖ + |c| * (2 * ‖y‖ * ‖z‖)) +
        |κ| * (4 * (shape p).1 * (‖y‖ * ‖z‖)) := by gcongr
    _ = _ := by rw [hα]; ring

open Filter Topology in
/-- **Positivity of the Levi form passes to a function whose level contains a given level.** Let
`p` lie over `q = shape p`, and let `G, φ : ℝ × ℝ → ℝ` be `C³` at `q`, with `G q = 0`,
`d(G ∘ shape)_p ≠ 0`, `dφ_q = c • dG_q` for some `c > 0`, and `φ = c₀` near `q` wherever
`G = 0`. If the Levi form of `G ∘ shape` at `p` is positive on the complex tangencies of the level
of `G ∘ shape`, then that of `φ ∘ shape` is positive on those of the level of `φ ∘ shape`. -/
theorem isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul {G φ : ℝ × ℝ → ℝ} {c c₀ : ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} {q : ℝ × ℝ} (hp : shape p = q)
    (hG : ContDiffAt ℝ 3 G q) (hφ : ContDiffAt ℝ 3 φ q) (hGq : G q = 0)
    (hG' : fderiv ℝ (G ∘ shape) p ≠ 0) (hc : 0 < c) (hdφ : fderiv ℝ φ q = c • fderiv ℝ G q)
    (hlevel : ∀ᶠ z in 𝓝 q, G z = 0 → φ z = c₀) (hGL : IsLeviPosLevelAt (G ∘ shape) p) :
    IsLeviPosLevelAt (φ ∘ shape) p := by
  subst hp
  have hshape : ContDiffAt ℝ 3 shape p := contDiff_shape.contDiffAt
  have hds : DifferentiableAt ℝ shape p := hshape.differentiableAt (by simp)
  have hfC : ContDiffAt ℝ 3 (G ∘ shape) p := hG.comp p hshape
  have hgC : ContDiffAt ℝ 3 (φ ∘ shape + fun _ ↦ -c₀) p :=
    (hφ.comp p hshape).add contDiffAt_const
  have hf' : mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (G ∘ shape) p ≠
      0 := fun h0 ↦ hG' (ContinuousLinearMap.ext fun u ↦ by
        have h := mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (G ∘ shape) p u
        rw [h0] at h
        exact h.symm.trans (zero_apply _))
  have hdg : fderiv ℝ (φ ∘ shape + fun _ ↦ -c₀) p = fderiv ℝ (φ ∘ shape) p := by
    rw [Pi.add_def, fderiv_add_const]
  have hgf : mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (φ ∘ shape + fun _ ↦ -c₀) p = c •
        mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (G ∘ shape) p := by
    rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, hdg,
      fderiv_comp p (hφ.differentiableAt (by simp)) hds,
      fderiv_comp p (hG.differentiableAt (by simp)) hds, hdφ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.smul_comp]
  have hfg : ∀ᶠ y in 𝓝 p, (G ∘ shape) y = 0 →
      (φ ∘ shape + fun _ ↦ -c₀ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ) y =
        0 := by
    filter_upwards [(continuous_shape.tendsto p).eventually hlevel]
      with y hy hy0
    rw [Pi.add_apply, Function.comp_apply, hy hy0, add_neg_cancel]
  have hiff := isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul
    (contMDiffAt_iff_contDiffAt.2 hfC) (contMDiffAt_iff_contDiffAt.2 hgC) hGq hf' hc hgf hfg
  rw [isManifoldLeviPosLevelAt_iff_isLeviPosLevelAt, isManifoldLeviPosLevelAt_iff_isLeviPosLevelAt,
    Pi.add_def, isLeviPosLevelAt_add_const_iff] at hiff
  exact hiff.2 hGL

/-- **Strict plurisubharmonicity of `f(s) + g(t)`**, on `ℂᵏ × ℂᵐ`. Let `f` and `g` be `C²` at
`s = (shape p).1` and at `t = (shape p).2`, and write `u⁻ = min u 0`. If
`f'(s) + g'(t) + 2 f''(s)⁻ s + 2 g''(t)⁻ t > 0` and, when `m ≠ 0`, `g'(t) + 2 g''(t)⁻ t > 0`,
then `q ↦ f (s q) + g (t q)` is strictly plurisubharmonic at `p`. -/
theorem isStrictlyPlurisubharmonicAt_shape {f g : ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hf : ContDiffAt ℝ 2 f (shape p).1) (hg : ContDiffAt ℝ 2 g (shape p).2)
    (h₁ : 0 < deriv f (shape p).1 + deriv g (shape p).2 +
      2 * min (iteratedDeriv 2 f (shape p).1) 0 * (shape p).1 +
      2 * min (iteratedDeriv 2 g (shape p).2) 0 * (shape p).2)
    (h₂ : m ≠ 0 →
      0 < deriv g (shape p).2 + 2 * min (iteratedDeriv 2 g (shape p).2) 0 * (shape p).2) :
    IsStrictlyPlurisubharmonicAt (fun q ↦ f (shape q).1 + g (shape q).2) p := by
  set s := (shape p).1 with hs
  set t := (shape p).2 with ht
  have hp : shape p = (s, t) := by rw [hs, ht]
  have hcomp : (fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      f (shape q).1 + g (shape q).2) = (f ∘ Prod.fst + g ∘ Prod.snd) ∘ shape := by
    funext q
    simp only [Function.comp_apply, Pi.add_apply]
  have hH : ContDiffAt ℝ 2 (f ∘ Prod.fst + g ∘ Prod.snd) (shape p) := by
    rw [hp]
    exact (hf.comp (s, t) contDiffAt_fst).add (hg.comp (s, t) contDiffAt_snd)
  rw [isStrictlyPlurisubharmonicAt_iff, hcomp]
  intro v hv
  rw [re_leviForm_comp_shape_apply_self hH v, hp,
    fderiv_comp_fst_add_comp_snd (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)),
    fderiv_fderiv_comp_fst_add_comp_snd hf hg]
  have hf₂ : deriv (fderiv ℝ f) s 1 = iteratedDeriv 2 f s := by
    simpa using fderiv_fderiv_apply_eq_smul_iteratedDeriv f s 1 1
  have hg₂ : deriv (fderiv ℝ g) t 1 = iteratedDeriv 2 g t := by
    simpa using fderiv_fderiv_apply_eq_smul_iteratedDeriv g t 1 1
  have hS := norm_sum_re_mul_sq_le p v
  have hT : ‖⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j‖ ^ 2 ≤
      (shape p).2 * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
    simpa using norm_ofReal_mul_add_ofReal_mul_sq_le 0 1 p v
  rw [← hs] at hS
  rw [← ht] at hT
  set S := ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2
  set T := ‖⟪p.2, v.2⟫_ℂ - I * ∑ j, ((p.1 j).im : ℂ) * v.1 j‖ ^ 2
  set a := ‖v.1‖ ^ 2 with ha
  set b := ‖v.2‖ ^ 2 with hb
  suffices H : 0 < deriv f s * (a / 2) + deriv g t * (a / 2 + b) + iteratedDeriv 2 f s * S +
      iteratedDeriv 2 g t * T by
    simpa [hf₂, hg₂] using H
  have hs₀ : 0 ≤ s := shape_fst_nonneg p
  have ht₀ : 0 ≤ t := shape_snd_nonneg p
  have ha₀ : 0 ≤ a := by positivity
  have hb₀ : 0 ≤ b := by positivity
  have hS₀ : 0 ≤ S := by positivity
  have hT₀ : 0 ≤ T := by positivity
  -- `f'' S ≥ f''⁻ s a` and `g'' T ≥ g''⁻ t (a + b)`.
  have hfS : min (iteratedDeriv 2 f s) 0 * s * a ≤ iteratedDeriv 2 f s * S :=
    mul_assoc (min _ 0) s a ▸ min_zero_mul_le_mul hS₀ hS
  have hgT : min (iteratedDeriv 2 g t) 0 * t * (a + b) ≤ iteratedDeriv 2 g t * T :=
    mul_assoc (min _ 0) t (a + b) ▸ min_zero_mul_le_mul hT₀ hT
  have hmg : min (iteratedDeriv 2 g t) 0 * t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) ht₀
  rcases hb₀.lt_or_eq with hb' | hb'
  · -- `v₂ ≠ 0`, so `m ≠ 0`.
    have hm : m ≠ 0 := by
      rintro rfl
      have h0 : v.2 = 0 := Subsingleton.elim _ _
      rw [hb, h0, norm_zero] at hb'
      norm_num at hb'
    nlinarith [mul_pos hb' (h₂ hm), mul_nonneg hb₀ (neg_nonneg.mpr hmg), mul_nonneg ha₀ h₁.le]
  · -- `v₂ = 0`, so `v₁ ≠ 0`.
    have ha' : 0 < a := by
      refine ha₀.lt_of_ne fun h ↦ hv ?_
      have h1 : v.1 = 0 := by simpa [ha] using h.symm
      have h2 : v.2 = 0 := by simpa [hb] using hb'.symm
      exact Prod.ext h1 h2
    rw [← hb'] at hgT ⊢
    nlinarith [mul_pos ha' h₁]

/-- If `f` is `C²` at `s = s p` and `f' s + 2 max(f'' s, 0) s < 1`, then `q ↦ t q - f (s q)`, in
the shape coordinates `s` and `t`, is strictly plurisubharmonic at `p`: the function whose zero
set is the curve `t = f s`. -/
theorem isStrictlyPlurisubharmonicAt_shape_snd_sub {f : ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hf : ContDiffAt ℝ 2 f (shape p).1)
    (h : deriv f (shape p).1 + 2 * max (iteratedDeriv 2 f (shape p).1) 0 * (shape p).1 < 1) :
    IsStrictlyPlurisubharmonicAt (fun q ↦ (shape q).2 - f (shape q).1) p := by
  have hg₁ (t : ℝ) : deriv (fun t : ℝ ↦ t) t = 1 := by simp
  have hg₂ (t : ℝ) : iteratedDeriv 2 (fun t : ℝ ↦ t) t = 0 := by simp [iteratedDeriv_succ]
  have hf₁ : deriv (fun s ↦ -f s) (shape p).1 = -deriv f (shape p).1 := deriv.fun_neg
  have hf₂ : iteratedDeriv 2 (fun s ↦ -f s) (shape p).1 = -iteratedDeriv 2 f (shape p).1 :=
    iteratedDeriv_neg 2 f _
  have hmin : min (-iteratedDeriv 2 f (shape p).1) 0 = -max (iteratedDeriv 2 f (shape p).1) 0 := by
    rw [← neg_zero, min_neg_neg, neg_zero]
  have H := isStrictlyPlurisubharmonicAt_shape (f := fun s ↦ -f s) (g := fun t ↦ t) (p := p)
    hf.neg contDiffAt_id
    (by rw [hf₁, hg₁, hf₂, hg₂, hmin, min_self, mul_zero, zero_mul, add_zero]; linarith)
    (fun _ ↦ by rw [hg₁, hg₂, min_self, mul_zero, zero_mul, add_zero]; exact one_pos)
  convert H using 2 with q
  ring

/-- If `g` is `C²` at `t = t p` and `1 < g' t + 2 min(g'' t, 0) t`, then
`q ↦ g (t q) - s q`, in the shape coordinates `s` and `t`, is strictly plurisubharmonic at
`p`. -/
theorem isStrictlyPlurisubharmonicAt_sub_shape_fst {g : ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hg : ContDiffAt ℝ 2 g (shape p).2)
    (h : 1 < deriv g (shape p).2 + 2 * min (iteratedDeriv 2 g (shape p).2) 0 * (shape p).2) :
    IsStrictlyPlurisubharmonicAt (fun q ↦ g (shape q).2 - (shape q).1) p := by
  have hf₁ (s : ℝ) : deriv (fun s : ℝ ↦ -s) s = -1 := by simp
  have hf₂ (s : ℝ) : iteratedDeriv 2 (fun s : ℝ ↦ -s) s = 0 := by simp [iteratedDeriv_succ]
  have H := isStrictlyPlurisubharmonicAt_shape (f := fun s ↦ -s) (g := g) (p := p)
    (by fun_prop) hg (by rw [hf₁, hf₂, min_self, mul_zero, zero_mul, add_zero]; linarith)
    (fun _ ↦ by linarith)
  convert H using 2 with q
  ring

/-- **Strict plurisubharmonicity of `f(s) + g(t)`**, on `ℂᵏ × ℂᵐ` as a complex manifold modelled
on itself. Let `f` and `g` be `C²` at `s = (shape p).1` and at `t = (shape p).2`, and write
`u⁻ = min u 0`. If `f'(s) + g'(t) + 2 f''(s)⁻ s + 2 g''(t)⁻ t > 0` and, when `m ≠ 0`,
`g'(t) + 2 g''(t)⁻ t > 0`, then `q ↦ f (s q) + g (t q)` is strictly plurisubharmonic at `p`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_shape {f g : ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hf : ContDiffAt ℝ 2 f (shape p).1) (hg : ContDiffAt ℝ 2 g (shape p).2)
    (h₁ : 0 < deriv f (shape p).1 + deriv g (shape p).2 +
      2 * min (iteratedDeriv 2 f (shape p).1) 0 * (shape p).1 +
      2 * min (iteratedDeriv 2 g (shape p).2) 0 * (shape p).2)
    (h₂ : m ≠ 0 →
      0 < deriv g (shape p).2 + 2 * min (iteratedDeriv 2 g (shape p).2) 0 * (shape p).2) :
    IsManifoldStrictlyPlurisubharmonicAt (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (fun q ↦ f (shape q).1 + g (shape q).2) p :=
  isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2 <|
    isStrictlyPlurisubharmonicAt_shape hf hg h₁ h₂

end Shape

end SymplecticGeometry

end
