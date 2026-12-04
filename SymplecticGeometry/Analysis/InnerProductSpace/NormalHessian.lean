/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A symmetric bilinear form with a prescribed row

On a real inner product space `G`, given a vector `w₀ ≠ 0`, a covector `γ` and a real number `R`,
`normalHessian w₀ γ R` is the symmetric bilinear form

`Q z z' = R ⟪P z, P z'⟫ + (γ z ⟪w₀, z'⟫ + ⟪w₀, z⟫ γ z') / ‖w₀‖² - γ w₀ ⟪w₀, z⟫ ⟪w₀, z'⟫ / ‖w₀‖⁴`,

where `P` is the orthogonal projection onto `(ℝ ∙ w₀)ᗮ`. Its row at `w₀` is `γ`, and on
`(ℝ ∙ w₀)ᗮ` it is `R` times the inner product. When `G` is the space of normal coordinates of a
submanifold, `Q` is the Hessian in the normal directions of a function vanishing to second
order along it, whose second derivative in the direction `w₀` is prescribed by `γ`, and which
is as convex as wanted in the other normal directions.

## Main definitions and results

* `SymplecticGeometry.normalHessian`: the form above, written without `P`;
* `SymplecticGeometry.normalHessian_apply`: its value on two vectors;
* `SymplecticGeometry.normalHessian_comm`: it is symmetric;
* `SymplecticGeometry.normalHessian_apply_left`: its row at `w₀ ≠ 0` is `γ`;
* `SymplecticGeometry.normalHessian_apply_of_inner_eq_zero`: on `(ℝ ∙ w₀)ᗮ` it is `R` times the
  inner product;
* `SymplecticGeometry.normalHessian_eq_add_smul`: it is affine in `R`, the coefficient of `R`
  being `normalHessian w₀ 0 1`, which is `⟪P z, P z'⟫` by
  `SymplecticGeometry.normalHessian_zero_one_apply`;
* `SymplecticGeometry.contDiffOn_normalHessian`: it depends smoothly on `(w₀, γ)` where
  `w₀ ≠ 0`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7.
-/

public section

open RealInnerProductSpace

namespace SymplecticGeometry

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- For `w₀ ≠ 0`, a covector `γ` and `R : ℝ`, the symmetric bilinear form on `G` whose row at
`w₀` is `γ` and which is `R` times the inner product on `(ℝ ∙ w₀)ᗮ`:
`R (⟪z, z'⟫ - ⟪w₀, z⟫ ⟪w₀, z'⟫ / ‖w₀‖²) + (γ z ⟪w₀, z'⟫ + ⟪w₀, z⟫ γ z') / ‖w₀‖²
  - γ w₀ ⟪w₀, z⟫ ⟪w₀, z'⟫ / ‖w₀‖⁴`. For `w₀ = 0` the formula gives `R ⟪z, z'⟫`. -/
noncomputable def normalHessian (w₀ : G) (γ : G →L[ℝ] ℝ) (R : ℝ) : G →L[ℝ] G →L[ℝ] ℝ :=
  R • ((by exact innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) -
      (‖w₀‖ ^ 2)⁻¹ • (innerSL ℝ w₀).smulRight (innerSL ℝ w₀)) +
    (‖w₀‖ ^ 2)⁻¹ • (γ.smulRight (innerSL ℝ w₀) + (innerSL ℝ w₀).smulRight γ) -
    (γ w₀ / ‖w₀‖ ^ 4) • (innerSL ℝ w₀).smulRight (innerSL ℝ w₀)

theorem normalHessian_def (w₀ : G) (γ : G →L[ℝ] ℝ) (R : ℝ) :
    normalHessian w₀ γ R =
      R • ((by exact innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) -
          (‖w₀‖ ^ 2)⁻¹ • (innerSL ℝ w₀).smulRight (innerSL ℝ w₀)) +
        (‖w₀‖ ^ 2)⁻¹ • (γ.smulRight (innerSL ℝ w₀) + (innerSL ℝ w₀).smulRight γ) -
        (γ w₀ / ‖w₀‖ ^ 4) • (innerSL ℝ w₀).smulRight (innerSL ℝ w₀) :=
  (rfl)

theorem normalHessian_apply (w₀ : G) (γ : G →L[ℝ] ℝ) (R : ℝ) (z z' : G) :
    normalHessian w₀ γ R z z' =
      R * (⟪z, z'⟫ - ⟪w₀, z⟫ * ⟪w₀, z'⟫ / ‖w₀‖ ^ 2) +
        (γ z * ⟪w₀, z'⟫ + ⟪w₀, z⟫ * γ z') / ‖w₀‖ ^ 2 -
        γ w₀ * ⟪w₀, z⟫ * ⟪w₀, z'⟫ / ‖w₀‖ ^ 4 := by
  -- `innerSL ℝ` is semilinear for `starRingEnd ℝ`, so `innerSL_apply_apply` does not match it
  -- when it is read as a real bilinear map.
  have hi : (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) z z' = ⟪z, z'⟫ := innerSL_apply_apply ℝ z z'
  simp only [normalHessian_def, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, hi]
  ring

/-- `normalHessian w₀ γ R` is symmetric. -/
theorem normalHessian_comm (w₀ : G) (γ : G →L[ℝ] ℝ) (R : ℝ) (z z' : G) :
    normalHessian w₀ γ R z z' = normalHessian w₀ γ R z' z := by
  simp only [normalHessian_apply, real_inner_comm z z']
  ring

/-- The row of `normalHessian w₀ γ R` at `w₀ ≠ 0` is `γ`. -/
theorem normalHessian_apply_left {w₀ : G} (hw₀ : w₀ ≠ 0) (γ : G →L[ℝ] ℝ) (R : ℝ) (z : G) :
    normalHessian w₀ γ R w₀ z = γ z := by
  have h : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.2 hw₀
  rw [normalHessian_apply, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The column of `normalHessian w₀ γ R` at `w₀ ≠ 0` is `γ`. -/
theorem normalHessian_apply_right {w₀ : G} (hw₀ : w₀ ≠ 0) (γ : G →L[ℝ] ℝ) (R : ℝ) (z : G) :
    normalHessian w₀ γ R z w₀ = γ z := by
  rw [normalHessian_comm, normalHessian_apply_left hw₀]

/-- On vectors orthogonal to `w₀`, `normalHessian w₀ γ R` is `R` times the inner product. -/
theorem normalHessian_apply_of_inner_eq_zero {w₀ z z' : G} (γ : G →L[ℝ] ℝ) (R : ℝ)
    (hz : ⟪w₀, z⟫ = 0) (hz' : ⟪w₀, z'⟫ = 0) : normalHessian w₀ γ R z z' = R * ⟪z, z'⟫ := by
  simp [normalHessian_apply, hz, hz']

/-- `normalHessian w₀ γ R` is affine in `R`. -/
theorem normalHessian_eq_add_smul (w₀ : G) (γ : G →L[ℝ] ℝ) (R : ℝ) :
    normalHessian w₀ γ R = normalHessian w₀ γ 0 + R • normalHessian w₀ 0 1 := by
  ext z z'
  simp only [add_apply, smul_apply, normalHessian_apply,
    zero_apply, smul_eq_mul]
  ring

/-- The coefficient of `R` in `normalHessian w₀ γ R` is the inner product of the components
orthogonal to `w₀`. -/
theorem normalHessian_zero_one_apply (w₀ z z' : G) :
    normalHessian w₀ 0 1 z z' =
      ⟪(ℝ ∙ w₀)ᗮ.starProjection z, (ℝ ∙ w₀)ᗮ.starProjection z'⟫ := by
  simp only [Submodule.starProjection_orthogonal', sub_apply,
    one_apply_eq_self, Submodule.starProjection_singleton, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    normalHessian_apply, zero_apply, RCLike.ofReal_real_eq_id, id,
    real_inner_comm w₀]
  rcases eq_or_ne w₀ 0 with rfl | hw₀
  · simp
  · have h : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.2 hw₀
    field_simp
    ring

/-- On the diagonal, the coefficient of `R` in `normalHessian w₀ γ R` is the squared norm of
`z - (⟪w₀, z⟫ / ‖w₀‖²) • w₀`, the component of `z` orthogonal to `w₀`. -/
theorem normalHessian_zero_one_apply_self (w₀ z : G) :
    normalHessian w₀ 0 1 z z = ‖z - (⟪w₀, z⟫ / ‖w₀‖ ^ 2) • w₀‖ ^ 2 := by
  rw [normalHessian_zero_one_apply, real_inner_self_eq_norm_sq,
    Submodule.starProjection_orthogonal', sub_apply,
    one_apply_eq_self, Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_real_eq_id, id]

/-- `normalHessian w₀ γ R` depends smoothly on `(w₀, γ)` where `w₀ ≠ 0`. -/
theorem contDiffOn_normalHessian {n : WithTop ℕ∞} (R : ℝ) :
    ContDiffOn ℝ n (fun p : G × (G →L[ℝ] ℝ) ↦ normalHessian p.1 p.2 R) {p | p.1 ≠ 0} := by
  have hn : ContDiffOn ℝ n (fun p : G × (G →L[ℝ] ℝ) ↦ (‖p.1‖ ^ 2)⁻¹) {p | p.1 ≠ 0} :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffOn.inv fun p hp ↦
      pow_ne_zero _ (norm_ne_zero_iff.2 hp)
  have hn4 : ContDiffOn ℝ n (fun p : G × (G →L[ℝ] ℝ) ↦ p.2 p.1 / ‖p.1‖ ^ 4) {p | p.1 ≠ 0} := by
    have : (fun p : G × (G →L[ℝ] ℝ) ↦ p.2 p.1 / ‖p.1‖ ^ 4) =
        fun p ↦ p.2 p.1 * ((‖p.1‖ ^ 2)⁻¹ * (‖p.1‖ ^ 2)⁻¹) := by
      ext p; rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [this]
    exact (contDiff_snd.clm_apply contDiff_fst).contDiffOn.mul (hn.mul hn)
  have hw : ContDiff ℝ n (fun p : G × (G →L[ℝ] ℝ) ↦ (innerSL ℝ p.1 : G →L[ℝ] ℝ)) :=
    (by exact innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hww := (hw.smulRight hw).contDiffOn (s := {p : G × (G →L[ℝ] ℝ) | p.1 ≠ 0})
  simp only [normalHessian_def]
  exact ((contDiffOn_const.sub (hn.smul hww)).const_smul R).add
    (hn.smul ((contDiff_snd.smulRight hw).contDiffOn.add (hw.smulRight contDiff_snd).contDiffOn))
    |>.sub (hn4.smul hww)

end SymplecticGeometry

end
