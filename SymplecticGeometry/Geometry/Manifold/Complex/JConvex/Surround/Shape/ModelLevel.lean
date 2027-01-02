/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Attached
public import SymplecticGeometry.LinearAlgebra.BilinearForm.DefiniteSplit

import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import TauCeti.Analysis.Calculus.Morse.NormSq
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Morse.Examples.Saddle
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# The model handle function and the model level

On the model `V = EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)` of
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic`, with shape
coordinates `(s, t) = shape p`, this file studies the quadratic function `b t - a s` and the
level `1 - s + 2 t` built from it, around which the J-convex surrounding is modelled.

* `SymplecticGeometry.modelHandle k m a b`: the model handle function `b t - a s`, which is
  smooth (`SymplecticGeometry.contDiff_modelHandle`). Its Levi form is
  `(b - a) ⟪v₁, w₁⟫ / 2 + b ⟪v₂, w₂⟫` at every point
  (`SymplecticGeometry.leviForm_modelHandle_apply`, from the Levi forms of `s` and `t`), with
  real part `(b - a) |v₁|² / 2 + b |v₂|²` on `(v, v)`
  (`SymplecticGeometry.re_leviForm_modelHandle_apply_self`). For `0 < b`
  and `a < b` it is strictly plurisubharmonic everywhere
  (`SymplecticGeometry.isStrictlyPlurisubharmonicAt_modelHandle`, by the criterion with
  `f' + g' = b - a` and `g' = b`, and its manifold form
  `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_modelHandle`), and so is
  `c + Q ∘ L` for a complex linear isomorphism `L` onto `ℂᵏ × ℂᵐ`
  (`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp`). On a
  bounded set
  its Levi form is then at least a fixed multiple of `max ‖D²(bt - as)‖ ‖D(bt - as)‖ ‖v‖²`
  (`SymplecticGeometry.exists_pos_mul_max_norm_le_re_leviForm_modelHandle`, the case of a
  closed ball of the general bound
  `IsCompact.exists_pos_mul_max_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt`).
  For `0 < a` and `0 < b`, the real splitting
  `SymplecticGeometry.modelHandleSplitting`, `(x + i y, w) ↦ (√a x, √b (y, w))`, built from Tau
  Ceti's `TauCeti.complexEuclideanEquivRealProd`, carries it to Tau Ceti's quadratic model
  `(u, v) ↦ -‖u‖² + ‖v‖²` on `ℝᵏ × (ℝᵏ × ℂᵐ)` (`SymplecticGeometry.modelHandle_eq_comp`). The
  critical data of that model in Tau Ceti's `TauCeti.Geometry.Manifold.Morse.Examples.Saddle`
  and `TauCeti.Analysis.Calculus.Morse.NormSq` then give: its only critical point is `0`
  (`SymplecticGeometry.criticalPoints_modelHandle`, from Tau Ceti's
  `TauCeti.criticalPoints_neg_norm_sq_add_norm_sq` through
  `IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff`), so every `c ≠ 0` is a regular value
  (`SymplecticGeometry.isRegularValue_modelHandle`), it is nondegenerate
  (`SymplecticGeometry.isNondegenerateCriticalPoint_modelHandle_zero`), and its Morse index there
  is `k` (`SymplecticGeometry.manifoldMorseIndex_modelHandle`). Both survive composing on the
  left with `k₁ : ℝ → ℝ`, `C²` at `0`, and reading the function through a local diffeomorphism
  `ψ` with `ψ p = 0`: for `k₁' 0 ≠ 0`, `p` is a nondegenerate critical point of
  `k₁ ∘ (b t - a s) ∘ ψ`
  (`SymplecticGeometry.isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp`), of index `k`
  when `0 < k₁' 0` (`SymplecticGeometry.manifoldMorseIndex_comp_modelHandle_comp`),
  by Tau Ceti's `TauCeti.IsManifoldNondegenerateCriticalPoint.scalar_comp` and
  `TauCeti.manifoldMorseIndex_scalar_comp_of_pos` for `k₁`, and
  `IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
  `IsLocalDiffeomorphAt.manifoldMorseIndex_comp` for `ψ`. The nondegeneracy and index facts at `0`
  follow the proof of
  Tau Ceti's `TauCeti.isMorse_neg_norm_sq_add_norm_sq`, through the change of coordinates
  `TauCeti.IsNondegenerateCriticalPoint.comp` and `TauCeti.morseIndex_comp`. It is a Morse
  function (`SymplecticGeometry.isMorse_modelHandle`), since Tau Ceti's
  `TauCeti.IsMorse.comp_isLocalDiffeomorph` carries the Morse property of the quadratic model
  back along the splitting. Its differential
  at `p = (x + i y, w)` is `v ↦ 2 b (∑ⱼ yⱼ Im v₁ⱼ + Re ⟪w, v₂⟫) - 2 a ∑ⱼ xⱼ Re v₁ⱼ`
  (`SymplecticGeometry.fderiv_modelHandle_apply`), of norm at most `(2 |a| + 4 |b|) ‖p‖`
  (`SymplecticGeometry.norm_fderiv_modelHandle_le`). At a core point `ι₀ y` it vanishes on the
  kernel `iℝᵏ × ℂᵐ` of `π₀` (`SymplecticGeometry.fderiv_modelHandle_modelDisc_apply_eq_zero`),
  and for `g : ℝ → ℝ` that is `C²` there, the Levi form of `g ∘ (b t - a s)` at `ι₀ y` has real
  part zero on a tangent vector `ι₀ x` of the core and a vector of that kernel
  (`SymplecticGeometry.re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero`, through Tau Ceti's
  chain rule `TauCeti.leviForm_scalar_comp_apply`). The differential is linear in `p`:
  `SymplecticGeometry.modelHandleBilin k m a b` is the symmetric bilinear form with
  `B u v = d(bt - as)_u v` (`SymplecticGeometry.modelHandleBilin_comm`), and the function is
  `z ↦ B z z / 2` (`SymplecticGeometry.modelHandleBilin_apply_self`). It is the second derivative
  of the function at every point (`SymplecticGeometry.fderiv_fderiv_modelHandle`). For `0 < a` it
  is negative on the nonzero vectors of the core `ℝᵏ × 0`
  (`SymplecticGeometry.modelHandleBilin_apply_self_neg`), for `0 < b` positive on the nonzero
  vectors of the kernel of `π₀` (`SymplecticGeometry.modelHandleBilin_apply_self_pos`), and it
  pairs these two subspaces to zero (`SymplecticGeometry.modelHandleBilin_apply_eq_zero`). So
  for `0 < a` and `0 < b` it splits definitely along the core and multiplication by `i`,
  where the complement can be taken to be `0 × ℂᵐ`
  (`SymplecticGeometry.hasDefiniteSplit_modelHandleBilin`).
* `SymplecticGeometry.modelLevel k m`: the model level `φ₀ = 1 - s + 2 t`, which is `1` plus the
  model handle function with `a = 1` and `b = 2` (`SymplecticGeometry.modelLevel_eq`), from which
  its smoothness, its differential, its Levi form and its strict plurisubharmonicity follow,
  since adding a constant changes neither the differential nor the Levi form
  (`TauCeti.leviForm_const_add`). It is strictly plurisubharmonic everywhere
  (`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_modelLevel`). Its only critical
  point is `0`
  (`SymplecticGeometry.criticalPoints_modelLevel`), so its differential vanishes nowhere else
  (`SymplecticGeometry.fderiv_modelLevel_ne_zero`), and there it takes the value `1`
  (`SymplecticGeometry.modelLevel_zero`), so its zero level is a J-convex level
  (`SymplecticGeometry.isJConvexLevel_modelLevel`).
  Through `SymplecticGeometry.modelLevel_eq`, its Levi form and its margin on bounded sets are
  those of the model handle function with `a = 1` and `b = 2`.
* `SymplecticGeometry.isJOrthogonallyAttached_model`: the model disc is attached J-orthogonally
  to `{φ₀ ≤ 0}`, the model case of `SymplecticGeometry.IsJOrthogonallyAttached`. Along the disc
  `φ₀ (ι₀ x) = 1 - |x|²` (`SymplecticGeometry.modelLevel_modelDisc`), and the differential of
  `φ₀` there (`SymplecticGeometry.fderiv_modelLevel_apply`) only sees the real parts of the
  first factor, so it vanishes on `i` times the tangent vectors of the disc. It is the
  differential of the model handle function with `a = 1` and any `b`
  (`SymplecticGeometry.fderiv_modelHandle_one_modelDisc`), and radially it is `-2 |x|²`
  (`SymplecticGeometry.fderiv_modelLevel_modelDisc_apply_self`).
* `SymplecticGeometry.isJOrthogonallyAttached_modelLevel_comp_symm`: the same through a partial
  diffeomorphism `Φ` from `V` whose differential is complex linear along the sphere, such as
  the chart of `SymplecticGeometry.exists_modelChart`: `Φ ∘ ι₀` is attached J-orthogonally to
  `{φ₀ ∘ Φ.symm ≤ 0}`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 4 (shapes of `i`-convex hypersurfaces) and §7.9 (discs attached J-orthogonally).
-/

public section

noncomputable section

open Manifold Topology
open scoped ContDiff

namespace SymplecticGeometry

open TauCeti

variable {k m : ℕ}

section Model

variable (k m) in
/-- The **model handle function** `b t - a s` on `ℂᵏ × ℂᵐ`, in the shape coordinates
`s = |x|²` and `t = |y|² + |w|²` of `p = (x + i y, w)`. -/
def modelHandle (a b : ℝ) (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) : ℝ :=
  b * (shape p).2 - a * (shape p).1

theorem modelHandle_def (a b : ℝ) (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandle k m a b p = b * (shape p).2 - a * (shape p).1 :=
  (rfl)

/-- The model handle function vanishes at the origin. -/
@[simp]
theorem modelHandle_apply_zero (a b : ℝ) : modelHandle k m a b 0 = 0 := by
  rw [modelHandle_def, shape_zero]
  simp

/-- For `k = 0` the model handle function is `p ↦ b ‖p‖²`, for every `a`: the coordinate
`s = |x|²` vanishes on `ℂ⁰ × ℂᵐ`. -/
@[simp]
theorem modelHandle_zero_apply (a b : ℝ)
    (p : EuclideanSpace ℂ (Fin 0) × EuclideanSpace ℂ (Fin m)) :
    modelHandle 0 m a b p = b * ‖p‖ ^ 2 := by
  have h : p.1 = 0 := Subsingleton.elim _ _
  simp [modelHandle_def, Prod.norm_def, h]

/-- On the core the model handle function is `-a |x|²`: `modelHandle k m a b (ι₀ x) = -(a ‖x‖²)`.
-/
@[simp]
theorem modelHandle_modelDisc (a b : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    modelHandle k m a b (modelDisc k m x) = -(a * ‖x‖ ^ 2) := by
  simp [modelHandle_def]

/-- The model handle function is smooth. -/
@[fun_prop]
theorem contDiff_modelHandle {n : WithTop ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (modelHandle k m a b) := by
  rw [show modelHandle k m a b = fun p ↦ b * (shape p).2 - a * (shape p).1 from
    funext (modelHandle_def a b)]
  exact (contDiff_const.mul contDiff_shape.snd).sub (contDiff_const.mul contDiff_shape.fst)

/-- For `0 ≤ b`, the model handle function `b t - a s` is at least `-(a s)`. -/
theorem neg_mul_shape_fst_le_modelHandle {a b : ℝ} (hb : 0 ≤ b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    -(a * (shape p).1) ≤ modelHandle k m a b p := by
  rw [modelHandle_def]
  nlinarith [shape_snd_nonneg p]

/-- For `0 ≤ b`, the first shape coordinate `s = |x|²` is positive where the model handle
function `b t - a s` is negative. -/
theorem shape_fst_pos_of_modelHandle_neg {a b : ℝ} (hb : 0 ≤ b)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : modelHandle k m a b p < 0) :
    0 < (shape p).1 := by
  rw [modelHandle_def] at hp
  rcases (shape_fst_nonneg p).lt_or_eq with h | h
  · exact h
  · rw [← h] at hp
    nlinarith [shape_snd_nonneg p]

/-- For `0 ≤ b`, `1` plus the model handle function `b t - s` is positive where `s < 1`. -/
theorem one_add_modelHandle_one_pos {b : ℝ} (hb : 0 ≤ b)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hs : (shape p).1 < 1) :
    0 < 1 + modelHandle k m 1 b p := by
  linarith [neg_mul_shape_fst_le_modelHandle (a := 1) hb p]

open scoped InnerProductSpace in
/-- The differential of the model handle function `b t - a s` at `p = (x + i y, w)`:
`v ↦ 2 b (∑ⱼ yⱼ Im v₁ⱼ + Re ⟪w, v₂⟫) - 2 a ∑ⱼ xⱼ Re v₁ⱼ`. -/
theorem fderiv_modelHandle_apply (a b : ℝ)
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (modelHandle k m a b) p v =
      b * (2 * (∑ j, (p.1 j).im * (v.1 j).im + (⟪p.2, v.2⟫_ℂ).re)) -
        a * (2 * ∑ j, (p.1 j).re * (v.1 j).re) := by
  have hs : Differentiable ℝ fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape q).1 := (contDiff_shape (n := 1)).fst.differentiable one_ne_zero
  have ht : Differentiable ℝ fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape q).2 := (contDiff_shape (n := 1)).snd.differentiable one_ne_zero
  have he : modelHandle k m a b = fun q ↦ b * (shape q).2 - a * (shape q).1 :=
    funext (modelHandle_def a b)
  rw [he, fderiv_fun_sub ((ht p).const_mul b) ((hs p).const_mul a), fderiv_const_mul (ht p),
    fderiv_const_mul (hs p)]
  simp only [sub_apply, smul_apply, smul_eq_mul,
    fderiv_shape_fst_apply, fderiv_shape_snd_apply]

open scoped InnerProductSpace in
/-- The differential of the model handle function grows linearly:
`‖d(bt - as)_p‖ ≤ (2 |a| + 4 |b|) ‖p‖`. -/
theorem norm_fderiv_modelHandle_le (a b : ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ‖fderiv ℝ (modelHandle k m a b) p‖ ≤ (2 * |a| + 4 * |b|) * ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_modelHandle_apply, Real.norm_eq_abs]
  -- The two coordinate sums are real inner products of the real and imaginary parts.
  have h₁ : |∑ j, (p.1 j).re * (v.1 j).re| ≤ ‖p.1‖ * ‖v.1‖ := by
    have hi : ∑ j, (p.1 j).re * (v.1 j).re =
        ⟪EuclideanSpace.reCLM p.1, EuclideanSpace.reCLM v.1⟫_ℝ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hi]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (EuclideanSpace.norm_reCLM_le p.1)
      (EuclideanSpace.norm_reCLM_le v.1) (norm_nonneg _) (norm_nonneg _))
  have h₂ : |∑ j, (p.1 j).im * (v.1 j).im| ≤ ‖p.1‖ * ‖v.1‖ := by
    have hi : ∑ j, (p.1 j).im * (v.1 j).im =
        ⟪EuclideanSpace.imCLM p.1, EuclideanSpace.imCLM v.1⟫_ℝ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hi]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (EuclideanSpace.norm_imCLM_le p.1)
      (EuclideanSpace.norm_imCLM_le v.1) (norm_nonneg _) (norm_nonneg _))
  have h₃ : |(⟪p.2, v.2⟫_ℂ).re| ≤ ‖p.2‖ * ‖v.2‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hp₂ : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hv₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hpv₁ : ‖p.1‖ * ‖v.1‖ ≤ ‖p‖ * ‖v‖ :=
    mul_le_mul hp₁ hv₁ (norm_nonneg _) (norm_nonneg _)
  have hpv₂ : ‖p.2‖ * ‖v.2‖ ≤ ‖p‖ * ‖v‖ :=
    mul_le_mul hp₂ hv₂ (norm_nonneg _) (norm_nonneg _)
  calc |b * (2 * (∑ j, (p.1 j).im * (v.1 j).im + (⟪p.2, v.2⟫_ℂ).re)) -
        a * (2 * ∑ j, (p.1 j).re * (v.1 j).re)|
      ≤ |b| * (2 * (|∑ j, (p.1 j).im * (v.1 j).im| + |(⟪p.2, v.2⟫_ℂ).re|)) +
          |a| * (2 * |∑ j, (p.1 j).re * (v.1 j).re|) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_two]
          gcongr
          exact abs_add_le _ _
        · rw [abs_mul, abs_mul, abs_two]
    _ ≤ |b| * (2 * (‖p‖ * ‖v‖ + ‖p‖ * ‖v‖)) + |a| * (2 * (‖p‖ * ‖v‖)) := by
        gcongr
        · exact h₂.trans hpv₁
        · exact h₃.trans hpv₂
        · exact h₁.trans hpv₁
    _ = (2 * |a| + 4 * |b|) * ‖p‖ * ‖v‖ := by ring

section Bilin

open scoped InnerProductSpace

variable (k m) in
/-- The **bilinear form of the model handle function**: `B u v` is the derivative of
`b t - a s` at `u` in the direction `v`. The function is the quadratic form `z ↦ B z z / 2`
(`SymplecticGeometry.modelHandleBilin_apply_self`). -/
def modelHandleBilin (a b : ℝ) :
    (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fderiv ℝ (modelHandle k m a b)
      map_add' := fun u v ↦ ContinuousLinearMap.ext fun w ↦ by
        rw [add_apply, fderiv_modelHandle_apply, fderiv_modelHandle_apply,
          fderiv_modelHandle_apply]
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Complex.add_im, Complex.add_re,
          inner_add_left, add_mul, Finset.sum_add_distrib, Complex.add_re]
        ring
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun w ↦ by
        have hw : (⟪c • u.2, w.2⟫_ℂ).re = c * (⟪u.2, w.2⟫_ℂ).re := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
            ← RCLike.re_to_complex, RCLike.re_ofReal_mul, RCLike.re_to_complex]
        rw [smul_apply, fderiv_modelHandle_apply, fderiv_modelHandle_apply, Prod.smul_snd, hw]
        simp only [Prod.smul_fst, PiLp.smul_apply, Complex.smul_im, Complex.smul_re, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }

/-- The bilinear form of the model handle function is its derivative. -/
theorem modelHandleBilin_apply (a b : ℝ)
    (u v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleBilin k m a b u v = fderiv ℝ (modelHandle k m a b) u v :=
  (rfl)

/-- The bilinear form of the model handle function is symmetric. -/
theorem modelHandleBilin_comm (a b : ℝ)
    (u v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleBilin k m a b u v = modelHandleBilin k m a b v u := by
  simp only [modelHandleBilin_apply, fderiv_modelHandle_apply, mul_comm (u.1 _).im,
    mul_comm (u.1 _).re]
  rw [← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_re_symm]

/-- The model handle function is half the quadratic form of its bilinear form:
`B z z = 2 (b t - a s)`. -/
theorem modelHandleBilin_apply_self (a b : ℝ)
    (z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleBilin k m a b z z = 2 * modelHandle k m a b z := by
  rw [modelHandleBilin_apply, fderiv_modelHandle_apply, modelHandle_def, shape_fst, shape_snd]
  have h : (⟪z.2, z.2⟫_ℂ).re = ‖z.2‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [h]
  simp only [← sq]
  ring

/-- The bilinear form of the model handle function is its second derivative, at every point. -/
theorem fderiv_fderiv_modelHandle (a b : ℝ)
    (z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (fderiv ℝ (modelHandle k m a b)) z = modelHandleBilin k m a b := by
  have h : fderiv ℝ (modelHandle k m a b) = modelHandleBilin k m a b :=
    funext fun u ↦ ContinuousLinearMap.ext fun v ↦ (modelHandleBilin_apply a b u v).symm
  rw [h, ContinuousLinearMap.fderiv]

/-- For `0 < a`, the bilinear form of the model handle function is negative on the nonzero
vectors of the core `ℝᵏ × 0`. -/
theorem modelHandleBilin_apply_self_neg {a : ℝ} (b : ℝ) (ha : 0 < a)
    {z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ LinearMap.range (modelDisc k m).toLinearMap) (hz0 : z ≠ 0) :
    modelHandleBilin k m a b z z < 0 := by
  obtain ⟨x, rfl⟩ := hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact hz0 (map_zero _)
  rw [ContinuousLinearMap.coe_coe, modelHandleBilin_apply_self, modelHandle_modelDisc]
  have := norm_pos_iff.2 hx
  nlinarith [mul_pos ha (pow_pos this 2)]

/-- For `0 < b`, the bilinear form of the model handle function is positive on the nonzero
vectors `(i y, w)` of the kernel of `π₀`. -/
theorem modelHandleBilin_apply_self_pos (a : ℝ) {b : ℝ} (hb : 0 < b)
    {z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) (hz0 : z ≠ 0) :
    0 < modelHandleBilin k m a b z z := by
  rw [mem_ker_modelDiscProj] at hz
  have hs : (shape z).1 = 0 := by simp [shape_fst, hz]
  have hst := shape_fst_add_shape_snd z
  have hpos : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    by_contra h
    have h1 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.1]
    have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.2]
    exact hz0 (Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2))
  rw [modelHandleBilin_apply_self, modelHandle_def, hs]
  nlinarith [mul_pos hb hpos]

end Bilin

open scoped InnerProductSpace in
/-- The Levi form of the model handle function `b t - a s` on `ℂᵏ × ℂᵐ` is
`(b - a) ⟪v₁, w₁⟫ / 2 + b ⟪v₂, w₂⟫`, at every point. -/
theorem leviForm_modelHandle_apply (a b : ℝ)
    (p v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    leviForm (modelHandle k m a b) p v w =
      ((b - a : ℝ) : ℂ) * ⟪v.1, w.1⟫_ℂ / 2 + (b : ℂ) * ⟪v.2, w.2⟫_ℂ := by
  have he : modelHandle k m a b = b • (fun q ↦ (shape q).2) - a • fun q ↦ (shape q).1 := by
    funext q
    rw [modelHandle_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hs : ContDiffAt ℝ 2 (a • fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape q).1) p := contDiff_shape.fst.contDiffAt.const_smul a
  have ht : ContDiffAt ℝ 2 (b • fun q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      (shape q).2) p := contDiff_shape.snd.contDiffAt.const_smul b
  rw [he, leviForm_sub ht hs, leviForm_smul, leviForm_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, leviForm_shape_fst_apply,
    leviForm_shape_snd_apply]
  push_cast
  ring

/-- The real part of the Levi form of the model handle function `b t - a s` on `v = (v₁, v₂)` is
`(b - a) |v₁|² / 2 + b |v₂|²`, at every point. -/
theorem re_leviForm_modelHandle_apply_self (a b : ℝ)
    (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (leviForm (modelHandle k m a b) p v v).re = (b - a) * ‖v.1‖ ^ 2 / 2 + b * ‖v.2‖ ^ 2 := by
  rw [leviForm_modelHandle_apply, Complex.add_re, Complex.div_ofNat_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]

/-- At a point `ι₀ y` of the core, the differential of the model handle function vanishes on the
kernel of `π₀`, the vectors `n = (n₁, n₂)` whose first component has purely imaginary
coordinates. -/
theorem fderiv_modelHandle_modelDisc_apply_eq_zero (a b : ℝ) (y : EuclideanSpace ℝ (Fin k))
    {n : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hn : n ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
    fderiv ℝ (modelHandle k m a b) (modelDisc k m y) n = 0 := by
  rw [mem_ker_modelDiscProj] at hn
  simp [fderiv_modelHandle_apply, hn]

/-- The bilinear form of the model handle function pairs the core `ℝᵏ × 0` with the kernel of
`π₀` to zero. -/
theorem modelHandleBilin_apply_eq_zero (a b : ℝ)
    {z w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ LinearMap.range (modelDisc k m).toLinearMap)
    (hw : w ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
    modelHandleBilin k m a b z w = 0 := by
  obtain ⟨x, rfl⟩ := hz
  rw [ContinuousLinearMap.coe_coe, modelHandleBilin_apply]
  exact fderiv_modelHandle_modelDisc_apply_eq_zero a b x hw

/-- For `0 < a` and `0 < b`, the bilinear form of the model handle function splits definitely
along the core `ℝᵏ × 0` and multiplication by `i`, where the complement can be taken to be
`0 × ℂᵐ` (`LinearMap.BilinForm.HasDefiniteSplit`). -/
theorem hasDefiniteSplit_modelHandleBilin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (modelHandleBilin k m a b).toBilinForm.HasDefiniteSplit
      (LinearMap.range (modelDisc k m).toLinearMap)
      ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
        Complex.I).restrictScalars ℝ) := by
  have hQ (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      (modelHandleBilin k m a b).toBilinForm.toQuadraticMap v = modelHandleBilin k m a b v v :=
    (LinearMap.BilinMap.toQuadraticMap_apply _ v).trans
      (ContinuousLinearMap.toBilinForm_apply _ v v)
  have hK := (ker_modelDiscProj_eq_map_range_modelDisc_sup_ker_fst (k := k) (m := m)).ge
  refine LinearMap.BilinForm.hasDefiniteSplit_def.2 ⟨LinearMap.ker (LinearMap.fst ℝ _ _),
    fun v hv ↦ ?_, isCompl_range_modelDisc_sup_map_range_modelDisc_ker_fst,
    fun ⟨v, hv⟩ hv0 ↦ ?_, fun ⟨v, hv⟩ hv0 ↦ ?_, fun v hv w hw ↦ ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.fst_apply] at hv ⊢
    simp [hv]
  · rw [QuadraticMap.restrict_apply, neg_apply, neg_pos, hQ]
    exact modelHandleBilin_apply_self_neg b ha hv fun h ↦ hv0 (Subtype.ext h)
  · rw [QuadraticMap.restrict_apply, hQ]
    exact modelHandleBilin_apply_self_pos a hb (hK hv) fun h ↦ hv0 (Subtype.ext h)
  · exact (ContinuousLinearMap.toBilinForm_apply _ v w).trans
      (modelHandleBilin_apply_eq_zero a b hv (hK hw))

/-- At a point `ι₀ y` of the core, for `g : ℝ → ℝ` that is `C²` at the value there, the Levi form
of `g ∘ (b t - a s)` pairs the tangent vector `ι₀ x` of the core with a vector `n` of the kernel
of `π₀` to a purely imaginary number. -/
theorem re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero {g : ℝ → ℝ} (a b : ℝ)
    (x y : EuclideanSpace ℝ (Fin k)) {n : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hg : ContDiffAt ℝ 2 g (modelHandle k m a b (modelDisc k m y)))
    (hn : n ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
    (leviForm (g ∘ modelHandle k m a b) (modelDisc k m y) (modelDisc k m x) n).re = 0 := by
  -- By `leviForm_scalar_comp_apply`, the Levi form of `g ∘ θ`, for `θ = b t - a s`, is `g'` times
  -- that of `θ`, whose real part on `(ι₀ x, n)` is `(b - a) ∑ⱼ xⱼ Re n₁ⱼ / 2 = 0`, plus `g'' / 4`
  -- times the conjugate of `∂θ(ι₀ x)` times `∂θ(n)`, where `∂θ(v) = dθ(v) - i dθ(i v)`. At a core
  -- point `dθ` only sees the real parts of the coordinates of `v₁`, so it vanishes on `n` and on
  -- `i ι₀ x`: the first factor is real and the second purely imaginary.
  have hI : (RCLike.I : ℂ) • modelDisc k m x ∈ LinearMap.ker (modelDiscProj k m).toLinearMap :=
    mem_ker_modelDiscProj.2 fun j ↦ by simp
  rw [leviForm_scalar_comp_apply hg (contDiff_modelHandle a b).contDiffAt,
    StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply,
    fderiv_modelHandle_modelDisc_apply_eq_zero a b y hI,
    fderiv_modelHandle_modelDisc_apply_eq_zero a b y hn, leviForm_modelHandle_apply]
  rw [mem_ker_modelDiscProj] at hn
  simp [PiLp.inner_apply, Complex.mul_re, RCLike.I_to_complex, hn]

/-- For `0 < b` and `a < b`, the model handle function `b t - a s` is strictly plurisubharmonic
at every point of `ℂᵏ × ℂᵐ`, as a function on a complex vector space. -/
theorem isStrictlyPlurisubharmonicAt_modelHandle {a b : ℝ} (hb : 0 < b) (hab : a < b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsStrictlyPlurisubharmonicAt (modelHandle k m a b) p := by
  have h := isStrictlyPlurisubharmonicAt_shape (f := fun s ↦ -a * s)
    (g := fun t ↦ b * t) (p := p) (by fun_prop) (by fun_prop)
    (by simp [iteratedDeriv_succ]; linarith) (fun _ ↦ by simp [iteratedDeriv_succ]; linarith)
  have he : modelHandle k m a b = fun q ↦ -a * (shape q).1 + b * (shape q).2 := by
    funext q
    rw [modelHandle_def]
    ring
  rwa [he]

/-- For `0 < b` and `a < b`, the model handle function `b t - a s` is strictly plurisubharmonic
at every point of `ℂᵏ × ℂᵐ`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_modelHandle {a b : ℝ} (hb : 0 < b) (hab : a < b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsManifoldStrictlyPlurisubharmonicAt (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelHandle k m a b) p :=
  isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2 <|
    isStrictlyPlurisubharmonicAt_modelHandle hb hab p

/-- For `0 < b`, `a < b`, a constant `c` and a complex linear isomorphism `L : E ≃ ℂᵏ × ℂᵐ`, the
function `y ↦ c + Q (L y)`, with `Q` the model handle function `b t - a s`, is strictly
plurisubharmonic at every point of `E`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℝ)
    (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {a b : ℝ} (hb : 0 < b)
    (hab : a < b) (z : E) :
    IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ c + modelHandle k m a b (L y)) z := by
  rw [isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt,
    isStrictlyPlurisubharmonicAt_const_add_iff]
  exact (isStrictlyPlurisubharmonicAt_modelHandle hb hab (L z)).comp
    (contDiff_modelHandle a b).contDiffAt L.contDiff.contDiffAt
    (by rw [L.fderiv]; exact L.injective)

/-- **The margin of the model handle function on bounded sets.** For `0 < b`, `a < b` and every
`R`, there is `c > 0` such that at every point `p` with `‖p‖ ≤ R` the real part of the Levi form
of `Ψ = b t - a s` on `v` is at least `c max ‖D²Ψ p‖ ‖DΨ p‖ ‖v‖²`. -/
theorem exists_pos_mul_max_norm_le_re_leviForm_modelHandle {a b : ℝ} (hb : 0 < b) (hab : a < b)
    (R : ℝ) :
    ∃ c > 0, ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), ‖p‖ ≤ R → ∀ v,
      c * max ‖fderiv ℝ (fderiv ℝ (modelHandle k m a b)) p‖ ‖fderiv ℝ (modelHandle k m a b) p‖ *
        ‖v‖ ^ 2 ≤ (leviForm (modelHandle k m a b) p v v).re := by
  have hK := isCompact_closedBall (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) R
  simpa only [mem_closedBall_zero_iff] using
    hK.exists_pos_mul_max_norm_le_re_leviForm_of_isStrictlyPlurisubharmonicAt
      (fun _ _ ↦ (contDiff_modelHandle a b).contDiffAt)
      fun p _ ↦ isStrictlyPlurisubharmonicAt_modelHandle hb hab p

/-- The real splitting `(x + i y, w) ↦ (√a x, √b (y, w))` of `ℂᵏ × ℂᵐ` as `ℝᵏ × (ℝᵏ × ℂᵐ)`, the
second factor with its `L²` norm, for `0 < a` and `0 < b`. It carries the model handle function
`b t - a s` to Tau Ceti's quadratic model `(u, v) ↦ -‖u‖² + ‖v‖²`
(`SymplecticGeometry.modelHandle_eq_comp`). -/
def modelHandleSplitting {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  (((complexEuclideanEquivRealProd (Fin k)).prodCongr (.refl ℝ _)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
    ((ContinuousLinearEquiv.smulLeft (Real.sqrtUnit ha)).prodCongr
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.trans
        (ContinuousLinearEquiv.smulLeft (Real.sqrtUnit hb))))

theorem modelHandleSplitting_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleSplitting ha hb p = (√a • modelDiscProj k m p,
        √b • WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ (p.1 j).im, p.2)) := by
  ext j
  · simp [modelHandleSplitting, Units.smul_def]
  · apply WithLp.ofLp_injective
    ext j <;> simp [modelHandleSplitting, Units.smul_def]

/-- For `0 < a` and `0 < b`, the model handle function `b t - a s` is Tau Ceti's quadratic model
`(u, v) ↦ -‖u‖² + ‖v‖²` read through the splitting `modelHandleSplitting`. -/
theorem modelHandle_eq_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    modelHandle k m a b = (fun z ↦ -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∘ modelHandleSplitting ha hb := by
  funext p
  rw [Function.comp_apply, modelHandleSplitting_apply, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, WithLp.prod_norm_sq_eq_of_L2, modelHandle_def,
    shape_fst, shape_snd]
  simp [EuclideanSpace.real_norm_sq_eq]
  ring

/-- The differential of the splitting is invertible at every point. -/
private theorem isInvertible_fderiv_modelHandleSplitting {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (fderiv ℝ (modelHandleSplitting ha hb) p).IsInvertible := by
  simp [ContinuousLinearEquiv.fderiv]

/-- For `0 < a` and `0 < b`, the only critical point of the model handle function `b t - a s` on
`ℂᵏ × ℂᵐ` is `0`. -/
theorem criticalPoints_modelHandle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    criticalPoints 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelHandle k m a b) = {0} := by
  ext p
  have h := ((modelHandleSplitting ha hb).toDiffeomorph.isLocalDiffeomorph p
    ).mem_criticalPoints_comp_iff (by simp) (f := fun z ↦ -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  rw [ContinuousLinearEquiv.coe_toDiffeomorph, criticalPoints_neg_norm_sq_add_norm_sq] at h
  rw [modelHandle_eq_comp ha hb, h]
  simp

/-- For `0 < a` and `0 < b`, every nonzero `c` is a regular value of the model handle function
`b t - a s` on `ℂᵏ × ℂᵐ`. -/
theorem isRegularValue_modelHandle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ) (modelHandle k m a b) c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints, criticalPoints_modelHandle ha hb,
    Set.image_singleton, modelHandle_apply_zero, Set.mem_singleton_iff]
  exact hc

/-- The point `0` is a nondegenerate critical point of Tau Ceti's quadratic model
`(u, v) ↦ -‖u‖² + ‖v‖²`, written at the image of `0` under the splitting. -/
private theorem isNondegenerateCriticalPoint_modelHandleSplitting_zero {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IsNondegenerateCriticalPoint (fun z : EuclideanSpace ℝ (Fin k) ×
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℂ (Fin m)) ↦ -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      (modelHandleSplitting ha hb 0) := by
  rw [map_zero]
  exact isNondegenerateCriticalPoint_neg_norm_sq_add_norm_sq

/-- For `0 < a` and `0 < b`, the point `0` is a nondegenerate critical point of the model handle
function `b t - a s` on `ℂᵏ × ℂᵐ`. -/
theorem isNondegenerateCriticalPoint_modelHandle_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNondegenerateCriticalPoint (modelHandle k m a b) 0 := by
  rw [modelHandle_eq_comp ha hb]
  exact (isNondegenerateCriticalPoint_modelHandleSplitting_zero ha hb).comp
    (modelHandleSplitting ha hb).contDiff.contDiffAt
    (isInvertible_fderiv_modelHandleSplitting ha hb 0)

/-- For `0 < a` and `0 < b`, the model handle function `b t - a s` is a Morse function on
`ℂᵏ × ℂᵐ`: its only critical point, `0`, is nondegenerate. -/
theorem isMorse_modelHandle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMorse 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelHandle k m a b) := by
  rw [modelHandle_eq_comp ha hb]
  exact (isMorse_neg_norm_sq_add_norm_sq (E := EuclideanSpace ℝ (Fin k))
    (F := WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℂ (Fin m))))
    |>.comp_isLocalDiffeomorph (modelHandleSplitting ha hb).toDiffeomorph.isLocalDiffeomorph

/-- For `0 < a` and `0 < b`, the critical point `0` of the model handle function `b t - a s` on
`ℂᵏ × ℂᵐ` has Morse index `k`. -/
theorem manifoldMorseIndex_modelHandle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    manifoldMorseIndex 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelHandle k m a b) 0 = k := by
  have hq := isNondegenerateCriticalPoint_modelHandleSplitting_zero (k := k) (m := m) ha hb
  rw [manifoldMorseIndex_modelSpace, modelHandle_eq_comp ha hb,
    morseIndex_comp hq.contDiffAt (modelHandleSplitting ha hb).contDiff.contDiffAt
      hq.fderiv_eq_zero (isInvertible_fderiv_modelHandleSplitting ha hb 0),
    morseIndex_neg_norm_sq_add_norm_sq, finrank_euclideanSpace_fin]

/-- For `0 < a` and `0 < b`, let `ψ` be a `C^n` local diffeomorphism at `p`, `2 ≤ n`, from a
boundaryless manifold `M` to `ℂᵏ × ℂᵐ`, with `ψ p = 0`, and let `k₁ : ℝ → ℝ` be `C²` at `0` with
`k₁' 0 ≠ 0`. Then `p` is a nondegenerate critical point of `k₁ ∘ (b t - a s) ∘ ψ`. -/
theorem isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} {ψ : M → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} {p : M}
    (hψ : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) n ψ p)
    (hn : 2 ≤ n) (hψp : ψ p = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k₁ : ℝ → ℝ}
    (hk₁ : ContDiffAt ℝ 2 k₁ 0) (hk₁' : deriv k₁ 0 ≠ 0) :
    IsManifoldNondegenerateCriticalPoint I (k₁ ∘ modelHandle k m a b ∘ ψ) p := by
  have h0 : (modelHandle k m a b ∘ ψ) p = 0 := by simp [hψp]
  have hq : IsManifoldNondegenerateCriticalPoint I (modelHandle k m a b ∘ ψ) p := by
    refine (hψ.isManifoldNondegenerateCriticalPoint_comp_iff hn).2 ?_
    rw [hψp, isManifoldNondegenerateCriticalPoint_modelSpace_iff]
    exact isNondegenerateCriticalPoint_modelHandle_zero ha hb
  exact hq.scalar_comp (by rwa [h0]) (by rwa [h0])

/-- For `0 < a` and `0 < b`, let `ψ` be a `C^n` local diffeomorphism at `p`, `2 ≤ n`, from a
boundaryless manifold `M` to `ℂᵏ × ℂᵐ`, with `ψ p = 0`, and let `k₁ : ℝ → ℝ` be `C²` at `0` with
`0 < k₁' 0`. Then the critical point `p` of `k₁ ∘ (b t - a s) ∘ ψ` has Morse index `k`. -/
theorem manifoldMorseIndex_comp_modelHandle_comp
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} {ψ : M → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} {p : M}
    (hψ : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) n ψ p)
    (hn : 2 ≤ n) (hψp : ψ p = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k₁ : ℝ → ℝ}
    (hk₁ : ContDiffAt ℝ 2 k₁ 0) (hk₁' : 0 < deriv k₁ 0) :
    manifoldMorseIndex I (k₁ ∘ modelHandle k m a b ∘ ψ) p = k := by
  have h0 : (modelHandle k m a b ∘ ψ) p = 0 := by simp [hψp]
  have hq : IsManifoldNondegenerateCriticalPoint
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelHandle k m a b) (ψ p) := by
    rw [hψp, isManifoldNondegenerateCriticalPoint_modelSpace_iff]
    exact isNondegenerateCriticalPoint_modelHandle_zero ha hb
  have hq' := (hψ.isManifoldNondegenerateCriticalPoint_comp_iff hn).2 hq
  rw [manifoldMorseIndex_scalar_comp_of_pos hq'.contMDiffAt (by rwa [h0]) hq'.mem_criticalPoints
      (by rwa [h0]), hψ.manifoldMorseIndex_comp hn hq.contMDiffAt hq.mem_criticalPoints, hψp,
    manifoldMorseIndex_modelHandle ha hb]

variable (k m) in
/-- The **model level** `φ₀ = 1 - s + 2 t` on `ℂᵏ × ℂᵐ`, in the shape coordinates `s = |x|²` and
`t = |y|² + |w|²` of `p = (x + i y, w)`. -/
def modelLevel (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) : ℝ :=
  1 - (shape p).1 + 2 * (shape p).2

theorem modelLevel_def (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelLevel k m p = 1 - (shape p).1 + 2 * (shape p).2 :=
  (rfl)

/-- The model level is `1` plus the model handle function with `a = 1` and `b = 2`. -/
theorem modelLevel_eq : modelLevel k m = fun p ↦ 1 + modelHandle k m 1 2 p := by
  funext p
  rw [modelLevel_def, modelHandle_def]
  ring

/-- The model level is smooth. -/
theorem contDiff_modelLevel {n : WithTop ℕ∞} : ContDiff ℝ n (modelLevel k m) := by
  rw [modelLevel_eq]
  exact contDiff_const.add (contDiff_modelHandle 1 2)

/-- The model level is strictly plurisubharmonic at every point of `ℂᵏ × ℂᵐ`, as a function on a
complex vector space. -/
theorem isStrictlyPlurisubharmonicAt_modelLevel
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsStrictlyPlurisubharmonicAt (modelLevel k m) p := by
  rw [modelLevel_eq, isStrictlyPlurisubharmonicAt_const_add_iff]
  exact isStrictlyPlurisubharmonicAt_modelHandle two_pos one_lt_two p

/-- The model level is strictly plurisubharmonic at every point of `ℂᵏ × ℂᵐ`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_modelLevel
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsManifoldStrictlyPlurisubharmonicAt (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelLevel k m) p :=
  isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2 <|
    isStrictlyPlurisubharmonicAt_modelLevel p

/-- The only critical point of the model level on `ℂᵏ × ℂᵐ` is `0`. -/
theorem criticalPoints_modelLevel :
    criticalPoints 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelLevel k m) = {0} := by
  rw [← criticalPoints_modelHandle one_pos two_pos]
  ext p
  simp only [mem_criticalPoints_iff_fderiv_eq_zero, modelLevel_eq, fderiv_const_add]

/-- The model level takes the value `1` at the origin. -/
@[simp]
theorem modelLevel_zero : modelLevel k m 0 = 1 := by
  simp [modelLevel_eq]

/-- The model level `1 - s + 2 t` is positive where `s < 1`. -/
theorem modelLevel_pos {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hs : (shape p).1 < 1) : 0 < modelLevel k m p := by
  rw [modelLevel_eq]
  exact one_add_modelHandle_one_pos two_pos.le hs

/-- **The model level is a J-convex level**: `0` is a regular value of `φ₀ = 1 - s + 2 t` on
`ℂᵏ × ℂᵐ`, and `φ₀` is strictly plurisubharmonic on its zero level. -/
theorem isJConvexLevel_modelLevel :
    IsJConvexLevel (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelLevel k m) 0 := by
  refine ⟨isRegularValue_iff_notMem_image_criticalPoints.2 ?_,
    fun p _ ↦ isManifoldStrictlyPlurisubharmonicAt_modelLevel p⟩
  rintro ⟨p, hp, hp0⟩
  rw [criticalPoints_modelLevel, Set.mem_singleton_iff] at hp
  subst hp
  rw [modelLevel_zero] at hp0
  exact one_ne_zero hp0

/-- On the model disc, the model level is `φ₀ (ι₀ x) = 1 - |x|²`. -/
theorem modelLevel_modelDisc (x : EuclideanSpace ℝ (Fin k)) :
    modelLevel k m (modelDisc k m x) = 1 - ‖x‖ ^ 2 := by
  simp [modelLevel_def]

open scoped InnerProductSpace in
/-- The differential of the model level `φ₀ = 1 - s + 2 t` at `p = (x + i y, w)` is
`v ↦ -2 ∑ⱼ xⱼ Re v₁ⱼ + 4 (∑ⱼ yⱼ Im v₁ⱼ + Re ⟪w, v₂⟫)`. -/
theorem fderiv_modelLevel_apply (p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    fderiv ℝ (modelLevel k m) p v = -(2 * ∑ j, (p.1 j).re * (v.1 j).re) +
      2 * (2 * (∑ j, (p.1 j).im * (v.1 j).im + (⟪p.2, v.2⟫_ℂ).re)) := by
  rw [modelLevel_eq, fderiv_const_add, fderiv_modelHandle_apply]
  ring

/-- On the core, the model handle function `modelHandle k m 1 b` and the model level
`modelLevel k m` have the same differential: both are `-ds` there, as the coordinate `t` and its
differential vanish on the core. -/
theorem fderiv_modelHandle_one_modelDisc (b : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (modelHandle k m 1 b) (modelDisc k m x) =
      fderiv ℝ (modelLevel k m) (modelDisc k m x) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [fderiv_modelLevel_apply, fderiv_modelHandle_apply]
  simp

/-- At a point `ι₀ x` of the core, the radial derivative of the model level is `-2 ‖x‖²`. -/
theorem fderiv_modelLevel_modelDisc_apply_self (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (modelLevel k m) (modelDisc k m x) (modelDisc k m x) = -2 * ‖x‖ ^ 2 := by
  rw [fderiv_modelLevel_apply]
  simp [← sq, ← EuclideanSpace.real_norm_sq_eq]

/-- Away from the origin, the differential of the model level does not vanish. -/
theorem fderiv_modelLevel_ne_zero {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ≠ 0) : fderiv ℝ (modelLevel k m) p ≠ 0 := by
  intro h
  have := mem_criticalPoints_iff_fderiv_eq_zero.2 h
  rw [criticalPoints_modelLevel] at this
  exact hp this

/-- **The model of a J-orthogonally attached disc.** The model disc `ι₀ : x ↦ (x, 0)` of
`ℂᵏ × ℂᵐ` is attached J-orthogonally to the domain `{φ₀ ≤ 0}` of the model level
`φ₀ = 1 - |x|² + 2 (|y|² + |w|²)`, at `p = (x + i y, w)`. -/
theorem isJOrthogonallyAttached_model :
    IsJOrthogonallyAttached (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (modelLevel k m) (modelDisc k m) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x _ v ↦ ?_⟩
  · rw [modelLevel_modelDisc]
    nlinarith [norm_nonneg x]
  · rw [modelLevel_modelDisc, hx]
    norm_num
  · -- The radial derivative is `-2 |x|²`.
    have key : mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
        (modelLevel k m) (modelDisc k m x) (modelDisc k m x) = -2 := by
      refine (mvfderiv_eq_fderiv_apply _ _ _).trans
        ((fderiv_modelLevel_modelDisc_apply_self x).trans ?_)
      simp [hx]
    rw [mfderiv_modelDisc]
    exact key.trans_lt (by norm_num)
  · -- The differential at `ι₀ x` only sees the real parts of the first factor.
    have key : mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
        (modelLevel k m) (modelDisc k m x) (Complex.I • modelDisc k m v) = 0 := by
      refine (mvfderiv_eq_fderiv_apply _ _ _).trans ((fderiv_modelLevel_apply _ _).trans ?_)
      simp
    rw [mfderiv_modelDisc]
    exact key

/-- **The model carried through a chart.** Let `Φ` be a partial diffeomorphism from `ℂᵏ × ℂᵐ`
to a complex manifold `M`, defined on the model disc `ι₀ (closedBall 0 1)`, whose differential
commutes with multiplication by `i` at the points of the boundary sphere. Then `Φ ∘ ι₀` is
attached J-orthogonally to the domain `{φ₀ ∘ Φ.symm ≤ 0}` of the model level read through `Φ`. -/
theorem isJOrthogonallyAttached_modelLevel_comp_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
    (hn : n ≠ 0) (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M n)
    (hsrc : modelDisc k m '' Metric.closedBall 0 1 ⊆ Φ.source)
    (hI : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 →
      ∀ v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
          (modelDisc k m x) (Complex.I • v) =
        Complex.I • (show E from mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
          𝓘(ℝ, E) Φ (modelDisc k m x) v)) :
    IsJOrthogonallyAttached E (modelLevel k m ∘ Φ.symm) (Φ ∘ modelDisc k m) :=
  isJOrthogonallyAttached_model.map_partialDiffeomorph hn Φ hsrc hI

end Model

end SymplecticGeometry

end
