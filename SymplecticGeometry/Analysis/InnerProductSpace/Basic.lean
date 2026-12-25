/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-!
# Inner products: bounds on balls, complex scalars, quotients on a line

Facts about inner product spaces that complement Mathlib's
`Mathlib.Analysis.InnerProductSpace.Basic`.

* `mul_norm_le_of_abs_inner_add_le`: if the affine function `z ↦ ⟪z, w⟫ + c` is bounded in
  absolute value by `R` on the closed ball of radius `r ≥ 0` about `0`, then `r ‖w‖ ≤ R`.
  It follows from Tau Ceti's `StrongDual.re_apply_add_mul_norm_le_iff`, applied to the
  functionals `⟪·, w⟫` and `⟪·, -w⟫`, whose norms are `‖w‖`.
* `real_inner_complex_smul_right`, `real_inner_complex_smul_self`,
  `real_inner_I_smul_complex_smul`, `real_inner_complex_smul_complex_smul`: on a complex normed
  space whose norm comes from a real inner product, such as a fibre of a Hermitian vector bundle,
  `⟪u, c • v⟫ = re c * ⟪u, v⟫ - im c * ⟪i • u, v⟫`, `⟪c • u, u⟫ = re c * ‖u‖ ^ 2`,
  `⟪i • u, c • u⟫ = im c * ‖u‖ ^ 2` and `⟪c • u, c • v⟫ = ‖c‖ ^ 2 * ⟪u, v⟫`.
  They complement Mathlib's `real_inner_smul_self_left` and `real_inner_I_smul_self`, which is
  stated only for the real inner product `Inner.rclikeToReal`, and Tau Ceti's
  `TauCeti.real_inner_smul_smul`, which needs a complex inner product. Multiplication by `i` is the
  orthogonal almost complex structure `TauCeti.AlmostComplexStructure.ofComplexModule`
  (Tau Ceti's `real_inner_ofComplexModule_ofComplexModule`). The proofs of the first three rest
  on Tau Ceti's `TauCeti.real_inner_I_smul_left`,
  `TauCeti.AlmostComplexStructure.inner_apply_self` and
  `Complex.re_smul_add_im_smul`. `real_inner_complex_smul_complex_smul` is Tau Ceti's
  `LinearMap.inner_map_map_of_norm_map_eq_mul` applied to multiplication by `c`, stated for
  `c • u` and `c • v` on a space whose inner product is only real.
* `norm_add_I_smul_eq_norm_sub_I_smul`: on such a space of complex dimension one, if `a` and `b`
  are orthogonal to a nonzero `u`, then `‖a + i • b‖ = ‖a - i • b‖`.
* `eq_I_mul_real_inner_smul_of_real_inner_eq_zero`: on such a space of complex dimension one, a
  vector `w` orthogonal to a unit vector `u` is `(i ⟪i • u, w⟫) • u`.
* `eq_real_inner_smul_add_real_inner_I_smul_smul`: on such a space of complex dimension one,
  `u` and `i • u` form a real orthonormal basis for a unit vector `u`, so every vector is
  `w = ⟪u, w⟫ • u + ⟪i • u, w⟫ • i • u`. It is Tau Ceti's
  `Orthonormal.eq_inner_smul_add_inner_smul` for the orthonormal pair `u`, `i • u` of
  `TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id`, in real dimension two.
* `real_inner_I_smul_smul_add_smul`: for a vector `u` and real numbers `a`, `b`, `c`, `d`,
  `⟪i • (a • u + b • i • u), c • u + d • i • u⟫ = (a * d - b * c) * ‖u‖ ^ 2`; for a unit vector
  `u`, this is the area form in the real orthonormal pair `u`, `i • u`.
* `one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub`: if `‖p + q‖ ≤ κ ‖p - q‖`, then
  `(1 - κ²) (‖p‖² + ‖q‖²) ≤ 2 (1 + κ²) ⟪p, -q⟫`. It is the linear algebra behind the pointwise
  estimate in the proof of Lemma 12 of [Giroux2017], Section B. Like Mathlib's `norm_add_sq_real`,
  it lies in the root namespace.
* `inner_div_norm_sq_smul_of_finrank_eq_one`, `inner_div_norm_sq_eq_inv_of_finrank_eq_one` and
  `norm_inner_div_norm_sq_of_finrank_eq_one`: in an inner product space of dimension one over
  `ℝ` or `ℂ`, the scalar `⟪v, w⟫ / ‖v‖ ^ 2` is the quotient of `w` by `v`. For `v ≠ 0` it is the
  scalar `c` with `c • v = w` (Mathlib's `Submodule.starProjection_singleton`, for a line that
  is the whole space), exchanging `v` and `w` inverts it, and its norm is `‖w‖ / ‖v‖`.
  They lie in the root namespace too. On the scalar field itself, `RCLike.inner_div_norm_sq`
  says that this quotient is `w / v`. In such a space, `inner_eq_zero_iff_of_finrank_eq_one`
  says that `⟪v, w⟫ = 0` for a nonzero `v` only when `w = 0`, and
  `vecCons_inner_ne_zero_iff_of_finrank_eq_one` says the same for the pair of inner products of
  `v` with the components of a pair.
* `LinearIsometryEquiv.inner_symm_one_left`: a linear isometry `e` of an inner product space onto
  its scalar field is `v ↦ ⟪e.symm 1, v⟫`.
* `ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero`: on a complex inner product
  space, multiplication by `i` is skew for `Im ⟪·, ·⟫`, so adding a real multiple of
  `Complex.I • ContinuousLinearMap.id ℝ F` to a map that is skew for `Im ⟪·, ·⟫` keeps it so.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

section NormAddLeMulNormSub

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In a real inner product space, if `‖p + q‖ ≤ κ ‖p - q‖`, then
`(1 - κ²) (‖p‖² + ‖q‖²) ≤ 2 (1 + κ²) ⟪p, -q⟫`. No sign condition on `κ` is needed: for `κ < 0` the
hypothesis forces `p = q = 0`. -/
theorem one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub {p q : F} {κ : ℝ}
    (h : ‖p + q‖ ≤ κ * ‖p - q‖) :
    (1 - κ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) ≤ 2 * (1 + κ ^ 2) * ⟪p, -q⟫ := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_add_sq_real, norm_sub_sq_real] at h2
  rw [inner_neg_right]
  linarith

end NormAddLeMulNormSub

section FinrankEqOne

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an inner product space of dimension one, a vector `w` is `(⟪v, w⟫ / ‖v‖ ^ 2) • v` for every
nonzero `v`. -/
theorem inner_div_norm_sq_smul_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) {v : E}
    (hv : v ≠ 0) (w : E) : (inner 𝕜 v w / (‖v‖ : 𝕜) ^ 2) • v = w := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).1 h w
  have hv2 : (‖v‖ : 𝕜) ^ 2 ≠ 0 := by simpa using hv
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_div_cancel_right₀ _ hv2]

/-- In an inner product space of dimension one, a vector `w` is orthogonal to a nonzero vector `v`
only when it is `0`. -/
theorem inner_eq_zero_iff_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) {v : E} (hv : v ≠ 0)
    {w : E} : inner 𝕜 v w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, inner_zero_right]⟩
  rw [← inner_div_norm_sq_smul_of_finrank_eq_one h hv w, hw, zero_div, zero_smul]

/-- In an inner product space of dimension one, the inner products `⟪v, w.1⟫` and `⟪v, w.2⟫` of a
nonzero vector `v` with the two components of a pair `w` both vanish only when `w = 0`. -/
theorem vecCons_inner_ne_zero_iff_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) {v : E}
    (hv : v ≠ 0) {w : E × E} : ![inner 𝕜 v w.1, inner 𝕜 v w.2] ≠ 0 ↔ w ≠ 0 := by
  simp only [ne_eq, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true,
    inner_eq_zero_iff_of_finrank_eq_one h hv, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- In an inner product space of dimension one, the quotient `⟪w, v⟫ / ‖w‖ ^ 2` of `v` by `w` is
the inverse of the quotient `⟪v, w⟫ / ‖v‖ ^ 2` of `w` by `v`. Both are `0` when `v` or `w`
is `0`. -/
theorem inner_div_norm_sq_eq_inv_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) (v w : E) :
    inner 𝕜 w v / (‖w‖ : 𝕜) ^ 2 = (inner 𝕜 v w / (‖v‖ : 𝕜) ^ 2)⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hq : (inner 𝕜 w v / (‖w‖ : 𝕜) ^ 2 * (inner 𝕜 v w / (‖v‖ : 𝕜) ^ 2)) • v = (1 : 𝕜) • v := by
    rw [mul_smul, inner_div_norm_sq_smul_of_finrank_eq_one h hv,
      inner_div_norm_sq_smul_of_finrank_eq_one h hw, one_smul]
  exact eq_inv_of_mul_eq_one_left (smul_left_injective 𝕜 hv hq)

/-- In an inner product space of dimension one, the norm of the quotient `⟪v, w⟫ / ‖v‖ ^ 2` of
`w` by `v` is `‖w‖ / ‖v‖`. Both are `0` when `v = 0`. -/
theorem norm_inner_div_norm_sq_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) (v w : E) :
    ‖inner 𝕜 v w / (‖v‖ : 𝕜) ^ 2‖ = ‖w‖ / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  conv_rhs => rw [← inner_div_norm_sq_smul_of_finrank_eq_one h hv w]
  rw [norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hv)]

/-- On the scalar field `𝕜` itself, the quotient `⟪a, b⟫ / ‖a‖ ^ 2` of `b` by `a` is `b / a`.
Both are `0` when `a = 0`. -/
theorem RCLike.inner_div_norm_sq (a b : 𝕜) : inner 𝕜 a b / (‖a‖ : 𝕜) ^ 2 = b / a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [eq_div_iff ha, ← smul_eq_mul]
  exact inner_div_norm_sq_smul_of_finrank_eq_one (Module.finrank_self 𝕜) ha b

end FinrankEqOne

section IsometryOntoScalars

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a linear isometry `e` of an inner product space onto its scalar field, `e v` is the inner
product of the vector `e.symm 1` with `v`. The inner product is conjugate-linear in its first
argument, so `e.symm 1` comes first. -/
theorem LinearIsometryEquiv.inner_symm_one_left (e : E ≃ₗᵢ[𝕜] 𝕜) (v : E) :
    inner 𝕜 (e.symm 1) v = e v := by
  rw [← e.inner_map_map, e.apply_symm_apply]
  simp

end IsometryOntoScalars

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `|⟪z, w⟫ + c| ≤ R` for every `z` in the closed ball of radius `r ≥ 0` about `0`, then
`r ‖w‖ ≤ R`. -/
theorem mul_norm_le_of_abs_inner_add_le {w : E} {c r R : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ Metric.closedBall (0 : E) r, |inner ℝ z w + c| ≤ R) :
    r * ‖w‖ ≤ R := by
  have h1 := (StrongDual.re_apply_add_mul_norm_le_iff (𝕜 := ℝ) (f := innerSL ℝ w) (x := 0)
    (u := R - c) hr).2 fun y hy ↦ by
      simpa [real_inner_comm] using
        (by linarith [(abs_le.1 (h y hy)).2] : inner ℝ y w ≤ R - c)
  have h2 := (StrongDual.re_apply_add_mul_norm_le_iff (𝕜 := ℝ) (f := innerSL ℝ (-w)) (x := 0)
    (u := R + c) hr).2 fun y hy ↦ by
      simpa [real_inner_comm, inner_neg_right] using
        (by linarith [(abs_le.1 (h y hy)).1] : -inner ℝ y w ≤ R + c)
  simp at h1 h2
  linarith

section ComplexScalars

open scoped RealInnerProductSpace
open TauCeti.AlmostComplexStructure

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedSpace ℂ L]

variable [IsScalarTower ℝ ℂ L]

/-- In a complex normed space whose norm comes from a real inner product, the real inner product
of `u` with `c • v` is `re c * ⟪u, v⟫ - im c * ⟪i • u, v⟫`. -/
theorem real_inner_complex_smul_right (c : ℂ) (u v : L) :
    ⟪u, c • v⟫ = c.re * ⟪u, v⟫ - c.im * ⟪Complex.I • u, v⟫ := by
  rw [← Complex.re_smul_add_im_smul c v, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, TauCeti.real_inner_I_smul_left
      fun x y ↦ by simpa using real_inner_ofComplexModule_ofComplexModule x y]
  ring

/-- In a complex normed space whose norm comes from a real inner product, the real inner product
of `c • u` with `u` is `re c * ‖u‖ ^ 2`. -/
theorem real_inner_complex_smul_self (c : ℂ) (u : L) : ⟪c • u, u⟫ = c.re * ‖u‖ ^ 2 := by
  have h : ⟪Complex.I • u, u⟫ = 0 := by
    simpa using (ofComplexModule L).inner_apply_self real_inner_ofComplexModule_ofComplexModule u
  rw [real_inner_comm, real_inner_complex_smul_right, real_inner_self_eq_norm_sq, h, mul_zero,
    sub_zero]

/-- In a complex normed space whose norm comes from a real inner product, the real inner product
of `i • u` with `c • u` is `im c * ‖u‖ ^ 2`. -/
theorem real_inner_I_smul_complex_smul (c : ℂ) (u : L) :
    ⟪Complex.I • u, c • u⟫ = c.im * ‖u‖ ^ 2 := by
  rw [real_inner_comm, show c • u = (c * -Complex.I) • Complex.I • u by
    rw [smul_smul, mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one],
    real_inner_complex_smul_self, norm_smul, Complex.norm_I, one_mul]
  simp

/-- In a complex normed space whose norm comes from a real inner product, multiplying both
vectors by a complex number `c` multiplies their real inner product by `‖c‖ ^ 2`. -/
theorem real_inner_complex_smul_complex_smul (c : ℂ) (u v : L) :
    ⟪c • u, c • v⟫ = ‖c‖ ^ 2 * ⟪u, v⟫ := by
  simpa using (DistribSMul.toLinearMap ℝ L c).inner_map_map_of_norm_map_eq_mul
    (c := ‖c‖) (norm_smul c) u v

/-- Let `L` be a complex line whose norm comes from a real inner product. If `a` and `b` are both
orthogonal to a nonzero `u`, then `‖a + i • b‖ = ‖a - i • b‖`: both are imaginary multiples of
`u`, `a = i α • u` and `b = i β • u` with `α`, `β` real, and `|i α - β| = |i α + β|`. -/
theorem norm_add_I_smul_eq_norm_sub_I_smul (hL : Module.finrank ℂ L = 1) {u a b : L}
    (hu : u ≠ 0) (ha : ⟪a, u⟫ = 0) (hb : ⟪b, u⟫ = 0) :
    ‖a + Complex.I • b‖ = ‖a - Complex.I • b‖ := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).1 hL a
  obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).1 hL b
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  rw [real_inner_complex_smul_self, mul_eq_zero, or_iff_left hu2] at ha hb
  rw [smul_smul, ← add_smul, ← sub_smul, norm_smul, norm_smul, ← Complex.norm_conj,
    ← norm_neg (c - _)]
  congr 2
  apply Complex.ext <;> simp [ha, hb]

/-- Let `L` be a complex line whose norm comes from a real inner product, and `u` a unit vector.
Every `w` orthogonal to `u` is the imaginary multiple `(i ⟪i • u, w⟫) • u` of `u`. -/
theorem eq_I_mul_real_inner_smul_of_real_inner_eq_zero (hL : Module.finrank ℂ L = 1)
    {u w : L} (hu : ‖u‖ = 1) (hw : ⟪w, u⟫ = 0) :
    w = (Complex.I * (⟪Complex.I • u, w⟫ : ℂ)) • u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).1 hL w
  rw [real_inner_complex_smul_self, hu, one_pow, mul_one] at hw
  have h : ⟪Complex.I • u, c • u⟫ = c.im := by
    rw [real_inner_I_smul_complex_smul, hu, one_pow, mul_one]
  rw [h]
  congr 1
  apply Complex.ext <;> simp [hw]

/-- Let `L` be a complex line whose norm comes from a real inner product, and `u` a unit vector.
Every `w` is `⟪u, w⟫ • u + ⟪i • u, w⟫ • i • u`: the vectors `u` and `i • u` form a real
orthonormal basis of `L`. -/
theorem eq_real_inner_smul_add_real_inner_I_smul_smul (hL : Module.finrank ℂ L = 1)
    {u : L} (hu : ‖u‖ = 1) (w : L) :
    w = ⟪u, w⟫ • u + ⟪Complex.I • u, w⟫ • Complex.I • u :=
  (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id (f := (Complex.I • ·))
    (fun x y ↦ by simp [real_inner_complex_smul_right])
    (fun x ↦ by simp [smul_smul]) hu).eq_inner_smul_add_inner_smul
    (by rw [← Module.finrank_mul_finrank ℝ ℂ L, Complex.finrank_real_complex, hL]) w

/-- In a complex normed space whose norm comes from a real inner product, let `u` be a vector.
For real numbers `a`, `b`, `c`, `d`,
`⟪i • (a • u + b • i • u), c • u + d • i • u⟫ = (a * d - b * c) * ‖u‖ ^ 2`. -/
theorem real_inner_I_smul_smul_add_smul (u : L) (a b c d : ℝ) :
    ⟪Complex.I • (a • u + b • Complex.I • u), c • u + d • Complex.I • u⟫ =
      (a * d - b * c) * ‖u‖ ^ 2 := by
  have h1 : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have h2 : ⟪Complex.I • u, Complex.I • u⟫ = ‖u‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]
  have h3 : ⟪Complex.I • u, u⟫ = 0 := by simpa using real_inner_complex_smul_self Complex.I u
  have h4 : ⟪u, Complex.I • u⟫ = 0 := by rw [real_inner_comm, h3]
  rw [smul_add, smul_comm Complex.I a, smul_comm Complex.I b, Complex.I_smul_I_smul,
    smul_neg]
  simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, h1, h2, h3, h4]
  ring

/-- **Shifting by a real multiple of `i` keeps a map infinitesimally symplectic** for
`Im ⟪·, ·⟫`: multiplication by `i` is skew for the Hermitian product. -/
theorem _root_.ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : F →L[ℝ] F}
    (hT : ∀ v w, (inner ℂ (T v) w).im + (inner ℂ v (T w)).im = 0) (r : ℝ) (v w : F) :
    (inner ℂ ((T + r • Complex.I • ContinuousLinearMap.id ℝ F) v) w).im +
      (inner ℂ v ((T + r • Complex.I • ContinuousLinearMap.id ℝ F) w)).im = 0 := by
  have hI : (inner ℂ (r • Complex.I • v) w).im + (inner ℂ v (r • Complex.I • w)).im = 0 := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right]
    simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    Complex.add_im]
  linarith [hT v w]

end ComplexScalars

end SymplecticGeometry

end
