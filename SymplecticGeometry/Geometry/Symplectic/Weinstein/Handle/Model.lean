/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Manifold.Flow.Linear
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.ODE.Linear
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Topology.Order.Interval.Basic

/-!
# The standard Weinstein handle

On `V = ℂᵏ × ℂᵐ`, with points `p = (x + i y, w)`, the standard Weinstein handle of index `k` is
given by three objects:

* the constant symplectic form of `(imInnerSymplecticForm _).prod (imInnerSymplecticForm _)`,
  the form `Im ⟪·, ·⟫_ℂ` on each factor;
* the linear vector field `SymplecticGeometry.modelHandleField k m`,
  `(x + i y, w) ↦ (-x + 2 i y, w / 2)`;
* the model handle function `SymplecticGeometry.modelHandle k m a b = b t - a s` of the
  `J`-convex surrounding, with `s = |x|²`, `t = |y|² + |w|²`, `0 < a` and `0 < b`. Its Morse
  data are those of `JConvex/Surround/Shape/ModelLevel.lean`.

For `k ≥ 1` the function is not bounded below, so the triple is not a Weinstein structure; it is
stated property by property. For `k = 0` the coordinate `s` vanishes, the function is `b ‖p‖²`,
and the triple is a Weinstein structure.

## Main results

* `SymplecticGeometry.isCompleteVectorField_modelHandleField`: the handle field is complete, as
  is every bounded linear field (`ContinuousLinearMap.isCompleteVectorField`,
  `Geometry/Manifold/Flow/Linear.lean`).
* `SymplecticGeometry.modelHandleField_flow_apply`: the linear flow `exp (t A)` of the handle field
  is `(x + i y, w) ↦ (e^{-t} x + i e^{2t} y, e^{t/2} w)`. The right side is an integral curve
  through `(x + i y, w)`, so it is the flow by uniqueness of integral curves
  (`ContinuousLinearMap.flow_eq_of_isMIntegralCurve`).
* `SymplecticGeometry.shape_fst_modelHandleField_flow`,
  `SymplecticGeometry.shape_snd_modelHandleField_flow`: along it the shape coordinate
  `s = |x|²` contracts and `t = |y|² + |w|²` expands.
* `SymplecticGeometry.strictMono_modelHandle_modelHandleField_flow`: for `0 < b` the handle
  function is strictly increasing along every nonzero orbit, by Tau Ceti's
  `ContinuousLinearMap.strictMono_apply_exp_smul_apply_of_forall_pos`. Computed along the flow
  (`SymplecticGeometry.modelHandle_modelHandleField_flow`), it meets every negative level on an
  orbit with `s > 0` (`SymplecticGeometry.exists_modelHandle_modelHandleField_flow_eq`). The set
  `{s = 0}` is invariant (`SymplecticGeometry.shape_fst_modelHandleField_flow_eq_zero_iff`).
  So is its complement, the open set `SymplecticGeometry.modelHandleUnstableSetCompl`
  (`SymplecticGeometry.isInvariant_modelHandleUnstableSetCompl`), on which the handle function
  increases strictly along the field
  (`SymplecticGeometry.mvfderiv_modelHandle_modelHandleField_pos`).
* `SymplecticGeometry.exists_norm_modelHandleField_flow_eq`: so an orbit that starts in a ball
  with `t > 0` reaches the sphere at a first time, found by Tau Ceti's `IsOpen.exists_first_exit`.
* `SymplecticGeometry.isLiouvilleVectorField_modelHandleField`: the handle field is a Liouville
  field of the constant product form. On each complex line of the first factor the field is
  `diag (-1, 2)`, of trace `1`, and on the second factor it is `1 / 2`, so that
  `ω (A u) v + ω u (A v) = ω u v`
  (`SymplecticGeometry.prod_imInnerSymplecticForm_modelHandleField_add`). The criterion
  `TauCeti.SymplecticForm.isLiouvilleVectorField_constSmooth` of
  `Liouville/VectorField.lean`, applied here, turns this identity into the Liouville property.
* `SymplecticGeometry.mvfderiv_modelHandle_modelHandleField`:
  `d(bt - as)_p (A p) = 2 a s + 4 b |y|² + b |w|²`.
* `SymplecticGeometry.isGradientLike_modelHandle_modelHandleField`: the handle field is
  gradient-like for the model handle function, by `isGradientLike_of_mul_le`, since the
  derivative above is a positive definite quadratic form in `p` while `A p` and `d(bt - as)_p`
  grow linearly in `p`. The differential of the model handle function and its bound,
  `SymplecticGeometry.fderiv_modelHandle_apply` and
  `SymplecticGeometry.norm_fderiv_modelHandle_le`, come from
  `JConvex/Surround/Shape/ModelLevel.lean`.
  The lower bound `min (2 a) b * ‖p‖ ^ 2` on the derivative along the field is
  `SymplecticGeometry.min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField`.
* `SymplecticGeometry.dCLiouvilleField_modelHandle_one_two`: on `ℂᵏ × ℂᵐ` as a complex manifold
  modelled on itself, the Liouville field `dCLiouvilleField` of `Weinstein/OfStein.lean` of the
  function `2 t - s`, bundled as the smooth map `SymplecticGeometry.modelHandleSmoothMap k m 1 2`,
  is the handle field. Its Levi form is `⟪v₁, w₁⟫ / 2 + 2 ⟪v₂, w₂⟫`
  (`SymplecticGeometry.leviForm_modelHandle_apply`), and `4 Re L(A z, w) = dφ_z(w)` for every
  `w`, which characterizes the field (`SymplecticGeometry.dCLiouvilleField_eq_of_forall`).
* `SymplecticGeometry.dCLiouvilleField_const_add_modelHandle_comp`: for a complex linear
  isomorphism `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` and a constant `c`, the Liouville field of `c + (2 t - s) ∘ L`
  at `y` is `L⁻¹` of the handle field at `L y`. The constant does not change the field
  (`SymplecticGeometry.dCLiouvilleField_eq_of_eq_mul_add`), and the field moves along `L`
  (`SymplecticGeometry.mfderiv_dCLiouvilleField_of_eq_comp`).
* `SymplecticGeometry.isWeinsteinStructure_modelHandle_zero`: for `k = 0` and `0 < b` the triple
  is a Weinstein structure. It is checked condition by condition: the Liouville, completeness and
  gradient-like results above, the Morse property `SymplecticGeometry.isMorse_modelHandle`, and
  properness and boundedness below of `b ‖p‖²`, the form the function takes for `k = 0`
  (`SymplecticGeometry.modelHandle_zero_apply`, from `JConvex/Surround/Shape/ModelLevel.lean`).
* `SymplecticGeometry.stableSubspace_modelHandleField`: the stable set of `0` for the handle
  field, Tau Ceti's `ContinuousLinearMap.stableSubspace`, is the core `range (modelDisc k m)`.
  In real coordinates the field is `(-1) • id ⊕ 2 • id ⊕ ½ • id`, so this follows from
  `ContinuousLinearMap.stableSubspace_prodMap`, `ContinuousLinearMap.stableSubspace_smul_id_of_neg`
  and `ContinuousLinearMap.stableSubspace_smul_id_of_nonneg` (`Analysis/ODE/Linear.lean`), carried
  through the coordinates by `ContinuousLinearEquiv.stableSubspace_conjContinuousAlgEquiv`.
  The block-diagonal step is
  `SymplecticGeometry.stableSubspace_conjContinuousAlgEquiv_prodMap_eq_map_modelDisc`: a field that
  is `A ⊕ B ⊕ ½ • id` in real coordinates, with `B` having no nonzero stable vector, has stable
  subspace `ι₀ (A.stableSubspace)`. `Homotopy/IsotropicLift.lean` uses it for the Liouville lift.
* `SymplecticGeometry.unstableSubspace_modelHandleField`: the unstable set of `0`, Tau Ceti's
  `ContinuousLinearMap.unstableSubspace`, is `{s = 0}`. It is the stable subspace of the negated
  field (`ContinuousLinearMap.stableSubspace_neg`), computed in real coordinates as above. So
  `SymplecticGeometry.modelHandleUnstableSetCompl` is its complement
  (`SymplecticGeometry.coe_modelHandleUnstableSetCompl`).
* `SymplecticGeometry.prod_imInnerSymplecticForm_eq_zero_of_mem_range_modelDisc`: the core is
  isotropic for the product form, by `ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace`
  (`Analysis/ODE/Linear.lean`) applied to the identity above.
* `SymplecticGeometry.range_modelDisc_inter_preimage_modelHandle_neg`: the attaching sphere of
  the model. Since `b t - a s` is `-a |x|²` on the core
  (`SymplecticGeometry.modelHandle_modelDisc`), the core meets the level `-c` in
  `ι₀ (sphere 0 √(c / a))`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.3: on `T^*L × ℂ^ℓ` a vector field `Y` on `L` extends to the Liouville field
  `p ∂_p + z ∂_z / 2 + X_H`, `H = ⟨p, Y(q)⟩`, given in coordinates in the proof of Lemma 12.8 (i).
  These `q`, `p` and `z` are the book's coordinates on `T^*L × ℂ^ℓ`, not the point `p` above.
  For `L = ℝᵏ` and `Y = -q` the field is `-q ∂_q + 2 p ∂_p + z ∂_z / 2`. Under the dictionary
  `q = x`, `p = y`, `z = w` and `ℓ = m`, it is `modelHandleField k m`, and the function
  `ψ(q) + |p|² + |z|²` of that section, for `ψ = -|q|²`, is `modelHandle k m 1 1`. The book
  takes `dp ∧ dq` on `T^*ℝᵏ`, the opposite of the form here, which does not change the Liouville
  condition. Definition 11.10 for Weinstein structures; Proposition 11.9 (a) for the isotropy of
  the stable subspace of the linearization of a Liouville field at a zero.
  The proof of Proposition 13.12 takes the Stein structure of a quadratic model near a critical
  point; `dCLiouvilleField_modelHandle_one_two` identifies its Liouville field for the model here.
-/

public section

open Complex Filter Metric Set Topology
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry

open TauCeti

variable (k m : ℕ)

/-- The **standard Weinstein handle field** on `ℂᵏ × ℂᵐ`: the real linear map
`(x + i y, w) ↦ (-x + 2 i y, w / 2)`. -/
noncomputable def modelHandleField :
    (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
  (((complexEuclideanEquivRealProd (Fin k)).symm :
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℂ (Fin k)) ∘L
      ((-ContinuousLinearMap.id ℝ _).prodMap ((2 : ℝ) • ContinuousLinearMap.id ℝ _)) ∘L
      (complexEuclideanEquivRealProd (Fin k) :
        EuclideanSpace ℂ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))).prodMap
    ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _)

variable {k m}

/-- The coordinates of the first component of the handle field: `x + i y ↦ -x + 2 i y`. -/
theorem modelHandleField_apply_fst_apply
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (j : Fin k) :
    (modelHandleField k m p).1 j = -(p.1 j).re + 2 * (p.1 j).im * I := by
  simp [modelHandleField]

/-- The second component of the handle field: `w ↦ w / 2`. -/
@[simp]
theorem modelHandleField_apply_snd (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (modelHandleField k m p).2 = (2⁻¹ : ℝ) • p.2 := by
  simp [modelHandleField]

/-- The real part of a coordinate of the handle field: `x ↦ -x`. -/
@[simp]
theorem re_modelHandleField_apply_fst_apply
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (j : Fin k) :
    ((modelHandleField k m p).1 j).re = -(p.1 j).re := by
  simp [modelHandleField_apply_fst_apply]

/-- The imaginary part of a coordinate of the handle field: `y ↦ 2 y`. -/
@[simp]
theorem im_modelHandleField_apply_fst_apply
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (j : Fin k) :
    ((modelHandleField k m p).1 j).im = 2 * (p.1 j).im := by
  simp [modelHandleField_apply_fst_apply]

/-- The handle field `(x + i y, w) ↦ (-x + 2 i y, w / 2)`. -/
theorem modelHandleField_apply (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleField k m p =
      (WithLp.toLp 2 fun j ↦ -(p.1 j).re + 2 * (p.1 j).im * I, (2⁻¹ : ℝ) • p.2) := by
  ext j
  · exact modelHandleField_apply_fst_apply p j
  · rw [modelHandleField_apply_snd]

/-- The handle field is smooth, as a section of the tangent bundle. -/
theorem contMDiff_modelHandleField {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)).tangent n
      (fun p ↦ (⟨p, modelHandleField k m p⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
          (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)))) :=
  (modelHandleField k m).contMDiff_tangent n

/-! ### Completeness and the flow -/

/-- The handle field is complete: its integral curves are defined for all time. -/
theorem isCompleteVectorField_modelHandleField :
    IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)))
      (fun p ↦ modelHandleField k m p) :=
  (modelHandleField k m).isCompleteVectorField

/-- The curve `t ↦ (e^{-t} x + i e^{2t} y, e^{t/2} w)` through `p = (x + i y, w)`, written with
the real and imaginary parts of `TauCeti.complexEuclideanEquivRealProd`, is an integral curve of
the handle field. -/
private theorem isMIntegralCurve_modelHandleField
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    IsMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)))
      (fun t : ℝ ↦ ((complexEuclideanEquivRealProd (Fin k)).symm
          (Real.exp (-t) • (complexEuclideanEquivRealProd (Fin k) p.1).1,
            Real.exp (2 * t) • (complexEuclideanEquivRealProd (Fin k) p.1).2),
        Real.exp (t / 2) • p.2))
      (fun q ↦ modelHandleField k m q) := by
  intro t
  set e := complexEuclideanEquivRealProd (Fin k)
  have h₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h₂ : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have h₃ : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (2⁻¹ * Real.exp (t / 2)) t := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id t).mul_const 2⁻¹).exp
  have h := HasDerivAt.prodMk (e.symm.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (h₁.smul_const (e p.1).1) (h₂.smul_const (e p.1).2)))
    (h₃.smul_const p.2)
  refine (h.congr_deriv ?_).hasFDerivAt.hasMFDerivAt
  ext j
  · apply Complex.ext <;> simp [e, modelHandleField_apply_fst_apply, -Complex.ofReal_exp]
    ring
  · simp [smul_smul, mul_comm]

/-- **The flow of the handle field**: at time `t` it is
`(x + i y, w) ↦ (e^{-t} x + i e^{2t} y, e^{t/2} w)`. -/
theorem modelHandleField_flow_apply (t : ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (modelHandleField k m).flow t p =
      (WithLp.toLp 2 fun j ↦
          ((Real.exp (-t) * (p.1 j).re : ℝ) : ℂ) + ((Real.exp (2 * t) * (p.1 j).im : ℝ) : ℂ) * I,
        Real.exp (t / 2) • p.2) := by
  have h := (modelHandleField k m).flow_eq_of_isMIntegralCurve
    (isMIntegralCurve_modelHandleField p) t
  simp only [neg_zero, mul_zero, zero_div, Real.exp_zero, one_smul, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h]
  ext j <;> simp

/-! ### The Liouville property -/

/-- The handle field scales the product form `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` at rate one:
`ω (A u) v + ω u (A v) = ω u v`. -/
theorem prod_imInnerSymplecticForm_modelHandleField_add
    (u v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (imInnerSymplecticForm _).prod (imInnerSymplecticForm _) (modelHandleField k m u) v +
        (imInnerSymplecticForm _).prod (imInnerSymplecticForm _) u (modelHandleField k m v) =
      (imInnerSymplecticForm _).prod (imInnerSymplecticForm _) u v := by
  simp only [SymplecticForm.prod_apply, imInnerSymplecticForm_apply, PiLp.inner_apply,
    Complex.im_sum, modelHandleField_apply_snd]
  have h₁ : ∑ j, (⟪(modelHandleField k m u).1 j, v.1 j⟫_ℂ).im +
      ∑ j, (⟪u.1 j, (modelHandleField k m v).1 j⟫_ℂ).im = ∑ j, (⟪u.1 j, v.1 j⟫_ℂ).im := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, mul_im, conj_re, conj_im, re_modelHandleField_apply_fst_apply,
      im_modelHandleField_apply_fst_apply]
    ring
  have h₂ : ∑ j, (⟪((2⁻¹ : ℝ) • u.2) j, v.2 j⟫_ℂ).im +
      ∑ j, (⟪u.2 j, ((2⁻¹ : ℝ) • v.2) j⟫_ℂ).im = ∑ j, (⟪u.2 j, v.2 j⟫_ℂ).im := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, RCLike.inner_apply, Complex.real_smul, map_mul, conj_ofReal,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
    ring
  linear_combination h₁ + h₂

/-- **The standard handle field is Liouville.** The field `(x + i y, w) ↦ (-x + 2 i y, w / 2)`
is a Liouville vector field of the constant form `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` on `ℂᵏ × ℂᵐ`. -/
theorem isLiouvilleVectorField_modelHandleField :
    IsLiouvilleVectorField
      ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth.val
      (fun p ↦ modelHandleField k m p :
        (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) p) :=
  SymplecticForm.isLiouvilleVectorField_constSmooth _
    prod_imInnerSymplecticForm_modelHandleField_add

/-! ### The gradient-like property -/

/-- **The derivative of the model handle function along the handle field**:
`d(bt - as)_p (A p) = 2 a s + 4 b |y|² + b |w|²` at `p = (x + i y, w)`. -/
theorem mvfderiv_modelHandle_modelHandleField (a b : ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelHandle k m a b) p
        (modelHandleField k m p) =
      2 * a * (shape p).1 + 4 * b * ∑ j, (p.1 j).im ^ 2 + b * ‖p.2‖ ^ 2 := by
  refine (mvfderiv_eq_fderiv_apply _ p _).trans ?_
  have hw : (⟪p.2, (2⁻¹ : ℝ) • p.2⟫_ℂ).re = 2⁻¹ * ‖p.2‖ ^ 2 := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, ← RCLike.re_to_complex,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  rw [fderiv_modelHandle_apply, modelHandleField_apply_snd, hw, shape_fst]
  simp only [re_modelHandleField_apply_fst_apply, im_modelHandleField_apply_fst_apply]
  have h₁ : ∑ j, (p.1 j).im * (2 * (p.1 j).im) = 2 * ∑ j, (p.1 j).im ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h₂ : ∑ j, (p.1 j).re * -(p.1 j).re = -∑ j, (p.1 j).re ^ 2 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h₁, h₂]
  ring

/-- **The model handle function is a Lyapunov function of the handle field**: for `0 ≤ b`, its
derivative along the field dominates `min (2 a) b * ‖p‖ ^ 2`. -/
theorem min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField {a b : ℝ} (hb : 0 ≤ b)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    min (2 * a) b * ‖p‖ ^ 2 ≤ fderiv ℝ (modelHandle k m a b) p (modelHandleField k m p) := by
  have hD : fderiv ℝ (modelHandle k m a b) p (modelHandleField k m p) =
      2 * a * (shape p).1 + 4 * b * ∑ j, (p.1 j).im ^ 2 + b * ‖p.2‖ ^ 2 :=
    (mvfderiv_eq_fderiv_apply _ p _).symm.trans (mvfderiv_modelHandle_modelHandleField a b p)
  rw [hD, shape_fst]
  have h1 : ‖p.1‖ ^ 2 = ∑ j, (p.1 j).re ^ 2 + ∑ j, (p.1 j).im ^ 2 := by
    have h := shape_fst_add_shape_snd p
    rw [shape_fst, shape_snd] at h
    linarith
  have hs : 0 ≤ ∑ j, (p.1 j).re ^ 2 := by positivity
  have hy : 0 ≤ ∑ j, (p.1 j).im ^ 2 := by positivity
  have hm₁ : min (2 * a) b ≤ 2 * a := min_le_left _ _
  have hm₂ : min (2 * a) b ≤ b := min_le_right _ _
  have hp := Prod.min_mul_norm_pow_le_add p 2 (le_max_of_le_right hb :
    0 ≤ max (min (2 * a) b) b)
  rw [min_eq_left hm₂, h1] at hp
  nlinarith

/-- **The standard handle field is gradient-like** for the model handle function `b t - a s`,
for `0 < a` and `0 < b`, with a constant `δ`. -/
theorem isGradientLike_modelHandle_modelHandleField {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGradientLike (modelHandle k m a b)
      (fun p ↦ modelHandleField k m p :
        (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) p) := by
  set A := modelHandleField k m
  set C := 2 * |a| + 4 * |b|
  have hC : 0 < C := by positivity
  refine isGradientLike_of_mul_le (c := min (2 * a) b / (‖A‖ ^ 2 + C ^ 2))
    (by positivity) fun p ↦ ?_
  have hA : ‖A p‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm p) 2
  have hdf : ‖fderiv ℝ (modelHandle k m a b) p‖ ^ 2 ≤ C ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_modelHandle_le a b p) 2
  calc min (2 * a) b / (‖A‖ ^ 2 + C ^ 2) *
        (‖A p‖ ^ 2 + ‖fderiv ℝ (modelHandle k m a b) p‖ ^ 2)
      ≤ min (2 * a) b / (‖A‖ ^ 2 + C ^ 2) * ((‖A‖ ^ 2 + C ^ 2) * ‖p‖ ^ 2) := by
        gcongr
        linarith
    _ = min (2 * a) b * ‖p‖ ^ 2 := by field_simp
    _ ≤ _ := min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField hb.le p

/-! ### The handle field as the Liouville field of a Stein function -/

variable (k m) in
/-- The model handle function `b t - a s` of `ℂᵏ × ℂᵐ`, bundled as a smooth real function on
`ℂᵏ × ℂᵐ` seen as a manifold modelled on itself. -/
noncomputable def modelHandleSmoothMap (a b : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m); ℝ⟯ :=
  ⟨modelHandle k m a b, (contDiff_modelHandle a b).contMDiff⟩

/-- The bundled model handle function is the model handle function. -/
@[simp]
theorem coe_modelHandleSmoothMap (a b : ℝ) :
    ⇑(modelHandleSmoothMap k m a b) = modelHandle k m a b :=
  (rfl)

/-- **The handle field is the Liouville field of the model handle function.** On `ℂᵏ × ℂᵐ`, as a
complex manifold modelled on itself, the Liouville field `(ω_φ♭)⁻¹ λ_φ` of the strictly
plurisubharmonic function `φ = 2 t - s` is the handle field `(x + i y, w) ↦ (-x + 2 i y, w / 2)`.
-/
theorem dCLiouvilleField_modelHandle_one_two
    (z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    dCLiouvilleField (modelHandleSmoothMap k m 1 2) z = modelHandleField k m z := by
  have hφ := isManifoldStrictlyPlurisubharmonicAt_modelHandle (k := k) (m := m) two_pos
    one_lt_two z
  rw [← coe_modelHandleSmoothMap] at hφ
  -- `w` is taken in `ℂᵏ × ℂᵐ` rather than its tangent space, so that the Levi form and the
  -- differential of the model handle function on the vector space apply to it.
  refine dCLiouvilleField_eq_of_forall hφ
    fun (w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ↦ ?_
  refine ((mextDerivₗ_covectorComplexStructure_apply_toEndomorphism _ z _ w).trans ?_).trans
    (mvfderiv_eq_fderiv_apply _ z w).symm
  have h₁ : (⟪(modelHandleField k m z).1, w.1⟫_ℂ).re =
      -∑ j, (z.1 j).re * (w.1 j).re + 2 * ∑ j, (z.1 j).im * (w.1 j).im := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, re_modelHandleField_apply_fst_apply,
      im_modelHandleField_apply_fst_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h₂ : (⟪(2⁻¹ : ℝ) • z.2, w.2⟫_ℂ).re = 2⁻¹ * (⟪z.2, w.2⟫_ℂ).re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
      ← RCLike.re_to_complex, RCLike.re_ofReal_mul, RCLike.re_to_complex]
  rw [coe_modelHandleSmoothMap, manifoldLeviForm_eq_leviForm, leviForm_modelHandle_apply,
    fderiv_modelHandle_apply, modelHandleField_apply_snd, Complex.add_re, Complex.div_ofNat_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, h₁, h₂]
  ring

/-- **The Liouville field of the point model.** For a complex linear isomorphism
`L : E ≃L[ℂ] ℂᵏ × ℂᵐ` and a smooth function `φ = c + Q ∘ L` on `E`, with `Q` the model handle
function `2 t - s`, the Liouville field of `φ` at `y` is the handle field at `L y` carried back by
`L`. -/
theorem dCLiouvilleField_const_add_modelHandle_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {c : ℝ}
    {φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (hφ : ∀ z, φ z = c + modelHandle k m 1 2 (L z)) (y : E) :
    dCLiouvilleField φ y = (L.restrictScalars' ℝ).symm (modelHandleField k m (L y)) := by
  have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞ L :=
    ContinuousLinearEquiv.coe_restrictScalars' ℝ L ▸ (L.restrictScalars' ℝ).contDiff.contMDiff
  set ψ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨fun z ↦ modelHandle k m 1 2 (L z),
    by simpa [Function.comp_def] using (modelHandleSmoothMap k m 1 2).contMDiff.comp hL⟩
  have hψ : ⇑ψ = fun z ↦ modelHandle k m 1 2 (L z) := ContMDiffMap.coeFn_mk _ _
  have h₁ : dCLiouvilleField φ = dCLiouvilleField ψ :=
    dCLiouvilleField_eq_of_eq_mul_add (c₀ := c) one_ne_zero fun z ↦ by
      rw [hφ, one_mul, add_comm, hψ]
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      L := L.mdifferentiable
  have h₂ := mfderiv_dCLiouvilleField_of_eq_comp hhol (ψ := modelHandleSmoothMap k m 1 2)
    (φ := ψ) (by rw [hψ, coe_modelHandleSmoothMap, Function.comp_def]) (x := y)
    (by simpa using isManifoldStrictlyPlurisubharmonicAt_modelHandle two_pos one_lt_two (L y))
    (by rw [L.mfderiv_eq]; exact L.bijective)
  rw [dCLiouvilleField_modelHandle_one_two] at h₂
  rw [h₁, ← h₂]
  have h₃ := (L.restrictScalars' ℝ).mfderiv_eq (x := y)
  rw [ContinuousLinearEquiv.coe_restrictScalars'] at h₃
  rw [h₃]
  exact ((L.restrictScalars' ℝ).symm_apply_apply _).symm

/-! ### Index zero -/

/-- **The standard handle of index zero is a Weinstein structure.** On `ℂ⁰ × ℂᵐ`, for `0 < b` and
every `a`, the constant form `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, the handle field `p ↦ p / 2` and the
model handle function `p ↦ b ‖p‖²` form a Weinstein structure. -/
theorem isWeinsteinStructure_modelHandle_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsWeinsteinStructure
      ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth
      (fun p ↦ modelHandleField 0 m p :
        (p : EuclideanSpace ℂ (Fin 0) × EuclideanSpace ℂ (Fin m)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 0) × EuclideanSpace ℂ (Fin m)) p)
      (modelHandle 0 m a b) := by
  have hf : modelHandle 0 m a b = (b * ·) ∘ fun p ↦ ‖p‖ ^ 2 :=
    funext (modelHandle_zero_apply a b)
  -- The function does not depend on `a`, so the Morse and gradient-like results apply with `1`.
  have h₁ : modelHandle 0 m a b = modelHandle 0 m 1 b := funext fun p ↦ by
    rw [modelHandle_zero_apply, modelHandle_zero_apply]
  refine ⟨SymplecticForm.isSymplectic_constSmooth _, contMDiff_modelHandleField,
    isLiouvilleVectorField_modelHandleField, isCompleteVectorField_modelHandleField, ?_, ?_,
    h₁ ▸ (isMorse_modelHandle one_pos hb).isGeneralizedMorse,
    h₁ ▸ isGradientLike_modelHandle_modelHandleField one_pos hb⟩
  · rw [hf]
    exact (Homeomorph.mulLeft₀ b hb.ne').isProperMap.comp
      (by simpa using isProperMap_norm_sq_sub (0 : EuclideanSpace ℂ (Fin 0) ×
        EuclideanSpace ℂ (Fin m)))
  · rw [hf, Set.range_comp]
    exact ⟨0, by rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩; positivity⟩

/-! ### The core: stable subspace, isotropy and attaching sphere -/

/-- On the core `ι₀ (ℝᵏ)` the handle field is the radial field `x ↦ -x`:
`modelHandleField k m (ι₀ x) = -ι₀ x`. -/
@[simp]
theorem modelHandleField_modelDisc (x : EuclideanSpace ℝ (Fin k)) :
    modelHandleField k m (modelDisc k m x) = -modelDisc k m x := by
  ext j <;> simp [modelHandleField_apply_fst_apply]

/-- On the core `ι₀ (ℝᵏ)` the flow of the handle field is the contraction `x ↦ e^{-t} x`. -/
theorem modelHandleField_flow_modelDisc (t : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (modelHandleField k m).flow t (modelDisc k m x) = modelDisc k m (Real.exp (-t) • x) := by
  rw [modelHandleField_flow_apply]
  ext j <;> simp

/-- Along the flow of the handle field the shape coordinate `s = |x|²` contracts:
`s (φ_τ q) = e^{-τ}² s q`. -/
theorem shape_fst_modelHandleField_flow (τ : ℝ)
    (q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape ((modelHandleField k m).flow τ q)).1 = Real.exp (-τ) ^ 2 * (shape q).1 := by
  rw [shape_fst, shape_fst, modelHandleField_flow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Along the flow of the handle field the shape coordinate `t = |y|² + |w|²` expands:
`t (φ_τ q) = e^{2τ}² |y|² + e^{τ/2}² |w|²`. -/
theorem shape_snd_modelHandleField_flow (τ : ℝ)
    (q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (shape ((modelHandleField k m).flow τ q)).2 =
      Real.exp (2 * τ) ^ 2 * ∑ j, (q.1 j).im ^ 2 + Real.exp (τ / 2) ^ 2 * ‖q.2‖ ^ 2 := by
  rw [shape_snd, modelHandleField_flow_apply, Finset.mul_sum, norm_smul, Real.norm_of_nonneg
    (Real.exp_pos _).le, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  ring

/-- **The handle function along the flow of the handle field**: at `φ_t p`, for
`p = (x + i y, w)`, it is `b (e^{2t}² |y|² + e^{t/2}² |w|²) - a e^{-t}² |x|²`. -/
theorem modelHandle_modelHandleField_flow (a b t : ℝ)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandle k m a b ((modelHandleField k m).flow t p) =
      b * (Real.exp (2 * t) ^ 2 * ∑ j, (p.1 j).im ^ 2 + Real.exp (t / 2) ^ 2 * ‖p.2‖ ^ 2) -
        a * (Real.exp (-t) ^ 2 * (shape p).1) := by
  rw [modelHandle_def, shape_fst_modelHandleField_flow, shape_snd_modelHandleField_flow]

/-- **The handle function increases along the nonzero orbits of the handle field.** For `0 < a`,
`0 < b` and `p ≠ 0`, the handle function is strictly increasing along the orbit of `p`: it is half
the symmetric form `modelHandleBilin` on the diagonal, and the handle field is a Lyapunov field for
that form (`ContinuousLinearMap.strictMono_apply_exp_smul_apply_of_forall_pos`). -/
theorem strictMono_modelHandle_modelHandleField_flow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : p ≠ 0) :
    StrictMono fun t ↦ modelHandle k m a b ((modelHandleField k m).flow t p) := by
  have h := ContinuousLinearMap.strictMono_apply_exp_smul_apply_of_forall_pos
    (A := modelHandleField k m) (modelHandleBilin_comm a b) (fun v hv ↦ by
      rw [modelHandleBilin_comm, modelHandleBilin_apply]
      exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity)
        (min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField hb.le v)) hp
  intro s t hst
  have := h hst
  simp only [← ContinuousLinearMap.flow_apply, modelHandleBilin_apply_self] at this
  simpa using this

/-- **The set `{s = 0}` is invariant.** The first shape coordinate `s = |x|²` vanishes at
`φ_t p` exactly when it vanishes at `p`. -/
theorem shape_fst_modelHandleField_flow_eq_zero_iff (t : ℝ)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    (shape ((modelHandleField k m).flow t p)).1 = 0 ↔ (shape p).1 = 0 := by
  rw [shape_fst_modelHandleField_flow, mul_eq_zero, or_iff_right (by positivity)]

/-! ### The complement of the unstable set -/

/-- The complement of the unstable set `Eᵤ = {p | s p = 0}` of the handle field, as an open set
of `ℂᵏ × ℂᵐ`: the points `p = (x + i y, w)` with `x ≠ 0`. -/
noncomputable def modelHandleUnstableSetCompl (k m : ℕ) :
    TopologicalSpace.Opens (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  ⟨{p | (shape p).1 = 0}ᶜ,
    (isClosed_eq (contDiff_shape (n := 0)).continuous.fst continuous_const).isOpen_compl⟩

@[simp]
theorem mem_modelHandleUnstableSetCompl
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    p ∈ modelHandleUnstableSetCompl k m ↔ (shape p).1 ≠ 0 :=
  Iff.rfl

/-- The complement of the unstable set is invariant under the flow of the handle field. -/
theorem isInvariant_modelHandleUnstableSetCompl :
    IsInvariant (modelHandleField k m).flow (modelHandleUnstableSetCompl k m : Set _) :=
  fun t _ hp ↦ mem_modelHandleUnstableSetCompl.2
    ((shape_fst_modelHandleField_flow_eq_zero_iff t).not.2 (mem_modelHandleUnstableSetCompl.1 hp))

/-- **Off the unstable set the handle function increases along the handle field.** For `0 < a`,
`0 ≤ b` and `p` with `s p ≠ 0`, the derivative `d(bt - as)_p (A p)` is positive. -/
theorem mvfderiv_modelHandle_modelHandleField_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∈ modelHandleUnstableSetCompl k m) :
    0 < mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelHandle k m a b) p
      (modelHandleField k m p) := by
  rw [mvfderiv_modelHandle_modelHandleField]
  have := lt_of_le_of_ne (shape_fst_nonneg p) (Ne.symm (mem_modelHandleUnstableSetCompl.1 hp))
  positivity

/-- **An orbit where `s > 0` crosses every negative level.** For `0 < a`, `0 ≤ b`,
`0 < c` and a point `p` with `s p = |x|² > 0`, the handle function takes the value `-c` at some
time of the orbit of `p`. -/
theorem exists_modelHandle_modelHandleField_flow_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : 0 < (shape p).1) :
    ∃ T, modelHandle k m a b ((modelHandleField k m).flow T p) = -c := by
  set X := (shape p).1
  set Y := ∑ j, (p.1 j).im ^ 2 + ‖p.2‖ ^ 2
  have hcont : Continuous fun t ↦ modelHandle k m a b ((modelHandleField k m).flow t p) :=
    (contDiff_modelHandle (n := 0) a b).continuous.comp
      ((modelHandleField k m).isMIntegralCurve_flow p).continuous
  -- In backward time, at `-N` with `N = (b Y + c) / (a X)`, the value is below `-c`.
  set N := (b * Y + c) / (a * X)
  have hN : 0 ≤ N := by positivity
  have hlow : modelHandle k m a b ((modelHandleField k m).flow (-N) p) < -c := by
    rw [modelHandle_modelHandleField_flow, neg_neg]
    have e₁ : Real.exp (2 * -N) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      (Real.exp_le_one_iff.2 (by linarith))
    have e₂ : Real.exp (-N / 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      (Real.exp_le_one_iff.2 (by linarith))
    have e₃ : 1 + N ≤ Real.exp N ^ 2 := by
      nlinarith [Real.add_one_le_exp N, Real.one_le_exp hN]
    have hNX : a * X * N = b * Y + c := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
    have hy : 0 ≤ ∑ j, (p.1 j).im ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have : b * (Real.exp (2 * -N) ^ 2 * ∑ j, (p.1 j).im ^ 2 + Real.exp (-N / 2) ^ 2 * ‖p.2‖ ^ 2)
        ≤ b * Y := mul_le_mul_of_nonneg_left (by nlinarith) hb
    nlinarith [mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ a * X)]
  -- In forward time, at `N' = a X / c`, the value is above `-c`.
  set N' := a * X / c
  have hN' : 0 ≤ N' := by positivity
  have hhigh : -c < modelHandle k m a b ((modelHandleField k m).flow N' p) := by
    rw [modelHandle_modelHandleField_flow]
    have e₃ : Real.exp (-N') ^ 2 * (1 + N') ≤ 1 := by
      have h1 : Real.exp (-N') * Real.exp N' = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-N') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.add_one_le_exp N', Real.exp_pos (-N')]
    have hcN : c * N' = a * X := by rw [mul_div_cancel₀ _ hc.ne']
    have : 0 ≤ b * (Real.exp (2 * N') ^ 2 * ∑ j, (p.1 j).im ^ 2 +
        Real.exp (N' / 2) ^ 2 * ‖p.2‖ ^ 2) := by positivity
    nlinarith [Real.exp_pos (-N'), mul_pos ha hp]
  obtain ⟨T, hT⟩ := intermediate_value_univ (-N) N' hcont ⟨hlow.le, hhigh.le⟩
  exact ⟨T, hT⟩

/-- **First exit of an orbit of the handle field from a ball.** The orbit of a point `q` of
`ball 0 r` with `t q > 0` leaves the ball: at some time `T > 0` it reaches the sphere of radius
`r`, and it stays in `ball 0 r` at the times of `[0, T)`. -/
theorem exists_norm_modelHandleField_flow_eq {r : ℝ}
    {q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hq : q ∈ ball 0 r)
    (ht : 0 < (shape q).2) :
    ∃ T, 0 < T ∧ ‖(modelHandleField k m).flow T q‖ = r ∧
      ∀ τ ∈ Ico 0 T, (modelHandleField k m).flow τ q ∈ ball 0 r := by
  set A := modelHandleField k m
  have hr : 0 < r := pos_of_mem_ball hq
  -- At the time `2 x`, with `x = r² / t q`, the coordinate `t` has grown past `2 r²`.
  set x := r ^ 2 / (shape q).2
  have hx : 0 ≤ x := by positivity
  have hex : r ≤ ‖A.flow (2 * x) q‖ := by
    have h1 : 1 + x ≤ Real.exp (2 * x / 2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      linarith [Real.add_one_le_exp x]
    have h2 : Real.exp (2 * x / 2) ^ 2 * (shape q).2 ≤ (shape (A.flow (2 * x) q)).2 := by
      rw [shape_snd_modelHandleField_flow, shape_snd, mul_add]
      gcongr
      linarith
    have hxT : x * (shape q).2 = r ^ 2 := div_mul_cancel₀ _ ht.ne'
    have h3 : 2 * r ^ 2 ≤ 2 * ‖A.flow (2 * x) q‖ ^ 2 := by
      nlinarith [shape_snd_le_two_mul_sq_norm (A.flow (2 * x) q),
        pow_le_pow_left₀ (by linarith) h1 2]
    exact (pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero).1 (by linarith)
  have h0 : A.flow 0 q ∈ ball 0 r := by rwa [Flow.map_zero_apply]
  have hout : A.flow (2 * x) q ∉ ball 0 r := by rwa [mem_ball_zero_iff, not_lt]
  obtain ⟨T, -, hT0, hTV, hTcl, hbefore⟩ := isOpen_ball.exists_first_exit (a := (0 : ℝ))
    (b := 2 * x) (γ := fun τ ↦ A.flow τ q) (A.isMIntegralCurve_flow q).continuous.continuousOn h0
    ⟨2 * x, ⟨by positivity, le_rfl⟩, hout⟩
  rw [closure_ball _ hr.ne', mem_closedBall_zero_iff] at hTcl
  rw [mem_ball_zero_iff, not_lt] at hTV
  exact ⟨T, hT0, le_antisymm hTcl hTV, hbefore⟩

/-- **Stable subspaces of block-diagonal fields on the handle.** For `A B : ℝᵏ →L[ℝ] ℝᵏ` with
`B.stableSubspace = ⊥`, the field on `ℂᵏ × ℂᵐ` that is `A ⊕ B ⊕ ½ I` in the real coordinates
`(x + i y, w) ↦ ((x, y), w)` has stable subspace the image of `A.stableSubspace` under `ι₀`. -/
theorem stableSubspace_conjContinuousAlgEquiv_prodMap_eq_map_modelDisc
    (A B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hB : B.stableSubspace = ⊥) :
    (((complexEuclideanEquivRealProd (Fin k)).prodCongr
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin m)))).symm.conjContinuousAlgEquiv
        ((A.prodMap B).prodMap ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _))).stableSubspace =
      A.stableSubspace.map (modelDisc k m).toLinearMap := by
  rw [ContinuousLinearEquiv.stableSubspace_conjContinuousAlgEquiv,
    ContinuousLinearMap.stableSubspace_prodMap, ContinuousLinearMap.stableSubspace_prodMap, hB,
    ContinuousLinearMap.stableSubspace_smul_id_of_nonneg (by norm_num), ← Submodule.map_inl,
    ← Submodule.map_inl, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun y ↦
    Prod.ext ((complexEuclideanEquivRealProd (Fin k)).injective ?_) ?_ <;> simp

/-- **The stable set of the handle field is the core**: the points whose orbit under the flow of
`(x + i y, w) ↦ (-x + 2 i y, w / 2)` tends to `0` are those of `ι₀ (ℝᵏ) = {(x, 0)}`. In real
coordinates the field is `(-1) • id ⊕ 2 • id ⊕ ½ • id`, whose stable subspace is `ℝᵏ × 0 × 0`. -/
theorem stableSubspace_modelHandleField :
    ((modelHandleField k m).stableSubspace :
        Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))) =
      range (modelDisc k m) := by
  have h : modelHandleField k m = ((complexEuclideanEquivRealProd (Fin k)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin m)))).symm.conjContinuousAlgEquiv
      ((((-1 : ℝ) • ContinuousLinearMap.id ℝ _).prodMap
          ((2 : ℝ) • ContinuousLinearMap.id ℝ _)).prodMap
        ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _)) := by
    ext p j <;> simp [modelHandleField_apply_fst_apply]
  rw [h, stableSubspace_conjContinuousAlgEquiv_prodMap_eq_map_modelDisc _ _
      (ContinuousLinearMap.stableSubspace_smul_id_of_nonneg (by norm_num)),
    ContinuousLinearMap.stableSubspace_smul_id_of_neg (by norm_num), Submodule.map_top,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe]

/-- **The unstable set of the handle field is `{s = 0}`**: the points whose orbit under the flow
of `(x + i y, w) ↦ (-x + 2 i y, w / 2)` tends to `0` in backward time are those with `x = 0`. The
unstable subspace of the field is the stable subspace of its negative
(`ContinuousLinearMap.stableSubspace_neg`), which in real coordinates is
`1 • id ⊕ (-2) • id ⊕ (-½) • id`, with stable subspace `0 × ℝᵏ × ℂᵐ`. -/
theorem unstableSubspace_modelHandleField :
    ((modelHandleField k m).unstableSubspace :
        Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))) =
      {p | (shape p).1 = 0} := by
  have h : -modelHandleField k m = ((complexEuclideanEquivRealProd (Fin k)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin m)))).symm.conjContinuousAlgEquiv
      ((((1 : ℝ) • ContinuousLinearMap.id ℝ _).prodMap
          ((-2 : ℝ) • ContinuousLinearMap.id ℝ _)).prodMap
        ((-2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _)) := by
    ext p j <;> simp [modelHandleField_apply_fst_apply, add_comm]
  rw [← ContinuousLinearMap.stableSubspace_neg, h,
    ContinuousLinearEquiv.stableSubspace_conjContinuousAlgEquiv,
    ContinuousLinearMap.stableSubspace_prodMap, ContinuousLinearMap.stableSubspace_prodMap,
    ContinuousLinearMap.stableSubspace_smul_id_of_nonneg zero_le_one,
    ContinuousLinearMap.stableSubspace_smul_id_of_neg (by norm_num),
    ContinuousLinearMap.stableSubspace_smul_id_of_neg (by norm_num)]
  ext p
  rw [SetLike.mem_coe, Submodule.mem_map_equiv]
  simp [PiLp.ext_iff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]

/-- The open set `modelHandleUnstableSetCompl k m` is the complement of the unstable subspace of
the handle field. -/
theorem coe_modelHandleUnstableSetCompl :
    (modelHandleUnstableSetCompl k m : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))) =
      ((modelHandleField k m).unstableSubspace : Set _)ᶜ := by
  ext p
  simp [unstableSubspace_modelHandleField]

/-- **The core of the handle is isotropic**: the constant form `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`
vanishes on pairs of vectors of `ι₀ (ℝᵏ)`. The core is the stable subspace of the handle field,
which the field's Liouville identity makes isotropic
(`ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace`). -/
theorem prod_imInnerSymplecticForm_eq_zero_of_mem_range_modelDisc
    {u v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hu : u ∈ range (modelDisc k m))
    (hv : v ∈ range (modelDisc k m)) :
    (imInnerSymplecticForm _).prod (imInnerSymplecticForm _) u v = 0 := by
  rw [← stableSubspace_modelHandleField, SetLike.mem_coe] at hu hv
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    ContinuousLinearMap.apply_eq_zero_of_mem_stableSubspace
      (B := ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).toBilinForm.toContinuousBilinearMap)
      (fun u v ↦ by
        simpa only [LinearMap.toContinuousBilinearMap_apply] using
          prod_imInnerSymplecticForm_modelHandleField_add u v) hu hv

/-- **The attaching sphere of the model**: for `0 < a` and `0 ≤ c`, the core `ι₀ (ℝᵏ)` meets the
level `-c` of the model handle function `b t - a s` in the image of the sphere of radius
`√(c / a)`, since that function is `-a |x|²` on the core. -/
theorem range_modelDisc_inter_preimage_modelHandle_neg {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    range (modelDisc k m) ∩ modelHandle k m a b ⁻¹' {-c} =
      modelDisc k m '' sphere 0 √(c / a) := by
  ext p
  simp only [mem_inter_iff, mem_range, mem_preimage, mem_singleton_iff, mem_image,
    mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    rw [modelHandle_modelDisc, neg_inj] at hx
    rw [← hx, mul_div_cancel_left₀ _ ha.ne', Real.sqrt_sq (norm_nonneg x)]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [modelHandle_modelDisc, hx, Real.sq_sqrt (div_nonneg hc ha.le),
      mul_div_cancel₀ _ ha.ne']

end SymplecticGeometry

end
