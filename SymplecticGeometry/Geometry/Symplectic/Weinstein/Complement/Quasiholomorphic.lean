/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
import Mathlib.Analysis.InnerProductSpace.Dual
import SymplecticGeometry.Topology.VectorBundle.Hom
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Normed.Operator.BoundedSMul
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Log
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Primitive
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Complex
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.OpNorm

/-!
# Quasiholomorphic sections

Let `P` be a principal `Circle`-bundle over an almost complex manifold `(M, J)` with a Riemannian
metric, `α` a connection form on `P`, and `D_k = SymplecticGeometry.powerConnection α k` the
induced covariant derivative on the line bundle `PowerBundle P k`. Following Giroux, a section `s`
of `PowerBundle P k` is `κ`-quasiholomorphic (`SymplecticGeometry.IsQuasiholomorphic`) when at
every point `x` the `(0,1)`-part of `D_k s` is controlled by its `(1,0)`-part:
`‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖`, where `∂ s(x) = J.oneZeroPart (D_k s x)` and
`∂̄ s(x) = J.zeroOnePart (D_k s x)`, and the norms are the operator norms for the Riemannian metric
on `M` and the norm of the fibre, as in `SymplecticGeometry.transversalityQuantity`.

Giroux takes `κ ∈ [0, 1)`. The predicate is defined for every real `κ`; the results that need
`κ < 1` take it as a hypothesis.

At a point `x` where `s` is differentiable and nonzero, write `ρ = ‖s‖`, `u = normalize s` and
`β_x` the phase form `CovariantDerivative.phaseForm` of `u` at `x`, for `D_k` and multiplication
by `i`, so that `β_x v = ⟪i u x, D_k u x v⟫`. The
results below about such points use the local form
`D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`
(`SymplecticGeometry.powerConnection_eq_smul_normalize`,
in `AsymptoticallyHolomorphic/Power/UnitFrame.lean`).

## Main definitions

* `SymplecticGeometry.IsQuasiholomorphic`: `κ`-quasiholomorphic sections of `PowerBundle P k`.
* `SymplecticGeometry.zeroSetLiouvilleField`: for a nondegenerate two-form `σ` and a smooth
  section `s`, the smooth vector field `Z` on the open set where `s` does not vanish with
  `ι_Z σ = λ_s`, for the primitive `λ_s = SymplecticGeometry.zeroSetPrimitive α k hα hs`
  (`Weinstein/Complement/Liouville/Primitive.lean`). It is
  `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` of the restriction of `σ`, inverted.

## Main results

* `SymplecticGeometry.IsQuasiholomorphic.mono`: the condition is monotone in `κ`.
* `SymplecticGeometry.isQuasiholomorphic_zero`: the zero section is `κ`-quasiholomorphic for
  every `κ`.
* `SymplecticGeometry.IsQuasiholomorphic.const_smul`: multiplying a differentiable section by a
  complex constant preserves the condition.
* `SymplecticGeometry.isQuasiholomorphic_const_smul_iff`: multiplying a differentiable section by
  a nonzero complex constant does not change the condition.
* `SymplecticGeometry.powerConnection_exp_mul_I_smul`: for a real function `θ`, the covariant
  derivative of the section `s' = exp (i θ) • s` at `x` is `exp (i θ x) • (D_k s x + i dθ_x ⊗ s x)`,
  by `IsCovariantDerivativeOn.exp_mul_I_smul` for the complex linear `D_k`.
* `SymplecticGeometry.abs_norm_oneZeroPart_powerConnection_exp_mul_I_smul_sub_le` and
  `SymplecticGeometry.abs_norm_zeroOnePart_powerConnection_exp_mul_I_smul_sub_le`: if `J x`
  preserves the norm of the metric, `‖∂ s'(x)‖` and `‖∂̄ s'(x)‖` differ from `‖∂ s(x)‖` and
  `‖∂̄ s(x)‖` by at most `‖s x‖ ‖dθ_x‖`, since each part has norm at most that of the one-form
  (`TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_le`,
  `TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_le`).
* `SymplecticGeometry.norm_zeroOnePart_powerConnection_exp_mul_I_smul_le`: hence, at a point
  where `‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖` and `‖s x‖ ‖dθ_x‖ ≤ ε ‖∂ s(x)‖` with `ε < 1`, the inequality
  `‖∂̄ s'(x)‖ ≤ (κ + ε) / (1 - ε) ‖∂ s'(x)‖` holds for `s'`.
* `SymplecticGeometry.isQuasiholomorphic_zero_iff_zeroOnePart_eq_zero`: a section is
  `0`-quasiholomorphic exactly when the `(0,1)`-part of its covariant derivative vanishes
  everywhere.
* `SymplecticGeometry.norm_oneZeroPart_powerConnection` and
  `SymplecticGeometry.norm_zeroOnePart_powerConnection`: at a point `x` as above where `J x`
  preserves the norm of the metric, `‖∂ s(x)‖` and `‖∂̄ s(x)‖` are half the norms of the real
  covectors `dρ_x + ρ(x) β_x ∘ J x` and `dρ_x - ρ(x) β_x ∘ J x`.
* `SymplecticGeometry.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add_of_norm_zeroOnePart_le`: at a
  point `x` as above where `‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖`, if `J x` preserves the norm of the metric,
  `‖dρ_x - ρ(x) β_x ∘ J x‖ ≤ κ ‖dρ_x + ρ(x) β_x ∘ J x‖`. By the local form, `D_k s x` is the
  rank-one form `(dρ_x + i ρ(x) β_x) ⊗ u x`, and the norms of its two parts are half the norms of
  these two covectors (`TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_smulRight`,
  `TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_smulRight`).
* `mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le` and
  `mvfderiv_neg_log_norm_eq_zero_iff_powerConnection_eq_zero_of_norm_zeroOnePart_le`, in the
  namespace `SymplecticGeometry`:
  at a point `x` as above where `‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖` with `κ < 1`, `x` is a critical point
  of `φ = -log ‖s‖` exactly when `∂ s(x) = 0`, and exactly when `D_k s x = 0`. Since
  `dφ_x = -ρ(x)⁻¹ dρ_x` (`mvfderiv_neg_log_comp`), a critical point of `φ` is one of `‖s‖²`,
  where `D_k` being metric gives `‖∂ s(x)‖ = ‖∂̄ s(x)‖`
  (`CovariantDerivative.IsMetricCompatible.norm_oneZeroPart_eq_norm_zeroOnePart`), so
  `‖∂ s(x)‖ ≤ κ ‖∂ s(x)‖` and `∂ s(x) = 0`. Conversely, `∂ s(x) = 0` forces `D_k s x = 0`
  (`TauCeti.SmoothAlmostComplexStructure.eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le`),
  and then `dρ_x = 0`.
* `SymplecticGeometry.one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le`: the
  pointwise estimate of the proof of Giroux's Lemma 12, at such a point. With `φ = -log ‖s‖` and
  `X` a vector with `⟪X, v⟫ = -β_x (J x v)` for every `v`, the dual through the metric of
  `-β_x ∘ J x`,
  `(1 - κ²) (‖X‖² + ‖dφ_x‖²) ≤ 2 (1 + κ²) dφ_x X`. Since `dφ_x = -ρ(x)⁻¹ dρ_x` (by
  `mvfderiv_neg_log_comp`), dividing the previous inequality by `ρ(x)` gives
  `‖dφ_x + β_x ∘ J x‖ ≤ κ ‖dφ_x - β_x ∘ J x‖`, and
  `one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub`, applied to the dual vectors
  (`InnerProductSpace.toDual` is an isometry), gives the estimate.
* `SymplecticGeometry.eq_zeroSetLiouvilleField_iff`: `zeroSetLiouvilleField` is the only smooth
  field `Y` on that open set with `ι_Y σ = λ_s`.
* `SymplecticGeometry.interior_zeroSetLiouvilleField` and
  `SymplecticGeometry.eval₂_zeroSetLiouvilleField`: `ι_Z σ = λ_s`, and its value
  `σ_x(Z x, v) = -(2πk)⁻¹ β_x v`.
* `SymplecticGeometry.isLiouvilleVectorField_zeroSetLiouvilleField`: Giroux's Lemma 12, first
  part. If the curvature of `α` is `-(2π) σ` and `k ≠ 0`, then `Z` is a Liouville vector field
  of the restriction of `σ`, by `TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq` and
  `dλ_s = σ` (`SymplecticGeometry.mextDeriv_zeroSetPrimitive`).
* `SymplecticGeometry.mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField_of_norm_zeroOnePart_le`:
  Giroux's Lemma 12, second part, at each point `x` where `s x ≠ 0`, `‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖` and
  the metric is `2πk σ(·, J ·)`: `(1 - κ²) / (2 (1 + κ²)) (‖Z x‖² + ‖dφ_x‖²) ≤ dφ_x (Z x)` for
  `φ = -log ‖s‖`. For this metric `g(Z x, v) = 2πk λ_s(J x v) = -β_x (J x v)`, so `Z x` is the
  vector `X` of the pointwise estimate, and `J x` preserves the norm since `σ` is alternating.
  The model `I` is general, so the inequality is stated at each point rather than as
  `SymplecticGeometry.IsGradientLike`, which needs the model `𝓘(ℝ, E)`.
  It is the case `h = 0`, `ε = 0` of the next estimate.
* `SymplecticGeometry.mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub`: the
  same estimate for a vector `X` at `x` with `σ_x(X, ·) = λ_s - dh_x`, such as the value at `x`
  of the Liouville field of `λ_s - dh`, at a point where moreover
  `2π |k| ‖s x‖ ‖dh_x‖ ≤ ε ‖∂ s(x)‖` with `ε < 1`, with `κ' = (κ + ε) / (1 - ε)` in place of
  `κ`. For `θ = 2πk h`, the section `s' = exp (i θ) • s` has the norm of `s` and phase form
  `β + dθ` (`CovariantDerivative.phaseForm_exp_mul_I_smul_of_norm_eq_one`), so
  `σ_x(X, ·) = λ_{s'}` at `x`, and `s'` satisfies the hypothesis with `κ'` by the
  bound on a change of phase above; the estimate is the pointwise one for `s'`. That `J x`
  preserves the norm of the metric is
  `TauCeti.SmoothAlmostComplexStructure.norm_apply_of_inner_eq_mul`
  (`Manifold/AlmostComplex/Metric.lean`).
* `mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible`, in the
  namespace `SymplecticGeometry`: the same estimate for `k > 0` and the metric
  `g = σ(·, J ·)` of a compatible pair (`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`), with
  every norm read in `g`, and the constant `min (c C) (c⁻¹ C)` for `c = 2πk` and the constant `C`
  above. The previous estimate applies to the metric `c g`, the constant rescaling
  `Bundle.ContMDiffRiemannianMetric.rescale` of `g`, whose norms of tangent vectors are those of
  `g` times `√c` (`Bundle.ContMDiffRiemannianMetric.norm_rescale`) and whose operator norms out of
  `T_x M` are those of `g` divided by `√c`
  (`Bundle.ContMDiffRiemannianMetric.opNorm_rescale`).
* `SymplecticGeometry.IsQuasiholomorphic.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add`,
  `SymplecticGeometry.IsQuasiholomorphic.one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply` and
  `SymplecticGeometry.IsQuasiholomorphic.mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField`:
  the three estimates above for a `κ`-quasiholomorphic section, whose hypothesis holds at every
  point, and
  `SymplecticGeometry.IsQuasiholomorphic.mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero`:
  for such a section with `κ < 1`, the critical points of `-log ‖s‖` are the zeros of `∂ s`.
* `SymplecticGeometry.exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection`: for a
  continuous Riemannian metric, if `∂ s` vanishes nowhere on a compact set `K`, then some `m > 0` is
  at most `‖∂ s(x)‖` for all `x` near `K`, by the lower semicontinuity of the operator norm
  (`IsCompact.exists_mem_nhdsSet_forall_le_norm_bundle`) and the smoothness of `∂ s`
  (`SymplecticGeometry.contMDiff_oneZeroPart_powerConnection`, in
  `AsymptoticallyHolomorphic/Basic.lean`). With `K` the zero set of `s`, this is
  the first step of the proof of Giroux's Proposition 13.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B,
  Definition 11, the proof of Lemma 12, and the proof of Proposition 13 (the critical points of
  `-log ‖s‖`)
-/

public section

open scoped Manifold ContDiff Topology InnerProductSpace
open TauCeti Bundle

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A section `s` of `PowerBundle P k` is **`κ`-quasiholomorphic**, for the almost complex
structure `J` and the connection form `α`, when at every point `x` the norm of the `(0,1)`-part
`J.zeroOnePart` of the covariant derivative `powerConnection α k s x` is at most `κ` times the
norm of its `(1,0)`-part `J.oneZeroPart`. The norms are the operator norms for the Riemannian
metric on `M` and the norm of the fibre.

Both sides are operator norms on the same tangent space, so multiplying the Riemannian metric by
a positive constant, such as passing from `g` to `k g`, multiplies them by the same factor and
leaves the condition unchanged. -/
def IsQuasiholomorphic (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℤ) (κ : ℝ)
    (s : Π y, PowerBundle P k y) : Prop :=
  ∀ x, ‖J.zeroOnePart (powerConnection α k s x)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s x)‖

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ} {κ κ' : ℝ}
  {s : Π y, PowerBundle P k y}

theorem isQuasiholomorphic_def :
    IsQuasiholomorphic J α k κ s ↔
      ∀ x, ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
        κ * ‖J.oneZeroPart (powerConnection α k s x)‖ :=
  Iff.rfl

/-- A `κ`-quasiholomorphic section is `κ'`-quasiholomorphic for every `κ' ≥ κ`. -/
theorem IsQuasiholomorphic.mono (hs : IsQuasiholomorphic J α k κ s) (hκ : κ ≤ κ') :
    IsQuasiholomorphic J α k κ' s := fun x ↦
  (hs x).trans (mul_le_mul_of_nonneg_right hκ (ContinuousLinearMap.opNorm_nonneg _))

/-- The zero section is `κ`-quasiholomorphic for every `κ`, since its covariant derivative
vanishes. -/
@[simp]
theorem isQuasiholomorphic_zero : IsQuasiholomorphic J α k κ (0 : Π y, PowerBundle P k y) := by
  intro x
  simp only [CovariantDerivative.zero, Pi.zero_apply, J.zeroOnePart_zero, J.oneZeroPart_zero,
    ContinuousLinearMap.opNorm_zero, mul_zero, le_refl]

/-- Multiplying a section that is differentiable at every point by a complex constant keeps it
`κ`-quasiholomorphic, since `D_k`, the `(1,0)`-part and the `(0,1)`-part commute with complex
constants. -/
theorem IsQuasiholomorphic.const_smul (hs : IsQuasiholomorphic J α k κ s)
    (hd : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) (c : ℂ) :
    IsQuasiholomorphic J α k κ (c • s) := by
  intro x
  rw [powerConnection_const_smul α k c (hd x), J.zeroOnePart_complex_smul,
    J.oneZeroPart_complex_smul, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs x) (norm_nonneg c)

/-- For a section that is differentiable at every point and a nonzero complex constant `c`, the
section `c • s` is `κ`-quasiholomorphic exactly when `s` is. -/
theorem isQuasiholomorphic_const_smul_iff
    (hd : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) {c : ℂ} (hc : c ≠ 0) :
    IsQuasiholomorphic J α k κ (c • s) ↔ IsQuasiholomorphic J α k κ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul hd c⟩
  simpa only [inv_smul_smul₀ hc] using
    h.const_smul (fun x ↦ (hd x).const_smul_section c) c⁻¹

/-! ### Changes of phase -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- **The covariant derivative of a change of phase.** For a real function `θ` and a section `s`
of `PowerBundle P k`, both differentiable at `x`, the section `y ↦ exp (i θ y) • s y` has
covariant derivative `exp (i θ x) • (D_k s x + i • dθ_x ⊗ s x)` at `x`. This is
`IsCovariantDerivativeOn.exp_mul_I_smul` for the complex linear connection `D_k`. -/
theorem powerConnection_exp_mul_I_smul {θ : M → ℝ} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x =
      Complex.exp (θ x * Complex.I) •
        (powerConnection α k s x + Complex.I • (mvfderiv I θ x).smulRight (s x)) :=
  (powerConnection α k).isCovariantDerivativeOnUniv.exp_mul_I_smul
    (isComplexLinearOperator_powerConnection α k) hs hθ

/-- **A change of phase moves the `(1,0)`-part by at most `‖s x‖ ‖dθ_x‖`.** For a real function
`θ` and a section `s`, both differentiable at `x`, and `J x` preserving the norm of the metric at
`x`, the norms of the `(1,0)`-parts of the covariant derivatives at `x` of
`y ↦ exp (i θ y) • s y` and of `s` differ by at most `‖s x‖ ‖dθ_x‖`. -/
theorem abs_norm_oneZeroPart_powerConnection_exp_mul_I_smul_sub_le {x : M}
    (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖) {θ : M → ℝ}
    (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    |‖J.oneZeroPart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖ -
        ‖J.oneZeroPart (powerConnection α k s x)‖| ≤ ‖s x‖ * ‖mvfderiv I θ x‖ := by
  rw [powerConnection_exp_mul_I_smul hθ hs, J.oneZeroPart_complex_smul, norm_smul,
    Complex.norm_exp_ofReal_mul_I, one_mul, J.oneZeroPart_add]
  refine (abs_norm_sub_norm_le _ (J.oneZeroPart (powerConnection α k s x))).trans ?_
  rw [add_sub_cancel_left]
  refine (J.norm_oneZeroPart_le hJ _).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul, ContinuousLinearMap.norm_smulRight_apply, mul_comm]

/-- **A change of phase moves the `(0,1)`-part by at most `‖s x‖ ‖dθ_x‖`.** For a real function
`θ` and a section `s`, both differentiable at `x`, and `J x` preserving the norm of the metric at
`x`, the norms of the `(0,1)`-parts of the covariant derivatives at `x` of
`y ↦ exp (i θ y) • s y` and of `s` differ by at most `‖s x‖ ‖dθ_x‖`. -/
theorem abs_norm_zeroOnePart_powerConnection_exp_mul_I_smul_sub_le {x : M}
    (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖) {θ : M → ℝ}
    (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) :
    |‖J.zeroOnePart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖ -
        ‖J.zeroOnePart (powerConnection α k s x)‖| ≤ ‖s x‖ * ‖mvfderiv I θ x‖ := by
  rw [powerConnection_exp_mul_I_smul hθ hs, J.zeroOnePart_complex_smul, norm_smul,
    Complex.norm_exp_ofReal_mul_I, one_mul, J.zeroOnePart_add]
  refine (abs_norm_sub_norm_le _ (J.zeroOnePart (powerConnection α k s x))).trans ?_
  rw [add_sub_cancel_left]
  refine (J.norm_zeroOnePart_le hJ _).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul, ContinuousLinearMap.norm_smulRight_apply, mul_comm]

/-- **A small change of phase keeps the quasiholomorphic inequality at a point.** Let `θ` be a
real function and `s` a section, both differentiable at `x`, with `J x` preserving the norm of the
metric at `x`. If `‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖` and `‖s x‖ ‖dθ_x‖ ≤ ε ‖∂ s(x)‖` with `ε < 1`, then
the section `s' = exp (i θ) • s` satisfies `‖∂̄ s'(x)‖ ≤ (κ + ε) / (1 - ε) ‖∂ s'(x)‖`. -/
theorem norm_zeroOnePart_powerConnection_exp_mul_I_smul_le {x : M}
    (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖) {θ : M → ℝ}
    (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) {ε : ℝ}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε : ‖s x‖ * ‖mvfderiv I θ x‖ ≤ ε * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε₁ : ε < 1) :
    ‖J.zeroOnePart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖ ≤
      (κ + ε) / (1 - ε) *
        ‖J.oneZeroPart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖ := by
  have ha := abs_le.1 (abs_norm_oneZeroPart_powerConnection_exp_mul_I_smul_sub_le (α := α) hJ hθ hs)
  have hb := abs_le.1 (abs_norm_zeroOnePart_powerConnection_exp_mul_I_smul_sub_le (α := α) hJ hθ hs)
  have ha₀ := norm_nonneg (J.oneZeroPart (powerConnection α k s x))
  have ha₀' := norm_nonneg
    (J.oneZeroPart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x))
  have hb₀ := norm_nonneg (J.zeroOnePart (powerConnection α k s x))
  set a := ‖J.oneZeroPart (powerConnection α k s x)‖
  set a' := ‖J.oneZeroPart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖
  set b := ‖J.zeroOnePart (powerConnection α k s x)‖
  set b' := ‖J.zeroOnePart (powerConnection α k (fun y ↦ Complex.exp (θ y * Complex.I) • s y) x)‖
  set δ := ‖s x‖ * ‖mvfderiv I θ x‖
  have hδ : 0 ≤ δ := by positivity
  have hε' : 0 < 1 - ε := sub_pos.2 hε₁
  rw [div_mul_eq_mul_div, le_div_iff₀ hε']
  rcases le_or_gt 0 (κ + ε) with h | h
  · -- `(κ + ε) a' - b' (1 - ε) ≥ (κ + ε) (a - δ) - (κ a + δ) (1 - ε) = (1 + κ) (ε a - δ) ≥ 0`.
    have h₁ := mul_le_mul_of_nonneg_left (show a - δ ≤ a' by linarith) h
    have h₂ := mul_le_mul_of_nonneg_right (show b' ≤ κ * a + δ by linarith) hε'.le
    have h₃ := mul_nonneg (show 0 ≤ 1 + κ by linarith) (show 0 ≤ ε * a - δ by linarith)
    nlinarith
  · -- Here `(κ + ε) a ≥ b + δ ≥ 0` forces `a = 0`, and then `δ = 0` and `a' = b' = 0`.
    have ha : a = 0 := le_antisymm (by nlinarith) ha₀
    rw [ha, mul_zero] at hε hκ
    nlinarith

/-- A section is `0`-quasiholomorphic exactly when the `(0,1)`-part of its covariant derivative
vanishes at every point. -/
theorem isQuasiholomorphic_zero_iff_zeroOnePart_eq_zero :
    IsQuasiholomorphic J α k 0 s ↔ ∀ x, J.zeroOnePart (powerConnection α k s x) = 0 := by
  simp only [isQuasiholomorphic_def, zero_mul]
  refine forall_congr' fun x ↦ ?_
  rw [← ContinuousLinearMap.opNorm_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (ContinuousLinearMap.opNorm_nonneg _), le_of_eq⟩

/-- The norms of the two parts of `D_k s x` at a point `x` where `s` is differentiable and nonzero
and `J x` preserves the norm of the Riemannian metric. By the local form, `D_k s x` is the
rank-one form `(dρ_x + i ρ(x) β_x) ⊗ u x`, so its parts have half the norms of the real covectors
`dρ_x ± ρ(x) β_x ∘ J x`. -/
private theorem norm_parts_powerConnection {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖J.oneZeroPart (powerConnection α k s x)‖ =
      ‖mvfderiv I (fun y ↦ ‖s y‖) x +
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ / 2 ∧
    ‖J.zeroOnePart (powerConnection α k s x)‖ =
      ‖mvfderiv I (fun y ↦ ‖s y‖) x -
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ / 2 := by
  set dρ := mvfderiv I (fun y ↦ ‖s y‖) x
  set β := (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
    (fun y ↦ NormedSpace.normalize (s y)) x
  -- The complex one-form `dρ_x + i ρ(x) β_x`, so that `D_k s x = η ⊗ u x` by the local form.
  set η : TangentSpace I x →L[ℝ] ℂ :=
    Complex.ofRealCLM ∘L dρ + Complex.I • (Complex.ofRealCLM ∘L (‖s x‖ • β))
  have hD : powerConnection α k s x = η.smulRight (NormedSpace.normalize (s x)) := by
    ext v
    rw [powerConnection_eq_smul_normalize α k hd hx v]
    simp only [Complex.ofReal_mul, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, η, dρ, β]
  have ha : Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L J.toEndomorphism x =
      dρ + ‖s x‖ • (β ∘L J.toEndomorphism x) := by
    ext v; simp [η]
  have hb : Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L J.toEndomorphism x =
      dρ - ‖s x‖ • (β ∘L J.toEndomorphism x) := by
    ext v; simp [η]
  have hu : ‖NormedSpace.normalize (s x)‖ = 1 := NormedSpace.norm_normalize hx
  rw [hD, J.norm_zeroOnePart_smulRight hJ, J.norm_oneZeroPart_smulRight hJ, ha, hb, hu, mul_one,
    mul_one]
  exact ⟨rfl, rfl⟩

/-- The norm of the `(1,0)`-part of `D_k s x` at a point `x` where `s` is differentiable and
nonzero and `J x` preserves the norm of the Riemannian metric: with `ρ = ‖s‖`,
`u = normalize s` and `β_x` the phase form of `u` at `x`, it is half the norm of the real covector
`dρ_x + ρ(x) β_x ∘ J x`. -/
theorem norm_oneZeroPart_powerConnection {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖J.oneZeroPart (powerConnection α k s x)‖ =
      ‖mvfderiv I (fun y ↦ ‖s y‖) x +
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ / 2 :=
  (norm_parts_powerConnection hJ hd hx).1

/-- The norm of the `(0,1)`-part of `D_k s x` at a point `x` where `s` is differentiable and
nonzero and `J x` preserves the norm of the Riemannian metric: with `ρ = ‖s‖`,
`u = normalize s` and `β_x` the phase form of `u` at `x`, it is half the norm of the real covector
`dρ_x - ρ(x) β_x ∘ J x`. -/
theorem norm_zeroOnePart_powerConnection {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖J.zeroOnePart (powerConnection α k s x)‖ =
      ‖mvfderiv I (fun y ↦ ‖s y‖) x -
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ / 2 :=
  (norm_parts_powerConnection hJ hd hx).2

/-- **The inequality of Giroux's Lemma 12 at a point where `s ≠ 0`.** Let `s` be a section of
`PowerBundle P k`, differentiable at `x` with `s x ≠ 0`, such that at `x` the `(0,1)`-part of
`D_k s x` has norm at most `κ` times the norm of its `(1,0)`-part, and suppose that `J x`
preserves the norm of the Riemannian metric at `x`. Write `ρ = ‖s‖`,
`u = normalize s`, and
`β_x = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x`, so
that `β_x v = ⟪i u x, D_k u x v⟫` as in `SymplecticGeometry.powerConnection_eq_smul_normalize`.
Then the real covectors
`a = dρ_x + ρ(x) β_x ∘ J x` and `b = dρ_x - ρ(x) β_x ∘ J x` at `x` satisfy `‖b‖ ≤ κ ‖a‖`: up to
the same factor `1 / 2`, they are the norms of the `(1,0)`- and `(0,1)`-parts of `D_k s x`. -/
theorem norm_mvfderiv_sub_le_mul_norm_mvfderiv_add_of_norm_zeroOnePart_le {x : M}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖mvfderiv I (fun y ↦ ‖s y‖) x -
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ ≤
      κ * ‖mvfderiv I (fun y ↦ ‖s y‖) x +
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ := by
  rw [norm_zeroOnePart_powerConnection hJ hd hx, norm_oneZeroPart_powerConnection hJ hd hx] at hκ
  linarith

/-- The inequality of `norm_mvfderiv_sub_le_mul_norm_mvfderiv_add_of_norm_zeroOnePart_le` for a
`κ`-quasiholomorphic section `s`, differentiable at `x` with `s x ≠ 0`, at a point `x` where
`J x` preserves the norm of the Riemannian metric:
`‖dρ_x - ρ(x) β_x ∘ J x‖ ≤ κ ‖dρ_x + ρ(x) β_x ∘ J x‖`. -/
theorem IsQuasiholomorphic.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add
    (hs : IsQuasiholomorphic J α k κ s) {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖mvfderiv I (fun y ↦ ‖s y‖) x -
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ ≤
      κ * ‖mvfderiv I (fun y ↦ ‖s y‖) x +
        ‖s x‖ • ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x)‖ :=
  norm_mvfderiv_sub_le_mul_norm_mvfderiv_add_of_norm_zeroOnePart_le (hs x) hJ hd hx

/-- **The pointwise estimate of Giroux's Lemma 12.** Let `s` be a section of `PowerBundle P k`,
differentiable at `x` with `s x ≠ 0`, such that at `x` the `(0,1)`-part of `D_k s x` has norm at
most `κ` times the norm of its `(1,0)`-part, and suppose that `J x` preserves the
norm of the Riemannian metric at `x`. Let `φ = -log ‖s‖`, let `u = normalize s` be the unit section
and `β_x = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x`, so that
`β_x v = ⟪i u x, D_k u x v⟫`, and let
`X` be a tangent vector at `x` with `⟪X, v⟫ = -β_x (J x v)` for every `v`, that is,
the vector dual, through the Riemannian metric, to the covector `-β_x ∘ J x`. Then
`(1 - κ²) (‖X‖² + ‖dφ_x‖²) ≤ 2 (1 + κ²) dφ_x X`.

For `0 ≤ κ < 1`, as Giroux takes it, this says that `dφ_x X` is at least
`(1 - κ²) / (2 (1 + κ²))` times `‖X‖² + ‖dφ_x‖²`. -/
theorem one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le
    [CompleteSpace E] {x : M}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) {X : TangentSpace I x}
    (hX : ∀ v, ⟪X, v⟫_ℝ =
      -(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun y ↦ NormedSpace.normalize (s y)) x (J x v)) :
    (1 - κ ^ 2) * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      2 * (1 + κ ^ 2) * mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  set dρ := mvfderiv I (fun y ↦ ‖s y‖) x
  set B := (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
    (fun y ↦ NormedSpace.normalize (s y)) x ∘L J.toEndomorphism x
  set e := InnerProductSpace.toDual ℝ (TangentSpace I x)
  -- `X` is the dual vector of `-B`.
  obtain rfl : X = -e.symm B := ext_inner_right ℝ fun v ↦ by
    rw [hX, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simp [B]
  have h := norm_mvfderiv_sub_le_mul_norm_mvfderiv_add_of_norm_zeroOnePart_le hκ hJ hd hx
  have hρ : 0 < ‖s x‖ := norm_pos_iff.2 hx
  -- `dφ_x = -ρ(x)⁻¹ dρ_x`.
  rw [mvfderiv_neg_log_comp (hd.norm_bundle hx) hρ.ne']
  set ρ := ‖s x‖
  -- `dφ_x + B = -ρ(x)⁻¹ (dρ_x - ρ(x) B)` and `dφ_x - B = -ρ(x)⁻¹ (dρ_x + ρ(x) B)`.
  have hadd : e.symm (-ρ⁻¹ • dρ) + e.symm B = -ρ⁻¹ • e.symm (dρ - ρ • B) := by
    simp only [map_sub, map_smul, map_neg, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hρ.ne',
      neg_smul, one_smul]
    abel
  have hsub : e.symm (-ρ⁻¹ • dρ) - e.symm B = -ρ⁻¹ • e.symm (dρ + ρ • B) := by
    simp only [map_add, map_smul, map_neg, smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hρ.ne',
      neg_smul, one_smul]
    abel
  have key : ‖e.symm (-ρ⁻¹ • dρ) + e.symm B‖ ≤ κ * ‖e.symm (-ρ⁻¹ • dρ) - e.symm B‖ := by
    rw [hadd, hsub, norm_smul, norm_smul, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have := one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub key
  rw [add_comm, InnerProductSpace.toDual_symm_apply] at this
  simpa only [norm_neg, LinearIsometryEquiv.norm_map, map_neg, inner_neg_right] using this

/-- The estimate of `one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le` for a
`κ`-quasiholomorphic section `s`, differentiable at `x` with `s x ≠ 0`, at a point `x` where
`J x` preserves the norm of the Riemannian metric: for `φ = -log ‖s‖` and `X` the metric dual of
`-β_x ∘ J x`, `(1 - κ²) (‖X‖² + ‖dφ_x‖²) ≤ 2 (1 + κ²) dφ_x X`. -/
theorem IsQuasiholomorphic.one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply [CompleteSpace E]
    (hs : IsQuasiholomorphic J α k κ s) {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) {X : TangentSpace I x}
    (hX : ∀ v, ⟪X, v⟫_ℝ =
      -(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun y ↦ NormedSpace.normalize (s y)) x (J x v)) :
    (1 - κ ^ 2) * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      2 * (1 + κ ^ 2) * mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X :=
  one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le (hs x) hJ hd hx hX

/-- **The critical points of `-log ‖s‖` where `κ < 1`.** Let `s` be a section of
`PowerBundle P k`, differentiable at `x` with `s x ≠ 0`, such that at `x` the `(0,1)`-part of
`D_k s x` has norm at most `κ` times the norm of its `(1,0)`-part, with `κ < 1`. Then `x` is a
critical point of `φ = -log ‖s‖` exactly when the `(1,0)`-part `∂ s(x)` of `D_k s x` vanishes. -/
theorem mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le {x : M}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖) (hκ₁ : κ < 1)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    mvfderiv I (fun y ↦ -Real.log ‖s y‖) x = 0 ↔ J.oneZeroPart (powerConnection α k s x) = 0 := by
  have hρ : ‖s x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hcov := isMetricCompatible_powerConnection α k
  -- `dφ_x = -ρ(x)⁻¹ dρ_x`, so `dφ_x = 0` exactly when `dρ_x = 0`.
  rw [mvfderiv_neg_log_comp (hd.norm_bundle hx) hρ, smul_eq_zero_iff_right (by simpa using hρ)]
  constructor
  · intro h
    -- At a critical point of `‖s‖`, hence of `‖s‖²`, the two parts have equal norms.
    have hcrit : mvfderiv I (fun y ↦ ‖s y‖ ^ 2) x = 0 := by
      ext v
      have := hcov.mvfderiv_norm hd hx v
      rw [h, zero_apply, eq_comm, div_eq_zero_iff, or_iff_left hρ] at this
      rw [hcov.mvfderiv_norm_sq hd, this, mul_zero, zero_apply]
    rw [← hcov.norm_oneZeroPart_eq_norm_zeroOnePart J (PowerBundle.finrank_eq_one P k x) hd hx
      hcrit] at hκ
    rw [← ContinuousLinearMap.opNorm_zero_iff]
    nlinarith [norm_nonneg (J.oneZeroPart (powerConnection α k s x))]
  · intro h
    have hD := (J.eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le hκ).2 h
    ext v
    rw [hcov.mvfderiv_norm hd hx v, hD, zero_apply, inner_zero_left, zero_div, zero_apply]

/-- With the hypotheses of
`mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le`, `x` is a
critical point of `φ = -log ‖s‖` exactly when `D_k s x` vanishes. -/
theorem mvfderiv_neg_log_norm_eq_zero_iff_powerConnection_eq_zero_of_norm_zeroOnePart_le {x : M}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖) (hκ₁ : κ < 1)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    mvfderiv I (fun y ↦ -Real.log ‖s y‖) x = 0 ↔ powerConnection α k s x = 0 := by
  rw [mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le hκ hκ₁ hd hx,
    J.eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le hκ]

/-- For a `κ`-quasiholomorphic section `s` with `κ < 1`, differentiable at `x` with `s x ≠ 0`,
`x` is a critical point of `φ = -log ‖s‖` exactly when the `(1,0)`-part `∂ s(x)` of `D_k s x`
vanishes. -/
theorem IsQuasiholomorphic.mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero
    (hs : IsQuasiholomorphic J α k κ s) (hκ₁ : κ < 1) {x : M}
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    mvfderiv I (fun y ↦ -Real.log ‖s y‖) x = 0 ↔ J.oneZeroPart (powerConnection α k s x) = 0 :=
  mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le (hs x) hκ₁ hd hx

/-! ### A lower bound on `∂ s` near a compact set -/

section LowerBound

variable [FiniteDimensional ℝ E]

/-- **A lower bound on `∂ s` near a compact set.** For a continuous Riemannian metric on `M`, a
connection form `α` and a smooth section `s` of `PowerBundle P k`, if the `(1,0)`-part
`∂ s(x) = J.oneZeroPart (powerConnection α k s x)` vanishes at no point of a compact set `K`, then
there are a neighbourhood `U` of `K` and `m > 0` with `m ≤ ‖∂ s(x)‖` for every `x ∈ U`. -/
theorem exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))
    {K : Set M} (hK : IsCompact K) (h0 : ∀ x ∈ K, J.oneZeroPart (powerConnection α k s x) ≠ 0) :
    ∃ U ∈ 𝓝ˢ K, ∃ m > 0, ∀ x ∈ U, m ≤ ‖J.oneZeroPart (powerConnection α k s x)‖ :=
  hK.exists_mem_nhdsSet_forall_le_norm_bundle (b := id)
    (contMDiff_oneZeroPart_powerConnection hα hs).continuous h0

end LowerBound

/-! ### The Liouville field of `λ_s` -/

section LiouvilleField

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}

variable (α k) in
/-- **The Liouville field of `λ_s`.** For a nondegenerate two-form `σ` and a smooth section `s`
of `PowerBundle P k`, the smooth vector field `Z` on the open set `W = Bundle.nonzeroOpens hs`
where `s` does not vanish that contracts with the restriction of `σ` to `W` to the primitive
`λ_s = zeroSetPrimitive α k hα hs`: `ι_Z σ = λ_s`, that is, `σ(Z, ·) = λ_s`. -/
noncomputable def zeroSetLiouvilleField (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    Cₛ^∞⟮I; E, TangentSpace I (M := nonzeroOpens hs)⟯ :=
  (hσ.isNondegenerate_mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_subtype_val (I := I) (n := ∞))).interiorEquiv.symm
      (zeroSetPrimitive α k hα hs)

variable (α k) in
/-- The field `zeroSetLiouvilleField` unfolds as the inverse of the contraction equivalence
`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` of the restriction of `σ`, applied to
`λ_s`. -/
theorem zeroSetLiouvilleField_def (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    zeroSetLiouvilleField α k hα hσ hs =
      (hσ.isNondegenerate_mpullback_of_isLocalDiffeomorph
        (isLocalDiffeomorph_subtype_val (I := I) (n := ∞))).interiorEquiv.symm
          (zeroSetPrimitive α k hα hs) :=
  (rfl)

variable (α k) in
/-- A smooth vector field `Y` on the open set where `s` does not vanish is the field
`zeroSetLiouvilleField` if and only if it contracts with the restriction of `σ` to the
primitive `λ_s`: `ι_Y σ = λ_s`. -/
theorem eq_zeroSetLiouvilleField_iff (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {Y : Cₛ^∞⟮I; E, TangentSpace I (M := nonzeroOpens hs)⟯} :
    Y = zeroSetLiouvilleField α k hα hσ hs ↔
      RoughForm.interior Y (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val =
        (zeroSetPrimitive α k hα hs).val := by
  rw [zeroSetLiouvilleField_def, LinearEquiv.eq_symm_apply,
    SmoothTwoForm.IsNondegenerate.interiorEquiv_apply, Subtype.ext_iff,
    SmoothTwoForm.coe_interiorₗ]

variable (α k) in
/-- The field `zeroSetLiouvilleField` contracts with the restriction of `σ` to the primitive
`λ_s`: `ι_Z σ = λ_s`. -/
theorem interior_zeroSetLiouvilleField (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    RoughForm.interior (zeroSetLiouvilleField α k hα hσ hs)
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val =
      (zeroSetPrimitive α k hα hs).val :=
  SmoothTwoForm.IsNondegenerate.interior_interiorEquiv_symm _ _

variable (α k) in
/-- At a point `x` of the open set where `s` does not vanish, `σ_x(Z x, v) = λ_s(v)` for the
field `Z = zeroSetLiouvilleField α k hα hσ hs`, so
`σ_x(Z x, v) = -(2πk)⁻¹ β_x v` for the phase form
`β_x = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x` of the unit section
`u = normalize s`. -/
theorem eval₂_zeroSetLiouvilleField (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (x : nonzeroOpens hs) (v : TangentSpace I (x : M)) :
    σ.eval₂ x (zeroSetLiouvilleField α k hα hσ hs x) v =
      -(2 * Real.pi * k)⁻¹ *
        (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
          (fun z ↦ NormedSpace.normalize (s z)) x v := by
  rw [zeroSetLiouvilleField_def]
  exact (SmoothForm.eval₂_mpullback_subtypeVal σ x _ v).symm.trans <|
    (SmoothTwoForm.IsNondegenerate.eval₂_interiorEquiv_symm _ _ x v).trans
      (zeroSetPrimitive_apply α k hα hs x v)

variable [I.Boundaryless]

variable (α) in
/-- **The Liouville field of `λ_s` is Liouville.** Let `α` be a connection form with curvature
`-(2π) σ` for a nondegenerate two-form `σ`, `k ≠ 0`, and `s` a smooth section of
`PowerBundle P k`. On the open set where `s` does not vanish, the field
`Z = zeroSetLiouvilleField α k hα hσ hs` with `ι_Z σ = λ_s` is a Liouville vector field of the
restriction of `σ`, since `dλ_s` is that restriction (`mextDeriv_zeroSetPrimitive`). -/
theorem isLiouvilleVectorField_zeroSetLiouvilleField (hα : IsCircleConnectionForm α)
    (hσ : σ.IsNondegenerate) (hασ : hα.curvature = -(2 * Real.pi) • σ) (hk : k ≠ 0)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    IsLiouvilleVectorField (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val
      (zeroSetLiouvilleField α k hα hσ hs) := by
  have hd := mextDeriv_zeroSetPrimitive α hα hασ hk hs
  rw [← hd]
  refine isLiouvilleVectorField_mextDeriv_of_interior_eq
    ((zeroSetPrimitive α k hα hs).isSmoothForm.of_le (by simp))
    ((zeroSetLiouvilleField α k hα hσ hs).contMDiff.mdifferentiable (by simp)) ?_
  rw [hd, interior_zeroSetLiouvilleField]

end LiouvilleField

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}

/-- **The pseudogradient estimate of Giroux's Lemma 12 after a change of primitive.** Let `s` be
a smooth section of `PowerBundle P k` with `k ≠ 0`, `σ` a two-form, `x` a point where `s` does
not vanish, at which the Riemannian metric is `2πk σ(·, J ·)` and
`‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖`, and `h` a real function differentiable at `x` with
`2π |k| ‖s x‖ ‖dh_x‖ ≤ ε ‖∂ s(x)‖` for some `ε < 1`. If a tangent vector `X` at `x` satisfies
`σ_x(X, ·) = λ_s - dh_x`, for the primitive `λ_s = zeroSetPrimitive α k hα hs`, as does the value
at `x` of a field `Y` with `ι_Y σ = λ_s - dh`, then, for `φ = -log ‖s‖` and
`κ' = (κ + ε) / (1 - ε)`,
`(1 - κ'²) / (2 (1 + κ'²)) * (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X`.

For `θ = 2πk h`, the section `s' = exp (i θ) • s` has the same norm as `s`, its unit section has
phase form `β_x + dθ_x` (`CovariantDerivative.phaseForm_exp_mul_I_smul_of_norm_eq_one`), so that
`X` is the metric dual of `-β'_x ∘ J x` for it, and it satisfies `‖∂̄ s'(x)‖ ≤ κ' ‖∂ s'(x)‖`
(`norm_zeroOnePart_powerConnection_exp_mul_I_smul_le`); the estimate is that of
`one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le` for `s'`. -/
theorem mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub
    (hα : IsCircleConnectionForm α) (hk : k ≠ 0)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {x : nonzeroOpens hs} {h : M → ℝ} (hh : MDifferentiableAt I 𝓘(ℝ) h x) {ε : ℝ}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε : 2 * Real.pi * |(k : ℝ)| * (‖s x‖ * ‖mvfderiv I h x‖) ≤
      ε * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε₁ : ε < 1)
    (hg : ∀ u v : TangentSpace I (x : M), ⟪u, v⟫_ℝ = 2 * Real.pi * k * σ.eval₂ x u (J x v))
    {X : TangentSpace I (x : M)}
    (hX : ∀ v, σ.eval₂ x X v = (zeroSetPrimitive α k hα hs).val x ![v] - mvfderiv I h x v) :
    (1 - ((κ + ε) / (1 - ε)) ^ 2) / (2 * (1 + ((κ + ε) / (1 - ε)) ^ 2)) *
        (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  have hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x :=
    (hs x).mdifferentiableAt (by simp)
  have hx : s x ≠ 0 := mem_nonzeroOpens.1 x.property
  have hk' : (2 * Real.pi * k : ℝ) ≠ 0 := by
    have := Real.pi_pos.ne'
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    positivity
  -- The change of phase `θ = 2πk h`.
  set θ : M → ℝ := fun y ↦ (2 * Real.pi * k) • h y
  have hθ : MDifferentiableAt I 𝓘(ℝ) θ x := hh.const_smul _
  have hdθ : mvfderiv I θ x = (2 * Real.pi * k) • mvfderiv I h x := mvfderiv_const_smul hh _
  set s' : Π y, PowerBundle P k y := fun y ↦ Complex.exp (θ y * Complex.I) • s y
  have hnorm (y : M) : ‖s' y‖ = ‖s y‖ := by
    simp only [s', norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hd' : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s' y)) x :=
    hd.complex_smul_section
      (((Complex.ofRealCLM.differentiableAt.mul_const Complex.I).cexp).comp_mdifferentiableAt hθ)
  have hx' : s' x ≠ 0 := smul_ne_zero (Complex.exp_ne_zero _) hx
  -- `s'` is `κ'`-quasiholomorphic at `x`.
  have hJ := J.norm_apply_of_inner_eq_mul hg
  have hκ' := norm_zeroOnePart_powerConnection_exp_mul_I_smul_le (α := α) hJ hθ hd hκ (ε := ε)
    (by
      rw [hdθ, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two,
        abs_of_pos Real.pi_pos]
      linarith) hε₁
  -- The phase form of the unit section of `s'` is `β_x + dθ_x`.
  have hβ : (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun y ↦ NormedSpace.normalize (s' y)) x =
      (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun y ↦ NormedSpace.normalize (s y)) x + mvfderiv I θ x := by
    have hu : (fun y ↦ NormedSpace.normalize (s' y)) =
        fun y ↦ Complex.exp (θ y * Complex.I) • (NormedSpace.normalize (s y)) := by
      ext1 y
      rw [NormedSpace.normalize.eq_1, NormedSpace.normalize.eq_1, hnorm, smul_comm]
    rw [hu, CovariantDerivative.phaseForm_exp_mul_I_smul_of_norm_eq_one _
      (isComplexLinearOperator_powerConnection α k) hθ (hd.normalize_bundle hx)
      (NormedSpace.norm_normalize hx)]
  -- `X` is the metric dual of `-β'_x ∘ J x`.
  have hX' (v : TangentSpace I (x : M)) :
      ⟪X, v⟫_ℝ = -(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
        (fun y ↦ NormedSpace.normalize (s' y)) x (J x v) := by
    rw [hg, hX, zeroSetPrimitive_apply α k hα hs x (J x v), hβ, add_apply, hdθ, smul_apply,
      smul_eq_mul]
    field_simp [hk']
    ring
  have h' := one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply_of_norm_zeroOnePart_le hκ' hJ hd' hx'
    hX'
  have hφ : (fun y ↦ -Real.log ‖s' y‖) = fun y ↦ -Real.log ‖s y‖ := by
    ext1 y
    rw [hnorm]
  rw [hφ] at h'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The pseudogradient estimate of Giroux's Lemma 12 at a point.** Let `s` be a smooth section
of `PowerBundle P k` with `k ≠ 0`, `σ` a nondegenerate two-form,
`Z = zeroSetLiouvilleField α k hα hσ hs` the field with `ι_Z σ = λ_s` on the open set where `s`
does not vanish, and `x` a point of that set at which the Riemannian metric is `2πk σ(·, J ·)`
and the `(0,1)`-part of `D_k s x` has norm at most `κ` times the norm of its `(1,0)`-part.
Then, for `φ = -log ‖s‖`,
`(1 - κ²) / (2 (1 + κ²)) * (‖Z x‖² + ‖dφ_x‖²) ≤ dφ_x (Z x)`.
The open set carries no Riemannian metric of its own, so `Z x` is read as a vector of `T_x M`,
which is the tangent space of the open set at `x` by definition, and `‖Z x‖` is its norm for the
Riemannian metric of `M`, the metric of `hg`.

This is the case `h = 0`, `ε = 0`, `X = Z x` of
`mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub`. -/
theorem mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField_of_norm_zeroOnePart_le
    (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate) (hk : k ≠ 0)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {x : nonzeroOpens hs}
    (hκ : ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
      κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hg : ∀ u v : TangentSpace I (x : M), ⟪u, v⟫_ℝ = 2 * Real.pi * k * σ.eval₂ x u (J x v)) :
    (1 - κ ^ 2) / (2 * (1 + κ ^ 2)) *
        -- The `show` reads `Z x` in `T_x M`, whose Riemannian metric gives `‖Z x‖`.
        (‖(show TangentSpace I (x : M) from zeroSetLiouvilleField α k hα hσ hs x)‖ ^ 2 +
          ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      mvfderiv I (fun y ↦ -Real.log ‖s y‖) x (zeroSetLiouvilleField α k hα hσ hs x) := by
  simpa using mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub hα hk hs
    (h := fun _ ↦ 0) mdifferentiableAt_const hκ (ε := 0)
    (by simp [mvfderiv_const, ContinuousLinearMap.opNorm_zero]) zero_lt_one hg
    (X := zeroSetLiouvilleField α k hα hσ hs x)
    fun v ↦ by
      rw [eval₂_zeroSetLiouvilleField, zeroSetPrimitive_apply α k hα hs x v, mvfderiv_const]; simp

/-- **The pseudogradient estimate of Giroux's Lemma 12.** Let `s` be a smooth
`κ`-quasiholomorphic section of `PowerBundle P k` with `k ≠ 0`, `σ` a nondegenerate two-form,
`Z = zeroSetLiouvilleField α k hα hσ hs` the field with `ι_Z σ = λ_s` on the open set where `s`
does not vanish, and `x` a point of that set at which the Riemannian metric is `2πk σ(·, J ·)`.
Then, for `φ = -log ‖s‖`,
`(1 - κ²) / (2 (1 + κ²)) * (‖Z x‖² + ‖dφ_x‖²) ≤ dφ_x (Z x)`, where `‖Z x‖` is the norm of
`Z x` in `T_x M`, as in
`mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField_of_norm_zeroOnePart_le`, which needs the
hypothesis on `s` at `x` only.

The model `I` is arbitrary, so this is the inequality of `SymplecticGeometry.IsGradientLike` at
one point, for this metric and the constant `(1 - κ²) / (2 (1 + κ²))`, which is positive for
`0 ≤ κ < 1`, as Giroux takes it. -/
theorem IsQuasiholomorphic.mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField
    (hq : IsQuasiholomorphic J α k κ s) (hα : IsCircleConnectionForm α) (hσ : σ.IsNondegenerate)
    (hk : k ≠ 0)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {x : nonzeroOpens hs}
    (hg : ∀ u v : TangentSpace I (x : M), ⟪u, v⟫_ℝ = 2 * Real.pi * k * σ.eval₂ x u (J x v)) :
    (1 - κ ^ 2) / (2 * (1 + κ ^ 2)) *
        -- The `show` reads `Z x` in `T_x M`, whose Riemannian metric gives `‖Z x‖`.
        (‖(show TangentSpace I (x : M) from zeroSetLiouvilleField α k hα hσ hs x)‖ ^ 2 +
          ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      mvfderiv I (fun y ↦ -Real.log ‖s y‖) x (zeroSetLiouvilleField α k hα hσ hs x) :=
  mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField_of_norm_zeroOnePart_le hα hσ hk hs (hq x) hg

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- **The pseudogradient estimate of Giroux's Lemma 12 for the metric of a compatible pair.** Let
`σ` be compatible with `J`, with metric `g = σ(·, J ·)` (`hc.riemannianBundle`), `k > 0`, `s` a
smooth section of `PowerBundle P k`, `x` a point where `s` does not vanish and
`‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖`, and `h` a real function differentiable at `x` with
`2πk ‖s x‖ ‖dh_x‖ ≤ ε ‖∂ s(x)‖` for some `ε < 1`, all norms for `g`. If a tangent vector `X` at
`x` satisfies `σ_x(X, ·) = λ_s - dh_x`, then, for `φ = -log ‖s‖`, `κ' = (κ + ε) / (1 - ε)`,
`C = (1 - κ'²) / (2 (1 + κ'²))` and `c = 2πk`,
`min (c C) (c⁻¹ C) * (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X`, the norms again for `g`. For `C ≥ 0` the
constant is `min c c⁻¹ * C`.

This is `mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub` for the metric
`c g`, the rescaling `Bundle.ContMDiffRiemannianMetric.rescale` of `g` by the constant `c`: for
it, the norms of tangent vectors are multiplied by `√c` (Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.norm_rescale`) and the operator norms out of `T_x M` are divided
by `√c` (`Bundle.ContMDiffRiemannianMetric.opNorm_rescale`), so the hypotheses carry over, while
`‖X‖²` gains the factor `c` and `‖dφ_x‖²` the factor `c⁻¹`. -/
theorem mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible
    (hα : IsCircleConnectionForm α) (hc : σ.Compatible J) (hk : 0 < k)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {x : nonzeroOpens hs} {h : M → ℝ} (hh : MDifferentiableAt I 𝓘(ℝ) h x) {ε : ℝ}
    (hκ : letI := hc.riemannianBundle
      ‖J.zeroOnePart (powerConnection α k s x)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε : letI := hc.riemannianBundle
      2 * Real.pi * k * (‖s x‖ * ‖mvfderiv I h x‖) ≤
        ε * ‖J.oneZeroPart (powerConnection α k s x)‖)
    (hε₁ : ε < 1) {X : TangentSpace I (x : M)}
    (hX : ∀ v, σ.eval₂ x X v = (zeroSetPrimitive α k hα hs).val x ![v] - mvfderiv I h x v) :
    letI := hc.riemannianBundle
    min (2 * Real.pi * k * ((1 - ((κ + ε) / (1 - ε)) ^ 2) / (2 * (1 + ((κ + ε) / (1 - ε)) ^ 2))))
        ((2 * Real.pi * k)⁻¹ *
          ((1 - ((κ + ε) / (1 - ε)) ^ 2) / (2 * (1 + ((κ + ε) / (1 - ε)) ^ 2)))) *
        (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  -- Read every norm of `g` through `hc.metric`, as the rescaling lemmas state them.
  rw [SmoothTwoForm.Compatible.riemannianBundle_def] at hκ hε ⊢
  set c : ℝ := 2 * Real.pi * k
  have hc₀ : 0 < c := by
    have : (0 : ℝ) < k := Int.cast_pos.2 hk
    positivity
  set C := (1 - ((κ + ε) / (1 - ε)) ^ 2) / (2 * (1 + ((κ + ε) / (1 - ε)) ^ 2))
  -- The metric `c g` and the comparison of its norms with those of `g`.
  set g' := hc.metric.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc₀
  have hv := hc.metric.norm_rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc₀) (x : M)
  have hsc : 0 < (√c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc₀)
  -- The hypotheses of the estimate for `c g`.
  have hκ' : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
        κ * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
    rw [hc.metric.opNorm_rescale _ contMDiff_const (fun _ ↦ hc₀),
      hc.metric.opNorm_rescale _ contMDiff_const (fun _ ↦ hc₀), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hκ hsc.le
  have hε' : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      2 * Real.pi * |(k : ℝ)| * (‖s x‖ * ‖mvfderiv I h x‖) ≤
        ε * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
    rw [hc.metric.opNorm_rescale _ contMDiff_const (fun _ ↦ hc₀),
      hc.metric.opNorm_rescale _ contMDiff_const (fun _ ↦ hc₀), abs_of_pos (Int.cast_pos.2 hk),
      mul_left_comm ‖s x‖, ← mul_assoc, mul_left_comm ε]
    exact (mul_le_mul_of_nonneg_left hε hsc.le).trans_eq' (by ring)
  have hg : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      ∀ u v : TangentSpace I (x : M), ⟪u, v⟫_ℝ = 2 * Real.pi * k * σ.eval₂ x u (J x v) := by
    intro u v
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle,
      ContMDiffRiemannianMetric.rescale_inner, SmoothTwoForm.Compatible.metric_inner]
  have key : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      C * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
        mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X :=
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub hα hk.ne' hs hh hκ' hε'
      hε₁ hg hX
  -- Back to `g`: `‖X‖²` gains the factor `c` and `‖dφ_x‖²` the factor `c⁻¹`.
  rw [hv, hc.metric.opNorm_rescale _ contMDiff_const (fun _ ↦ hc₀), mul_pow, mul_pow,
    Real.sq_sqrt hc₀.le, inv_pow, Real.sq_sqrt hc₀.le] at key
  have final (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : C * (c * a + c⁻¹ * b) ≤ d) :
      min (c * C) (c⁻¹ * C) * (a + b) ≤ d := by
    have h₁ := min_le_left (c * C) (c⁻¹ * C)
    have h₂ := min_le_right (c * C) (c⁻¹ * C)
    nlinarith
  exact final _ _ _ (sq_nonneg _) (sq_nonneg _) key

end SymplecticGeometry

end
