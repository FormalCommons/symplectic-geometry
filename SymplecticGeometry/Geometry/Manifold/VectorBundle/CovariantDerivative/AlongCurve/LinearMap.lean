/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic

/-!
# Covariant product rule along a curve for linear maps out of a finite-dimensional space

Tau Ceti's `CovariantDerivative.alongCurve` differentiates a tangent field `V r` along a curve
`γ`. This file proves the product rule for a field of the form `r ↦ Φ r (c r)`, where each
`Φ r : W →L[𝕜] TangentSpace I (γ r)` is a continuous linear map out of a fixed
finite-dimensional normed space `W` and `c : 𝕜 → W` is a curve in that space: the covariant
derivative splits into that of the field with the vector frozen at `c t`, and `Φ t` applied to
the ordinary derivative of `c`.

Tau Ceti proves this as `CovariantDerivative.alongCurve_apply_apply` when `W` is the model space
`E` of the manifold. The proof here is that one, with a basis of `W` in place of a basis of `E`:
expand `c r` in the basis, apply the additivity `CovariantDerivative.alongCurve_sum` and the
scalar Leibniz rule `CovariantDerivative.alongCurve_smul` to each term, and collect.

## Main results

* `CovariantDerivative.alongCurve_apply_apply_of_finiteDimensional`: for
  `Φ r : W →L[𝕜] TangentSpace I (γ r)` whose fields `r ↦ Φ r v` have coordinate readings
  differentiable at `t`, and `c` differentiable at `t`, the covariant derivative of
  `r ↦ Φ r (c r)` at `t` is that of `r ↦ Φ r (c t)` plus `Φ t (deriv c t)`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2.
-/

public section

open Bundle
open scoped Manifold

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- **Covariant product rule for linear maps out of a finite-dimensional space.** Let
`Φ r : W →L[𝕜] TangentSpace I (γ r)` be continuous linear maps from a finite-dimensional normed
space `W` to the tangent spaces along `γ`, such that each field `r ↦ Φ r v` has a coordinate
reading differentiable at `t`, and let `c : 𝕜 → W` be differentiable at `t`. Then the covariant
derivative of `r ↦ Φ r (c r)` at `t` is that of `r ↦ Φ r (c t)`, with the vector frozen at its
value at `t`, plus `Φ t` applied to the ordinary derivative of `c` at `t`.

Tau Ceti's `CovariantDerivative.alongCurve_apply_apply` is the case where `W` is the model
space `E`. -/
theorem alongCurve_apply_apply_of_finiteDimensional
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (γ : 𝕜 → M)
    (Φ : ∀ r, W →L[𝕜] TangentSpace I (γ r)) (c : 𝕜 → W) {t : 𝕜}
    (hΦ : ∀ v, DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ (fun r ↦ Φ r v) (γ t)) t)
    (hc : DifferentiableAt 𝕜 c t) :
    alongCurve cov γ (fun r ↦ Φ r (c r)) t =
      alongCurve cov γ (fun r ↦ Φ r (c t)) t + Φ t (deriv c t) := by
  classical
  set b := Module.finBasis 𝕜 W
  -- Expand vectors of `W` in the basis `b`, with coefficients read by `b.equivFunL`.
  have hexp (r : 𝕜) (v : W) : Φ r v = ∑ i, b.equivFunL v i • Φ r (b i) := by
    conv_lhs => rw [← b.sum_equivFun v]
    simp only [map_sum, map_smul, Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply]
  have hf (i : Fin (Module.finrank 𝕜 W)) :
      HasDerivAt (fun r ↦ b.equivFunL (c r) i) (b.equivFunL (deriv c t) i) t :=
    ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap).hasFDerivAt
      |>.comp_hasDerivAt t hc.hasDerivAt
  -- Frozen coefficients: the covariant derivative is linear over constant scalars.
  have hfrozen : alongCurve cov γ (fun r ↦ Φ r (c t)) t =
      ∑ i, b.equivFunL (c t) i • alongCurve cov γ (fun r ↦ Φ r (b i)) t := by
    simp_rw [hexp _ (c t)]
    rw [alongCurve_sum cov γ _ _ fun i _ ↦ by
      simpa only [sectionCoord_fun_smul] using
        (differentiableAt_const (b.equivFunL (c t) i)).smul (hΦ (b i))]
    simp only [alongCurve_const_smul]
  -- Moving coefficients: the scalar Leibniz rule on each basis field.
  rw [hfrozen, show (fun r ↦ Φ r (c r)) = fun r ↦ ∑ i, b.equivFunL (c r) i • Φ r (b i) from
      funext fun r ↦ hexp r (c r), alongCurve_sum cov γ _ _ fun i _ ↦ by
      simpa only [sectionCoord_fun_smul] using (hf i).differentiableAt.smul (hΦ (b i)),
    hexp t (deriv c t), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul cov γ (fun r ↦ Φ r (b i)) _ (hf i).differentiableAt (hΦ (b i)),
    (hf i).deriv, add_comm]

end CovariantDerivative
