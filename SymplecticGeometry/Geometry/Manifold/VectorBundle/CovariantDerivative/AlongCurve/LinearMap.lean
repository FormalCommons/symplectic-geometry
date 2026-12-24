/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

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
* `CovariantDerivative.alongCurve_linearMap_apply_apply`: for a linear map `F` from `W` to the
  vector fields on `M` whose fields are differentiable at `γ t`, the covariant derivative of
  `r ↦ F (c r) (γ r)` at `t` is `cov (F (c t))` in the direction of the velocity of `γ`, plus
  `F (deriv c t)` at `γ t`. It combines the product rule above with Tau Ceti's
  `CovariantDerivative.alongCurve_pullback`.
* `CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply`: for such `F`, `γ`
  and `c`, the coordinate reading of `r ↦ F (c r) (γ r)` is differentiable at `t`, which
  `CovariantDerivative.alongCurve_add` asks of a summand.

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

/-- **Covariant product rule for a linear family of vector fields.** Let `F` be a linear map from
a finite-dimensional normed space `W` to the vector fields on `M`, each field `F e`
differentiable at `γ t` as a section of the tangent bundle, let `γ` be a curve in `M`
differentiable at `t`, and `c : 𝕜 → W` a curve differentiable at `t`. Then the covariant
derivative at `t` of `r ↦ F (c r) (γ r)` is the covariant derivative of the field `F (c t)` at
`γ t` in the direction of the velocity of `γ`, plus the field `F (deriv c t)` at `γ t`. -/
theorem alongCurve_linearMap_apply_apply
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {γ : 𝕜 → M}
    (F : W →ₗ[𝕜] ∀ y : M, TangentSpace I y) {c : 𝕜 → W} {t : 𝕜}
    (hF : ∀ e, MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, F e y⟩ : TangentBundle I M)) (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) (hc : DifferentiableAt 𝕜 c t) :
    alongCurve cov γ (fun r ↦ F (c r) (γ r)) t =
      cov (F (c t)) (γ t) (curveVelocity I γ t) + F (deriv c t) (γ t) := by
  let Φ : ∀ r, W →L[𝕜] TangentSpace I (γ r) := fun r ↦
    LinearMap.toContinuousLinearMap
      ((LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (γ r)) ∘ₗ F)
  have hΦ (r : 𝕜) (e : W) : Φ r e = F e (γ r) := by
    simp only [Φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
  have h := alongCurve_apply_apply_of_finiteDimensional cov γ Φ c
    (fun e ↦ (differentiableAt_sectionCoord_iff _ _ hγ
      (FiberBundle.mem_baseSet_trivializationAt' (γ t))).2 ((hF e).comp t hγ)) hc
  simp only [hΦ] at h
  rw [h, alongCurve_pullback cov γ (F (c t)) (hasMFDerivAt_curveVelocity hγ) (hF _)]

omit [FiniteDimensional 𝕜 E] in
/-- **A linear family of vector fields along a curve is differentiable.** Let `F` be a linear
map from a finite-dimensional normed space `W` to the vector fields on `M`, each field `F e`
differentiable at `γ t` as a section of the tangent bundle, let `γ` be a curve in `M`
differentiable at `t`, and `c : 𝕜 → W` a curve differentiable at `t`. Then the coordinate
reading of `r ↦ F (c r) (γ r)` in the trivialization at `γ t` is differentiable at `t`. -/
theorem differentiableAt_sectionCoord_linearMap_apply_apply {γ : 𝕜 → M}
    (F : W →ₗ[𝕜] ∀ y : M, TangentSpace I y) {c : 𝕜 → W} {t : 𝕜}
    (hF : ∀ e, MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, F e y⟩ : TangentBundle I M)) (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) (hc : DifferentiableAt 𝕜 c t) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ (fun r ↦ F (c r) (γ r)) (γ t)) t := by
  -- The coordinate reading is the family of continuous linear maps `L r` applied to `c r`.
  let L : 𝕜 → W →L[𝕜] E := fun r ↦ LinearMap.toContinuousLinearMap
    (((trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt 𝕜 (γ r)).toLinearMap ∘ₗ
      LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (γ r) ∘ₗ F)
  have hL (e : W) : (fun r ↦ L r e) = sectionCoord 𝕜 (F := E) γ (fun r ↦ F e (γ r)) (γ t) := by
    funext r
    simp [L, sectionCoord_apply]
  have hLc : sectionCoord 𝕜 (F := E) γ (fun r ↦ F (c r) (γ r)) (γ t) = fun r ↦ L r (c r) := by
    funext r
    simp [L, sectionCoord_apply]
  rw [hLc]
  refine (TauCeti.differentiableAt_clm_apply.2 fun e ↦ ?_).clm_apply hc
  rw [hL]
  exact (differentiableAt_sectionCoord_iff _ _ hγ
    (FiberBundle.mem_baseSet_trivializationAt' (γ t))).2 ((hF e).comp t hγ)

end CovariantDerivative
