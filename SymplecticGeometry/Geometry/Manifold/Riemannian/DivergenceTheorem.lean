/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorField.Derivation
import SymplecticGeometry.Geometry.Manifold.VectorField.ComplexDerivation
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Integration by parts along a compactly supported vector field

On a Riemannian manifold without boundary with volume `dV`, Tau Ceti's
`TauCeti.Manifold.integral_mvfderiv_mul` integrates by parts along a vector field `X`,
`∫ df(X) g dV = -∫ f (dg(X) + (div X) g) dV`, when `f` or `g` has compact support. This file
proves the same identity when instead `X` has compact support, for any `C¹` functions `f` and
`g`, and its version for a complex-valued smooth function `f`. The proof of
`TauCeti.Manifold.integral_mvfderiv_mul_of_hasCompactSupport_field` adapts that of
`TauCeti.Manifold.integral_mvfderiv_mul`, applying the divergence theorem
`TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right` to the compactly
supported field `g X`.

## Main results

* `TauCeti.Manifold.integral_mvfderiv_mul_of_hasCompactSupport_field`: integration by parts
  along a compactly supported `C¹` vector field.
* `TauCeti.Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field`: the same for a
  complex-valued smooth function, by its real and imaginary parts.
* `TauCeti.Manifold.integrable_mvfderiv_complex_mul_of_hasCompactSupport_field`,
  `TauCeti.Manifold.integrable_complex_mul_mvfderiv_add_divergence_mul_of_hasCompactSupport_field`:
  the integrability of its two sides.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 2 (the divergence theorem).
-/

public section

open Bundle Complex MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {X : (x : M) → TangentSpace I x}

/-- **Integration by parts along a compactly supported vector field**: for `C¹` functions `f` and
`g` and a compactly supported `C¹` vector field `X` on a manifold without boundary,
`∫ df(X) g dV = -∫ f (dg(X) + (div X) g) dV`. -/
theorem integral_mvfderiv_mul_of_hasCompactSupport_field {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    ∫ x, mvfderiv I f x (X x) * g x ∂riemannianVolume I M =
      -∫ x, f x * (mvfderiv I g x (X x) + divergence I X x * g x) ∂riemannianVolume I M := by
  have hgX : ContMDiff I I.tangent 1 (T% (fun x ↦ g x • X x)) := hg.smul_section hX
  have h := integral_mul_divergence_of_hasCompactSupport_right hf hgX
    (hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _))
  have hpt (x : M) : f x * divergence I (fun x ↦ g x • X x) x =
      f x * (mvfderiv I g x (X x) + divergence I X x * g x) := by
    have hdiv : divergence I (fun x ↦ g x • X x) x =
        g x * divergence I X x + mvfderiv I g x (X x) :=
      divergence_smul_function I g X x ((hg x).mdifferentiableAt one_ne_zero)
        ((hX x).mdifferentiableAt one_ne_zero)
    rw [hdiv]
    ring
  simp_rw [hpt, map_smul, smul_eq_mul] at h
  rw [h, neg_neg]
  simp_rw [mul_comm (g _)]

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [I.Boundaryless] [T2Space M] in
/-- For a complex-valued smooth function `u`, a real smooth function `g` and a compactly
supported smooth vector field `X`, the function `du(X) g` is integrable. -/
theorem integrable_mvfderiv_complex_mul_of_hasCompactSupport_field
    (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (g : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ mvfderiv I u x (X x) * g x) (riemannianVolume I M) := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hXc.mono' fun x hx ↦ by_contra fun h ↦ hx ?_)
  · simp_rw [← complexify_vectorFieldDerivation_apply]
    exact (Derivation.complexify (vectorFieldDerivation X) u).contMDiff.continuous.mul
      (continuous_ofReal.comp g.contMDiff.continuous)
  · dsimp only
    have h0 : (X x : TangentSpace I x) = 0 := image_eq_zero_of_notMem_tsupport h
    rw [h0, map_zero, zero_mul]

omit [I.Boundaryless] [T2Space M] in
/-- For a complex-valued smooth function `u`, a real smooth function `g` and a compactly
supported smooth vector field `X`, the function `u (dg(X) + (div X) g)` is integrable. -/
theorem integrable_complex_mul_mvfderiv_add_divergence_mul_of_hasCompactSupport_field
    (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (g : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ u x * ((mvfderiv I g x (X x) + divergence I X x * g x : ℝ) : ℂ))
      (riemannianVolume I M) := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hXc.mono' fun x hx ↦ by_contra fun h ↦ hx ?_)
  · simp_rw [← ContMDiffSection.vectorFieldDerivation_apply_apply, ← smoothDivergence_apply]
    exact u.contMDiff.continuous.mul (continuous_ofReal.comp
      ((vectorFieldDerivation X g).contMDiff.continuous.add
        ((smoothDivergence I M X).contMDiff.continuous.mul g.contMDiff.continuous)))
  · dsimp only
    have h0 : (X x : TangentSpace I x) = 0 := image_eq_zero_of_notMem_tsupport h
    rw [h0, map_zero, divergence_eq_zero_of_notMem_tsupport I h]
    simp

/-- **Integration by parts along a compactly supported vector field, for a complex-valued
function**: for a complex-valued smooth function `u`, a real smooth function `g` and a compactly
supported smooth vector field `X` on a manifold without boundary,
`∫ du(X) g dV = -∫ u (dg(X) + (div X) g) dV`. -/
theorem integral_mvfderiv_complex_mul_of_hasCompactSupport_field
    (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (g : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport (β := E) X) :
    ∫ x, mvfderiv I u x (X x) * g x ∂riemannianVolume I M =
      -∫ x, u x * ((mvfderiv I g x (X x) + divergence I X x * g x : ℝ) : ℂ)
        ∂riemannianVolume I M := by
  have hf (v : C^∞⟮I, M; ℝ⟯) : ContMDiff I 𝓘(ℝ) 1 v := v.contMDiff.of_le (by simp)
  have hre := integral_mvfderiv_mul_of_hasCompactSupport_field (hf u.re) (hf g)
    (X.contMDiff.of_le (by simp)) hXc
  have him := integral_mvfderiv_mul_of_hasCompactSupport_field (hf u.im) (hf g)
    (X.contMDiff.of_le (by simp)) hXc
  simp only [ContMDiffMap.mvfderiv_re u (by simp), ContMDiffMap.mvfderiv_im u (by simp),
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, ContMDiffMap.re_apply,
    ContMDiffMap.im_apply] at hre him
  have hl := integrable_mvfderiv_complex_mul_of_hasCompactSupport_field u g X hXc
  have hr := integrable_complex_mul_mvfderiv_add_divergence_mul_of_hasCompactSupport_field
    u g X hXc
  have h1 := integral_re hl
  have h2 := integral_re hr
  have h3 := integral_im hl
  have h4 := integral_im hr
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, mul_re, mul_im, ofReal_re,
    ofReal_im, mul_zero, sub_zero] at h1 h2 h3 h4
  apply Complex.ext
  · rw [neg_re, ← h1, ← h2]
    simpa using hre
  · rw [neg_im, ← h3, ← h4]
    simpa using him

end TauCeti.Manifold

end
