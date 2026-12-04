/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.Sharp
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The weighted formal adjoint of `∂̄` on `(0,1)`-forms

On a complex manifold `M` with a Riemannian metric `g`, the formal adjoint of `∂̄` on smooth
`(0,1)`-forms comes from writing the Hermitian pairing `⟪∂̄u, f⟫` as a derivative of `u` along a
complex vector field, and then using the formal adjoints of vector fields for the Riemannian
volume.

This file proves the pointwise identity behind that step, on a manifold with an almost complex
structure `J` and a Riemannian metric; for a complex manifold, `J` is
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`. For a `1`-form `f` at `x`, let `X`
and `Y` be the tangent vectors metrically dual to the real and imaginary parts of `f`. Since
`∂̄u(v) = (du(v) + i du(J v)) / 2`, the degree-one formula
`TauCeti.complexAlternatingFormInner_one_eq_conj` gives

`⟪∂̄u x, f⟫ = conj (du(A) + i du(B))`, with `A = (X + J Y) / 2` and `B = (J X - Y) / 2`.

The metric need not be `J`-invariant, so `(1,0)`- and `(0,1)`-forms need not be orthogonal; the
identity does not use it.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_dbarFunction`: the
  identity for the `1`-form of Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction` of
  any function `u : M → ℂ`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_delBar`: the same for `∂̄` of
  a smooth `0`-form, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`, which is the `∂̄`
  of `Geometry/Manifold/Complex/Dbar/Weak.lean`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- On a manifold with an almost complex structure `J` and a Riemannian metric, the Hermitian
pairing of `∂̄u` at `x` with a `1`-form `f` at `x` is `conj (du(A) + i du(B))`, for the tangent
vectors `A = (X + J Y) / 2` and `B = (J X - Y) / 2`, where `X` and `Y` are metrically dual to the
real and imaginary parts of `f`. -/
theorem complexAlternatingFormInner_dbarFunction (u : M → ℂ) (x : M)
    (f : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    let X := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction u x)) f =
      conj (mvfderiv I u x ((2⁻¹ : ℝ) • (X + J x Y)) +
        Complex.I * mvfderiv I u x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro X Y
  rw [complexAlternatingFormInner_one_eq_conj]
  congr 1
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
    dbarFunction_apply, map_smul, map_add, map_sub, real_smul, ofReal_inv, ofReal_ofNat]
  linear_combination (-2⁻¹ * mvfderiv I u x (J x Y)) * I_sq

/-- On a manifold with an almost complex structure `J` and a Riemannian metric, the Hermitian
pairing of `∂̄α` at `x`, for a smooth `0`-form `α` with function `u`, with a `1`-form `f` at `x`
is `conj (du(A) + i du(B))`, for the tangent vectors `A = (X + J Y) / 2` and
`B = (J X - Y) / 2`, where `X` and `Y` are metrically dual to the real and imaginary parts of
`f`. -/
theorem complexAlternatingFormInner_delBar (α : SmoothForm I M ℂ 0) (x : M)
    (f : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    let X := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace I x) 1 ((J.delBar α).val x) f =
      conj (mvfderiv I (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (X + J x Y)) +
        Complex.I * mvfderiv I (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro X Y
  rw [← complexAlternatingFormInner_dbarFunction]
  congr 2
  refine ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_
  rw [delBar_apply_apply_eq_dbarFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_fin_one]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The smooth vector field `J X`, obtained by applying the almost complex structure `J` to a
smooth vector field `X` at every point. -/
def applySection (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ J x (X x), J.toEndomorphism.contMDiff.clm_bundle_apply X.contMDiff⟩

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem applySection_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    J.applySection X x = J x (X x) :=
  (rfl)

end TauCeti.SmoothAlmostComplexStructure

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

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The complexified derivation of a smooth vector field `X` differentiates a complex-valued
smooth function `u` along `X`: its value at `x` is `du_x(X x)`. -/
theorem complexify_vectorFieldDerivation_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Derivation.complexify (vectorFieldDerivation X) u x = mvfderiv I u x (X x) := by
  apply Complex.ext <;>
  simp [ContMDiffMap.mvfderiv_re u (by simp : (∞ : ℕ∞ω) ≠ 0),
    ContMDiffMap.mvfderiv_im u (by simp : (∞ : ℕ∞ω) ≠ 0)]
  · exact reCLM_apply _
  · exact imCLM_apply _

end TauCeti

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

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
  -- Both integrands are continuous and vanish off the compact set `tsupport X`.
  have hsupp {F : M → ℂ} (hF : ∀ x, x ∉ tsupport (α := E) X → F x = 0) : HasCompactSupport F :=
    hXc.mono' fun x hx ↦ by_contra fun h ↦ hx (hF x h)
  have hl : Integrable (fun x ↦ mvfderiv I u x (X x) * g x) (riemannianVolume I M) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hsupp fun x hx ↦ ?_)
    · simp_rw [← complexify_vectorFieldDerivation_apply]
      exact (Derivation.complexify (vectorFieldDerivation X) u).contMDiff.continuous.mul
        (continuous_ofReal.comp g.contMDiff.continuous)
    · have h0 : (X x : TangentSpace I x) = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, map_zero, zero_mul]
  have hr : Integrable (fun x ↦ u x * ((mvfderiv I g x (X x) + divergence I X x * g x : ℝ) : ℂ))
      (riemannianVolume I M) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hsupp fun x hx ↦ ?_)
    · simp_rw [← ContMDiffSection.vectorFieldDerivation_apply_apply, ← smoothDivergence_apply]
      exact u.contMDiff.continuous.mul (continuous_ofReal.comp
        ((vectorFieldDerivation X g).contMDiff.continuous.add
          ((smoothDivergence I M X).contMDiff.continuous.mul g.contMDiff.continuous)))
    · have h0 : (X x : TangentSpace I x) = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, map_zero,
        divergence_eq_zero_of_notMem_tsupport I hx]
      simp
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
