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
import TauCeti.Geometry.Manifold.MFDeriv.Exp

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
  have h : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply Complex.ext
  · simp only [Derivation.complexify_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.ofReal_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.mvfderiv_re u h, ContinuousLinearMap.comp_apply,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.mvfderiv_im u h, add_re, ofReal_re, mul_re,
      I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
    exact reCLM_apply _
  · simp only [Derivation.complexify_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.ofReal_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.mvfderiv_re u h, ContinuousLinearMap.comp_apply,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.mvfderiv_im u h, add_im, ofReal_im, mul_im,
      I_re, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact imCLM_apply _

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
namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The sharp of a real `1`-form obtained from a complex `1`-form `f` by a real-linear map
`L : ℂ → ℝ`, such as the real or imaginary part, is the Riesz representative of `L ∘ f`. -/
theorem sharp_mapCoeff_apply (L : ℂ →L[ℝ] ℝ) (f : SmoothForm I M ℂ 1) (x : M) :
    (mapCoeff L f).sharp x = (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (L.compContinuousAlternatingMap (f.val x))) :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_sharp_apply, InnerProductSpace.toDual_symm_apply]
    simp [RoughForm.mapCoeff_apply]

end TauCeti.SmoothForm

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- For a complex `1`-form `f`, the real vector field `A = (X + J Y) / 2`, where `X` and `Y` are
metrically dual to the real and imaginary parts of `f`. The pairing `⟪∂̄u, f⟫` is the conjugate
of `du(A) + i du(B)`, with `B = J.dbarAdjointFieldIm f`. -/
def dbarAdjointFieldRe (f : SmoothForm I M ℂ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (2⁻¹ : ℝ) • ((SmoothForm.mapCoeff reCLM f).sharp +
    J.applySection (SmoothForm.mapCoeff imCLM f).sharp)

/-- For a complex `1`-form `f`, the real vector field `B = (J X - Y) / 2`, where `X` and `Y` are
metrically dual to the real and imaginary parts of `f`. -/
def dbarAdjointFieldIm (f : SmoothForm I M ℂ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (2⁻¹ : ℝ) • (J.applySection (SmoothForm.mapCoeff reCLM f).sharp -
    (SmoothForm.mapCoeff imCLM f).sharp)

theorem dbarAdjointFieldRe_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldRe f x = (2⁻¹ : ℝ) • ((SmoothForm.mapCoeff reCLM f).sharp x +
      J x ((SmoothForm.mapCoeff imCLM f).sharp x)) :=
  (rfl)

theorem dbarAdjointFieldIm_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldIm f x = (2⁻¹ : ℝ) • (J x ((SmoothForm.mapCoeff reCLM f).sharp x) -
      (SmoothForm.mapCoeff imCLM f).sharp x) :=
  (rfl)

theorem dbarAdjointFieldRe_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldRe f x = 0 := by
  rw [dbarAdjointFieldRe_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

theorem dbarAdjointFieldIm_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldIm f x = 0 := by
  rw [dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

theorem tsupport_dbarAdjointFieldRe_subset (f : SmoothForm I M ℂ 1) :
    tsupport (α := E) (J.dbarAdjointFieldRe f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_mono fun _ hx ↦ fun h ↦ hx (J.dbarAdjointFieldRe_eq_zero h)

theorem tsupport_dbarAdjointFieldIm_subset (f : SmoothForm I M ℂ 1) :
    tsupport (α := E) (J.dbarAdjointFieldIm f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_mono fun _ hx ↦ fun h ↦ hx (J.dbarAdjointFieldIm_eq_zero h)

/-- The weighted formal adjoint `ϑ_ψ f` of `∂̄`, for a smooth weight `ψ` and a complex `1`-form
`f`: with `A = J.dbarAdjointFieldRe f` and `B = J.dbarAdjointFieldIm f`, it is the smooth function
`(dψ(A) - div A) + i (div B - dψ(B))`. For `f` with compact support it satisfies
`∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV`
(`TauCeti.SmoothAlmostComplexStructure.integral_complexAlternatingFormInner_delBar_mul_exp`). -/
def dbarFormalAdjoint (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.ofReal (vectorFieldDerivation (J.dbarAdjointFieldRe f) ψ -
      smoothDivergence I M (J.dbarAdjointFieldRe f)) +
    Complex.I • ContMDiffMap.ofReal (smoothDivergence I M (J.dbarAdjointFieldIm f) -
      vectorFieldDerivation (J.dbarAdjointFieldIm f) ψ)

theorem dbarFormalAdjoint_apply (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarFormalAdjoint ψ f x =
      (mvfderiv I ψ x (J.dbarAdjointFieldRe f x) : ℂ) - divergence I (J.dbarAdjointFieldRe f) x +
        Complex.I * ((divergence I (J.dbarAdjointFieldIm f) x : ℂ) -
          mvfderiv I ψ x (J.dbarAdjointFieldIm f x)) := by
  simp [dbarFormalAdjoint]

/-- `ϑ_ψ f` vanishes off the support of `f`. -/
theorem tsupport_dbarFormalAdjoint_subset (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) :
    tsupport (J.dbarFormalAdjoint ψ f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
  refine closure_minimal (fun x hx ↦ by_contra fun h ↦ hx ?_) (isClosed_tsupport _)
  have hA := fun hA ↦ h (J.tsupport_dbarAdjointFieldRe_subset f hA)
  have hB := fun hB ↦ h (J.tsupport_dbarAdjointFieldIm_subset f hB)
  have hA0 : (J.dbarAdjointFieldRe f x : TangentSpace I x) = 0 :=
    image_eq_zero_of_notMem_tsupport hA
  have hB0 : (J.dbarAdjointFieldIm f x : TangentSpace I x) = 0 :=
    image_eq_zero_of_notMem_tsupport hB
  rw [dbarFormalAdjoint_apply, hA0, hB0, map_zero,
    Manifold.divergence_eq_zero_of_notMem_tsupport I hA,
    Manifold.divergence_eq_zero_of_notMem_tsupport I hB]
  simp
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The weighted formal adjoint of `∂̄`.** On a manifold without boundary with a smooth almost
complex structure `J` and a smooth Riemannian metric with volume `dV`, for a smooth weight `ψ`, a
compactly supported smooth complex `1`-form `f` and a smooth function `u : M → ℂ`,
`∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV`, where the pairing is the Hermitian one,
conjugate-linear in `∂̄u`. -/
theorem integral_complexAlternatingFormInner_delBar_mul_exp (ψ : C^∞⟮I, M; ℝ⟯)
    {f : SmoothForm I M ℂ 1} (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, complexAlternatingFormInner (TangentSpace I x) 1
        ((J.delBar (SmoothForm.ofFunction u)).val x) (f.val x) * Real.exp (-ψ x)
        ∂riemannianVolume I M =
      ∫ x, conj (u x) * J.dbarFormalAdjoint ψ f x * Real.exp (-ψ x) ∂riemannianVolume I M := by
  let A := J.dbarAdjointFieldRe f
  let B := J.dbarAdjointFieldIm f
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ Real.exp (-ψ x), Real.contDiff_exp.contMDiff.comp
    ψ.contMDiff.neg⟩
  have hw (x : M) (v : TangentSpace I x) :
      mvfderiv I w x v = -(w x * mvfderiv I ψ x v) := by
    have hψ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ -ψ y) x :=
      (ψ.contMDiff.mdifferentiableAt (by simp)).neg
    have hn : (fun y ↦ -ψ y) = -⇑ψ := rfl
    rw [ContMDiffMap.coeFn_mk, mvfderiv_exp hψ, _root_.smul_apply, smul_eq_mul, hn, mvfderiv_neg]
    exact mul_neg _ _
  have hA : HasCompactSupport (β := E) A :=
    hf.of_isClosed_subset (isClosed_tsupport _) (J.tsupport_dbarAdjointFieldRe_subset f)
  have hB : HasCompactSupport (β := E) B :=
    hf.of_isClosed_subset (isClosed_tsupport _) (J.tsupport_dbarAdjointFieldIm_subset f)
  -- The pointwise identity `⟪∂̄u, f⟫ = conj (du(A) + i du(B))`.
  have hpt (x : M) : complexAlternatingFormInner (TangentSpace I x) 1
      ((J.delBar (SmoothForm.ofFunction u)).val x) (f.val x) =
        conj (mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) := by
    rw [complexAlternatingFormInner_delBar, SmoothForm.ofFunction_apply_zero,
      dbarAdjointFieldRe_apply, dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply,
      SmoothForm.sharp_mapCoeff_apply]
  -- Off the support of `f`, the fields `A` and `B` and their divergences vanish.
  have hA0 (x : M) (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      (A x : TangentSpace I x) = 0 ∧ divergence I A x = 0 := by
    have h := fun h ↦ hx (J.tsupport_dbarAdjointFieldRe_subset f h)
    exact ⟨image_eq_zero_of_notMem_tsupport h, divergence_eq_zero_of_notMem_tsupport I h⟩
  have hB0 (x : M) (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      (B x : TangentSpace I x) = 0 ∧ divergence I B x = 0 := by
    have h := fun h ↦ hx (J.tsupport_dbarAdjointFieldIm_subset f h)
    exact ⟨image_eq_zero_of_notMem_tsupport h, divergence_eq_zero_of_notMem_tsupport I h⟩
  -- A smooth function that vanishes off the support of `f` is integrable.
  have hint {G : M → ℂ} (F : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hFG : ∀ x, F x = G x)
      (hG : ∀ x, x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val → G x = 0) :
      Integrable G (riemannianVolume I M) := by
    have hFG' : ⇑F = G := funext hFG
    subst hFG'
    exact F.contMDiff.continuous.integrable_of_hasCompactSupport
      (hf.mono' fun x hx ↦ by_contra fun h ↦ hx (hG x h))
  have hdA : Integrable (fun x ↦ mvfderiv I u x (A x) * w x) (riemannianVolume I M) :=
    hint (Derivation.complexify (vectorFieldDerivation A) u * ContMDiffMap.ofReal w)
      (fun x ↦ by
        rw [ContMDiffMap.coe_mul, Pi.mul_apply, complexify_vectorFieldDerivation_apply]; simp)
      fun x hx ↦ by rw [(hA0 x hx).1, map_zero, zero_mul]
  have hdB : Integrable (fun x ↦ Complex.I * (mvfderiv I u x (B x) * w x))
      (riemannianVolume I M) :=
    (hint (Derivation.complexify (vectorFieldDerivation B) u * ContMDiffMap.ofReal w)
      (fun x ↦ by
        rw [ContMDiffMap.coe_mul, Pi.mul_apply, complexify_vectorFieldDerivation_apply]; simp)
      fun x hx ↦ by rw [(hB0 x hx).1, map_zero, zero_mul]).const_mul Complex.I
  have hrA : Integrable (fun x ↦ -(u x * ((mvfderiv I w x (A x) + divergence I A x * w x : ℝ) : ℂ)))
      (riemannianVolume I M) :=
    (hint (u * ContMDiffMap.ofReal (vectorFieldDerivation A w + smoothDivergence I M A * w))
      (fun x ↦ by simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply]; simp)
      fun x hx ↦ by rw [(hA0 x hx).1, (hA0 x hx).2, map_zero]; simp).neg
  have hrB : Integrable (fun x ↦ Complex.I *
      -(u x * ((mvfderiv I w x (B x) + divergence I B x * w x : ℝ) : ℂ))) (riemannianVolume I M) :=
    ((hint (u * ContMDiffMap.ofReal (vectorFieldDerivation B w + smoothDivergence I M B * w))
      (fun x ↦ by simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply]; simp)
      fun x hx ↦ by rw [(hB0 x hx).1, (hB0 x hx).2, map_zero]; simp).neg).const_mul Complex.I
  -- Integrate by parts along `A` and along `B`.
  have key : ∫ x, (mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) * w x
      ∂riemannianVolume I M =
      ∫ x, u x * conj (J.dbarFormalAdjoint ψ f x) * w x ∂riemannianVolume I M := by
    have h1 := Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field u w A hA
    have h2 := Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field u w B hB
    calc _ = ∫ x, mvfderiv I u x (A x) * w x + Complex.I * (mvfderiv I u x (B x) * w x)
          ∂riemannianVolume I M := by congr 1 with x; ring
      _ = ∫ x, -(u x * ((mvfderiv I w x (A x) + divergence I A x * w x : ℝ) : ℂ)) +
          Complex.I * -(u x * ((mvfderiv I w x (B x) + divergence I B x * w x : ℝ) : ℂ))
          ∂riemannianVolume I M := by
        rw [integral_add hdA hdB, integral_const_mul, h1, h2, integral_add hrA hrB,
          integral_const_mul, integral_neg, integral_neg]
      _ = _ := by
        congr 1 with x
        rw [dbarFormalAdjoint_apply, hw, hw]
        simp only [map_add, map_sub, map_mul, conj_ofReal, conj_I]
        push_cast
        ring
  calc _ = ∫ x, conj ((mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) * w x)
        ∂riemannianVolume I M := by
        congr 1 with x
        rw [hpt, map_mul, conj_ofReal]
        rfl
    _ = _ := by
      rw [integral_conj, key, ← integral_conj]
      congr 1 with x
      simp only [map_mul, conj_conj, conj_ofReal]
      rfl

end TauCeti.SmoothAlmostComplexStructure

end
