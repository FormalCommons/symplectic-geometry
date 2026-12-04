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
public import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.Sharp
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import SymplecticGeometry.Geometry.Manifold.VectorField.ComplexDerivation
import SymplecticGeometry.Geometry.Manifold.Riemannian.DivergenceTheorem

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

For a smooth complex `1`-form `f`, the same construction at every point gives smooth real vector
fields `A = J.dbarAdjointFieldRe f` and `B = J.dbarAdjointFieldIm f`, built from the sharps of the
real and imaginary parts of `f` (`TauCeti.SmoothForm.sharp`) and the vector field `J X`
(`TauCeti.SmoothAlmostComplexStructure.applySection`). For a smooth weight `ψ`, integrating
`du(A) e^{-ψ}` and `du(B) e^{-ψ}` by parts along these compactly supported fields
(`TauCeti.Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field`), with
`d(e^{-ψ}) = -e^{-ψ} dψ`, moves all derivatives onto the weight and the fields, which gives the
weighted formal adjoint

`ϑ_ψ f = (dψ(A) - div A) + i (div B - dψ(B))`

(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint`), with
`∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV` for every smooth `u` when `f` has compact
support. The identity holds for every compactly supported `1`-form, of type `(0,1)` or not.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.applySection`: the smooth vector field `J X`.
* `TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldRe`,
  `TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldIm`: the fields `A` and `B` of `f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint`: the weighted formal adjoint `ϑ_ψ f`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_dbarFunction`: the
  identity for the `1`-form of Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction` of
  any function `u : M → ℂ`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_delBar`: the same for `∂̄` of
  a smooth `0`-form, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`, which is the `∂̄`
  of `Geometry/Manifold/Complex/Dbar/Weak.lean`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint_apply`: the value of `ϑ_ψ f` in terms
  of `A`, `B`, their divergences and `dψ`.
* `TauCeti.SmoothAlmostComplexStructure.tsupport_dbarFormalAdjoint_subset`: `ϑ_ψ f` vanishes off
  the support of `f`.
* `TauCeti.SmoothAlmostComplexStructure.integral_complexAlternatingFormInner_delBar_mul_exp`: the
  weighted formal adjoint identity.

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
/-- The value of `J X` at `x` is `J` applied to `X x`. -/
@[simp]
theorem applySection_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    J.applySection X x = J x (X x) :=
  (rfl)

end TauCeti.SmoothAlmostComplexStructure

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

/-- The value of `A` at `x` is `(X x + J (Y x)) / 2`. -/
theorem dbarAdjointFieldRe_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldRe f x = (2⁻¹ : ℝ) • ((SmoothForm.mapCoeff reCLM f).sharp x +
      J x ((SmoothForm.mapCoeff imCLM f).sharp x)) :=
  (rfl)

/-- The value of `B` at `x` is `(J (X x) - Y x) / 2`. -/
theorem dbarAdjointFieldIm_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldIm f x = (2⁻¹ : ℝ) • (J x ((SmoothForm.mapCoeff reCLM f).sharp x) -
      (SmoothForm.mapCoeff imCLM f).sharp x) :=
  (rfl)

/-- `A` vanishes where `f` does. -/
theorem dbarAdjointFieldRe_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldRe f x = 0 := by
  rw [dbarAdjointFieldRe_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

/-- `B` vanishes where `f` does. -/
theorem dbarAdjointFieldIm_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldIm f x = 0 := by
  rw [dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

/-- The support of `A` lies in the support of `f`. -/
theorem tsupport_dbarAdjointFieldRe_subset (f : SmoothForm I M ℂ 1) :
    tsupport (α := E) (J.dbarAdjointFieldRe f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_mono fun _ hx ↦ fun h ↦ hx (J.dbarAdjointFieldRe_eq_zero h)

/-- The support of `B` lies in the support of `f`. -/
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

/-- The value of `ϑ_ψ f` at `x` is `(dψ(A) - div A) + i (div B - dψ(B))` at `x`. -/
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
