/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial

/-!
# `(0,1)`-forms as sections and as one-forms

Tau Ceti writes an `F`-valued `(0,1)`-form of an almost complex manifold `(M, J)` in two ways:
pointwise, as a real linear map `η : T_x M → F` with `η (J v) = -(i • η v)`
(`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm` for the trivial bundle with fibre `F`),
and globally, as a smooth one-form `α : SmoothForm I M F 1` of type `(0,1)`
(`TauCeti.SmoothForm.IsOfType`). A smooth section `β` of `x ↦ (T_x M →L[ℝ] F)` becomes a
one-form through `TauCeti.SmoothForm.degreeOneEquiv`. This file links the two descriptions.

## Main results

* `TauCeti.SmoothForm.isOfType_zero_one_iff_isZeroOneForm`: a one-form `α` has type `(0,1)`
  exactly when its section `degreeOneEquiv α` is a `(0,1)`-form at every point.
* `TauCeti.SmoothForm.isOfType_zero_one_degreeOneEquiv_symm_iff`: the same, for the one-form of
  a smooth section `β`.
* `TauCeti.SmoothAlmostComplexStructure.degreeOneEquiv_delBar`: for a smooth function `f`, the
  section of `∂bar f` at `x` is `TauCeti.SmoothAlmostComplexStructure.dbarFunction` of `f` at `x`.
* `TauCeti.SmoothAlmostComplexStructure.ofSubsingleton_dbarFunction_eq_delBar`: for a smooth
  `0`-form `α`, `∂bar α` at `x` is `dbarFunction` of its function at `x`, as an alternating map
  of one vector.
* `TauCeti.SmoothAlmostComplexStructure.isOfType_ofSubsingleton_dbarFunction`: for any `f`,
  `dbarFunction` of `f` at `x`, as an alternating map of one vector, has type `(0,1)`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_eq_degreeOneEquiv_symm_iff`: for a smooth function
  `f`, the one-form `∂bar f` is the one-form of `β` exactly when `dbarFunction` of `f` is `β x`
  at every point `x`.
* `TauCeti.SmoothAlmostComplexStructure.continuousOn_toWithHermitianGram_dbarFunction`: for `f`
  smooth on an open set `Ω`, `dbarFunction` of `f`, as an alternating map of one vector read in
  the fibres carrying the Hermitian Gram product, is continuous on `Ω`. Near each point of `Ω`,
  `f` agrees with a globally smooth function, whose `∂bar` is a smooth form
  (`TauCeti.SmoothForm.continuous_toWithHermitianGram`).

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*,
  2nd ed.][McDuffSalamon2012], Appendix C.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {J : SmoothAlmostComplexStructure I M}

namespace SmoothForm

/-- A one-form `α` has type `(0,1)` exactly when its section `degreeOneEquiv α` is a
`(0,1)`-form at every point `x`. -/
theorem isOfType_zero_one_iff_isZeroOneForm {α : SmoothForm I M F 1} :
    α.IsOfType J 0 1 ↔
      ∀ x, J.IsZeroOneForm (V := Bundle.Trivial M F) (degreeOneEquiv α x) := by
  simp [isOfType_zero_one_iff, SmoothAlmostComplexStructure.isZeroOneForm_iff]

/-- The one-form of a smooth section `β` of `x ↦ (T_x M →L[ℝ] F)` has type `(0,1)` exactly when
`β x` is a `(0,1)`-form at every point `x`. -/
theorem isOfType_zero_one_degreeOneEquiv_symm_iff
    {β : ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F)} :
    (degreeOneEquiv.symm β).IsOfType J 0 1 ↔
      ∀ x, J.IsZeroOneForm (V := Bundle.Trivial M F) (β x) := by
  simp [isOfType_zero_one_iff_isZeroOneForm]

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- For a smooth function `f`, seen as a `0`-form, the section of `∂bar f` at `x` is `∂bar` of
the function `y ↦ f y` at `x`. -/
@[simp]
theorem degreeOneEquiv_delBar (f : SmoothForm I M F 0) (x : M) :
    SmoothForm.degreeOneEquiv (J.delBar f) x = J.dbarFunction (fun y ↦ f.val y 0) x := by
  ext v
  simp [delBar_apply_apply_eq_dbarFunction]

/-- For a smooth `0`-form `α`, the `1`-form `∂bar α` at `x` is
`TauCeti.SmoothAlmostComplexStructure.dbarFunction` at `x` of the function of `α`, seen as an
alternating map of one vector. -/
theorem ofSubsingleton_dbarFunction_eq_delBar (α : SmoothForm I M F 0) (x : M) :
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)
        (J.dbarFunction (fun y ↦ α.val y 0) x) = (J.delBar α).val x :=
  ContinuousAlternatingMap.ext fun v ↦ by
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ← degreeOneEquiv_delBar,
      SmoothForm.degreeOneEquiv_apply_apply]
    exact congrArg _ (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])

/-- The value of `∂bar_J f` at `x`, viewed as a complex `1`-form on the tangent space at `x`,
has type `(0,1)` for `J`. -/
theorem isOfType_ofSubsingleton_dbarFunction (J : SmoothAlmostComplexStructure I M) (f : M → F)
    (x : M) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)
      (J.dbarFunction f x)).IsOfType (J.toEndomorphism x) 0 1 :=
  (ContinuousAlternatingMap.isOfType_zero_one_iff _).2 fun v ↦ by
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
      neg_smul]
    exact J.dbarFunction_apply_almostComplex f x v

/-- For a smooth function `f`, seen as a `0`-form, `∂bar f` is the one-form of a smooth section
`β` of `x ↦ (T_x M →L[ℝ] F)` exactly when `∂bar` of the function `y ↦ f y` is `β x` at every
point `x`. -/
theorem delBar_eq_degreeOneEquiv_symm_iff (f : SmoothForm I M F 0)
    {β : ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F)} :
    J.delBar f = SmoothForm.degreeOneEquiv.symm β ↔
      ∀ x, J.dbarFunction (fun y ↦ f.val y 0) x = β x := by
  simp [LinearEquiv.eq_symm_apply, ContMDiffSection.ext_iff]

end SmoothAlmostComplexStructure

end TauCeti

namespace TauCeti.SmoothAlmostComplexStructure

open Bundle SymplecticGeometry Set

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (J : SmoothAlmostComplexStructure I M)

/-- For `η : M → ℂ` smooth on an open set `Ω`, the `1`-form `∂̄η`, read in the fibres carrying the
Hermitian Gram product, is a section continuous on `Ω`. -/
theorem continuousOn_toWithHermitianGram_dbarFunction {Ω : Set M}
    (hΩ : IsOpen Ω) {η : M → ℂ} (hη : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ η Ω) :
    ContinuousOn (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) (E := WithHermitianGram I M 1) x
      (WithHermitianGram.toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction η x)))) Ω := by
  intro x hx
  -- Near `x`, `η` agrees with a global smooth function `G`, whose `∂̄` is a smooth form.
  obtain ⟨G, hG, -, -, hGη⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiff_hasCompactSupport_eventuallyEq I hΩ
      (singleton_subset_iff.2 hx) hη
  rw [nhdsSet_singleton] at hGη
  let G' : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨G, hG⟩
  refine ((SmoothForm.continuous_toWithHermitianGram
    (J.delBar (SmoothForm.ofFunction G'))).continuousAt.congr ?_).continuousWithinAt
  filter_upwards [hGη.eventuallyEq_nhds] with y hy
  rw [← ofSubsingleton_dbarFunction_eq_delBar, SmoothForm.ofFunction_apply_zero G',
    J.dbarFunction_congr_of_eventuallyEq (f := ⇑G') hy]

end TauCeti.SmoothAlmostComplexStructure

end
