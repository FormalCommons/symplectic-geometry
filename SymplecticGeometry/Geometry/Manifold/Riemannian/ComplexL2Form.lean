/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# Square-integrable complex-valued differential forms

Let `M` be a manifold with a continuous Riemannian metric and `μ` a measure on `M`. The fibres
of the bundle of complex-valued `k`-forms carry the Hermitian Gram product
`TauCeti.complexAlternatingFormInner`, as a complex inner product on the copy
`SymplecticGeometry.WithHermitianGram I M k` of the bundle. The Hilbert space of square-integrable
complex-valued `k`-forms for `μ`, `SymplecticGeometry.ComplexL2Form I M k μ`, is the space of
square-integrable sections of this copy (`TauCeti.LpSection ℂ` of exponent `2`). Any measure is
allowed, not only the Riemannian volume, so that weighted measures and measures restricted to an
open set fit.

Smooth complex-valued forms with compact support form a complex subspace
`SymplecticGeometry.complexCompactlySupportedForms I M k` of all smooth complex-valued forms.
Such a form, read in the copy, is a compactly supported continuous section, and so has a class
in `ComplexL2Form I M k μ` for every measure finite on compact sets; the `L²` inner product of
two classes is the integral of the pointwise Hermitian Gram product, and the classes determine
the forms when `μ` charges every nonempty open set.

The definitions and proofs follow Tau Ceti's `TauCeti.L2Form`,
`TauCeti.compactlySupportedForms`, `TauCeti.compactlySupportedForms.toContinuousSection`,
`TauCeti.compactlySupportedForms.toL2Form`, `TauCeti.compactlySupportedForms.coeFn_toL2Form`,
`TauCeti.compactlySupportedForms.inner_toL2Form` and
`TauCeti.compactlySupportedForms.toL2Form_injective`, which do the same for real forms and the
Riemannian volume. The complex-linearity of the classes follows `ContMDiffSection.toLp`.

## Main definitions

* `SymplecticGeometry.ComplexL2Form I M k μ`: the Hilbert space of square-integrable
  complex-valued `k`-forms for the measure `μ`.
* `SymplecticGeometry.complexCompactlySupportedForms I M k`: the compactly supported smooth
  complex-valued `k`-forms.
* `SymplecticGeometry.complexCompactlySupportedForms.toContinuousSection`: such a form as a
  compactly supported continuous section of the copy carrying the Hermitian Gram product.
* `SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form`: its class in
  `ComplexL2Form I M k μ`, a complex-linear map.

## Main results

* `SymplecticGeometry.complexCompactlySupportedForms.inner_toComplexL2Form`: the `L²` inner
  product of two classes is `∫ ⟪α x, β x⟫ dμ` for the Hermitian Gram product.
* `SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form_injective`: for a measure
  positive on open sets, distinct forms have distinct classes.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped InnerProductSpace Manifold

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

variable (I M) in
/-- The complex subspace of smooth complex-valued `k`-forms with compact topological support. -/
def complexCompactlySupportedForms (k : ℕ) : Submodule ℂ (TauCeti.SmoothForm I M ℂ k) where
  carrier := {φ | IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.val)}
  add_mem' := TauCeti.RoughForm.isCompact_tsupport_add
  zero_mem' := TauCeti.RoughForm.isCompact_tsupport_zero
  smul_mem' c φ hφ := by
    refine hφ.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) _)
      (closure_mono fun x hx h ↦ hx ?_)
    rw [TauCeti.SmoothForm.smul_toRoughForm, Pi.smul_apply, show φ.val x = 0 from h, smul_zero]
    -- The zero of the fibre at `x` is, by definition, that of the model `E [⋀^Fin k]→L[ℝ] ℂ`.
    rfl

/-- A smooth complex-valued form is compactly supported when its topological support is
compact. -/
@[simp]
theorem mem_complexCompactlySupportedForms {φ : TauCeti.SmoothForm I M ℂ k} :
    φ ∈ complexCompactlySupportedForms I M k ↔
      IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.val) :=
  Iff.rfl

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

variable (I M k) in
/-- The Hilbert space of square-integrable complex-valued `k`-forms on a manifold with a
continuous Riemannian metric, for a measure `μ`: the square-integrable sections of the bundle of
complex-valued `k`-forms, for the Hermitian Gram product on its fibres and the measure `μ`,
modulo equality `μ`-almost everywhere. Its inner product is `⟪α, β⟫ = ∫ ⟪α x, β x⟫ dμ`. -/
abbrev ComplexL2Form (μ : Measure M) : Type _ :=
  TauCeti.LpSection ℂ (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) 2 μ

end L2

namespace complexCompactlySupportedForms

variable (I M k) in
/-- A compactly supported smooth complex-valued `k`-form, read in the fibres carrying the
Hermitian Gram product, as a compactly supported continuous section. -/
def toContinuousSection : complexCompactlySupportedForms I M k →ₗ[ℝ]
    ContMDiffSection.compactlySupported I (E [⋀^Fin k]→L[ℝ] ℂ) 0 (WithHermitianGram I M k) where
  toFun α := ⟨⟨fun x ↦ WithHermitianGram.toWithHermitianGram I M k x (α.val.val x),
    contMDiff_zero_iff.2 (TauCeti.SmoothForm.continuous_toWithHermitianGram α.val)⟩, by
      rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
      convert mem_complexCompactlySupportedForms.1 α.property using 1
      exact TauCeti.SmoothForm.closure_setOf_toWithHermitianGram_ne_zero α.val⟩
  map_add' _ _ := by ext; simp
  map_smul' r α := by
    ext x
    simp only [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      ContMDiffSection.coeFn_mk, Submodule.coe_smul_of_tower]
    exact LinearMap.map_smul_of_tower
      (WithHermitianGram.toWithHermitianGram I M k x).toLinearEquiv.toLinearMap r (α.val.val x)

/-- The continuous section of a compactly supported form evaluates to the form, read in the
fibre carrying the Hermitian Gram product. -/
@[simp]
theorem toContinuousSection_apply (α : complexCompactlySupportedForms I M k) (x : M) :
    (toContinuousSection I M k α : Cₛ^0⟮I; E [⋀^Fin k]→L[ℝ] ℂ, WithHermitianGram I M k⟯) x =
      WithHermitianGram.toWithHermitianGram I M k x (α.val.val x) := by
  simp [toContinuousSection]

/-- A compactly supported complex-valued form is determined by its continuous section. -/
theorem toContinuousSection_injective : Function.Injective (toContinuousSection I M k) := by
  intro α β h
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  simpa using congrArg (fun s : ContMDiffSection.compactlySupported I (E [⋀^Fin k]→L[ℝ] ℂ) 0
    (WithHermitianGram I M k) ↦
      (s : Cₛ^0⟮I; E [⋀^Fin k]→L[ℝ] ℂ, WithHermitianGram I M k⟯) x) h

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]

variable (I M k μ) in
/-- The class in `ComplexL2Form I M k μ` of a compactly supported smooth complex-valued
`k`-form: the class of its continuous section. -/
def toComplexL2Form : complexCompactlySupportedForms I M k →ₗ[ℂ] ComplexL2Form I M k μ where
  toFun α := TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α)
  map_add' α β := by rw [map_add, map_add]
  map_smul' c α := by
    rw [TauCeti.LpSection.ext_iff]
    filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
        (toContinuousSection I M k (c • α)),
      TauCeti.LpSection.coeFn_smul (c := c)
        (f := TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α)),
      TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
        (toContinuousSection I M k α)] with x h₁ h₂ h₃
    simp [h₁, h₂, h₃]

/-- The class of a compactly supported complex-valued form is the class of its continuous
section. -/
theorem toComplexL2Form_apply (α : complexCompactlySupportedForms I M k) :
    toComplexL2Form I M k μ α =
      TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α) :=
  (rfl)

/-- The class of a compactly supported smooth complex-valued form is represented by the form. -/
theorem coeFn_toComplexL2Form (α : complexCompactlySupportedForms I M k) :
    ∀ᵐ x ∂μ, toComplexL2Form I M k μ α x =
      WithHermitianGram.toWithHermitianGram I M k x (α.val.val x) := by
  filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
    (toContinuousSection I M k α)] with x hx
  rw [toComplexL2Form_apply, hx, toContinuousSection_apply]

/-- The `L²` inner product of compactly supported smooth complex-valued forms is the integral
against `μ` of their pointwise Hermitian Gram product. -/
theorem inner_toComplexL2Form (α β : complexCompactlySupportedForms I M k) :
    ⟪toComplexL2Form I M k μ α, toComplexL2Form I M k μ β⟫_ℂ =
      ∫ x, TauCeti.complexAlternatingFormInner (TangentSpace I x) k (α.val.val x)
        (β.val.val x) ∂μ := by
  simp [toComplexL2Form_apply, TauCeti.LpSection.inner_ofCompactlySupported,
    WithHermitianGram.inner_toWithHermitianGram]

/-- For a measure positive on nonempty open sets, distinct compactly supported smooth
complex-valued forms have distinct classes in `ComplexL2Form I M k μ`. -/
theorem toComplexL2Form_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toComplexL2Form I M k μ) :=
  TauCeti.LpSection.ofCompactlySupported_injective.comp toContinuousSection_injective

end complexCompactlySupportedForms

end SymplecticGeometry

end
