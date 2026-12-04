/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm

/-!
# The Hermitian Gram inner product of complex-valued forms

Let `V` be a finite-dimensional real inner product space. Tau Ceti's
`TauCeti.alternatingFormInner V k` is the Gram inner product of real `k`-forms
`V [⋀^Fin k]→L[ℝ] ℝ`. A complex-valued form `ω : V [⋀^Fin k]→L[ℝ] ℂ` has a real part
`Re ω = Complex.reCLM.compContinuousAlternatingMap ω` and an imaginary part
`Im ω = Complex.imCLM.compContinuousAlternatingMap ω`, and the Gram product extends to the
Hermitian product
`⟪ω, η⟫ = (⟨Re ω, Re η⟩ + ⟨Im ω, Im η⟩) + i (⟨Re ω, Im η⟩ - ⟨Im ω, Re η⟩)`,
conjugate-linear in `ω` and complex-linear in `η` for the action of `ℂ` on the values, as
Mathlib's inner products are. On real forms it is the Gram product, and it is positive definite.

The product is packaged as an `InnerProductSpace.Core`, a structure and not an instance, so that
it can be installed on a copy of `V [⋀^Fin k]→L[ℝ] ℂ` without clashing with the operator norm of
continuous alternating maps.

## Main definitions

* `TauCeti.complexAlternatingFormInner`: the Hermitian Gram product, as a sesquilinear form.
* `TauCeti.complexAlternatingFormInnerCore`: the same product as an `InnerProductSpace.Core ℂ`.

## Main results

* `TauCeti.re_complexAlternatingFormInner`, `TauCeti.im_complexAlternatingFormInner`: its real
  and imaginary parts.
* `TauCeti.complexAlternatingFormInner_ofReal`: on real forms it is the Gram product.
* `TauCeti.conj_complexAlternatingFormInner`: it is Hermitian.
* `TauCeti.re_complexAlternatingFormInner_self_nonneg`,
  `TauCeti.complexAlternatingFormInner_self_eq_zero`: it is positive definite.
* `Complex.reCLM_compContinuousAlternatingMap_smul`,
  `Complex.imCLM_compContinuousAlternatingMap_smul`: the real and imaginary parts of `c • ω`,
  and `Complex.continuousAlternatingMap_ext`: a complex-valued alternating map is determined by
  its real and imaginary parts.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open ComplexConjugate

namespace Complex

variable {M ι : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

@[simp]
theorem reCLM_compContinuousAlternatingMap_add (ω η : M [⋀^ι]→L[ℝ] ℂ) :
    reCLM.compContinuousAlternatingMap (ω + η) =
      reCLM.compContinuousAlternatingMap ω + reCLM.compContinuousAlternatingMap η := by
  ext; simp

@[simp]
theorem imCLM_compContinuousAlternatingMap_add (ω η : M [⋀^ι]→L[ℝ] ℂ) :
    imCLM.compContinuousAlternatingMap (ω + η) =
      imCLM.compContinuousAlternatingMap ω + imCLM.compContinuousAlternatingMap η := by
  ext; simp

/-- The real part of `c • ω` is `c.re • Re ω - c.im • Im ω`. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_smul (c : ℂ) (ω : M [⋀^ι]→L[ℝ] ℂ) :
    reCLM.compContinuousAlternatingMap (c • ω) =
      c.re • reCLM.compContinuousAlternatingMap ω -
        c.im • imCLM.compContinuousAlternatingMap ω := by
  ext; simp

/-- The imaginary part of `c • ω` is `c.re • Im ω + c.im • Re ω`. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_smul (c : ℂ) (ω : M [⋀^ι]→L[ℝ] ℂ) :
    imCLM.compContinuousAlternatingMap (c • ω) =
      c.re • imCLM.compContinuousAlternatingMap ω +
        c.im • reCLM.compContinuousAlternatingMap ω := by
  ext; simp

/-- The real part of a real form, viewed as complex-valued, is that form. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_ofRealCLM (α : M [⋀^ι]→L[ℝ] ℝ) :
    reCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap α) = α := by
  ext; simp

/-- The imaginary part of a real form, viewed as complex-valued, is zero. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_ofRealCLM (α : M [⋀^ι]→L[ℝ] ℝ) :
    imCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap α) = 0 := by
  ext; simp

/-- Two complex-valued alternating maps with the same real and imaginary parts are equal. -/
theorem continuousAlternatingMap_ext {ω η : M [⋀^ι]→L[ℝ] ℂ}
    (hre : reCLM.compContinuousAlternatingMap ω = reCLM.compContinuousAlternatingMap η)
    (him : imCLM.compContinuousAlternatingMap ω = imCLM.compContinuousAlternatingMap η) :
    ω = η := by
  ext v : 1
  apply Complex.ext
  · simpa using congr($hre v)
  · simpa using congr($him v)

end Complex

namespace TauCeti

open Complex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

variable (V) in
/-- The Hermitian Gram product of complex-valued `k`-forms,
`⟪ω, η⟫ = (⟨Re ω, Re η⟩ + ⟨Im ω, Im η⟩) + i (⟨Re ω, Im η⟩ - ⟨Im ω, Re η⟩)` for the Gram product
`⟨·, ·⟩ = TauCeti.alternatingFormInner V k` of real forms. It is conjugate-linear in `ω` and
complex-linear in `η`. -/
def complexAlternatingFormInner (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ⋆[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
  let g := alternatingFormInner V k
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun ω η ↦
      ⟨g (reCLM.compContinuousAlternatingMap ω) (reCLM.compContinuousAlternatingMap η) +
          g (imCLM.compContinuousAlternatingMap ω) (imCLM.compContinuousAlternatingMap η),
        g (reCLM.compContinuousAlternatingMap ω) (imCLM.compContinuousAlternatingMap η) -
          g (imCLM.compContinuousAlternatingMap ω) (reCLM.compContinuousAlternatingMap η)⟩)
    (fun _ _ _ ↦ by apply Complex.ext <;> simp <;> ring)
    (fun _ _ _ ↦ by apply Complex.ext <;> simp <;> ring)
    (fun _ _ _ ↦ by apply Complex.ext <;> simp <;> ring)
    (fun _ _ _ ↦ by apply Complex.ext <;> simp <;> ring)

/-- The real part of `⟪ω, η⟫` is `⟨Re ω, Re η⟩ + ⟨Im ω, Im η⟩`. -/
@[simp]
theorem re_complexAlternatingFormInner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInner V k ω η).re =
      alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) := by
  simp [complexAlternatingFormInner]

/-- The imaginary part of `⟪ω, η⟫` is `⟨Re ω, Im η⟩ - ⟨Im ω, Re η⟩`. -/
@[simp]
theorem im_complexAlternatingFormInner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInner V k ω η).im =
      alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) -
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) := by
  simp [complexAlternatingFormInner]

/-- The Hermitian Gram product of complex-valued forms, in terms of the Gram products of their
real and imaginary parts. -/
theorem complexAlternatingFormInner_apply (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k ω η =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) : ℝ) : ℂ) +
      I * ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) -
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

/-- On real forms, viewed as complex-valued, the Hermitian Gram product is the Gram product. -/
@[simp]
theorem complexAlternatingFormInner_ofReal (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    complexAlternatingFormInner V k (ofRealCLM.compContinuousAlternatingMap α)
        (ofRealCLM.compContinuousAlternatingMap β) =
      alternatingFormInner V k α β := by
  apply Complex.ext <;> simp

/-- The Hermitian Gram product is Hermitian: `conj ⟪η, ω⟫ = ⟪ω, η⟫`. -/
theorem conj_complexAlternatingFormInner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    conj (complexAlternatingFormInner V k η ω) = complexAlternatingFormInner V k ω η := by
  apply Complex.ext <;> simp [alternatingFormInner_comm (imCLM.compContinuousAlternatingMap η),
    alternatingFormInner_comm (reCLM.compContinuousAlternatingMap η)]

/-- The Hermitian Gram product of a form with itself is real. -/
theorem im_complexAlternatingFormInner_self (ω : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInner V k ω ω).im = 0 := by
  simp [alternatingFormInner_comm (imCLM.compContinuousAlternatingMap ω)]

/-- The Hermitian Gram product is positive semidefinite. -/
theorem re_complexAlternatingFormInner_self_nonneg (ω : V [⋀^Fin k]→L[ℝ] ℂ) :
    0 ≤ (complexAlternatingFormInner V k ω ω).re := by
  rw [re_complexAlternatingFormInner]
  exact add_nonneg (alternatingFormInner_self_nonneg _) (alternatingFormInner_self_nonneg _)

/-- The Hermitian Gram product is definite. -/
@[simp]
theorem complexAlternatingFormInner_self_eq_zero {ω : V [⋀^Fin k]→L[ℝ] ℂ} :
    complexAlternatingFormInner V k ω ω = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre := congr_arg Complex.re h
  rw [re_complexAlternatingFormInner, Complex.zero_re] at hre
  have h₁ := alternatingFormInner_self_nonneg (V := V) (reCLM.compContinuousAlternatingMap ω)
  have h₂ := alternatingFormInner_self_nonneg (V := V) (imCLM.compContinuousAlternatingMap ω)
  have h₃ : reCLM.compContinuousAlternatingMap ω = 0 :=
    alternatingFormInner_self_eq_zero.mp (by linarith)
  have h₄ : imCLM.compContinuousAlternatingMap ω = 0 :=
    alternatingFormInner_self_eq_zero.mp (by linarith)
  refine continuousAlternatingMap_ext (h₃.trans ?_) (h₄.trans ?_) <;> ext <;> simp

variable (V k) in
/-- The Hermitian Gram product of complex-valued `k`-forms as an `InnerProductSpace.Core`. It is
not an instance: `V [⋀^Fin k]→L[ℝ] ℂ` carries the operator norm, and the product is meant to be
installed on a copy of it. -/
@[instance_reducible]
def complexAlternatingFormInnerCore : InnerProductSpace.Core ℂ (V [⋀^Fin k]→L[ℝ] ℂ) where
  inner ω η := complexAlternatingFormInner V k ω η
  conj_inner_symm := conj_complexAlternatingFormInner
  re_inner_nonneg := re_complexAlternatingFormInner_self_nonneg
  add_left ω ω' η := by simp
  smul_left ω η c := by simp
  definite _ h := complexAlternatingFormInner_self_eq_zero.mp h

/-- The inner product of `TauCeti.complexAlternatingFormInnerCore` is the Hermitian Gram
product. -/
theorem complexAlternatingFormInnerCore_inner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInnerCore V k).inner ω η = complexAlternatingFormInner V k ω η :=
  (rfl)

end TauCeti
