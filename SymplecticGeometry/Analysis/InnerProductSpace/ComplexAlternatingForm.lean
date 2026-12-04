/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Complex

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

The construction and its first lemmas follow Tau Ceti's
`WithLp.instComplexificationInnerProductSpace`, which builds the same formula on the
complexification of a real inner product space: `TauCeti.re_complexAlternatingFormInner`,
`TauCeti.im_complexAlternatingFormInner` and `TauCeti.complexAlternatingFormInner_ofReal` follow
`WithLp.complexification_re_inner`, `WithLp.complexification_im_inner` and
`WithLp.complexification_inner_toLp_ofReal`.

The product is Hermitian (`TauCeti.isSymm_complexAlternatingFormInner`) and positive on nonzero
forms (`TauCeti.re_complexAlternatingFormInner_self_pos`), so Tau Ceti's
`LinearMap.IsSymm.innerProductCore` turns it into an `InnerProductSpace.Core ℂ`. That structure is
not an instance, and can be installed on a copy of `V [⋀^Fin k]→L[ℝ] ℂ` without clashing with the
operator norm of continuous alternating maps.

## Main definitions

* `TauCeti.complexAlternatingFormInner`: the Hermitian Gram product, as a sesquilinear form.

## Main results

* `TauCeti.re_complexAlternatingFormInner`, `TauCeti.im_complexAlternatingFormInner`: its real
  and imaginary parts.
* `TauCeti.complexAlternatingFormInner_ofReal`: on real forms it is the Gram product.
* `TauCeti.conj_complexAlternatingFormInner`, `TauCeti.isSymm_complexAlternatingFormInner`: it is
  Hermitian.
* `TauCeti.re_complexAlternatingFormInner_self_nonneg`,
  `TauCeti.complexAlternatingFormInner_self_eq_zero`,
  `TauCeti.re_complexAlternatingFormInner_self_pos`: it is positive definite.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open ComplexConjugate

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

/-- The Hermitian Gram product of a form with itself is the real number
`⟨Re ω, Re ω⟩ + ⟨Im ω, Im ω⟩`. -/
theorem complexAlternatingFormInner_self (ω : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k ω ω =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap ω) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap ω) : ℝ) : ℂ) :=
  Complex.ext (by simp) (by rw [im_complexAlternatingFormInner_self, ofReal_im])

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
  exact continuousAlternatingMap_ext (by simpa using h₃) (by simpa using h₄)

/-- The Hermitian Gram product is positive on nonzero forms. -/
theorem re_complexAlternatingFormInner_self_pos {ω : V [⋀^Fin k]→L[ℝ] ℂ} (hω : ω ≠ 0) :
    0 < (complexAlternatingFormInner V k ω ω).re := by
  refine (re_complexAlternatingFormInner_self_nonneg ω).lt_of_ne fun h ↦ hω ?_
  exact complexAlternatingFormInner_self_eq_zero.mp
    (Complex.ext h.symm (im_complexAlternatingFormInner_self ω))

variable (V k) in
/-- The Hermitian Gram product is a Hermitian form: `conj ⟪η, ω⟫ = ⟪ω, η⟫`. -/
theorem isSymm_complexAlternatingFormInner : (complexAlternatingFormInner V k).IsSymm :=
  ⟨fun ω η ↦ conj_complexAlternatingFormInner η ω⟩

end TauCeti
