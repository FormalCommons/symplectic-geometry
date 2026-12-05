/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Complex
public import TauCeti.Analysis.Normed.Module.Alternating.Curry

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
complexification of a real inner product space:
`SymplecticGeometry.re_complexAlternatingFormInner`,
`SymplecticGeometry.im_complexAlternatingFormInner` and
`SymplecticGeometry.complexAlternatingFormInner_ofReal` follow
`WithLp.complexification_re_inner`, `WithLp.complexification_im_inner` and
`WithLp.complexification_inner_toLp_ofReal`.

The product is Hermitian (`SymplecticGeometry.isSymm_complexAlternatingFormInner`) and positive
on nonzero forms (`SymplecticGeometry.re_complexAlternatingFormInner_self_pos`), so Tau Ceti's
`LinearMap.IsSymm.innerProductCore` turns it into an `InnerProductSpace.Core ℂ`. That structure is
not an instance, and can be installed on a copy of `V [⋀^Fin k]→L[ℝ] ℂ` without clashing with the
operator norm of continuous alternating maps.

The proof of `TauCeti.alternatingFormInner_one_eq_apply` adapts, to a single inner product space,
the proofs of Tau Ceti's `TauCeti.SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv` and
`TauCeti.SmoothForm.alternatingFormInner_eq_inner_rieszDual` for one-forms on a Riemannian
manifold.

## Main definitions

* `SymplecticGeometry.complexAlternatingFormInner`: the Hermitian Gram product, as a
  sesquilinear form.

## Main results

* `SymplecticGeometry.re_complexAlternatingFormInner`,
  `SymplecticGeometry.im_complexAlternatingFormInner`: its real and imaginary parts.
* `SymplecticGeometry.complexAlternatingFormInner_ofReal`: on real forms it is the Gram product.
* `SymplecticGeometry.conj_complexAlternatingFormInner`,
  `SymplecticGeometry.isSymm_complexAlternatingFormInner`: it is Hermitian.
* `SymplecticGeometry.re_complexAlternatingFormInner_self_nonneg`,
  `SymplecticGeometry.complexAlternatingFormInner_self_eq_zero`,
  `SymplecticGeometry.re_complexAlternatingFormInner_self_pos`: it is positive definite.
* `TauCeti.alternatingFormInner_one_eq_apply`: in degree one, the Gram product `⟨α, β⟩` of real
  forms is `α` evaluated on the vector metrically dual to `β`.
* `SymplecticGeometry.complexAlternatingFormInner_one_eq_conj`: hence, in degree one,
  `⟪ω, f⟫ = conj (ω X - i ω Y)` for the vectors `X` and `Y` metrically dual to the real and
  imaginary parts of `f`.
* `TauCeti.alternatingFormInner_wedge_wedge`: the Gram determinant
  `⟨a ∧ b, c ∧ d⟩ = ⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩` of wedges of real `1`-forms, read off from
  Tau Ceti's `exteriorPower.inner_ιMulti_two` through `TauCeti.alternatingFormEquiv`.
* `Complex.reCLM_compContinuousAlternatingMap_wedgeMul`,
  `Complex.imCLM_compContinuousAlternatingMap_wedgeMul`: the real and imaginary parts of the
  wedge `ContinuousAlternatingMap.wedgeMul` of complex-valued forms, taken for the multiplication
  of `ℂ`.
* `SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul`: the same Gram determinant
  for the Hermitian Gram product of wedges of complex `1`-forms, and
  `SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul_of_orthonormal`: the wedges
  `ω j ∧ ω k`, `j < k`, of an orthonormal family of complex `1`-forms are orthonormal.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A real `1`-form `β` is the form of the vector metrically dual to it. -/
theorem alternatingFormEquiv_ιMulti_toDual_symm (β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1
        ![(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β)]) = β := by
  refine ContinuousAlternatingMap.ext_fin_one fun w ↦ ?_
  rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  simp [InnerProductSpace.toDual_symm_apply]

/-- In degree one, the Gram product of real `1`-forms `α` and `β` is the value of `α` on the
vector metrically dual to `β`. -/
theorem alternatingFormInner_one_eq_apply (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner V 1 α β =
      α ![(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β)] := by
  rw [alternatingFormInner_apply]
  conv_lhs => rw [← alternatingFormEquiv_ιMulti_toDual_symm β, LinearEquiv.symm_apply_apply,
    inner_alternatingFormEquiv_symm_ιMulti]

/-- In degree one, the Gram product of real `1`-forms is the inner product of the vectors
metrically dual to them. -/
theorem alternatingFormInner_one_eq_inner (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner V 1 α β =
      inner ℝ ((InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual α))
        ((InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β)) := by
  conv_lhs => rw [← alternatingFormEquiv_ιMulti_toDual_symm α,
    ← alternatingFormEquiv_ιMulti_toDual_symm β]
  simp [exteriorPower.inner_ιMulti_ιMulti]

/-- **The Gram determinant of wedges of real `1`-forms**:
`⟨a ∧ b, c ∧ d⟩ = ⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩` for the Gram products of real forms. -/
theorem alternatingFormInner_wedge_wedge (a b c d : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner V 2 (a.wedge b) (c.wedge d) =
      alternatingFormInner V 1 a c * alternatingFormInner V 1 b d -
        alternatingFormInner V 1 a d * alternatingFormInner V 1 b c := by
  have hpair (β γ : V [⋀^Fin 1]→L[ℝ] ℝ) : β.wedge γ = alternatingFormEquiv V 2
      (exteriorPower.ιMulti ℝ 2
        ![(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β),
          (InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual γ)]) := by
    rw [alternatingFormEquiv_ιMulti_pair, alternatingFormEquiv_ιMulti_toDual_symm]
    congr 1
    ext v
    simp
  rw [hpair, hpair, alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_two]
  simp only [alternatingFormInner_one_eq_inner]

end TauCeti

namespace Complex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}

/-- The real part of the wedge `α ∧ β` of complex-valued forms is `Re α ∧ Re β - Im α ∧ Im β`. -/
theorem reCLM_compContinuousAlternatingMap_wedgeMul (α : E [⋀^Fin k]→L[ℝ] ℂ)
    (β : E [⋀^Fin l]→L[ℝ] ℂ) :
    reCLM.compContinuousAlternatingMap (α.wedgeMul β) =
      (reCLM.compContinuousAlternatingMap α).wedge (reCLM.compContinuousAlternatingMap β) -
        (imCLM.compContinuousAlternatingMap α).wedge (imCLM.compContinuousAlternatingMap β) := by
  ext v
  simp [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Units.smul_def, ← mul_sub]

/-- The imaginary part of the wedge `α ∧ β` of complex-valued forms is
`Re α ∧ Im β + Im α ∧ Re β`. -/
theorem imCLM_compContinuousAlternatingMap_wedgeMul (α : E [⋀^Fin k]→L[ℝ] ℂ)
    (β : E [⋀^Fin l]→L[ℝ] ℂ) :
    imCLM.compContinuousAlternatingMap (α.wedgeMul β) =
      (reCLM.compContinuousAlternatingMap α).wedge (imCLM.compContinuousAlternatingMap β) +
        (imCLM.compContinuousAlternatingMap α).wedge (reCLM.compContinuousAlternatingMap β) := by
  ext v
  simp [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Units.smul_def, ← mul_add]

end Complex

namespace SymplecticGeometry

open Complex TauCeti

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

/-- In degree one, the Hermitian Gram product `⟪ω, f⟫` is `conj (ω X - i ω Y)`, where `X` and `Y`
are the vectors metrically dual to the real and imaginary parts of `f`. -/
theorem complexAlternatingFormInner_one_eq_conj (ω f : V [⋀^Fin 1]→L[ℝ] ℂ) :
    complexAlternatingFormInner V 1 ω f =
      conj (ω ![(InnerProductSpace.toDual ℝ V).symm
          (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))] -
        I * ω ![(InnerProductSpace.toDual ℝ V).symm
          (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))]) := by
  apply Complex.ext
  · simp [alternatingFormInner_one_eq_apply]
  · simp [alternatingFormInner_one_eq_apply]
    ring

/-- **The Gram determinant of wedges of complex `1`-forms**: for the Hermitian Gram product,
`⟪α ∧ β, γ ∧ δ⟫ = ⟪α, γ⟫ ⟪β, δ⟫ - ⟪α, δ⟫ ⟪β, γ⟫`, the wedge being taken for the multiplication
of `ℂ`. -/
theorem complexAlternatingFormInner_wedgeMul_wedgeMul (α β γ δ : V [⋀^Fin 1]→L[ℝ] ℂ) :
    complexAlternatingFormInner V 2 (α.wedgeMul β) (γ.wedgeMul δ) =
      complexAlternatingFormInner V 1 α γ * complexAlternatingFormInner V 1 β δ -
        complexAlternatingFormInner V 1 α δ * complexAlternatingFormInner V 1 β γ := by
  -- The wedges have degree `1 + 1`, which the Gram product of degree `2` sees as `2`.
  have hre (a b : V [⋀^Fin 1]→L[ℝ] ℂ) :
      reCLM.compContinuousAlternatingMap (a.wedgeMul b : V [⋀^Fin 2]→L[ℝ] ℂ) =
        (reCLM.compContinuousAlternatingMap a).wedge (reCLM.compContinuousAlternatingMap b) -
          (imCLM.compContinuousAlternatingMap a).wedge (imCLM.compContinuousAlternatingMap b) :=
    reCLM_compContinuousAlternatingMap_wedgeMul a b
  have him (a b : V [⋀^Fin 1]→L[ℝ] ℂ) :
      imCLM.compContinuousAlternatingMap (a.wedgeMul b : V [⋀^Fin 2]→L[ℝ] ℂ) =
        (reCLM.compContinuousAlternatingMap a).wedge (imCLM.compContinuousAlternatingMap b) +
          (imCLM.compContinuousAlternatingMap a).wedge (reCLM.compContinuousAlternatingMap b) :=
    imCLM_compContinuousAlternatingMap_wedgeMul a b
  apply Complex.ext <;>
  · simp only [re_complexAlternatingFormInner, im_complexAlternatingFormInner, hre, him,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      alternatingFormInner_wedge_wedge, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im]
    ring

/-- The wedges `ω j ∧ ω k`, `j < k`, of a family of complex `1`-forms that is orthonormal for the
Hermitian Gram product are orthonormal for it in degree two. -/
theorem complexAlternatingFormInner_wedgeMul_wedgeMul_of_orthonormal {ι : Type*} [LinearOrder ι]
    {ω : ι → V [⋀^Fin 1]→L[ℝ] ℂ}
    (hω : ∀ i j, complexAlternatingFormInner V 1 (ω i) (ω j) = if i = j then 1 else 0)
    (p q : {p : ι × ι // p.1 < p.2}) :
    complexAlternatingFormInner V 2 ((ω p.val.1).wedgeMul (ω p.val.2))
        ((ω q.val.1).wedgeMul (ω q.val.2)) = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨⟨i', j'⟩, hij'⟩ := q
  have hne : ¬(i = j' ∧ j = i') := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hij'
  rw [complexAlternatingFormInner_wedgeMul_wedgeMul, hω, hω, hω, hω]
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> simp_all

end SymplecticGeometry
