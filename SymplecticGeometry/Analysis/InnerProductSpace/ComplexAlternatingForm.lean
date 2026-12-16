/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
import SymplecticGeometry.Analysis.InnerProductSpace.AlternatingForm
import SymplecticGeometry.Analysis.Normed.Module.Alternating.Wedge.Complex

/-!
# The Hermitian Gram product of complex-valued forms

Let `V` be a finite-dimensional real inner product space. Tau Ceti's
`TauCeti.complexAlternatingFormInner V k` is the Hermitian Gram product of complex-valued
`k`-forms `V [⋀^Fin k]→L[ℝ] ℂ`, conjugate-linear in the first argument; in terms of real and
imaginary parts `Re ω = Complex.reCLM.compContinuousAlternatingMap ω` and
`Im ω = Complex.imCLM.compContinuousAlternatingMap ω` it is
`⟪ω, η⟫ = (⟨Re ω, Re η⟩ + ⟨Im ω, Im η⟩) + i (⟨Re ω, Im η⟩ - ⟨Im ω, Re η⟩)`
(`TauCeti.complexAlternatingFormInner_eq`), for the Gram product
`⟨·, ·⟩ = TauCeti.alternatingFormInner V k` of real forms. This file adds lemmas about it that
Tau Ceti does not have.

The product is Hermitian (`SymplecticGeometry.isSymm_complexAlternatingFormInner`) and positive
on nonzero forms (`TauCeti.complexAlternatingFormInner_self_pos`), so Tau Ceti's
`LinearMap.IsSymm.innerProductCore` turns it into an `InnerProductSpace.Core ℂ`. That structure is
not an instance, and can be installed on a copy of `V [⋀^Fin k]→L[ℝ] ℂ` without clashing with the
operator norm of continuous alternating maps.

## Main results

* `SymplecticGeometry.re_complexAlternatingFormInner`,
  `SymplecticGeometry.im_complexAlternatingFormInner`: its real and imaginary parts.
* `SymplecticGeometry.isSymm_complexAlternatingFormInner`: it is a Hermitian form.
* `SymplecticGeometry.complexAlternatingFormInner_one_eq_conj`: in degree one,
  `⟪ω, f⟫ = conj (ω X - i ω Y)` for the vectors `X` and `Y` metrically dual to the real and
  imaginary parts of `f`.
* `SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul`: the Gram determinant
  for the Hermitian Gram product of wedges of complex `1`-forms, and
  `SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul_of_orthonormal`: the wedges
  `ω j ∧ ω k`, `j < k`, of an orthonormal family of complex `1`-forms are orthonormal.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open ComplexConjugate

namespace SymplecticGeometry

open Complex TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

/-- The real part of `⟪ω, η⟫` is `⟨Re ω, Re η⟩ + ⟨Im ω, Im η⟩`. -/
@[simp]
theorem re_complexAlternatingFormInner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInner V k ω η).re =
      alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) := by
  simp [complexAlternatingFormInner_eq]

/-- The imaginary part of `⟪ω, η⟫` is `⟨Re ω, Im η⟩ - ⟨Im ω, Re η⟩`. -/
@[simp]
theorem im_complexAlternatingFormInner (ω η : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormInner V k ω η).im =
      alternatingFormInner V k (reCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap η) -
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap η) := by
  simp [complexAlternatingFormInner_eq]

variable (V k) in
/-- The Hermitian Gram product is a Hermitian form: `conj ⟪η, ω⟫ = ⟪ω, η⟫`. -/
theorem isSymm_complexAlternatingFormInner : (complexAlternatingFormInner V k).IsSymm :=
  ⟨fun ω η ↦ complexAlternatingFormInner_conj ω η⟩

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
