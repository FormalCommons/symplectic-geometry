/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic

/-!
# The Gram product of real forms in low degree

Let `V` be a finite-dimensional real inner product space, and `TauCeti.alternatingFormInner V k`
Tau Ceti's Gram inner product of real `k`-forms `V [⋀^Fin k]→L[ℝ] ℝ`. This file computes it on
`1`-forms and on wedges of two `1`-forms, through the vectors metrically dual to `1`-forms,
`(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β)`.

`TauCeti.alternatingFormEquiv_ιMulti_toDual_symm` and `TauCeti.alternatingFormInner_one_eq_inner`
adapt, to a single inner product space, Tau Ceti's
`TauCeti.SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv` and
`TauCeti.SmoothForm.alternatingFormInner_eq_inner_rieszDual` respectively, which are stated for
one-forms on a Riemannian manifold. `TauCeti.alternatingFormInner_one_eq_apply` follows from the
first of them.

## Main results

* `TauCeti.alternatingFormEquiv_ιMulti_toDual_symm`,
  `TauCeti.alternatingFormEquiv_ιMulti_two_toDual_symm`: a real `1`-form, and the wedge of two
  of them, is the image under `TauCeti.alternatingFormEquiv` of the metrically dual vectors.
* `TauCeti.alternatingFormInner_one_eq_apply`: in degree one, the Gram product `⟨α, β⟩` of real
  forms is `α` evaluated on the vector metrically dual to `β`.
* `TauCeti.alternatingFormInner_one_eq_inner`: in degree one, the Gram product of real forms is
  the inner product of the metrically dual vectors.
* `TauCeti.alternatingFormInner_wedge_wedge`: the Gram determinant
  `⟨a ∧ b, c ∧ d⟩ = ⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩` of wedges of real `1`-forms, read off from
  Tau Ceti's `exteriorPower.inner_ιMulti_two` through `TauCeti.alternatingFormEquiv`.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A real `1`-form `β` is the form of the vector metrically dual to it. -/
theorem alternatingFormEquiv_ιMulti_toDual_symm (β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1
        ![(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β)]) = β := by
  refine ContinuousAlternatingMap.ext_fin_one fun w ↦ ?_
  rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  simp [InnerProductSpace.toDual_symm_apply]

/-- The wedge `β ∧ γ` of real `1`-forms is the `2`-form of the wedge of the vectors metrically
dual to `β` and `γ`. -/
theorem alternatingFormEquiv_ιMulti_two_toDual_symm (β γ : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormEquiv V 2 (exteriorPower.ιMulti ℝ 2
        ![(InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual β),
          (InnerProductSpace.toDual ℝ V).symm (ContinuousAlternatingMap.toDual γ)]) =
      β.wedge γ := by
  rw [alternatingFormEquiv_ιMulti_pair, alternatingFormEquiv_ιMulti_toDual_symm]
  congr 1
  ext v
  simp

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
  rw [alternatingFormInner_one_eq_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousAlternatingMap.toDual_apply]

/-- **The Gram determinant of wedges of real `1`-forms**:
`⟨a ∧ b, c ∧ d⟩ = ⟨a, c⟩ ⟨b, d⟩ - ⟨a, d⟩ ⟨b, c⟩` for the Gram products of real forms. -/
theorem alternatingFormInner_wedge_wedge (a b c d : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner V 2 (a.wedge b) (c.wedge d) =
      alternatingFormInner V 1 a c * alternatingFormInner V 1 b d -
        alternatingFormInner V 1 a d * alternatingFormInner V 1 b c := by
  rw [← alternatingFormEquiv_ιMulti_two_toDual_symm, ← alternatingFormEquiv_ιMulti_two_toDual_symm,
    alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_two]
  simp only [alternatingFormInner_one_eq_inner]

end TauCeti

end
