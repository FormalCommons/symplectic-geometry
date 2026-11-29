/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Real covectors and orthogonal complex structures

On a real inner product space `V`, take a norm-preserving `J : AlmostComplexStructure V` and a
continuous real covector `a`. The real-linear map `v ↦ a v - i a (J v)` into `ℂ` has operator norm
`‖a‖` (`TauCeti.AlmostComplexStructure.norm_eq_of_forall_apply_eq_sub_I_mul`).

Under Tau Ceti's `TauCeti.AlmostComplexStructure.complexInnerProductSpace`, the complex structure
on `V` in which `i • v = J v`, this map is the complex-linear extension `StrongDual.extendRCLike a`
of `a`, and the statement is Mathlib's `StrongDual.norm_extendRCLike`. The lemma is stated without
that instance, so that callers need not install it.

The equality is a step in the proof of Lemma 12 of [Giroux2017], where it computes the norms of
the `(1,0)`- and `(0,1)`-parts of a rank-one one-form.

The file also records that this complex inner product is complex linear for `J` in its second
argument, `⟪v, J w⟫_ℂ = i ⟪v, w⟫_ℂ` (`TauCeti.AlmostComplexStructure.inner_apply_right`), which is
`inner_smul_right` for `i • w = J w`.

## Main results

* `TauCeti.AlmostComplexStructure.norm_eq_of_forall_apply_eq_sub_I_mul`: the operator norm of
  `v ↦ a v - i a (J v)` is `‖a‖`.
* `TauCeti.AlmostComplexStructure.inner_apply_right`: `⟪v, J w⟫_ℂ = i ⟪v, w⟫_ℂ`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For an almost complex structure `J` that preserves norms and a continuous real covector `a`,
a continuous real-linear map `f : V →L[ℝ] ℂ` with `f v = a v - i a (J v)` for every `v` has
operator norm `‖a‖`. -/
theorem norm_eq_of_forall_apply_eq_sub_I_mul {J : AlmostComplexStructure V}
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (a : V →L[ℝ] ℝ) (f : V →L[ℝ] ℂ)
    (hf : ∀ v, f v = a v - Complex.I * a (J v)) : ‖f‖ = ‖a‖ := by
  let := J.complexInnerProductSpace hJ
  have := J.complexInnerProductSpace_isScalarTower hJ
  have hI (v : V) : (Complex.I : ℂ) • v = J v := by
    simp [J.complexInnerProductSpace_smul_def hJ]
  have h : f = (StrongDual.extendRCLike (𝕜 := ℂ) a).restrictScalars ℝ := by
    ext v
    rw [hf, ContinuousLinearMap.coe_restrictScalars', StrongDual.extendRCLike_apply,
      RCLike.I_to_complex, hI]
    simp
  rw [h, ContinuousLinearMap.norm_restrictScalars, StrongDual.norm_extendRCLike]

/-- **The complex inner product of an orthogonal complex structure is complex linear in `J`.** In
the complex structure `TauCeti.AlmostComplexStructure.complexInnerProductSpace` of a
norm-preserving `J`, applying `J` to the second argument multiplies the inner product by
`Complex.I`: `⟪v, J w⟫_ℂ = i ⟪v, w⟫_ℂ`. -/
theorem inner_apply_right {J : AlmostComplexStructure V} (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) :
    letI := J.complexInnerProductSpace hJ
    inner ℂ v (J w) = Complex.I * inner ℂ v w := by
  let := J.complexInnerProductSpace hJ
  have hI : J w = (Complex.I : ℂ) • w := by
    simp [J.complexInnerProductSpace_smul_def hJ]
  rw [hI, inner_smul_right]

end TauCeti.AlmostComplexStructure

end
