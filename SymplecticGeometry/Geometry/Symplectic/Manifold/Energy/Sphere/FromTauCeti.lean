/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere

/-!
# The area density of a sphere read on the plane

This file is a part of Tau Ceti's file `TauCeti/Geometry/Symplectic/Manifold/Energy/Sphere.lean`,
as of the commit `9417c6f053b8881b189573ee368b2d9a9610d05a` of Tau Ceti, the version that this
library is pinned to. It contains one step of the proofs of Tau Ceti's
`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq` and
`TauCeti.SmoothTwoForm.integrable_eval₂_mfderiv_of_forall_eq`, and not those theorems, which the
library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_of_forall_eq`: the area density `form(∂ₛw, ∂ₜw)` of the
  plane `w` that a smooth sphere `u` restricts to is the area density `form(∂ₓu, ∂ᵧu)` of `u` in
  the affine coordinate.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof, docstring
and comment. The changes are these: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Geometry/Symplectic/Manifold/Energy/Sphere.lean` uses it; the variables of
Tau Ceti's file that it does not use, and with them the `omit` line before it, are left out; and
this file imports Tau Ceti's file in place of the imports of that file. Because of the first
change, a move of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti
makes this declaration public.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (Lemma 2.2.1: the energy of a pseudoholomorphic
  sphere is the symplectic area of its homology class).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {form : SmoothTwoForm I X} {u : OnePoint ℂ → X}

/-- The area density `form(∂ₛw, ∂ₜw)` of the plane `w` that a smooth sphere `u` restricts to is,
at `y`, the area density `form(∂ₓu, ∂ᵧu)` of `u` in the affine coordinate at the point
`y.1 + i y.2`. -/
theorem eval₂_mfderiv_eq_of_forall_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {w : ℝ × ℝ → X}
    (huw : ∀ z : ℂ, u z = w (Complex.equivRealProdCLM z)) (y : ℝ × ℝ) :
    form.eval₂ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) =
      form.eval₂ (u (Complex.measurableEquivRealProd.symm y))
        (mfderiv 𝓘(ℝ, ℂ) I u (Complex.measurableEquivRealProd.symm y) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I u (Complex.measurableEquivRealProd.symm y) (Complex.I : ℂ)) := by
  -- On the plane `w` is `u` after the inclusion `y ↦ s + it` of the affine chart, whose derivative
  -- is the identification `ℝ × ℝ ≃ ℂ`: it carries `∂ₛ` and `∂ₜ` to `1` and `i`.
  have hw : w = u ∘ fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) :=
    funext fun y ↦ by simp [huw]
  have hdw : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y =
      (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm y)).comp
        (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) := by
    rw [hw, ← OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm]
    exact mfderiv_comp y ((hu _).mdifferentiableAt (by simp))
      ((OnePoint.hasMFDerivAt_coe _).comp y
        (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mdifferentiableAt
  have hd (a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y a =
      mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm a) :=
    congrArg (fun L ↦ L a) hdw
  have hwy : w y = u (Complex.equivRealProdCLM.symm y) := by
    rw [huw, ContinuousLinearEquiv.apply_symm_apply]
  have hy : (Complex.measurableEquivRealProd.symm y : ℂ) = Complex.equivRealProdCLM.symm y := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  rw [hy, hd, hd, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag, hwy]

end SmoothTwoForm

end TauCeti
