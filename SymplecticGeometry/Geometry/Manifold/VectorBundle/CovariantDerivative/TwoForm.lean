/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Two readings of the covariant derivative of a two-form

Let `∇` be a connection on the tangent bundle of a manifold and let `σ` be a smooth real
two-form. Its covariant derivative `∇σ` can be read in two ways: as the derivative of the field
of bilinear maps `σ♭ = TauCeti.SmoothTwoForm.flat σ` for the connection induced by `∇` on
`Hom(TM, Hom(TM, ℝ))`, that is Tau Ceti's `CovariantDerivative.bilinear covT` applied to
`σ.flat`, or as the derivative of `σ` itself for the connection
`covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ)` induced on alternating
maps. This file shows that the two agree.

Tau Ceti's `CovariantDerivative.mextDeriv_apply_two` and
`CovariantDerivative.mextDeriv_apply_two_of_torsion_eq_zero` give the exterior derivative of a
two-form through the second reading. Rewriting them with the lemma below gives the same formulas
through the first one.

## Main results

* `CovariantDerivative.bilinear_flat_apply_eq_continuousAlternatingMap`: the two readings of `∇σ`
  agree. The proof evaluates both on extensions of the tangent vectors to vector fields, by
  Tau Ceti's `CovariantDerivative.hom_hom_apply` and
  `CovariantDerivative.continuousAlternatingMap_apply`, as Tau Ceti's private
  `continuousAlternatingMap_apply_vecCons` (behind `CovariantDerivative.mextDeriv_apply_two`)
  does for the second reading.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The covariant derivative of a smooth two-form `σ`, for a connection `∇` on the tangent
bundle, is the same whether `σ` is read as the field of bilinear maps `σ♭`, with the connection
induced on `Hom(TM, Hom(TM, ℝ))`, or as a field of alternating maps, with the connection induced
on alternating maps: `(∇_u σ♭) v w = (∇_u σ)(v, w)`. -/
theorem bilinear_flat_apply_eq_continuousAlternatingMap (σ : TauCeti.SmoothTwoForm I M) (x : M)
    (u v w : TangentSpace I x) :
    covT.bilinear σ.flat x u v w =
      covT.continuousAlternatingMap (Fin 2) (trivial ℝ) σ.val x u ![v, w] := by
  have hV := mdifferentiableAt_extend I E v
  have hW := mdifferentiableAt_extend I E w
  have h₁ := covT.hom_hom_apply covT (trivial ℝ)
    (σ.contMDiff_flat.mdifferentiableAt (x := x) (by simp)) hV hW u
  have h₂ := covT.continuousAlternatingMap_apply (trivial ℝ)
    ((σ.contMDiff x).mdifferentiableAt (by simp)) (s := ![extend E v, extend E w])
    (fun i ↦ by fin_cases i <;> assumption) u
  have htuple (a b : Π y : M, TangentSpace I y) (y : M) :
      (fun i ↦ ![a, b] i y) = ![a y, b y] := by
    funext i; fin_cases i <;> rfl
  simp only [htuple, Fin.sum_univ_two, extend_apply_self] at h₁ h₂
  simp only [TauCeti.SmoothTwoForm.flat_apply, TauCeti.SmoothBundleForm.eval₂_apply] at h₁
  rw [bilinear_def, h₁, h₂, sub_sub]
  congr 2 <;> exact congrArg (σ.val x) (by funext i; fin_cases i <;> rfl)

end CovariantDerivative

end
