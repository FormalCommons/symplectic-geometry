/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The exterior derivative of a two-form through a connection

Let `∇` be a connection on the tangent bundle of a manifold, with torsion `T`, and let `σ` be a
smooth real two-form. Its covariant derivative `∇σ` can be read in two ways: as the derivative of
the field of bilinear maps `σ♭ = TauCeti.SmoothTwoForm.flat σ` for the connection induced by `∇`
on `Hom(TM, Hom(TM, ℝ))`, that is `covT.hom (covT.hom (CovariantDerivative.trivial ℝ)) σ.flat`,
or as the derivative of `σ` itself for the connection
`covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ)` induced on alternating
maps. The two agree (`CovariantDerivative.hom_hom_flat_apply_eq_continuousAlternatingMap`).

Tau Ceti's `CovariantDerivative.mextDeriv_apply_two` expresses the exterior derivative through
the second reading. This file restates it through the first one, in cyclic form:

`dσ(u, v, w) = (∇_u σ)(v, w) + (∇_v σ)(w, u) + (∇_w σ)(u, v)`
`  + σ(T(u, v), w) + σ(T(v, w), u) + σ(T(w, u), v)`.

## Main results

* `CovariantDerivative.hom_hom_flat_apply_eq_continuousAlternatingMap`: the two readings of `∇σ`
  agree. The proof evaluates both on extensions of the tangent vectors to vector fields, by
  Tau Ceti's `CovariantDerivative.hom_hom_apply` and
  `CovariantDerivative.continuousAlternatingMap_apply`, as Tau Ceti's private
  `continuousAlternatingMap_apply_vecCons` (behind `CovariantDerivative.mextDeriv_apply_two`)
  does for the second reading.
* `CovariantDerivative.mextDeriv_smoothTwoForm`: the formula above, for any connection, from
  Tau Ceti's `CovariantDerivative.mextDeriv_apply_two`.
* `CovariantDerivative.mextDeriv_smoothTwoForm_of_torsion_eq_zero`: at a point where the
  torsion vanishes, `dσ` is the cyclic sum of `∇σ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  proof of Lemma 4.1.14.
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
theorem hom_hom_flat_apply_eq_continuousAlternatingMap (σ : TauCeti.SmoothTwoForm I M) (x : M)
    (u v w : TangentSpace I x) :
    covT.hom (covT.hom (trivial ℝ)) σ.flat x u v w =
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
  rw [h₁, h₂, sub_sub]
  congr 2 <;> exact congrArg (σ.val x) (by funext i; fin_cases i <;> rfl)

/-- The exterior derivative of a smooth two-form `σ`, through a connection `∇` on the tangent
bundle with torsion `T`: `dσ(u, v, w)` is the cyclic sum of `(∇_u σ)(v, w) + σ(T(u, v), w)`. -/
theorem mextDeriv_smoothTwoForm (σ : TauCeti.SmoothTwoForm I M) (x : M)
    (u v w : TangentSpace I x) :
    TauCeti.mextDeriv σ.val x ![u, v, w] =
      covT.hom (covT.hom (trivial ℝ)) σ.flat x u v w +
        covT.hom (covT.hom (trivial ℝ)) σ.flat x v w u +
        covT.hom (covT.hom (trivial ℝ)) σ.flat x w u v +
        σ.eval₂ x (covT.torsion x u v) w + σ.eval₂ x (covT.torsion x v w) u +
        σ.eval₂ x (covT.torsion x w u) v := by
  -- Tau Ceti's formula has `-(∇_v σ)(u, w)` and `-σ(T(u, w), v)` where this one has
  -- `(∇_v σ)(w, u)` and `σ(T(w, u), v)`.
  rw [covT.mextDeriv_apply_two ((σ.contMDiff x).mdifferentiableAt (by simp)),
    hom_hom_flat_apply_eq_continuousAlternatingMap, hom_hom_flat_apply_eq_continuousAlternatingMap,
    hom_hom_flat_apply_eq_continuousAlternatingMap,
    (covT.continuousAlternatingMap (Fin 2) (trivial ℝ) σ.val x v).apply_vecCons_swap w u,
    TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothBundleForm.eval₂_apply, covT.torsion_antisymm w u,
    (σ.val x).apply_vecCons_neg_left]
  abel

/-- At a point where a connection `∇` on the tangent bundle is torsion free, the exterior
derivative of a smooth two-form `σ` is the cyclic sum of its covariant derivative:
`dσ(u, v, w) = (∇_u σ)(v, w) + (∇_v σ)(w, u) + (∇_w σ)(u, v)`. -/
theorem mextDeriv_smoothTwoForm_of_torsion_eq_zero (σ : TauCeti.SmoothTwoForm I M) {x : M}
    (ht : covT.torsion x = 0) (u v w : TangentSpace I x) :
    TauCeti.mextDeriv σ.val x ![u, v, w] =
      covT.hom (covT.hom (trivial ℝ)) σ.flat x u v w +
        covT.hom (covT.hom (trivial ℝ)) σ.flat x v w u +
        covT.hom (covT.hom (trivial ℝ)) σ.flat x w u v := by
  simp only [covT.mextDeriv_smoothTwoForm, ht, zero_apply, ← TauCeti.SmoothTwoForm.flat_apply,
    map_zero, add_zero]

end CovariantDerivative

end
