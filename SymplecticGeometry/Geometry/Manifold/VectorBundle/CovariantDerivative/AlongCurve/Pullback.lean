/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic

/-!
# The pullback connection along a curve

For a continuous curve `γ : 𝕜 → M` and a covariant derivative `cov` on `TM`, Tau Ceti's
`CovariantDerivative.pullback` gives a covariant derivative `cov.pullback γ` on the pullback
bundle `γ *ᵖ TM` over `𝕜`. Its value in the direction `1` is the covariant derivative along the
curve, Tau Ceti's `CovariantDerivative.alongCurve`: `cov.pullback γ W s 1 = D W / ds` for a field
`W` differentiable into `TM` (`CovariantDerivative.pullback_apply_one`). This is Tau Ceti's
`CovariantDerivative.alongMap_curveVelocity` for the identity curve of `𝕜`, whose velocity is `1`.

So the connections that `cov.pullback γ` induces, such as Tau Ceti's `CovariantDerivative.hom` on
the endomorphisms of `γ *ᵖ TM`, differentiate fields along the curve, whether or not they come
from fields on `M`.

## Main results

* `CovariantDerivative.pullback_apply_one`: `cov.pullback γ W s 1 = cov.alongCurve γ W s`.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **The pullback connection along a curve is the covariant derivative along it.** For a field
`W` along a continuous curve `γ`, differentiable at `s` into `TM`, the pullback covariant
derivative of `W` at `s` in the direction `1` is the covariant derivative of `W` along `γ`. -/
theorem pullback_apply_one (γ : C(𝕜, M)) {W : ∀ s, TangentSpace I (γ s)} {s : 𝕜}
    (hW : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s) :
    cov.pullback (J := 𝓘(𝕜)) γ W s (1 : 𝕜) = cov.alongCurve γ W s := by
  have h := alongMap_curveVelocity (f := γ) (J := 𝓘(𝕜)) (γ := id) (tangentCov := cov)
    (tangentV := W) (t := s) mdifferentiableAt_id hW
  rw [curveVelocity_eq_deriv, deriv_id] at h
  -- `pullback_apply` is stated for sections of `γ *ᵖ TM`, and `W` is one only up to unfolding
  -- `Bundle.Pullback`, so it is chained with `.trans` rather than rewritten.
  exact (DFunLike.congr_fun (pullback_apply (J := 𝓘(𝕜)) cov γ W s) (1 : 𝕜)).trans h

end CovariantDerivative

end
