/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.SectionAlongMap.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart

/-!
# The linear equation `D V / dt + A V` along a curve, read in a trivialization

Let `cov` be a covariant derivative on `TM`, `γ` a curve in `M`, `V` a field along `γ` and
`A t` an endomorphism of `T_(γ t) M` for each parameter `t`, where `D / dt` is Tau Ceti's
`CovariantDerivative.alongCurve`. This file reads `D V / dt + A V` in the trivialization of `TM`
at a point `x` whose base set contains `γ t`: in that trivialization it is the derivative of the
reading of `V`, plus the Christoffel map of `cov` applied to that reading and to the chart
velocity of `γ`, plus the reading of `A t` applied to the reading of `V t`. This uses Tau Ceti's
chart independence of the along-curve derivative,
`CovariantDerivative.symmL_alongCurveInChartWithin`, and
`TauCeti.Manifold.sectionCoord_clm_apply` for the reading of `A t (V t)`.

Both the existence of local solutions of `D V / dt + A V = 0`
(`AlongCurve/LocalSolution.lean`) and their uniqueness (`AlongCurve/Uniqueness.lean`) rest on
this reading, which is why it has a file of its own.

## Main results

* `CovariantDerivative.alongCurve_add_apply_eq_symmL`: at a parameter where the curve and the
  field are differentiable, `cov.alongCurve γ V s + A s (V s)` read in the trivialization of `TM`
  at any point `x` whose base set contains `γ s`.
* `CovariantDerivative.hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero`: the linear ODE that
  the reading of a solution of `D V / dt + A V = 0` satisfies, with the reading of `A t` written
  by `TauCeti.Manifold.sectionCoord_clm_eq_inCoordinates`.
* `CovariantDerivative.alongCurve_add_add_eq_zero`: the sum of two solutions of
  `D V / dt + A V = 0` at a parameter is a solution there.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Filter Set TauCeti.Manifold
open scoped Manifold Topology

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

section Apply

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **The equation `D V + A V` read in a fixed chart.** Let `V` be a field along a curve `γ`
and `A r` endomorphisms of `T_(γ r) M`. At a parameter `s` where `γ` and `r ↦ (γ r, V r)` are
differentiable, and `γ s` lies in the base set of the trivialization of `TM` at `x`,
`cov.alongCurve γ V s + A s (V s)` is the vector at `γ s` with coordinates `v' + Γ(v, u') + a v`
in that trivialization, where `u` and `v` are the readings of `γ` and `V` at `x`, `Γ` is the
Christoffel map of `cov` there, and `a` is the reading of `A`. -/
theorem alongCurve_add_apply_eq_symmL {γ : 𝕜 → M} (V : ∀ r, TangentSpace I (γ r))
    (A : ∀ r, TangentSpace I (γ r) →L[𝕜] TangentSpace I (γ r)) {x : M} {s : 𝕜}
    (hx : γ s ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ s)
    (hV : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    cov.alongCurve γ V s + A s (V s) =
      (trivializationAt E (TangentSpace I) x).symmL 𝕜 (γ s)
        (deriv (sectionCoord 𝕜 (F := E) γ V x) s +
          christoffelMap (Module.finBasis 𝕜 E)
            (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
            (γ s) (sectionCoord 𝕜 (F := E) γ V x s) (deriv (extChartAt I x ∘ γ) s) +
          sectionCoord 𝕜 (F := E →L[𝕜] E)
            (V := fun x : M ↦ TangentSpace I x →L[𝕜] TangentSpace I x) γ A x s
            (sectionCoord 𝕜 (F := E) γ V x s)) := by
  have hVs : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ s)) univ s :=
    differentiableWithinAt_sectionCoord γ V hV.mdifferentiableWithinAt
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
  rw [← alongCurveWithin_univ, ← symmL_alongCurveInChartWithin cov γ V hx
    hγ.mdifferentiableWithinAt hVs, alongCurveInChartWithin_apply, derivWithin_univ,
    derivWithin_univ, sectionCoord_clm_apply γ A V hx hx, map_add _ (_ + _)]
  congr 1
  exact (symmL_sectionCoord γ (fun r ↦ A r (V r)) x s hx).symm

end Apply

section HasDerivAt

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The equation `D V / dt + A V = 0` in a chart.** Let `V` be a field along `γ` whose lift to
the tangent bundle is differentiable at `t`, and suppose that `D V / dt + A t (V t) = 0` at `t`.
Then in the trivialization of `TM` at any `x` whose base set contains `γ t`, the reading `v` of
`V` has derivative `-(Â(t) + Γ(γ t)(·, c'(t))) (v t)` at `t`, where `Â(t)` is `A t` read in the
trivialization, `Γ` is the Christoffel map of `cov` there, and `c` is the reading of `γ` in the
chart at `x`. -/
theorem hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero {γ : 𝕜 → M}
    {V : ∀ t, TangentSpace I (γ t)} {A : ∀ t, TangentSpace I (γ t) →L[𝕜] TangentSpace I (γ t)}
    {x : M} {t : 𝕜} (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hV : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (h : cov.alongCurve γ V t + A t (V t) = 0) :
    HasDerivAt (sectionCoord 𝕜 (F := E) γ V x)
      (-(ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x (γ t) x
            (γ t) (A t) +
          (christoffelMap (Module.finBasis 𝕜 E)
            (cov.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)).flip
            (deriv (extChartAt I x ∘ γ) t))
        (sectionCoord 𝕜 (F := E) γ V x t)) t := by
  set e := trivializationAt E (TangentSpace I) x
  have hγ : MDifferentiableAt 𝓘(𝕜) I γ t := (mdifferentiableAt_proj (TangentSpace I)).comp t hV
  -- Read the equation in the trivialization at `x`.
  have hcoord := congrArg (e.continuousLinearMapAt 𝕜 (γ t))
    (alongCurve_add_apply_eq_symmL cov V A hx hγ hV)
  rw [h, map_zero, e.continuousLinearMapAt_symmL hx,
    sectionCoord_clm_eq_inCoordinates γ A hx hx] at hcoord
  convert (differentiableAt_sectionCoord γ V hV hx).hasDerivAt using 1
  simp only [add_apply, ContinuousLinearMap.flip_apply]
  rw [neg_eq_iff_add_eq_zero, hcoord]
  abel

/-- The sum of two solutions of `cov.alongCurve γ V + A V = 0` at `s`, both differentiable at `s`
into the tangent bundle, is a solution at `s`. -/
theorem alongCurve_add_add_eq_zero {γ : 𝕜 → M}
    {A : ∀ s, TangentSpace I (γ s) →L[𝕜] TangentSpace I (γ s)} {V W : ∀ s, TangentSpace I (γ s)}
    {s : 𝕜} (hV : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    (hW : MDifferentiableAt 𝓘(𝕜) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s)
    (hV₀ : cov.alongCurve γ V s + A s (V s) = 0) (hW₀ : cov.alongCurve γ W s + A s (W s) = 0) :
    cov.alongCurve γ (fun r ↦ V r + W r) s + A s (V s + W s) = 0 := by
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
  rw [alongCurve_add cov γ V W (differentiableAt_sectionCoord γ V hV hx)
    (differentiableAt_sectionCoord γ W hW hx), map_add]
  linear_combination (norm := module) hV₀ + hW₀

end HasDerivAt

end CovariantDerivative

end
