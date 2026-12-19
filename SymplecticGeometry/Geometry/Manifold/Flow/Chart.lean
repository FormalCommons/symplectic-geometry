/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.VectorField.Chart.IntegralCurve

/-!
# Integral curves and flows read in a chart

Let `v` be a vector field on a manifold with a boundaryless model `I`, let `e` be the extended
chart at a point `p`, and write `V = mpullback 𝓘(ℝ, E) I e.symm v` for the coordinate field of `v`
in `e`. Tau Ceti's `IsMIntegralCurveOn.isIntegralCurveOn_extChartAt_comp` and
`IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp` pass between the integral curves of
`v` in the chart and the solutions of `z' = V z`. This file adds:

* `IsMIntegralCurveOn.isIntegralCurveOn_centeredExtChartAt`: if `γ` is an integral curve of `v`
  on a set of times at which it lies in the chart source, then `t ↦ c (γ t)` solves the
  recentred equation `y' = V (e p + y)` there, for `c` the centred chart `y ↦ e y - e p`
  (`SymplecticGeometry.centeredExtChartAt`).

For a complete `C¹` field on a Hausdorff manifold, with flow `φ = TauCeti.globalFlow v`, these
give:

* `TauCeti.extChartAt_symm_add_eq_globalFlow`: if `y` solves `y' = V (e p + y)` on `[0, ∞)`
  with `e p + y t` in the chart target for `t ≥ 0`, then
  `e.symm (e p + y t) = φ_t (e.symm (e p + y 0))` for `t ≥ 0`, by
  `IsMIntegralCurveOn.globalFlow_sub_eq_Ici`;
* `TauCeti.isIntegralCurveOn_centeredExtChartAt_globalFlow`: on a set of times at which the
  orbit of `x` stays in the chart source, `t ↦ c (φ_t x)` solves `y' = V (e p + y)`.

When `v p = 0`, `V` vanishes at `e p` with derivative the linearization of `v` at `p`
(`VectorField.mpullback_extChartAt_symm_self`,
`MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm`), so these statements carry results
on the forward solutions near a rest point of a field on a normed space, such as local stable
graphs, over to the flow.

For a `C¹` field `v`, not necessarily complete, on a Hausdorff boundaryless manifold modelled on
a finite-dimensional space, with maximal flow `φ = TauCeti.flowOf v`, and an extended chart `e`
whose source contains `φᵤ x`:

* `TauCeti.isInvertible_mfderiv_extChartAt_comp_flowOf`: the differential `d(e ∘ φᵤ)ₓ` is
  invertible;
* `TauCeti.ringInverse_mfderiv_extChartAt_comp_flowOf_apply`: its inverse sends `de w` to
  `dφ₋ᵤ w`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapters 8 and 9 (vector fields and integral curves in coordinates).
-/

public section

open Set VectorField
open scoped Manifold

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {v : (x : M) → TangentSpace I x} {p : M} {J : Set ℝ}

/-- **Integral curves in a chart are solutions.** Let `e` be the extended chart at `p` and `c`
the centred chart `y ↦ e y - e p` at `p` (`SymplecticGeometry.centeredExtChartAt`). If `γ` is an
integral curve of `v` on a set `s` of times at which it lies in the source of `c`, then the
curve `t ↦ c (γ t)` is an integral curve on `s` of the coordinate field
`w ↦ mpullback 𝓘(ℝ, E) I e.symm v (e p + w)` of `v`, recentred at `p`. -/
theorem IsMIntegralCurveOn.isIntegralCurveOn_centeredExtChartAt {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hmem : ∀ t ∈ s, γ t ∈ (SymplecticGeometry.centeredExtChartAt I p).source) :
    IsIntegralCurveOn (fun t ↦ SymplecticGeometry.centeredExtChartAt I p (γ t))
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I p).symm v (extChartAt I p p + w)) s := by
  have hsrc : MapsTo γ s (extChartAt I p).source := fun t ht ↦
    (SymplecticGeometry.centeredExtChartAt_source_eq_extChartAt_source I p).subset (hmem t ht)
  intro t ht
  have h := (hγ.isIntegralCurveOn_extChartAt_comp hsrc t ht).sub_const (extChartAt I p p)
  have hc : (fun t ↦ SymplecticGeometry.centeredExtChartAt I p (γ t)) =
      fun t ↦ (extChartAt I p ∘ γ) t - extChartAt I p p :=
    funext fun _ ↦ SymplecticGeometry.centeredExtChartAt_apply I p _
  rw [hc]
  -- The two derivatives differ by `e p + (q - e p) = q`, inside a dependent type.
  exact h.congr_deriv (congrArg (fun w : E ↦ (mpullback 𝓘(ℝ, E) I (extChartAt I p).symm v w : E))
    (add_sub_cancel _ _).symm)

end General

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v)

/-- **Forward solutions in a chart are orbits.** Let `e` be the extended chart at `p`, and let
`y` be an integral curve on `[0, ∞)` of the coordinate field `w ↦ mpullback 𝓘(ℝ, E) I e.symm v
(e p + w)` of a complete `C¹` field `v`, recentred at `p`, with `e p + y t` in the chart target
for every `t ≥ 0`. Then for `t ≥ 0` the point `e.symm (e p + y t)` is the image of
`e.symm (e p + y 0)` under the flow of `v` at time `t`. -/
theorem extChartAt_symm_add_eq_globalFlow {p : M} {y : ℝ → E}
    (hy : IsIntegralCurveOn y
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I p).symm v (extChartAt I p p + w)) (Ici 0))
    (hmem : ∀ t, 0 ≤ t → extChartAt I p p + y t ∈ (extChartAt I p).target) {t : ℝ}
    (ht : 0 ≤ t) :
    (extChartAt I p).symm (extChartAt I p p + y t) =
      globalFlow v hv hcomplete t ((extChartAt I p).symm (extChartAt I p p + y 0)) := by
  have hγ := IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp
    (y := fun s ↦ extChartAt I p p + y s) (fun s hs ↦ (hy s hs).const_add _)
    (fun s hs ↦ hmem s hs)
  simpa using (hγ.globalFlow_sub_eq_Ici hv hcomplete ht).symm

/-- **Orbits in a chart are solutions.** Let `e` be the extended chart at `p` and `c` the
centred chart `y ↦ e y - e p` at `p` (`SymplecticGeometry.centeredExtChartAt`). On a set `s` of
times at which the orbit of `x` under the flow of a complete `C¹` field `v` lies in the source
of `c`, the curve `t ↦ c (φ_t x)` is an integral curve of the coordinate field
`w ↦ mpullback 𝓘(ℝ, E) I e.symm v (e p + w)` of `v`, recentred at `p`. -/
theorem isIntegralCurveOn_centeredExtChartAt_globalFlow {p x : M} {s : Set ℝ}
    (hmem : ∀ t ∈ s,
      globalFlow v hv hcomplete t x ∈ (SymplecticGeometry.centeredExtChartAt I p).source) :
    IsIntegralCurveOn
      (fun t ↦ SymplecticGeometry.centeredExtChartAt I p (globalFlow v hv hcomplete t x))
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I p).symm v (extChartAt I p p + w)) s :=
  ((isMIntegralCurve_globalFlow hv hcomplete x).isMIntegralCurveOn s)
    |>.isIntegralCurveOn_centeredExtChartAt hmem

end TauCeti

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}

/-- **The differential of a flow map read in a chart is invertible.** Let `v` be a `C¹` vector
field on a Hausdorff boundaryless manifold modelled on a finite-dimensional space, `(u, x)` a
point of the domain of its flow `φ = flowOf v`, and `e = extChartAt I z` an extended chart whose
source contains `φᵤ x`. Then `d(e ∘ φᵤ)ₓ` is invertible. -/
theorem isInvertible_mfderiv_extChartAt_comp_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {u : ℝ} {x z : M}
    (hu : (u, x) ∈ flowDomain v) (hy : flowOf v u x ∈ (extChartAt I z).source) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf v u) x).IsInvertible :=
  isInvertible_mfderiv_comp (isInvertible_mfderiv_extChartAt hy)
    ((isInvertible_mfderiv_iff_injective rfl).2 (bijective_mfderiv_flowOf hv hu).1)

/-- **The inverse of the differential of a flow map read in a chart.** In the setting of
`TauCeti.isInvertible_mfderiv_extChartAt_comp_flowOf`, the inverse of `d(e ∘ φᵤ)ₓ` sends the
chart reading `de w` of a tangent vector `w` at `φᵤ x` to `dφ₋ᵤ w`. -/
theorem ringInverse_mfderiv_extChartAt_comp_flowOf_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {u : ℝ} {x z : M}
    (hu : (u, x) ∈ flowDomain v) (hy : flowOf v u x ∈ (extChartAt I z).source)
    (w : TangentSpace I (flowOf v u x)) :
    Ring.inverse (M₀ := E →L[ℝ] E) (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf v u) x)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf v u x) w) =
      (mfderiv I I (flowOf v (-u)) (flowOf v u x) w : E) := by
  have he := mdifferentiableAt_extChartAt (I := I) (x := z)
    (by rwa [← extChartAt_source I] : flowOf v u x ∈ (chartAt H z).source)
  have hinv := isInvertible_mfderiv_extChartAt_comp_flowOf hv hu hy
  rw [mfderiv_comp x he (mdifferentiableAt_flowOf_apply hv hu)] at hinv ⊢
  rw [ContinuousLinearMap.ringInverse_eq_inverse]
  refine hinv.inverse_apply_eq.mpr ?_
  -- The composite is applied to a vector at `flowOf v (-u) (flowOf v u x)`, a point equal to
  -- `x` but not by definition, so `ContinuousLinearMap.comp_apply` cannot rewrite it; both
  -- tangent spaces are `E`, and the composite applies the two maps in turn by definition.
  exact congrArg (fun a : E ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf v u x) a : E))
    (mfderiv_flowOf_mfderiv_flowOf_neg_apply hv hu w).symm

end TauCeti

end
