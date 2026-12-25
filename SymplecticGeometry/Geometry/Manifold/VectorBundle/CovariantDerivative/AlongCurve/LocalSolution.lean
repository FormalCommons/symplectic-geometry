/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ChartCoefficient
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearEquation
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.ODE.Propagator
import TauCeti.Analysis.ODE.Regularity

/-!
# Local solutions of the linear equation of parallel transport along a curve

Let `γ : ℝ → M` be a smooth curve, `cov` a smooth covariant derivative on `TM`, and
`A s : T_(γ s) M →L[ℝ] T_(γ s) M` a smooth family of endomorphisms along `γ`, smooth as a map
into the bundle of endomorphisms of `TM`. This file proves that the linear equation

`cov.alongCurve γ V s + A s (V s) = 0`

for a field `V` along `γ`, with Tau Ceti's `CovariantDerivative.alongCurve`, has local smooth
solutions with any initial value
(`CovariantDerivative.exists_contMDiffOn_alongCurve_add_eq_zero`); around each parameter, one
open set serves for every initial parameter in it and every initial value
(`CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`). For
`A = 0` its solutions are the parallel fields along `γ`. Neither a metric nor a torsion
condition on `cov` is assumed.

The proof reads the equation in the trivialization of `TM` at `γ s₀`. On the open set of
parameters whose image lies in its base set, a field `V` with reading `y` solves the equation
exactly when `y' = P(s) y`, where `-P(s)` is the sum of the Christoffel map of `cov` at `γ s`
applied to the chart velocity of `γ` and of the reading of `A s`, by the chart reading
`CovariantDerivative.alongCurve_add_apply_eq_symmL` of `AlongCurve/LinearEquation.lean`. The
coefficient `P` is smooth there, by
`CovariantDerivative.contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv` of
`AlongCurve/ChartCoefficient.lean` for the direction `1 : ℝ`, and agrees near `s₀` with a
globally smooth coefficient
(Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional`), whose propagator
`TauCeti.propagator`, started at any parameter `t` of the open set where the two coefficients
agree, gives the solution with a prescribed value at `t` (`TauCeti.hasDerivAt_propagator_left`),
smooth by `TauCeti.contDiff_succ_of_hasDerivAt_clm_apply`. Tau Ceti's
`TauCeti.Manifold.IsNormalDomain.radialParallelCoefficients` solves the parallel equation of the
Levi-Civita connection along radial geodesics in the same way, in an orthonormal frame.

## Main results

* `CovariantDerivative.exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero`: every
  `s₀` has an open neighbourhood `U` on which the equation has a smooth solution with any value at
  any parameter of `U`.
* `CovariantDerivative.exists_contMDiffOn_alongCurve_add_eq_zero`: for every `s₀` and every
  `v : T_(γ s₀) M`, there is a field `V` along `γ` with `V s₀ = v` that solves the equation on
  an open set `U ∋ s₀` and is smooth there as a map into the tangent bundle.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **Local solutions of the equation of parallel transport, on one open set for all initial
data.** Let `cov` be a covariant derivative on `TM`, smooth on the base set of each
trivialization `trivializationAt E (TangentSpace I) x`, let `γ : ℝ → M` be a smooth curve, and
let `A s : T_(γ s) M →L[ℝ] T_(γ s) M` be endomorphisms along `γ` that form a smooth map into the
bundle of endomorphisms of `TM`. Then every `s₀ : ℝ` has an open neighbourhood `U` such that for
every `t ∈ U` and every `w : T_(γ t) M` there is a field `V` along `γ` with `V t = w`, smooth on
`U` as a map `s ↦ (γ s, V s)` into the tangent bundle, such that
`cov.alongCurve γ V s + A s (V s) = 0` for every `s ∈ U`. -/
theorem exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    (s₀ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ s₀ ∈ U ∧ ∀ t ∈ U, ∀ w : TangentSpace I (γ t),
      ∃ V : ∀ s, TangentSpace I (γ s), V t = w ∧
        ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) U ∧
        ∀ s ∈ U, cov.alongCurve γ V s + A s (V s) = 0 := by
  let x := γ s₀
  set e := trivializationAt E (TangentSpace I) x
  set O := γ ⁻¹' e.baseSet
  have hO : IsOpen O := e.open_baseSet.preimage hγ.continuous
  have hs₀ : s₀ ∈ O := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  -- The coefficient of the equation read in the trivialization at `γ s₀`, smooth on `O`.
  set P : ℝ → E →L[ℝ] E := fun s ↦ -(sectionCoord ℝ (F := E →L[ℝ] E)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) γ A x s +
    (christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
      (γ s)).flip (fderiv ℝ (extChartAt I x ∘ γ) s 1))
  have hP : ContDiffOn ℝ ∞ P O :=
    contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv cov (hcov x) hγ hA 1
  -- A globally smooth coefficient that agrees with `P` near `s₀`. The open set is the interior
  -- of the set where they agree, inside `O`; it does not depend on the initial data.
  obtain ⟨g, hg, -, hgP⟩ :=
    hP.exists_contDiff_eventuallyEq_of_finiteDimensional (hO.mem_nhds hs₀)
  refine ⟨interior {s | g s = P s} ∩ O, isOpen_interior.inter hO,
    ⟨mem_interior_iff_mem_nhds.2 hgP, hs₀⟩, fun t ht w ↦ ?_⟩
  -- The solution given by the propagator of `g` from `t`.
  set y : ℝ → E := fun s ↦ TauCeti.propagator g s t (e.continuousLinearMapAt ℝ (γ t) w)
  have hy (s : ℝ) : HasDerivAt y (g s (y s)) s := by
    simpa [y] using (TauCeti.hasDerivAt_propagator_left hg.continuous t s).clm_apply
      (hasDerivAt_const s (e.continuousLinearMapAt ℝ (γ t) w))
  have hyt : y t = e.continuousLinearMapAt ℝ (γ t) w := by simp [y, TauCeti.propagator_self]
  have hyd : ContDiff ℝ ∞ y :=
    (TauCeti.contDiff_succ_of_hasDerivAt_clm_apply (n := ⊤) hg hy).of_le le_self_add
  -- The field with reading `y` in the trivialization at `γ s₀`.
  set V : ∀ s, TangentSpace I (γ s) := fun s ↦ e.symmL ℝ (γ s) (y s)
  have hcoord (s : ℝ) (hs : s ∈ O) : sectionCoord ℝ (F := E) γ V x s = y s := by
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_symmL hs _
  have hcoordEv (s : ℝ) (hs : s ∈ O) : sectionCoord ℝ (F := E) γ V x =ᶠ[𝓝 s] y :=
    eventually_of_mem (hO.mem_nhds hs) hcoord
  have hsmooth (s : ℝ) (hs : s ∈ O) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) s :=
    contMDiffWithinAt_univ.1 ((contDiffWithinAt_sectionCoord_iff γ V (hγ s).contMDiffWithinAt
      hs).1 (hyd.contDiffAt.congr_of_eventuallyEq (hcoordEv s hs)).contDiffWithinAt)
  refine ⟨V, ?_, fun s hs ↦ (hsmooth s hs.2).contMDiffWithinAt, fun s hs ↦ ?_⟩
  · simpa [V, hyt] using e.symmL_continuousLinearMapAt (R := ℝ) ht.2 w
  have hgPs : g s = P s := interior_subset hs.1
  rw [alongCurve_add_apply_eq_symmL cov V A hs.2 ((hγ s).mdifferentiableAt (by simp))
    ((hsmooth s hs.2).mdifferentiableAt (by simp)), (hcoordEv s hs.2).deriv_eq, (hy s).deriv,
    hcoord s hs.2, hgPs]
  simp [P, add_comm]

/-- **Local solutions of the equation of parallel transport with a term of order zero.** Let
`cov` be a covariant derivative on `TM`, smooth on the base set of each trivialization
`trivializationAt E (TangentSpace I) x`, let `γ : ℝ → M` be a smooth curve, and let
`A s : T_(γ s) M →L[ℝ] T_(γ s) M` be endomorphisms along `γ` that form a smooth map into the
bundle of endomorphisms of `TM`. Then for every `s₀ : ℝ` and `v : T_(γ s₀) M` there are an open
set `U ∋ s₀` and a field `V` along `γ` with `V s₀ = v`, smooth on `U` as a map
`s ↦ (γ s, V s)` into the tangent bundle, such that `cov.alongCurve γ V s + A s (V s) = 0` for
every `s ∈ U`. -/
theorem exists_contMDiffOn_alongCurve_add_eq_zero
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))
    (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    ∃ U : Set ℝ, IsOpen U ∧ s₀ ∈ U ∧ ∃ V : ∀ s, TangentSpace I (γ s), V s₀ = v ∧
      ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (V s)) U ∧
      ∀ s ∈ U, cov.alongCurve γ V s + A s (V s) = 0 := by
  obtain ⟨U, hU, hs₀, h⟩ :=
    exists_isOpen_forall_exists_contMDiffOn_alongCurve_add_eq_zero cov hcov hγ hA s₀
  exact ⟨U, hU, hs₀, h s₀ hs₀ v⟩

end CovariantDerivative

end
