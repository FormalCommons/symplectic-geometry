/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# Smoothness of the coefficient of the equation of parallel transport in a chart

Let `cov` be a covariant derivative on `TM`, `c : D → M` a smooth map from a real normed space
`D`, `A p` endomorphisms of `T_(c p) M` that form a smooth map into the bundle of endomorphisms
of `TM`, and `x : M`. Along a curve `r ↦ c (p + r v)`, the reading in the trivialization of `TM`
at `x` of a solution of `D V / dr + A V = 0` solves `y' = Q y`, where `-Q` is the reading of `A`
plus the Christoffel map of `cov` at `c p` applied to the derivative of the chart reading of `c`
in the direction `v` (`CovariantDerivative.hasDerivAt_sectionCoord_of_alongCurve_add_eq_zero`,
`AlongCurve/LinearEquation.lean`). This file shows that this coefficient is smooth in `p` on the
preimage under `c` of the base set of that trivialization, when `cov` is smooth there.

## Main results

* `CovariantDerivative.contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv`: the
  coefficient `-(Â p + Γ (c p) (·, D(φ ∘ c)(p) v))` is smooth on `c ⁻¹' e.baseSet`, where `e` is
  the trivialization of `TM` at `x`, `φ` the chart at `x`, `Â` the reading of `A` and `Γ` the
  Christoffel map of `cov`.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- **The coefficient of the equation of parallel transport is smooth in a chart.** Let `cov`
be a covariant derivative on `TM` that is smooth on the base set of the trivialization of `TM`
at `x`, let `c : D → M` be smooth, and let `A p : T_(c p) M →L[ℝ] T_(c p) M` form a smooth map
into the bundle of endomorphisms of `TM`. For every direction `v : D`, the map sending `p` to
minus the sum of the reading of `A p` in that trivialization and of the Christoffel map of `cov`
at `c p` with the derivative of the chart reading of `c` at `p` in the direction `v` put in its
second slot is smooth on the preimage of the base set under `c`. -/
theorem contDiffOn_neg_sectionCoord_add_christoffelMap_flip_fderiv {x : M}
    (hcov : ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {c : D → M} (hc : ContMDiff 𝓘(ℝ, D) I ∞ c)
    {A : ∀ p, TangentSpace I (c p) →L[ℝ] TangentSpace I (c p)}
    (hA : ContMDiff 𝓘(ℝ, D) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (c p) (A p)))
    (v : D) :
    ContDiffOn ℝ ∞ (fun p ↦ -(sectionCoord ℝ (F := E →L[ℝ] E)
        (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A x p +
      (christoffelMap (Module.finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
        (c p)).flip (fderiv ℝ (extChartAt I x ∘ c) p v)))
      (c ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet) := by
  set e := trivializationAt E (TangentSpace I) x
  set O := c ⁻¹' e.baseSet
  have hO : IsOpen O := e.open_baseSet.preimage hc.continuous
  -- The chart reading of `c` and its derivative in the direction `v`.
  have hu : ContDiffOn ℝ ∞ (extChartAt I x ∘ c) O := fun p hp ↦
    ((contMDiffAt_extChartAt' (by
      rw [← TangentBundle.trivializationAt_baseSet (I := I)]; exact hp)).comp p
        (hc p)).contDiffAt.contDiffWithinAt
  have hu' : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (extChartAt I x ∘ c) p v) O :=
    (hu.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
  -- The Christoffel term.
  have hΓ : ContDiffOn ℝ ∞ (fun p ↦ christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) (c p)) O := by
    have := hcov
    have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
      .of_le (n := ∞) (by simp)
    have h := contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))
    exact contMDiffOn_iff_contDiffOn.1 (h.comp hc.contMDiffOn fun p hp ↦ hp)
  -- The reading of `A`.
  have hÂ : ContDiffOn ℝ ∞ (sectionCoord ℝ (F := E →L[ℝ] E)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A x) O := fun p hp ↦
    (contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffWithinAt_sectionCoord_iff
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) c A (hc p).contMDiffWithinAt
        (by simp only [hom_trivializationAt_baseSet]; exact ⟨hp, hp⟩)).2
          (hA p).contMDiffWithinAt)).mono (subset_univ _)
  exact (hÂ.add (((ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff.comp_contDiffOn hΓ).clm_apply
    hu')).neg

end CovariantDerivative

end
