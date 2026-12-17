/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
import SymplecticGeometry.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Surface

/-!
# Integrals of the curvature of circle connections

Let `P` be a smooth principal `Circle`-bundle over a compact, boundaryless, Hausdorff manifold `B`
with an orientation `o` of dimension `2`, so that the curvature of a connection form on `P` is a
top form. The de Rham class of the curvature does not depend on the connection form
(`IsCircleConnectionForm.deRhamCohomology_mk_curvature_eq`), and the integral of a closed top form
depends only on its class, so neither does the integral of the curvature. Conversely, if `B`
is moreover preconnected, a smooth top form with the same integral as the curvature differs from
it by an exact form `d a` (Poincaré duality in the top degree), so it is the curvature of the
connection form `α + π^* a`.

## Main results

* `SymplecticGeometry.IsCircleConnectionForm.integralTopForm_curvature_eq`: all connection forms
  have curvatures with the same integral.
* `SymplecticGeometry.IsCircleConnectionForm.isCircleConnectionCurvature_of_integralTopForm_eq`:
  over a preconnected base, every top form with that integral is the curvature of a connection
  form.

The first is the case of the group `Circle` of Tau Ceti's
`TauCeti.PrincipalBundle.IsConnectionForm.integralTopForm_curvaturePairing_eq`, and the second
one direction of the same case of
`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_iff`, read through
`SymplecticGeometry.IsCircleConnectionForm.curvature_def`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (circle bundles, connection forms and their curvature).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §5 (top
  compactly supported cohomology) and §6 (the Euler class of a circle bundle).
-/

public section

open Bundle Manifold TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B] [T2Space B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {α β : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

/-- Over a compact, boundaryless, oriented base, the curvatures of any two connection forms on a
principal `Circle`-bundle have the same integral. -/
theorem IsCircleConnectionForm.integralTopForm_curvature_eq (hα : IsCircleConnectionForm α)
    (hβ : IsCircleConnectionForm β) (o : Manifold.Orientation IB B (Fin 2)) :
    integralTopForm o hβ.curvature.val = integralTopForm o hα.curvature.val := by
  simpa only [IsCircleConnectionForm.curvature_def] using
    PrincipalBundle.IsConnectionForm.integralTopForm_curvaturePairing_eq o
      (isConnectionForm_mapCoeff_iff.mpr hβ) (isConnectionForm_mapCoeff_iff.mpr hα)

/-- Over a compact, preconnected, boundaryless, oriented base, every smooth `2`-form whose
integral is that of the curvature of a connection form `α` is the curvature of a connection
form. -/
theorem IsCircleConnectionForm.isCircleConnectionCurvature_of_integralTopForm_eq
    [PreconnectedSpace B] (hα : IsCircleConnectionForm α) (o : Manifold.Orientation IB B (Fin 2))
    {σ : SmoothForm IB B ℝ 2}
    (hσ : integralTopForm o σ.val = integralTopForm o hα.curvature.val) :
    IsCircleConnectionCurvature P σ :=
  hα.isCircleConnectionCurvature_iff_sub_mem_exactForms.2
    ((sub_mem_exactForms_iff_integralTopForm_eq o).2 hσ)

end SymplecticGeometry

end
