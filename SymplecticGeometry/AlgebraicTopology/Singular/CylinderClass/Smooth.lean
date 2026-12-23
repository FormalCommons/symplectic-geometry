/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.Cylinder

/-!
# Smooth representatives of classes of cylinders

Let `x y : C(AddCircle 1, M)` be two loops of a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional space whose periodic extensions `t ↦ x t`, `t ↦ y t` to `ℝ` are smooth. This
file shows that every class `c : SymplecticGeometry.CylinderClass x y` of cylinders from `x` to
`y` is the class of a cylinder `w` that is the restriction of a smooth cylinder in the sense of
Tau Ceti, `TauCeti.IsSmoothCylinder I (fun t ↦ x t) (fun t ↦ y t) u`, through
`w (s, t) = u (s, t)` for `s ∈ [0, 1]` and `t : ℝ`
(`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`). Tau Ceti's cylinders run from their
first loop at `s = 0` to their second at `s = 1`, as homotopies do, so `u` runs from `x` to `y`.

The result is the smoothing of homotopies relative to their ends,
`ContinuousMap.Homotopy.exists_isSmoothCylinder_homotopic`, passed to classes by
`SymplecticGeometry.CylinderClass.mk_eq_mk_of_homotopic`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CylinderClass

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {x y : C(AddCircle (1 : ℝ), M)}

/-- **Smooth representatives of classes of cylinders.** Take two loops `x`, `y` of a Hausdorff
boundaryless manifold modelled on a finite-dimensional space, whose periodic extensions
`t ↦ x t` and `t ↦ y t` to `ℝ` are smooth. Every class of cylinders from `x` to `y` is the class
of a cylinder `w` that is the restriction of a smooth cylinder `u` from `t ↦ x t` to `t ↦ y t`
(`TauCeti.IsSmoothCylinder`): `w (s, t) = u (s, t)` for `s ∈ [0, 1]` and `t : ℝ`. -/
theorem exists_isSmoothCylinder (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (c : CylinderClass x y) :
    ∃ (u : ℝ × ℝ → M) (w : ContinuousMap.Homotopy x y),
      IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u ∧
        (∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) ∧ mk w = c := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  obtain ⟨u, w', hu, hw', h⟩ := w.exists_isSmoothCylinder_homotopic hx hy
  exact ⟨u, w', hu, hw', mk_eq_mk_of_homotopic h⟩

end CylinderClass

end SymplecticGeometry

end
