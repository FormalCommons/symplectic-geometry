/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Reparam
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder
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

Two such representatives that meet, `u` from `x` to `y` and `v` from `y` to `z`, glue along their
common edge into Tau Ceti's `TauCeti.rectangleTrans u v`, which on `[0, 1] × ℝ` is a cylinder
whose class is the concatenation of their classes
(`SymplecticGeometry.CylinderClass.exists_mk_eq_trans_of_rectangleTrans`).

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] in
/-- **Gluing two representatives.** Let `w` be a cylinder from `x` to `y` that is a map
`u : ℝ × ℝ → M` on `[0, 1] × ℝ`, and `w'` a cylinder from `y` to `z` that is, there, a smooth
cylinder `v` from `t ↦ y t` to `t ↦ z t`. Then `u (1, t) = v (0, t)` for every `t`, and
`TauCeti.rectangleTrans u v`, which glues them along that edge, is on `[0, 1] × ℝ` a cylinder
`W` from `x` to `z` whose class is `(mk w).trans (mk w')`. -/
theorem exists_mk_eq_trans_of_rectangleTrans {z : C(AddCircle (1 : ℝ), M)} {u v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ y t) (fun t : ℝ ↦ z t) v)
    {w : ContinuousMap.Homotopy x y} {w' : ContinuousMap.Homotopy y z}
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), w' (s, t) = v (s, t)) :
    (∀ t : ℝ, u (1, t) = v (0, t)) ∧ ∃ W : ContinuousMap.Homotopy x z,
      (∀ (s : unitInterval) (t : ℝ), W (s, t) = rectangleTrans u v (s, t)) ∧
        mk W = (mk w).trans (mk w') := by
  have h₀ (t : ℝ) : u (1, t) = v (0, t) := by
    rw [hv.apply_zero]
    simpa using (hw 1 t).symm
  refine ⟨h₀, (w.trans w').reparamTime (Path.transReparam id id)
    Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
    (Path.transReparam_one le_rfl), fun s t ↦
      ContinuousMap.Homotopy.reparamTime_trans_apply_eq_rectangleTrans _ _ h₀ (hw · t) (hw' · t) s,
    ?_⟩
  rw [← mk_trans, mk_eq_mk_iff, ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left,
    ContinuousMap.Homotopy.cylinderHomologyClass_self]

end CylinderClass

end SymplecticGeometry

end
