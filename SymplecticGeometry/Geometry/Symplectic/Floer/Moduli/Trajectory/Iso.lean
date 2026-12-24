/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation

/-!
# Isomorphisms of the domains of Floer trajectories

An isomorphism of two trajectory domains `SymplecticGeometry.Floer.TrajectoryDomain` is an
isomorphism `e : D.toTreeCurve.Iso D'.toTreeCurve` of their trees of spheres with two marks. This
file shows that it respects the structure built on the domains: it sends cylinders to cylinders in
order, acts on each cylinder as a dilation `z ↦ a * z`, preserves the punctured domain, and shifts
the coordinates `(s, t)` on it by the translation and rotation of each cylinder.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderIndexEquiv`: the bijection of cylinder
  indices induced by an isomorphism of trajectory domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph`: the homeomorphism of punctured
  domains induced by an isomorphism of trajectory domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling`: the unit by which an isomorphism
  dilates a cylinder.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.length_eq_of_iso` and
  `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_cylinders`: isomorphic domains have the
  same number of cylinders, and an isomorphism `e : D.toTreeCurve.Iso D'.toTreeCurve` sends the
  `i`-th cylinder of `D` to the `i`-th cylinder of `D'`. It keeps the marks, so its map of the dual
  trees fixes the components of `x⁻` and `x⁺` and preserves betweenness and distances.
* `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_attachedCylinder` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_vertexEquiv`: an isomorphism carries the
  cylinder to which a component is attached to the cylinder to which its image is attached, with
  the same index.
* `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_infty`: on each
  cylinder, an isomorphism fixes `0` and `∞`, since it keeps the directions of `x⁻` and `x⁺`
  (`SymplecticGeometry.StableCurve.TreeCurve.Iso.pointToward_vertexEquiv`).
* `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_coe`: on the `i`-th
  cylinder, an isomorphism is the dilation `z ↦ a * z` by the unit
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling e i`, as every biholomorphism of the
  Riemann sphere fixing `0` and `∞` is (`Diffeomorph.exists_apply_coe_eq_mul`).
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_componentDiffeomorph_cylinders`: in the
  coordinates `(s, t)` of a cylinder, an isomorphism adds `Complex.cylinderCoord a`, where `a` is
  its unit of dilation: it translates `s` by `log ‖a‖ / (2π)` and rotates `t` by the class of
  `arg a / (2π)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.coe_cylinderScaling`: that unit is the image of the
  point `1` of the cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling_refl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling_symm` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling_trans`: the identity dilates each
  cylinder by `1`, the inverse by the inverse unit and a composite by the product of the units.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluedCurveHomeomorph_mk_cylinders_coe` and
  `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph_cylinderPoint`: the same dilation
  read on the glued curve, and at the point with coordinates `(s, t)` of a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph_spherePoint`: on a component
  that is not a cylinder, the homeomorphism of punctured domains is the isomorphism of that
  component onto its image.
* `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff`: an isomorphism
  carries the components that are not cylinders to the components that are not cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluedCurveHomeomorph_mem_punctured_iff`: the
  homeomorphism of glued curves induced by an isomorphism preserves the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_vertexEquiv` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv`: an
  isomorphism moves the point of attachment of a tree of spheres by the dilation of its cylinder,
  that is by a translation of `s` and a rotation of `t`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk`: on the
  punctured domain, an isomorphism moves the coordinates `(s, t)` of the points of a cylinder and
  of the trees attached to it by the translation and rotation of that cylinder.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D D' : TrajectoryDomain}

/-! ### Isomorphisms carry cylinders to cylinders -/

/-- **Isomorphic trajectory domains have the same number of cylinders.** -/
theorem length_eq_of_iso (e : D.toTreeCurve.Iso D'.toTreeCurve) : D.length = D'.length := by
  rw [length_def, length_def, ← TreeCurve.Iso.vertexEquiv_fst_point e 0,
    ← TreeCurve.Iso.vertexEquiv_fst_point e 1, NodalGluing.Iso.dist_vertexEquiv]

/-- **The bijection of cylinder indices** induced by an isomorphism of trajectory domains: the
index `i` of a cylinder of `D` goes to the same index `i` among the cylinders of `D'`, which has
as many (`length_eq_of_iso`). The isomorphism carries the `i`-th cylinder of `D` to the
`cylinderIndexEquiv e i`-th cylinder of `D'` (`vertexEquiv_cylinders`). -/
def cylinderIndexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve) :
    Fin (D.length + 1) ≃ Fin (D'.length + 1) :=
  finCongr (congrArg (· + 1) (length_eq_of_iso e))

theorem cylinderIndexEquiv_def (e : D.toTreeCurve.Iso D'.toTreeCurve) :
    cylinderIndexEquiv e = finCongr (congrArg (· + 1) (length_eq_of_iso e)) :=
  (rfl)

/-- The bijection of cylinder indices keeps the value of an index. -/
@[simp]
theorem val_cylinderIndexEquiv_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) : (cylinderIndexEquiv e i : ℕ) = i :=
  (rfl)

/-- The inverse bijection of cylinder indices keeps the value of an index. -/
@[simp]
theorem val_cylinderIndexEquiv_symm_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (j : Fin (D'.length + 1)) : ((cylinderIndexEquiv e).symm j : ℕ) = j :=
  (rfl)

/-- The bijection of cylinder indices does not depend on the isomorphism, only on the two
domains. -/
theorem cylinderIndexEquiv_congr (e e' : D.toTreeCurve.Iso D'.toTreeCurve) :
    cylinderIndexEquiv e = cylinderIndexEquiv e' :=
  (rfl)

variable (D) in
/-- The identity of a trajectory domain induces the identity of its cylinder indices. -/
@[simp]
theorem cylinderIndexEquiv_refl :
    cylinderIndexEquiv (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) = Equiv.refl _ :=
  (rfl)

/-- The inverse of an isomorphism of trajectory domains induces the inverse bijection of cylinder
indices. -/
@[simp]
theorem cylinderIndexEquiv_symm (e : D.toTreeCurve.Iso D'.toTreeCurve) :
    cylinderIndexEquiv e.symm = (cylinderIndexEquiv e).symm :=
  (rfl)

/-- A composite of isomorphisms of trajectory domains induces the composite bijection of cylinder
indices. -/
@[simp]
theorem cylinderIndexEquiv_trans {D'' : TrajectoryDomain} (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (e' : D'.toTreeCurve.Iso D''.toTreeCurve) :
    cylinderIndexEquiv (e.trans e') = (cylinderIndexEquiv e).trans (cylinderIndexEquiv e') :=
  (rfl)

/-- **An isomorphism of trajectory domains carries cylinders to cylinders, in order**: the `i`-th
cylinder of `D` to the `i`-th cylinder of `D'`. -/
@[simp]
theorem vertexEquiv_cylinders (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) :
    e.toIso.vertexEquiv (D.cylinders i) =
      D'.cylinders (cylinderIndexEquiv e i) := by
  refine (D'.cylinders_eq_of_isBetween ?_ ?_).symm
  · simpa only [← TreeCurve.Iso.vertexEquiv_fst_point e, NodalGluing.Iso.isBetween_vertexEquiv_iff]
      using D.isBetween_cylinders i
  · simp only [← TreeCurve.Iso.vertexEquiv_fst_point e, NodalGluing.Iso.dist_vertexEquiv,
      dist_cylinders, val_cylinderIndexEquiv_apply]

/-- An isomorphism of trajectory domains carries the cylinder to which a component is attached to
the cylinder to which its image is attached. -/
@[simp]
theorem vertexEquiv_attachedCylinder (e : D.toTreeCurve.Iso D'.toTreeCurve) (v : D.V) :
    e.toIso.vertexEquiv (D.attachedCylinder v) = D'.attachedCylinder (e.toIso.vertexEquiv v) := by
  have h := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_attachedCylinder v)
  have h₀ := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_fst_marking_attachedCylinder v 0)
  have h₁ := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_fst_marking_attachedCylinder v 1)
  simp only [TreeCurve.Iso.vertexEquiv_fst_point] at h h₀ h₁
  exact (D'.attachedCylinder_eq_of_isBetween h h₀ h₁).symm

/-- An isomorphism of trajectory domains preserves the index of the cylinder to which a component
is attached. -/
theorem attachedIndex_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve) (v : D.V) :
    D'.attachedIndex (e.toIso.vertexEquiv v) =
      cylinderIndexEquiv e (D.attachedIndex v) := by
  rw [attachedIndex_eq_iff, ← vertexEquiv_attachedCylinder, ← cylinders_attachedIndex,
    vertexEquiv_cylinders]

/-- An isomorphism of trajectory domains keeps the index of the cylinder to which the component of
a point is attached, as a natural number (`attachedIndex_vertexEquiv`). -/
theorem val_attachedIndex_fst_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (z : Σ _ : D.V, OnePoint ℂ) :
    (D'.attachedIndex (e z).1 : ℕ) = D.attachedIndex z.1 := by
  rw [← AuxiliaryIso.coe_toIso, Iso.fst_apply, attachedIndex_vertexEquiv,
    val_cylinderIndexEquiv_apply]

/-- An isomorphism of trajectory domains carries the components that are cylinders exactly to the
components that are cylinders. -/
theorem vertexEquiv_mem_range_cylinders_iff (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V} :
    e.toIso.vertexEquiv v ∈ range D'.cylinders ↔ v ∈ range D.cylinders := by
  rw [← attachedCylinder_eq_self_iff, ← attachedCylinder_eq_self_iff,
    ← vertexEquiv_attachedCylinder, e.toIso.vertexEquiv.apply_eq_iff_eq]

/-! ### On a cylinder, an isomorphism is a dilation -/

/-- On every cylinder, an isomorphism of trajectory domains fixes the point `0`, the direction of
`x⁻`. -/
@[simp]
theorem componentDiffeomorph_cylinders_zero (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.componentDiffeomorph (D.cylinders i) ((0 : ℂ) : OnePoint ℂ) =
      ((0 : ℂ) : OnePoint ℂ) := by
  have h := TreeCurve.Iso.pointToward_vertexEquiv e (D.cylinders i) 0
  rw [vertexEquiv_cylinders, pointToward_cylinders_zero, pointToward_cylinders_zero] at h
  exact h.symm

/-- On every cylinder, an isomorphism of trajectory domains fixes the point `∞`, the direction of
`x⁺`. -/
@[simp]
theorem componentDiffeomorph_cylinders_infty (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.componentDiffeomorph (D.cylinders i) ∞ = ∞ := by
  have h := TreeCurve.Iso.pointToward_vertexEquiv e (D.cylinders i) 1
  rw [vertexEquiv_cylinders, pointToward_cylinders_one, pointToward_cylinders_one] at h
  exact h.symm

/-- The unit by which an isomorphism of trajectory domains dilates the `i`-th cylinder: on that
cylinder the isomorphism is `z ↦ cylinderScaling e i * z` (`componentDiffeomorph_cylinders_coe`).
-/
def cylinderScaling (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) : ℂˣ :=
  ((e.toIso.componentDiffeomorph (D.cylinders i)).exists_apply_coe_eq_mul (by simp)
    (componentDiffeomorph_cylinders_zero e i) (componentDiffeomorph_cylinders_infty e i)).choose

/-- **On a cylinder, an isomorphism of trajectory domains is a dilation**: on the `i`-th cylinder
it is `z ↦ a * z` with `a = cylinderScaling e i`. -/
theorem componentDiffeomorph_cylinders_coe (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) (z : ℂ) :
    e.toIso.componentDiffeomorph (D.cylinders i) z =
      ((cylinderScaling e i * z : ℂ) : OnePoint ℂ) :=
  ((e.toIso.componentDiffeomorph (D.cylinders i)).exists_apply_coe_eq_mul (by simp)
    (componentDiffeomorph_cylinders_zero e i)
    (componentDiffeomorph_cylinders_infty e i)).choose_spec z

/-- The unit of dilation of the `i`-th cylinder is the image of the point `1` of that cylinder;
in particular it does not depend on a choice. -/
theorem coe_cylinderScaling (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) :
    (((cylinderScaling e i : ℂ) : ℂ) : OnePoint ℂ) =
      e.toIso.componentDiffeomorph (D.cylinders i) ((1 : ℂ) : OnePoint ℂ) := by
  rw [componentDiffeomorph_cylinders_coe, mul_one]

/-- **On a cylinder, an isomorphism of trajectory domains is a translation in `s`**, together with
a rotation in `t`: in the coordinates `(s, t)` of the `i`-th cylinder it adds the coordinates
`Complex.cylinderCoord a` of its unit of dilation `a = cylinderScaling e i`, that is
`log ‖a‖ / (2π)` to `s` and the class of `arg a / (2π)` to `t`. -/
theorem cylinderCoord_componentDiffeomorph_cylinders (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) {z : ℂ} (hz : z ≠ 0) :
    OnePoint.cylinderCoord (e.toIso.componentDiffeomorph (D.cylinders i) z) =
      OnePoint.cylinderCoord (z : OnePoint ℂ) +
        Complex.cylinderCoord (cylinderScaling e i : ℂ) := by
  rw [componentDiffeomorph_cylinders_coe, OnePoint.cylinderCoord_coe_mul (Units.ne_zero _) hz]

/-! ### Isomorphisms carry the punctured domain and its coordinates along -/

/-- **An isomorphism of trajectory domains carries points of attachment along.** For a component
`v` that is not a cylinder, the point of attachment of its image is the image of the point of
attachment of `v` under the dilation by which the isomorphism acts on the cylinder to which `v` is
attached (`componentDiffeomorph_cylinders_coe`). -/
theorem attachmentPoint_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V}
    (hv : v ∉ range D.cylinders) :
    D'.attachmentPoint (e.toIso.vertexEquiv v) =
      e.toIso.componentDiffeomorph (D.cylinders (D.attachedIndex v)) (D.attachmentPoint v) := by
  have h : D.cylinders (D.attachedIndex v) ≠ v := by
    rw [cylinders_attachedIndex]
    exact mt D.attachedCylinder_eq_self_iff.1 hv
  rw [attachmentPoint_def, attachmentPoint_def, ← vertexEquiv_attachedCylinder,
    ← cylinders_attachedIndex, TreeCurve.Iso.flagPointToward_vertexEquiv e h]

/-- **In coordinates, an isomorphism of trajectory domains moves points of attachment by a
translation and a rotation.** For a component `v` that is not a cylinder, the coordinates `(s, t)`
of the point of attachment of its image are those of the point of attachment of `v` plus the
coordinates `Complex.cylinderCoord a`, that is `log ‖a‖ / (2π)` added to `s` and the class of
`arg a / (2π)` added to `t`, where `a` is the unit by which the isomorphism dilates the cylinder
to which `v` is attached. -/
theorem cylinderCoord_attachmentPoint_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {v : D.V} (hv : v ∉ range D.cylinders) :
    OnePoint.cylinderCoord (D'.attachmentPoint (e.toIso.vertexEquiv v)) =
      OnePoint.cylinderCoord (D.attachmentPoint v) +
        Complex.cylinderCoord (cylinderScaling e (D.attachedIndex v) : ℂ) := by
  obtain ⟨z, hz, h⟩ := D.exists_attachmentPoint_eq_coe hv
  rw [attachmentPoint_vertexEquiv e hv, h, cylinderCoord_componentDiffeomorph_cylinders e _ hz]

/-- An isomorphism of trajectory domains carries the point `∞` of the `i`-th cylinder to the point
`∞` of the `i`-th cylinder. -/
theorem gluedCurveHomeomorph_mk_cylinders_infty (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨D.cylinders i, ∞⟩) =
      Quotient.mk _ ⟨D'.cylinders (cylinderIndexEquiv e i), ∞⟩ := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
    componentDiffeomorph_cylinders_infty, vertexEquiv_cylinders]

/-- **An isomorphism of trajectory domains dilates each cylinder**: it carries the point `z ∈ ℂ` of
the `i`-th cylinder to the point `cylinderScaling e i * z` of the `i`-th cylinder. -/
theorem gluedCurveHomeomorph_mk_cylinders_coe (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) (z : ℂ) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩) =
      Quotient.mk _ ⟨D'.cylinders (cylinderIndexEquiv e i),
        ((cylinderScaling e i * z : ℂ) : OnePoint ℂ)⟩ := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
    componentDiffeomorph_cylinders_coe, vertexEquiv_cylinders]

/-- An isomorphism of trajectory domains carries the point `0` of the `i`-th cylinder to the point
`0` of the `i`-th cylinder. -/
theorem gluedCurveHomeomorph_mk_cylinders_zero (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) =
      Quotient.mk _ ⟨D'.cylinders (cylinderIndexEquiv e i),
        ((0 : ℂ) : OnePoint ℂ)⟩ := by
  rw [gluedCurveHomeomorph_mk_cylinders_coe, mul_zero]

variable (D) in
/-- The identity of a trajectory domain dilates each cylinder by `1`. -/
@[simp]
theorem cylinderScaling_refl (i : Fin (D.length + 1)) :
    cylinderScaling (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) i = 1 := by
  have h := gluedCurveHomeomorph_mk_cylinders_coe
    (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) i 1
  rw [AuxiliaryIso.toIso_refl, NodalGluing.Iso.gluedCurveHomeomorph_refl, Homeomorph.refl_apply,
    id_eq, cylinderIndexEquiv_refl, Equiv.refl_apply, mul_one] at h
  exact Units.ext
    (OnePoint.coe_injective ((D.toTreeCurve.isClosedEmbedding_mk_sigmaMk _).injective h.symm))

/-- A composite of isomorphisms of trajectory domains dilates the `i`-th cylinder by the product
of the units of the two isomorphisms, the second one at the image of that cylinder. -/
@[simp]
theorem cylinderScaling_trans {D'' : TrajectoryDomain} (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (e' : D'.toTreeCurve.Iso D''.toTreeCurve) (i : Fin (D.length + 1)) :
    cylinderScaling (e.trans e') i =
      cylinderScaling e i *
        cylinderScaling e' (cylinderIndexEquiv e i) := by
  have h := gluedCurveHomeomorph_mk_cylinders_coe (e.trans e') i 1
  rw [AuxiliaryIso.toIso_trans, NodalGluing.Iso.gluedCurveHomeomorph_trans, Homeomorph.trans_apply,
    gluedCurveHomeomorph_mk_cylinders_coe, gluedCurveHomeomorph_mk_cylinders_coe, mul_one, mul_one,
    cylinderIndexEquiv_trans, Equiv.trans_apply, ← Units.val_mul, mul_comm] at h
  exact Units.ext
    (OnePoint.coe_injective ((D''.toTreeCurve.isClosedEmbedding_mk_sigmaMk _).injective h.symm))

/-- The inverse of an isomorphism of trajectory domains dilates the `j`-th cylinder of `D'` by the
inverse of the unit of the isomorphism on the cylinder of `D` that it comes from. -/
@[simp]
theorem cylinderScaling_symm (e : D.toTreeCurve.Iso D'.toTreeCurve) (j : Fin (D'.length + 1)) :
    cylinderScaling e.symm j =
      (cylinderScaling e ((cylinderIndexEquiv e).symm j))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := cylinderScaling_trans e.symm e j
  rw [AuxiliaryIso.symm_trans_self, cylinderScaling_refl] at h
  exact h.symm

/-- A step of `gluedCurveHomeomorph_mem_punctured_iff`: an isomorphism of trajectory domains
carries the points outside the punctured domain to points outside the punctured domain. -/
private theorem gluedCurveHomeomorph_notMem_punctured (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : GluedCurve D.data} (hx : x ∉ D.punctured) :
    e.toIso.gluedCurveHomeomorph x ∉ D'.punctured := by
  simp only [← SetLike.mem_coe, coe_punctured, mem_compl_iff, not_not, mem_union,
    mem_range] at hx ⊢
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨_, (gluedCurveHomeomorph_mk_cylinders_zero e i).symm⟩
  · exact .inr ⟨_, (gluedCurveHomeomorph_mk_cylinders_infty e i).symm⟩

/-- **An isomorphism of trajectory domains preserves the punctured domain**: the homeomorphism of
glued curves that it induces sends a point into the punctured domain of `D'` exactly when the
point lies in the punctured domain of `D`. -/
@[simp]
theorem gluedCurveHomeomorph_mem_punctured_iff (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : GluedCurve D.data} :
    e.toIso.gluedCurveHomeomorph x ∈ D'.punctured ↔ x ∈ D.punctured := by
  refine ⟨not_imp_not.1 (gluedCurveHomeomorph_notMem_punctured e), not_imp_not.1 fun h ↦ ?_⟩
  have h' := gluedCurveHomeomorph_notMem_punctured e.symm h
  rwa [AuxiliaryIso.toIso_symm, NodalGluing.Iso.gluedCurveHomeomorph_symm,
    Homeomorph.symm_apply_apply] at h'

/-- **The homeomorphism of punctured domains** induced by an isomorphism of trajectory domains: the
restriction of Tau Ceti's `NodalGluing.Iso.gluedCurveHomeomorph`
(`gluedCurveHomeomorph_mem_punctured_iff`). -/
def puncturedHomeomorph (e : D.toTreeCurve.Iso D'.toTreeCurve) : D.punctured ≃ₜ D'.punctured :=
  e.toIso.gluedCurveHomeomorph.subtype fun _ ↦ (gluedCurveHomeomorph_mem_punctured_iff e).symm

/-- The homeomorphism of punctured domains acts as the homeomorphism of glued curves. -/
@[simp]
theorem coe_puncturedHomeomorph_apply (e : D.toTreeCurve.Iso D'.toTreeCurve) (x : D.punctured) :
    (puncturedHomeomorph e x : GluedCurve D'.data) = e.toIso.gluedCurveHomeomorph x :=
  Homeomorph.subtype_apply_coe _ _ x

/-- The inverse of the homeomorphism of punctured domains acts as the inverse of the
homeomorphism of glued curves. -/
@[simp]
theorem coe_puncturedHomeomorph_symm_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (y : D'.punctured) :
    ((puncturedHomeomorph e).symm y : GluedCurve D.data) = e.toIso.gluedCurveHomeomorph.symm y :=
  Homeomorph.subtype_symm_apply_coe _ _ y

variable (D) in
/-- The homeomorphism of punctured domains induced by the identity is the identity. -/
@[simp]
theorem puncturedHomeomorph_refl :
    puncturedHomeomorph (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) =
      Homeomorph.refl D.punctured := by
  ext
  simp

/-- The homeomorphism of punctured domains induced by the inverse is the inverse. -/
@[simp]
theorem puncturedHomeomorph_symm (e : D.toTreeCurve.Iso D'.toTreeCurve) :
    puncturedHomeomorph e.symm = (puncturedHomeomorph e).symm := by
  ext
  simp

/-- The homeomorphism of punctured domains induced by a composite is the composite. -/
@[simp]
theorem puncturedHomeomorph_trans {D'' : TrajectoryDomain} (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (e' : D'.toTreeCurve.Iso D''.toTreeCurve) :
    puncturedHomeomorph (e.trans e') = (puncturedHomeomorph e).trans (puncturedHomeomorph e') := by
  ext
  simp

/-- **On a cylinder, the homeomorphism of punctured domains is a dilation.** It carries the point
with coordinates `z = (s, t)` of the `i`-th cylinder of `D` to the point
`cylinderScaling e i * e^{2π(s + i t)}` of the `i`-th cylinder of `D'`. -/
theorem puncturedHomeomorph_cylinderPoint (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) (z : ℝ × ℝ) :
    (puncturedHomeomorph e (D.cylinderPoint i z) : GluedCurve D'.data) =
      Quotient.mk _ ⟨D'.cylinders (cylinderIndexEquiv e i),
        ((cylinderScaling e i * Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)⟩ := by
  rw [coe_puncturedHomeomorph_apply, coe_cylinderPoint, gluedCurveHomeomorph_mk_cylinders_coe]

/-- **On a component that is not a cylinder, the homeomorphism of punctured domains is the
isomorphism of that component**: it carries the point `z` of the component `v` to the point
`e.toIso.componentDiffeomorph v z` of the component `e.toIso.vertexEquiv v`, which is not a
cylinder either (`vertexEquiv_mem_range_cylinders_iff`). -/
theorem puncturedHomeomorph_spherePoint (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    puncturedHomeomorph e (D.spherePoint hv z) =
      D'.spherePoint ((vertexEquiv_mem_range_cylinders_iff e).not.2 hv)
        (e.toIso.componentDiffeomorph v z) := by
  ext1
  rw [coe_puncturedHomeomorph_apply, coe_spherePoint, coe_spherePoint,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply]

/-- **An isomorphism of trajectory domains translates `s` and rotates `t`.** At a point
of the punctured domain lying on a component `v`, the coordinates `(s, t)` of its image are its
own coordinates plus the coordinates `Complex.cylinderCoord a`, that is `log ‖a‖ / (2π)` added to
`s` and the class of `arg a / (2π)` added to `t`, where `a` is the unit by which the isomorphism
dilates the cylinder to which `v` is attached: the `i`-th cylinder itself when `v` is the `i`-th
cylinder. -/
theorem cylinderCoord_gluedCurveHomeomorph_mk (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D'.cylinderCoord (e.toIso.gluedCurveHomeomorph (Quotient.mk _ x)) =
      D.cylinderCoord (Quotient.mk _ x) +
        Complex.cylinderCoord (cylinderScaling e (D.attachedIndex x.1) : ℂ) := by
  obtain ⟨v, z⟩ := x
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, cylinderCoord_mk, cylinderCoord_mk,
    ← NodalGluing.Iso.mk_componentDiffeomorph_apply]
  by_cases hv : v ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hv
    have hz := (D.mk_mem_punctured_iff.1 hx i)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦ hz.2 (h ▸ rfl)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.1 rfl
    rw [D'.sigmaCylinderCoord_of_mem_range ⟨_, (vertexEquiv_cylinders e i).symm⟩,
      sigmaCylinderCoord_cylinders, attachedIndex_cylinders,
      cylinderCoord_componentDiffeomorph_cylinders e i hz0]
  · rw [D'.sigmaCylinderCoord_of_notMem_range ((vertexEquiv_mem_range_cylinders_iff e).not.2 hv),
      D.sigmaCylinderCoord_of_notMem_range hv, cylinderCoord_attachmentPoint_vertexEquiv e hv]
end TrajectoryDomain

end SymplecticGeometry.Floer

end
