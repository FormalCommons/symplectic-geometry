/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.SingularHomologyPeriod
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.Basic
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Rectangle
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Topology.Homotopy.Homotopic.Homotopy
import TauCeti.Topology.PathSpace.CollaredTrans
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder

/-!
# Periods of closed two-forms on classes of cylinders

For two cylinders `w w' : ContinuousMap.Homotopy x y` between loops `x y : C(AddCircle 1, M)` of
a manifold, `ContinuousMap.Homotopy.cylinderHomologyClass w w'` is the class in `H₂(M; ℤ)` of the
difference of their triangulated squares (`SymplecticGeometry/AlgebraicTopology/Singular/
CylinderClass/Basic.lean`). When the two cylinders are the restrictions to the unit square of
smooth maps `u u' : ℝ × ℝ → M`, the period `TauCeti.closedFormHomologyPeriod σ` of a closed
two-form `σ` on that class is the difference `∫_{[0,1]²} u^* σ - ∫_{[0,1]²} u'^* σ` of Tau Ceti's
rectangle integrals (`ContinuousMap.Homotopy.closedFormHomologyPeriod_cylinderHomologyClass`).
The sign is that of the orientation of classes of cylinders, with the homotopy parameter first.

The same holds for classes of cylinders: for classes `β β' : SymplecticGeometry.CylinderClass x y`
represented by restrictions of smooth cylinders `u u'` from `x` (`TauCeti.IsSmoothCylinder`), in
the form that `SymplecticGeometry.CylinderClass.exists_isSmoothCylinder` gives them, the period of
`σ` on the torus class `β -ᵥ β'` is the difference of the rectangle integrals of `u` and `u'`
(`SymplecticGeometry.CylinderClass.closedFormSingularHomologyPeriod_vsub`), for the period
`TauCeti.closedFormSingularHomologyPeriod σ` on the group of the singular homology functor, where
the torus classes lie. In particular two smooth representatives of one class have the same
rectangle integral
(`SymplecticGeometry.CylinderClass.rectangleIntegral_eq_of_mk_eq`).

This makes the **area** `SymplecticGeometry.CylinderClass.area σ β` of a class of cylinders
between smooth loops well defined: the rectangle integral of any smooth representative
(`SymplecticGeometry.CylinderClass.area_eq`). It is `0` on the constant class (`area_refl`),
changes sign under reversal (`area_symm`), adds up under gluing (`area_trans`), and a torus class
`h` adds the period of `σ` on `h` (`area_vadd`). It does not change under transport along
equalities of the loops (`area_cast`), and the area of a concatenation along a chain of smooth
loops is the sum of the areas (`area_chain`). It is `0` on the class `ofEq h` of an equality of
loops (`area_ofEq`), and on the cylinder of the constant loops along a path
(`area_mk_toHomotopyConst`), computed on a smooth path homotopic to it
(`Path.exists_homotopic_contMDiff_extend`), whose cylinder depends on one coordinate only: for a
smooth curve `ℓ`, the map `(s, t) ↦ ℓ s` is a smooth cylinder between constant loops
(`TauCeti.isSmoothCylinder_comp_fst`).
Gluing goes through Tau Ceti's `TauCeti.rectangleTrans` and
`TauCeti.rectangleIntegral_rectangleTrans`, reversal through
`TauCeti.rectangleIntegral_comp_prodMap_one_sub`. The area is a total function: it is `0` when
one of the two loops is not smooth, so that it needs no proof of smoothness as an argument.

The proof goes through the torus. Tau Ceti's concatenation `TauCeti.rectangleTrans` of `u` run
backwards and `u'` is smooth, and its rectangle integral is the difference of the two
(`TauCeti.rectangleIntegral_rectangleTrans_comp_prodMap_one_sub`). On the unit square it is the
cylinder `w.symm.trans w'` from `y` to itself reparametrized in the homotopy parameter by
`Path.transReparam id id`
(`ContinuousMap.Homotopy.reparamTime_symm_trans_apply_eq_rectangleTrans`). That cylinder closes
up to a torus, whose pushed forward class is the period of `σ` on the rectangle integral
(`TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`) and, by
`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap`, the class of that
cylinder against the constant one. A reparametrization does not change the class
(`ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left`), and the class of
`w.symm.trans w'` against the constant cylinder is that of `w'` against `w`
(`ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`). The glued square and that class
come together from
`ContinuousMap.Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq`.

The proof adapts those of Tau Ceti's
`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_vsub_homotopyClass_toMul` and
`TauCeti.Floer.IsSmoothBasedCap.sphereIntegral_homotopyClass_vsub_homotopyClass`, which take the
same steps for two smooth caps of a loop and the class in `π₂` by which they differ: glue the
first map run backwards to the second with `TauCeti.rectangleTrans`, recognize the result as
their concatenation reparametrized by `Path.transReparam id id`, remove the reparametrization,
and integrate over the glued map. Here the steps are taken for cylinders and classes in
`H₂(M; ℤ)`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The cylinder of constant loops along a smooth curve.** For a smooth curve `ℓ : ℝ → M`, the
map `(s, t) ↦ ℓ s` is a smooth cylinder from a loop `γ₀` that is constant at `ℓ 0` to a loop `γ₁`
that is constant at `ℓ 1` on `[0, 1]`. -/
theorem isSmoothCylinder_comp_fst {ℓ : ℝ → M} (hℓ : ContMDiff 𝓘(ℝ) I ∞ ℓ) {γ₀ γ₁ : ℝ → M}
    (h₀ : ∀ t, ℓ 0 = γ₀ t) (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ℓ 1 = γ₁ t) :
    IsSmoothCylinder I γ₀ γ₁ (ℓ ∘ Prod.fst) :=
  IsSmoothCylinder.mk (hℓ.comp contDiff_fst.contMDiff) h₀ h₁ fun _ _ ↦ rfl

end TauCeti

namespace ContinuousMap.Homotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {x y : C(AddCircle (1 : ℝ), M)}

/-- **The period of a closed two-form on the class of two smooth cylinders.** Let `w w'` be
cylinders from the loop `x` to the loop `y` that are, on the unit square, the smooth maps
`u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`,
and with `u (0, t) = u' (0, t)` for every `t`, as for two of Tau Ceti's
`TauCeti.IsSmoothCylinder` starting along `x`.
Then the period of a closed two-form `σ` on the class `w.cylinderHomologyClass w'` is
`∫_{[0,1]²} u^* σ - ∫_{[0,1]²} u'^* σ`: the class of `w` against `w'` counts the rectangle
integral of `u` with sign `+` and that of `u'` with sign `-`. -/
theorem closedFormHomologyPeriod_cylinderHomologyClass (σ : closedForms I M 2)
    (w w' : Homotopy x y) {u u' : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u') (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t)) :
    closedFormHomologyPeriod σ (w.cylinderHomologyClass w') =
      rectangleIntegral σ.val.val u (0, 0) (1, 1) -
        rectangleIntegral σ.val.val u' (0, 0) (1, 1) := by
  -- The torus glued from `u` run backwards and `u'`, smooth, with the difference of the two
  -- rectangle integrals.
  set ū := u ∘ Prod.map (fun s ↦ 1 - s) id
  have hglue (t : ℝ) : ū (1, t) = u' (0, t) := by simp [ū, h₀]
  have hū : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ū :=
    hu.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff
  have hφ : IsSmoothForm I 0 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
  have hg := contMDiff_rectangleTrans hū hu' hglue
  have hint := rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hφ (hu.of_le (by simp))
    (hu'.of_le (by simp)) h₀ 0 1
  -- On the unit square it is a cylinder `v` from `y` to itself whose class against the constant
  -- cylinder is the class of `w'` against `w`.
  obtain ⟨v, hv, h₂⟩ :=
    exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq w w' h₀ hw hw'
  let F := v.toContinuousMap.liftAddCircle 1 (by simp)
  have hFg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, t) = rectangleTrans ū u' (s, t) := by
    intro s hs t ht
    have hs' : (s : AddCircle (1 : ℝ)) = AddCircle.ofUnitInterval 1 ⟨s, hs⟩ := by
      simp [AddCircle.ofUnitInterval_apply]
    rw [hs', ContinuousMap.liftAddCircle_apply_ofUnitInterval,
      ContinuousMap.Homotopy.coe_toContinuousMap]
    exact hv ⟨s, hs⟩ t ht
  have h₁ := rectangleIntegral_eq_closedFormHomologyPeriod σ hg F hFg
  -- The class of the torus is the class of `v` against the constant cylinder.
  have h₃ : w.cylinderHomologyClass w' =
      -ContinuousMap.singularHomologyMap ℤ 2 F (addCircleProdFundamentalClass 1 1) := by
    rw [cylinderHomologyClass_swap, ← h₂, cylinderHomologyClass_refl_eq_singularHomologyMap v F
      fun s t ↦ ContinuousMap.liftAddCircle_apply_ofUnitInterval _ _ s t,
      ContinuousMap.singularHomologyFunctor_map_hom_apply, ← map_neg,
      eqToHom_singularHomologyFunctor_obj_obj_symm_apply]
  rw [h₃, map_neg, ← h₁, hint, neg_sub]

end ContinuousMap.Homotopy

namespace SymplecticGeometry.CylinderClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {x y : C(AddCircle (1 : ℝ), M)} {β β' : CylinderClass x y} {u u' : ℝ × ℝ → M}
  {w w' : ContinuousMap.Homotopy x y}

/-- **The period of a closed two-form on the difference of two classes of cylinders.** Let
`β β'` be classes of cylinders from `x` to `y`, of cylinders `w w'` that are the restrictions of
smooth cylinders `u u'` from `t ↦ x t` to `t ↦ y t` (`TauCeti.IsSmoothCylinder`):
`w (s, t) = u (s, t)` and `w' (s, t) = u' (s, t)` for `s ∈ [0, 1]` and `t : ℝ`. Then the period
of a closed two-form `σ` on the torus class `β -ᵥ β'` is
`∫_{[0,1]²} u^* σ - ∫_{[0,1]²} u'^* σ`, for the period `TauCeti.closedFormSingularHomologyPeriod σ`
on the group of the singular homology functor. -/
theorem closedFormSingularHomologyPeriod_vsub (σ : closedForms I M 2)
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u)
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) (hwβ : mk w = β)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u')
    (hw' : ∀ (s : unitInterval) (t : ℝ), w' (s, t) = u' (s, t)) (hwβ' : mk w' = β') :
    closedFormSingularHomologyPeriod σ (β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) =
      rectangleIntegral σ.val.val u (0, 0) (1, 1) -
        rectangleIntegral σ.val.val u' (0, 0) (1, 1) := by
  subst hwβ hwβ'
  rw [coe_mk_vsub_mk, closedFormSingularHomologyPeriod_apply]
  exact w.closedFormHomologyPeriod_cylinderHomologyClass σ w' hu.contMDiff hu'.contMDiff
    (fun t ↦ (hu.apply_zero t).trans (hu'.apply_zero t).symm) (fun s t _ ↦ hw s t)
    (fun s t _ ↦ hw' s t)

/-- **Smooth representatives of one class of cylinders have the same area.** If two cylinders
`w w'` from `x` to `y` have the same class and are the restrictions of smooth cylinders `u u'`
from `t ↦ x t` to `t ↦ y t` (`TauCeti.IsSmoothCylinder`), then a closed two-form `σ` has the same
rectangle integral over the unit square on `u` and on `u'`. -/
theorem rectangleIntegral_eq_of_mk_eq (σ : closedForms I M 2)
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u)
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t))
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u')
    (hw' : ∀ (s : unitInterval) (t : ℝ), w' (s, t) = u' (s, t)) (h : mk w = mk w') :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) = rectangleIntegral σ.val.val u' (0, 0) (1, 1) := by
  have hper := closedFormSingularHomologyPeriod_vsub σ hu hw h hu' hw' rfl
  rwa [vsub_self, ZeroMemClass.coe_zero, map_zero, eq_comm, sub_eq_zero] at hper

section Area

variable [BoundarylessManifold I M] {z : C(AddCircle (1 : ℝ), M)}

omit [SigmaCompactSpace M] in
open Classical in
/-- **The area of a class of cylinders.** For a closed two-form `σ` and a class `β` of cylinders
from `x` to `y`, whose periodic extensions `t ↦ x t` and `t ↦ y t` to `ℝ` are smooth, the area of
`β` is the rectangle integral `∫_{[0,1]²} u^* σ` of a smooth representative `u` of `β`, the one
that `SymplecticGeometry.CylinderClass.exists_isSmoothCylinder` chooses. It does not depend on
that choice (`SymplecticGeometry.CylinderClass.area_eq`). When one of the two loops is not
smooth, the area is `0` by convention. -/
noncomputable def area (σ : closedForms I M 2) (β : CylinderClass x y) : ℝ :=
  if h : ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ x t) ∧ ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ y t) then
    rectangleIntegral σ.val.val (exists_isSmoothCylinder h.1 h.2 β).choose (0, 0) (1, 1)
  else 0

omit [SigmaCompactSpace M] in
open Classical in
/-- The area is the rectangle integral of the chosen smooth representative when both loops are
smooth, and `0` otherwise. -/
theorem area_def (σ : closedForms I M 2) (β : CylinderClass x y) :
    area σ β =
      if h : ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ x t) ∧ ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ y t) then
        rectangleIntegral σ.val.val (exists_isSmoothCylinder h.1 h.2 β).choose (0, 0) (1, 1)
      else 0 :=
  (rfl)

omit [SigmaCompactSpace M] in
/-- The area of a class of cylinders between two loops one of which is not smooth is `0`. -/
theorem area_eq_zero_of_not_contMDiff (σ : closedForms I M 2) (β : CylinderClass x y)
    (h : ¬(ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ x t) ∧ ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ y t))) :
    area σ β = 0 := by
  rw [area_def, dite_eq_right h]

/-- **The area on any smooth representative.** If a class `β` of cylinders from `x` to `y` is
the class of a cylinder `w` that is the restriction of a smooth cylinder `u` from `t ↦ x t` to
`t ↦ y t` (`TauCeti.IsSmoothCylinder`), `w (s, t) = u (s, t)` for `s ∈ [0, 1]` and `t : ℝ`,
then the area of `β` for a closed two-form `σ` is `∫_{[0,1]²} u^* σ`. -/
theorem area_eq (σ : closedForms I M 2)
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u)
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) (hwβ : mk w = β) :
    area σ β = rectangleIntegral σ.val.val u (0, 0) (1, 1) := by
  -- The two loops are the edges `s = 0` and `s = 1` of `u`, so they are smooth.
  have hedge (s : ℝ) : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ u (s, t) :=
    hu.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t := by
    simpa only [hu.apply_zero] using hedge 0
  have hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t := by
    convert hedge 1 using 2 with t
    simpa using hw 1 t
  obtain ⟨w₀, hu₀, hw₀, hwβ₀⟩ := (exists_isSmoothCylinder hx hy β).choose_spec
  rw [area_def, dite_eq_left ⟨hx, hy⟩]
  exact rectangleIntegral_eq_of_mk_eq σ hu₀ hw₀ hu hw (hwβ₀.trans hwβ.symm)

/-- **The area of the reversed class** is minus the area: for a closed two-form `σ` and a class
`β` of cylinders from `x` to `y`, the area of `β.symm`, from `y` to `x`, is minus that of `β`. -/
@[simp]
theorem area_symm (σ : closedForms I M 2) (β : CylinderClass x y) :
    area σ β.symm = -area σ β := by
  by_cases h : ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ x t) ∧ ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ y t)
  · obtain ⟨u, w, hu, hw, rfl⟩ := exists_isSmoothCylinder h.1 h.2 β
    -- `u` run backwards is a smooth cylinder from its edge `u (1, ·)`, which is `y`.
    have hu₁ : (fun t : ℝ ↦ u (1, t)) = fun t : ℝ ↦ y t :=
      funext fun t ↦ by simpa using (hw 1 t).symm
    have hus := hu.comp_prodMap_one_sub
    rw [hu₁] at hus
    have hφ : IsSmoothForm I 0 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
    rw [← mk_symm, area_eq σ hus (w := w.symm) (fun s t ↦ ?_) rfl, area_eq σ hu hw rfl,
      rectangleIntegral_comp_prodMap_one_sub hφ (hu.contMDiff.of_le (by simp))]
    rw [ContinuousMap.Homotopy.symm_apply, hw]
    simp [unitInterval.symm]
  · rw [area_eq_zero_of_not_contMDiff σ β h, area_eq_zero_of_not_contMDiff σ β.symm
      fun h' ↦ h ⟨h'.2, h'.1⟩, neg_zero]

/-- **The area of glued classes** is the sum of the areas: for a closed two-form `σ`, loops
`x y z` whose periodic extensions to `ℝ` are smooth, and classes `β` of cylinders from `x` to `y`
and `β'` from `y` to `z`, the area of `β.trans β'` is the area of `β` plus that of `β'`. -/
theorem area_trans (σ : closedForms I M 2) (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (hz : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ z t)
    (β : CylinderClass x y) (β' : CylinderClass y z) :
    area σ (β.trans β') = area σ β + area σ β' := by
  obtain ⟨u₁, w₁, hu₁, hw₁, rfl⟩ := exists_isSmoothCylinder hx hy β
  obtain ⟨u₂, w₂, hu₂, hw₂, rfl⟩ := exists_isSmoothCylinder hy hz β'
  obtain ⟨h₀, w, hw, hwβ⟩ := exists_mk_eq_trans_rectangleTrans hw₁ hw₂
  have hφ : IsSmoothForm I 0 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
  rw [area_eq σ (hu₁.trans hu₂ h₀) hw hwβ, area_eq σ hu₁ hw₁ rfl,
    area_eq σ hu₂ hw₂ rfl, rectangleIntegral_rectangleTrans hφ (hu₁.contMDiff.of_le (by simp))
      (hu₂.contMDiff.of_le (by simp)) h₀]

/-- **The area of the constant class** is `0`: for a closed two-form `σ` and a loop `x`, the area
of the class of the constant cylinder at `x` vanishes. -/
@[simp]
theorem area_refl (σ : closedForms I M 2) (x : C(AddCircle (1 : ℝ), M)) :
    area σ (refl x) = 0 := by
  by_cases hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t
  · have h := area_trans σ hx hx hx (refl x) (refl x)
    rw [refl_trans] at h
    linarith
  · exact area_eq_zero_of_not_contMDiff σ _ fun h ↦ hx h.1

/-- **A torus class adds its period to the area.** For a closed two-form `σ`, loops `x y` whose
periodic extensions to `ℝ` are smooth, a class `β` of cylinders from `x` to `y` and a torus class
`h` of `x`, the area of `h +ᵥ β` is the area of `β` plus the period
`TauCeti.closedFormSingularHomologyPeriod σ h` of `σ` on `h`, with sign `+`. -/
theorem area_vadd (σ : closedForms I M 2) (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (h : torusClasses (ZerothHomotopy.mk x))
    (β : CylinderClass x y) :
    area σ (h +ᵥ β) = area σ β + closedFormSingularHomologyPeriod σ h := by
  obtain ⟨u, w, hu, hw, hwβ⟩ := exists_isSmoothCylinder hx hy β
  obtain ⟨u', w', hu', hw', hwβ'⟩ := exists_isSmoothCylinder hx hy (h +ᵥ β)
  have hper := closedFormSingularHomologyPeriod_vsub σ hu' hw' hwβ' hu hw hwβ
  rw [vadd_vsub] at hper
  rw [area_eq σ hu' hw' hwβ', area_eq σ hu hw hwβ, hper]
  ring

omit [SigmaCompactSpace M] in
/-- Transport along equalities of the two loops does not change the area. -/
@[simp]
theorem area_cast (σ : closedForms I M 2) {x' y' : C(AddCircle (1 : ℝ), M)} (hx : x = x')
    (hy : y = y') (β : CylinderClass x y) : area σ (β.cast hx hy) = area σ β := by
  subst hx hy
  rw [cast_rfl]

/-- The class of the constant cylinder read along an equality of loops has area `0`. -/
@[simp]
theorem area_ofEq (σ : closedForms I M 2) (h : x = y) : area σ (ofEq h) = 0 := by
  subst h
  rw [ofEq_rfl, area_refl]

/-- **A cylinder of constant loops has area `0`**: for a path `ℓ` from `m` to `m'`, the class of
the cylinder `Path.toHomotopyConst` of the constant loops at the points of `ℓ` has area `0`. -/
@[simp]
theorem area_mk_toHomotopyConst (σ : closedForms I M 2) {m m' : M} (ℓ : Path m m') :
    area σ (mk (ℓ.toHomotopyConst (Y := AddCircle (1 : ℝ)))) = 0 := by
  -- Replace `ℓ` by a homotopic path `ℓ'` that is smooth on `ℝ`; the cylinder `(s, t) ↦ ℓ' s`
  -- is then smooth and depends on `s` only.
  obtain ⟨ℓ', ⟨P⟩, hℓ'⟩ := ℓ.exists_homotopic_contMDiff_extend (J := I) ⊤
  have hclass : mk (ℓ.toHomotopyConst (Y := AddCircle (1 : ℝ))) = mk ℓ'.toHomotopyConst :=
    mk_eq_mk_of_homotopic (.of_continuous (fun q ↦ P (q.2.1, q.1)) (by fun_prop)
      (fun s _ ↦ P.source s) (fun s _ ↦ P.target s) (fun t _ ↦ P.apply_zero t)
      (fun t _ ↦ P.apply_one t))
  have hu : IsSmoothCylinder I (fun t : ℝ ↦ ContinuousMap.const (AddCircle (1 : ℝ)) m t)
      (fun t : ℝ ↦ ContinuousMap.const (AddCircle (1 : ℝ)) m' t) (ℓ'.extend ∘ Prod.fst) :=
    isSmoothCylinder_comp_fst hℓ' (fun _ ↦ ℓ'.extend_zero) fun _ _ ↦ ℓ'.extend_one
  rw [hclass, area_eq σ hu (fun s _ ↦ (ℓ'.extend_extends' s).symm) rfl,
    rectangleIntegral_comp_fst]

/-- **The area of a concatenation along a chain** of loops whose periodic extensions to `ℝ` are
smooth is the sum of the areas of the classes. -/
theorem area_chain (σ : closedForms I M 2) {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), M))
    (hf : ∀ j, ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ f j t)
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) :
    area σ (chain f c) = ∑ i, area σ (c i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- `chain_succ` ends the chain at `f (Fin.last k).succ`, which is `f (Fin.last (k + 1))` by
    -- definition, so the area of the glued class is matched up to that unfolding.
    have h := area_trans σ (hf _) (hf _) (hf (Fin.last k).succ)
      (chain (fun i : Fin (k + 1) ↦ f i.castSucc) fun i ↦ c i.castSucc) (c (Fin.last k))
    rw [chain_succ]
    refine h.trans ?_
    rw [ih _ (fun j ↦ hf _), Fin.sum_univ_castSucc]

end Area

end SymplecticGeometry.CylinderClass

end
