/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Rectangle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.Topology.PathSpace.CollaredTrans

/-!
# Periods of closed two-forms on classes of cylinders

For two cylinders `w w' : ContinuousMap.Homotopy x y` between loops `x y : C(AddCircle 1, M)` of
a manifold, `ContinuousMap.Homotopy.cylinderHomologyClass w w'` is the class in `H₂(M; ℤ)` of the
difference of their triangulated squares (`SymplecticGeometry/AlgebraicTopology/Singular/
CylinderClass.lean`). When the two cylinders are the restrictions to the unit square of smooth
maps `u u' : ℝ × ℝ → M`, the period `TauCeti.closedFormHomologyPeriod σ` of a closed two-form `σ`
on that class is the difference `∫_{[0,1]²} u^* σ - ∫_{[0,1]²} u'^* σ` of Tau Ceti's rectangle
integrals (`ContinuousMap.Homotopy.closedFormHomologyPeriod_cylinderHomologyClass`). The sign is
that of the orientation of classes of cylinders, with the homotopy parameter first.

The proof goes through the torus. Tau Ceti's concatenation `TauCeti.rectangleTrans` of `u` run
backwards and `u'` is smooth, and its rectangle integral is the difference of the two
(`TauCeti.rectangleIntegral_rectangleTrans_comp_prodMap_one_sub`). On the unit square it is the
cylinder `w.symm.trans w'` from `y` to itself reparametrized in the homotopy parameter by
`Path.transReparam id id` (`TauCeti.rectangleTrans_apply_eq_ite`). That cylinder closes up to a
torus, whose pushed forward class is the period of `σ` on the rectangle integral
(`TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`) and, by
`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap`, the class of that
cylinder against the constant one. A reparametrization does not change the class
(Tau Ceti's `ContinuousMap.Homotopy.Homotopic.of_reparam`), and the class of `w.symm.trans w'`
against the constant cylinder is that of `w'` against `w`, by the additivity of classes under
concatenation.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace ContinuousMap.Homotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {x y : C(AddCircle (1 : ℝ), M)}

/-- **The period of a closed two-form on the class of two smooth cylinders.** Let `w w'` be
cylinders from the loop `x` to the loop `y` that are, on the unit square, the smooth maps
`u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`,
with `u (0, t) = x [t] = u' (0, t)` for every `t`, as for Tau Ceti's `TauCeti.IsSmoothCylinder`.
Then the period of a closed two-form `σ` on the class `w.cylinderHomologyClass w'` is
`∫_{[0,1]²} u^* σ - ∫_{[0,1]²} u'^* σ`: the class of `w` against `w'` counts the rectangle
integral of `u` with sign `+` and that of `u'` with sign `-`. -/
theorem closedFormHomologyPeriod_cylinderHomologyClass (σ : closedForms I M 2)
    (w w' : Homotopy x y) {u u' : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u') (hu₀ : ∀ t : ℝ, u (0, t) = x t)
    (hu'₀ : ∀ t : ℝ, u' (0, t) = x t)
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t)) :
    closedFormHomologyPeriod σ (w.cylinderHomologyClass w') =
      rectangleIntegral σ.val.val u (0, 0) (1, 1) -
        rectangleIntegral σ.val.val u' (0, 0) (1, 1) := by
  -- The torus glued from `u` run backwards and `u'`, smooth, with the difference of the two
  -- rectangle integrals.
  set ū := u ∘ Prod.map (fun s ↦ 1 - s) id
  have hglue (t : ℝ) : ū (1, t) = u' (0, t) := by simp [ū, hu₀, hu'₀]
  have hū : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ū :=
    hu.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff
  have hφ : IsSmoothForm I 0 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
  have hg := contMDiff_rectangleTrans hū hu' hglue
  have hint := rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hφ (hu.of_le (by simp))
    (hu'.of_le (by simp)) (fun t ↦ (hu₀ t).trans (hu'₀ t).symm) 0 1
  -- On the unit square it is the cylinder `w.symm.trans w'` from `y` to itself, reparametrized
  -- by `c = Path.transReparam id id`.
  set c := Path.transReparam id id
  let v : Homotopy y y :=
    { toFun := fun p ↦ w.symm.trans w' (c p.1, p.2)
      continuous_toFun := by
        have := Path.continuous_transReparam_id_id
        fun_prop
      map_zero_left := fun t ↦ by simp [c, Path.transReparam_zero]
      map_one_left := fun t ↦ by simp [c, Path.transReparam_one] }
  have hv (p : unitInterval × AddCircle (1 : ℝ)) : v p = w.symm.trans w' (c p.1, p.2) := rfl
  obtain ⟨F, hF⟩ := v.exists_apply_ofUnitInterval_eq (p := 1)
  have hFg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, t) = rectangleTrans ū u' (s, t) := by
    intro s hs t ht
    have hs' : (s : AddCircle (1 : ℝ)) = AddCircle.ofUnitInterval 1 ⟨s, hs⟩ := by
      simp [AddCircle.ofUnitInterval_apply]
    have hr := rectangleTrans_apply_eq_ite hglue ⟨s, hs⟩ t
    simp only at hr
    rw [hs', hF, hv, trans_apply, hr]
    split_ifs with h
    · rw [symm_apply, hw _ _ ht]
      simp [ū, c, unitInterval.symm]
    · rw [hw' _ _ ht]
  have h₁ := rectangleIntegral_eq_closedFormHomologyPeriod σ hg F hFg
  -- The class of the torus is the class of `v`, that of `w.symm.trans w'`, against the constant
  -- cylinder, and that is the class of `w'` against `w`.
  have h₂ : v.cylinderHomologyClass (refl y) = w'.cylinderHomologyClass w := by
    have hv₀ : v.cylinderHomologyClass (w.symm.trans w') = 0 :=
      cylinderHomologyClass_eq_zero_of_homotopic
        (Homotopic.of_reparam c Path.continuous_transReparam_id_id
          (Path.transReparam_zero (by simp)) (Path.transReparam_one (by simp))
          fun s t ↦ (hv (s, t)).symm).symm
    have hr₀ : (w.symm.trans w).cylinderHomologyClass (refl y) = 0 :=
      cylinderHomologyClass_eq_zero_of_homotopic (Homotopic.symm_trans w)
    rw [← cylinderHomologyClass_add_cylinderHomologyClass _ (w.symm.trans w'), hv₀, zero_add,
      ← cylinderHomologyClass_add_cylinderHomologyClass _ (w.symm.trans w), hr₀, add_zero,
      cylinderHomologyClass_trans_trans, cylinderHomologyClass_self, zero_add]
  have h₃ : w.cylinderHomologyClass w' =
      -ContinuousMap.singularHomologyMap ℤ 2 F (addCircleProdFundamentalClass 1 1) := by
    rw [cylinderHomologyClass_swap, ← h₂, cylinderHomologyClass_refl_eq_singularHomologyMap v F hF]
    -- The class is pushed forward by the functor `singularHomologyFunctor` and here by Tau Ceti's
    -- `singularHomologyMap`, which are the same map by definition
    -- (`TauCeti.singularHomologyFunctor_obj_obj`).
    rfl
  rw [h₃, map_neg, ← h₁, hint, neg_sub]

end ContinuousMap.Homotopy

end
