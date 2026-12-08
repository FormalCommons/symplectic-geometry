/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic

/-!
# One-forms on the cylinder `[0, 1] × P`

A tangent vector of the cylinder `[0, 1] × P` at `(t, x)` is `c • (1, 0) + (0, v)`, a multiple of
the unit time vector plus a spatial vector (Tau Ceti's `TauCeti.eq_mvfderiv_subtypeVal_smul_one_Icc`
writes every tangent vector of `[0, 1]` as a multiple of `1`). So a one-form on the cylinder
is determined by its slices `ι_t^* α` and its values on the unit time vector. In particular it is
zero when its slices are and it vanishes on `(1, 0)`
(`TauCeti.SmoothForm.eq_zero_of_forall_mpullback_prodMk_eq_zero`).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  [IsManifold J ∞ P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A one-form on the cylinder `[0, 1] × P` is zero when its slice at every time `t` is zero and
it vanishes on the unit time vector `(1, 0)` at every point. -/
theorem eq_zero_of_forall_mpullback_prodMk_eq_zero
    {α : SmoothForm ((𝓡∂ 1).prod J) (unitInterval × P) F 1}
    (hs : ∀ t : unitInterval, mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α = 0)
    (ht : ∀ p : unitInterval × P,
      α.val p ![((1 : TangentSpace (𝓡∂ 1) p.1), (0 : E'))] = 0) :
    α = 0 := by
  refine SmoothBundleForm.ext_eval₁ fun p w ↦ ?_
  obtain ⟨t, x⟩ := p
  obtain ⟨a, v⟩ := w
  -- On a spatial vector `W = (0, v)`, the form is its slice at `t`.
  set W : TangentSpace ((𝓡∂ 1).prod J) (t, x) := ((0 : TangentSpace (𝓡∂ 1) t), v)
  have hW : α.val (t, x) ![W] = 0 := by
    have h := mpullback_prodMk_apply t α x ![v]
    rw [hs t, SmoothBundleForm.zero_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply] at h
    refine Eq.trans (congrArg (α.val (t, x)) (funext fun i ↦ ?_)) h.symm
    fin_cases i
    -- Both sides are `(0, v)`, typed once as a tangent vector of the product and once as a pair.
    -- The tangent spaces of `[0, 1] × P` are products by definition.
    rfl
  -- Every tangent vector is `c • T + W`, with `T = (1, 0)`.
  set T : TangentSpace ((𝓡∂ 1).prod J) (t, x) := ((1 : TangentSpace (𝓡∂ 1) t), (0 : E'))
  set c := mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) t a
  have hw : ((a, v) : TangentSpace ((𝓡∂ 1).prod J) (t, x)) = c • T + W := by
    refine Prod.ext ?_ ?_
    · -- The tangent spaces of `[0, 1] × P` are products by definition.
      change a = c • (1 : TangentSpace (𝓡∂ 1) t) + (0 : TangentSpace (𝓡∂ 1) t)
      rw [add_zero]
      exact eq_mvfderiv_subtypeVal_smul_one_Icc t a
    · -- The tangent spaces of `[0, 1] × P` are products by definition.
      change v = c • (0 : E') + v
      rw [smul_zero, zero_add]
  refine (congrArg (fun w ↦ α.val (t, x) ![w]) hw).trans ?_
  rw [ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul, ht (t, x), hW,
    smul_zero, add_zero, SmoothBundleForm.zero_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply]

end TauCeti.SmoothForm
