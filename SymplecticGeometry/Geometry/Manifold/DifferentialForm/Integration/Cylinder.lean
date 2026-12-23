/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Topology.Homotopy.TimeReparam

/-!
# Two glued cylinders as a reparametrized concatenation

Let `w w'` be cylinders from a loop `x` to a loop `y` of a space `M` that are, on the unit square,
maps `u u' : ℝ × ℝ → M` with the same initial edge `u (0, ·) = u' (0, ·)`. Tau Ceti glues `u` run
backwards to `u'` along the first coordinate into `TauCeti.rectangleTrans (u ∘ Prod.map (1 - ·) id)
u'`, which is smooth when `u` and `u'` are. This file identifies that map on the unit square with
the cylinder `w.symm.trans w'` from `y` to itself, reparametrized in the homotopy parameter by
`Path.transReparam id id`
(`ContinuousMap.Homotopy.reparamTime_symm_trans_apply_eq_rectangleTrans`). With
`ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left` and
`ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`, the glued map therefore carries
the class of `w'` against `w`.

The proof is Tau Ceti's `TauCeti.rectangleTrans_apply_eq_ite`, read through Mathlib's
`ContinuousMap.Homotopy.trans_apply`; it adapts the private lemma `trans_reparam_apply` of
Tau Ceti's `TauCeti/Geometry/Symplectic/Floer/Cap/Area.lean`, which takes the same step for the
paths in the loop space of two smooth based homotopies.
-/

public section

open Set unitInterval

namespace ContinuousMap.Homotopy

variable {M : Type*} [TopologicalSpace M] {x y : C(AddCircle (1 : ℝ), M)}

/-- **Two glued cylinders as a reparametrized concatenation.** Let `w w'` be cylinders from `x`
to `y` that are, on the unit square, the maps `u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and
`w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`, with `u (0, t) = u' (0, t)` for every `t`. Then on
the unit square the concatenation `rectangleTrans (u ∘ Prod.map (1 - ·) id) u'` of `u` run
backwards and `u'` is the cylinder `w.symm.trans w'` with its homotopy parameter reparametrized
by `Path.transReparam id id`. -/
theorem reparamTime_symm_trans_apply_eq_rectangleTrans (w w' : Homotopy x y)
    {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    (s : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (w.symm.trans w').reparamTime (Path.transReparam id id) Path.continuous_transReparam_id_id
        (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl) (s, t) =
      TauCeti.rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t) := by
  rw [TauCeti.rectangleTrans_apply_eq_ite (fun t ↦ by simp [h₀]), reparamTime_apply, trans_apply]
  split_ifs with h
  · rw [symm_apply, hw _ _ ht]
    simp [unitInterval.symm]
  · rw [hw' _ _ ht]

end ContinuousMap.Homotopy

end
