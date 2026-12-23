/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Topology.Homotopy.TimeReparam
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Reparam

/-!
# Two glued cylinders as a reparametrized concatenation

Let `w` be a cylinder from a loop `x` to a loop `y` of a space `M`, and `w'` one from `y` to a
loop `z`, that are, on the unit square, maps `u u' : ℝ × ℝ → M` with `u (1, ·) = u' (0, ·)`.
Tau Ceti glues them along the first coordinate into `TauCeti.rectangleTrans u u'`, which is smooth
when `u` and `u'` are. This file identifies that map on the unit square with the concatenation
`w.trans w'`, a cylinder from `x` to `z`, reparametrized in the homotopy parameter by
`Path.transReparam id id` (`ContinuousMap.Homotopy.reparamTime_trans_apply_eq_rectangleTrans`).

The case that the library uses is that of two cylinders `w w'` from `x` to `y` that start on the
same edge, `u (0, ·) = u' (0, ·)`, with `u` run backwards: then
`TauCeti.rectangleTrans (u ∘ Prod.map (1 - ·) id) u'` is the reparametrized `w.symm.trans w'`, a
cylinder from `y` to itself
(`ContinuousMap.Homotopy.reparamTime_symm_trans_apply_eq_rectangleTrans`). With
`ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left` and
`ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`, the glued map therefore carries
the class of `w'` against `w`: there is a cylinder from `y` to itself that is the glued map on
the unit square and whose class against the constant cylinder is `w'.cylinderHomologyClass w`
(`ContinuousMap.Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq`).

The proof is Tau Ceti's `TauCeti.rectangleTrans_apply_eq_ite`, read through Mathlib's
`ContinuousMap.Homotopy.trans_apply`. It adapts the private lemmas `trans_reparam_apply` and
`fromDoubleLoop_trans_reparam_apply` of Tau Ceti's
`TauCeti/Geometry/Symplectic/Floer/Cap/Area.lean`, which take the same step for the paths in the
loop space of two smooth based homotopies.
-/

public section

open Set unitInterval

namespace ContinuousMap.Homotopy

variable {M : Type*} [TopologicalSpace M] {x y z : C(AddCircle (1 : ℝ), M)}

/-- **Two glued cylinders as a reparametrized concatenation.** Let `w` be a cylinder from `x` to
`y` and `w'` one from `y` to `z`, and let `u u' : ℝ × ℝ → M` be maps with
`u (1, t) = u' (0, t)` for every `t`. If at some `t : ℝ` the cylinders are `u` and `u'`, that is
`w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for every `s ∈ [0, 1]`, then at that `t`
the concatenation `rectangleTrans u u'` agrees on `[0, 1]` with the cylinder `w.trans w'` whose
homotopy parameter is reparametrized by `Path.transReparam id id`. -/
theorem reparamTime_trans_apply_eq_rectangleTrans (w : Homotopy x y) (w' : Homotopy y z)
    {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (1, t) = u' (0, t)) {t : ℝ}
    (hw : ∀ s : I, w (s, t) = u (s, t)) (hw' : ∀ s : I, w' (s, t) = u' (s, t)) (s : I) :
    (w.trans w').reparamTime (Path.transReparam id id) Path.continuous_transReparam_id_id
        (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl) (s, t) =
      TauCeti.rectangleTrans u u' (s, t) := by
  rw [TauCeti.rectangleTrans_apply_eq_ite h₀, reparamTime_apply, trans_apply]
  split_ifs with h
  · rw [hw]
  · rw [hw']

/-- **Two cylinders with a common start, glued.** Let `w w'` be cylinders from `x` to `y` that
are, on the unit square, the maps `u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and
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
      TauCeti.rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t) :=
  reparamTime_trans_apply_eq_rectangleTrans _ _ (by simp [h₀])
    (fun s ↦ by rw [symm_apply, hw _ _ ht]; simp [unitInterval.symm]) (hw' · t ht) s

end ContinuousMap.Homotopy

namespace ContinuousMap.Homotopy

variable {M : Type} [TopologicalSpace M] {x y : C(AddCircle (1 : ℝ), M)}

/-- **The class of two glued cylinders with a common start.** Let `w w'` be cylinders from `x` to
`y` that are, on the unit square, the maps `u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and
`w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`, with `u (0, t) = u' (0, t)` for every `t`. Then
there is a cylinder `v` from `y` to itself that is, on the unit square, the concatenation
`rectangleTrans (u ∘ Prod.map (1 - ·) id) u'` of `u` run backwards and `u'`, and whose class
against the constant cylinder at `y` is the class of `w'` against `w`. The proof takes for `v`
the cylinder `w.symm.trans w'` with its homotopy parameter reparametrized by
`Path.transReparam id id`. -/
theorem exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq (w w' : Homotopy x y)
    {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t)) :
    ∃ v : Homotopy y y,
      (∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        v (s, t) = TauCeti.rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)) ∧
      v.cylinderHomologyClass (refl y) = w'.cylinderHomologyClass w :=
  ⟨_, fun s _ ht ↦ reparamTime_symm_trans_apply_eq_rectangleTrans w w' h₀ hw hw' s ht,
    by rw [cylinderHomologyClass_reparamTime_left, cylinderHomologyClass_symm_trans_refl]⟩

end ContinuousMap.Homotopy

end
