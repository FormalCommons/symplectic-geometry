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

On classes of cylinders, the first identification says that the class of the glued map is the
concatenation `(mk w).trans (mk w')` of the two classes
(`SymplecticGeometry.CylinderClass.exists_mk_eq_trans_rectangleTrans`).

The proof is Tau Ceti's `TauCeti.rectangleTrans_apply_eq_ite`, read through Mathlib's
`ContinuousMap.Homotopy.trans_apply`. It adapts the private lemmas `trans_reparam_apply` and
`fromDoubleLoop_trans_reparam_apply` of Tau Ceti's
`TauCeti/Geometry/Symplectic/Floer/Cap/Area.lean`, which take the same step for the paths in the
loop space of two smooth based homotopies.

The file also records that a smooth curve `ℓ` gives a smooth cylinder `(s, t) ↦ ℓ s` between
loops that are constant at `ℓ 0` and at `ℓ 1` (`TauCeti.isSmoothCylinder_comp_fst`), built with
Tau Ceti's constructor `TauCeti.IsSmoothCylinder.mk`, and that on the unit square
`TauCeti.rectangleTrans u₁ u₂` only depends on the values of `u₁` and `u₂` there
(`TauCeti.rectangleTrans_eq_rectangleTrans_of_eqOn_square`) and closes up in `t` when they do
(`TauCeti.rectangleTrans_apply_one_eq_apply_zero`), both read from Tau Ceti's
`TauCeti.rectangleTrans_eq_left` and `TauCeti.rectangleTrans_eq_right`. A map that is a cylinder
on the unit square closes up there in `t`
(`ContinuousMap.Homotopy.apply_one_eq_apply_zero_of_eqOn_square`), and two such maps for
cylinders with the same end agree along the edge `s = 1`
(`ContinuousMap.Homotopy.apply_one_eq_of_eqOn_square`).
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **The cylinder of constant loops along a smooth curve.** For a smooth curve `ℓ : ℝ → M`, the
map `(s, t) ↦ ℓ s` is a smooth cylinder from a loop `γ₀` that is constant at `ℓ 0` to a loop `γ₁`
that is constant at `ℓ 1` on `[0, 1]`. -/
theorem isSmoothCylinder_comp_fst {ℓ : ℝ → M} (hℓ : ContMDiff 𝓘(ℝ) I ∞ ℓ) {γ₀ γ₁ : ℝ → M}
    (h₀ : ∀ t, ℓ 0 = γ₀ t) (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ℓ 1 = γ₁ t) :
    IsSmoothCylinder I γ₀ γ₁ (ℓ ∘ Prod.fst) :=
  IsSmoothCylinder.mk (hℓ.comp contDiff_fst.contMDiff) h₀ h₁ fun _ _ ↦ rfl

section RectangleTrans

variable {X : Type*}

/-- On the unit square, the concatenation `rectangleTrans u₁ u₂` of two maps that agree along
their common edge only depends on their values on the unit square. -/
theorem rectangleTrans_eq_rectangleTrans_of_eqOn_square {u₁ u₂ v₁ v₂ : ℝ × ℝ → X}
    (hu : ∀ t, u₁ (1, t) = u₂ (0, t)) (hv : ∀ t, v₁ (1, t) = v₂ (0, t))
    (h₁ : ∀ z : unitInterval × unitInterval, u₁ (z.1, z.2) = v₁ (z.1, z.2))
    (h₂ : ∀ z : unitInterval × unitInterval, u₂ (z.1, z.2) = v₂ (z.1, z.2))
    (z : unitInterval × unitInterval) :
    rectangleTrans u₁ u₂ (z.1, z.2) = rectangleTrans v₁ v₂ (z.1, z.2) := by
  by_cases hz : (z.1 : ℝ) ≤ 1 / 2
  · rw [rectangleTrans_eq_left hu (by simp only; linarith),
      rectangleTrans_eq_left hv (by simp only; linarith)]
    exact h₁ (⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * z.1)⟩, z.2)
  · rw [rectangleTrans_eq_right hu (by simp only; linarith),
      rectangleTrans_eq_right hv (by simp only; linarith)]
    exact h₂ (⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * z.1 - 2)⟩,
      z.2)

/-- The concatenation `rectangleTrans u₁ u₂` of two maps that agree along their common edge and
close up in `t` on the unit square closes up in `t` on the unit square. -/
theorem rectangleTrans_apply_one_eq_apply_zero {u₁ u₂ : ℝ × ℝ → X}
    (h : ∀ t, u₁ (1, t) = u₂ (0, t)) (h₁ : ∀ s : unitInterval, u₁ (s, 1) = u₁ (s, 0))
    (h₂ : ∀ s : unitInterval, u₂ (s, 1) = u₂ (s, 0)) (s : unitInterval) :
    rectangleTrans u₁ u₂ (s, 1) = rectangleTrans u₁ u₂ (s, 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [rectangleTrans_eq_left h (by simp only; linarith),
      rectangleTrans_eq_left h (by simp only; linarith)]
    exact h₁ ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * s)⟩
  · rw [rectangleTrans_eq_right h (by simp only; linarith),
      rectangleTrans_eq_right h (by simp only; linarith)]
    exact h₂ ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * s - 2)⟩

end RectangleTrans

end TauCeti

open unitInterval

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

/-- A map `u : ℝ × ℝ → M` that is a cylinder `w` on the unit square, `w (s, [t]) = u (s, t)` for
`s, t ∈ [0, 1]`, closes up there in `t`: `u (s, 1) = u (s, 0)`. -/
theorem apply_one_eq_apply_zero_of_eqOn_square (w : Homotopy x y) {u : ℝ × ℝ → M}
    (hw : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t)) (s : I) :
    u (s, 1) = u (s, 0) := by
  rw [← hw s 1 ⟨zero_le_one, le_rfl⟩, ← hw s 0 ⟨le_rfl, zero_le_one⟩, AddCircle.coe_period,
    AddCircle.coe_zero]

/-- Two maps `u u' : ℝ × ℝ → M` that are, on the unit square, cylinders `w w'` with the same end
`y`, `w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`, agree along the
edge `s = 1` of the square. -/
theorem apply_one_eq_of_eqOn_square (w w' : Homotopy x y) {u u' : ℝ × ℝ → M}
    (hw : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : I) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t)) (t : I) :
    u (1, t) = u' (1, t) := by
  have h := hw 1 t t.property
  have h' := hw' 1 t t.property
  rw [apply_one, Set.Icc.coe_one] at h h'
  rw [← h, ← h']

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

namespace SymplecticGeometry.CylinderClass

variable {M : Type} [TopologicalSpace M] {x y z : C(AddCircle (1 : ℝ), M)}

/-- **Gluing two representatives.** Let `w` be a cylinder from `x` to `y` that is the map
`u : ℝ × ℝ → M` on `[0, 1] × ℝ`, and `w'` a cylinder from `y` to `z` that is the map `v` there.
Then `u (1, t) = v (0, t)` for every `t`, and `TauCeti.rectangleTrans u v`, which glues them along
that edge, is on `[0, 1] × ℝ` a cylinder `W` from `x` to `z` whose class is
`(mk w).trans (mk w')`. -/
theorem exists_mk_eq_trans_rectangleTrans {u v : ℝ × ℝ → M} {w : ContinuousMap.Homotopy x y}
    {w' : ContinuousMap.Homotopy y z} (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), w' (s, t) = v (s, t)) :
    (∀ t : ℝ, u (1, t) = v (0, t)) ∧ ∃ W : ContinuousMap.Homotopy x z,
      (∀ (s : unitInterval) (t : ℝ), W (s, t) = TauCeti.rectangleTrans u v (s, t)) ∧
        mk W = (mk w).trans (mk w') := by
  have h₀ (t : ℝ) : u (1, t) = v (0, t) := by
    have h : w (1, t) = w' (0, t) := by simp
    simpa using (hw 1 t).symm.trans (h.trans (hw' 0 t))
  refine ⟨h₀, (w.trans w').reparamTime (Path.transReparam id id)
    Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
    (Path.transReparam_one le_rfl), fun s t ↦
      ContinuousMap.Homotopy.reparamTime_trans_apply_eq_rectangleTrans _ _ h₀ (hw · t) (hw' · t) s,
    ?_⟩
  rw [← mk_trans, mk_eq_mk_iff, ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left,
    ContinuousMap.Homotopy.cylinderHomologyClass_self]

end SymplecticGeometry.CylinderClass

end
