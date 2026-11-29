/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Pulling back along the time slices of a diffeotopy on a fixed open set

Let `Φ` be a diffeotopy of `M` that fixes every point of an open set `W` at every time. Each
time slice `Φ_t` is then the identity near each point of `W`
(`TauCeti.Diffeotopy.timeSlice_eventuallyEq_id`), so pulling back along `Φ_t` changes neither
the value at a point of `W` of a smooth form, by
`TauCeti.SmoothForm.mpullback_apply_eq_self_of_eventuallyEq_id`, nor that of a vector field, by
`VectorField.mpullback_apply_eq_self_of_eventuallyEq_id`.

## Main results

* `TauCeti.Diffeotopy.mpullback_timeSlice_apply_of_mem`: the pull-back of a smooth form along
  `Φ_t` has, at each point of `W`, the value of the form.
* `TauCeti.Diffeotopy.vectorField_mpullback_timeSlice_apply_of_mem`: the same for a vector field.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Set M}

/-- If a smooth diffeotopy `Φ` fixes every point of an open set `W` at every time, then at each
point `x ∈ W` the pull-back of a smooth form `θ` along the time slice `Φ_t` has the value of `θ`
at `x`. -/
theorem mpullback_timeSlice_apply_of_mem [IsManifold I 1 M] {Φ : Diffeotopy I ∞ M} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (hW : IsOpen W)
    (hΦW : ∀ t, ∀ x ∈ W, Φ (t, x) = x) (θ : SmoothForm I M F k) (t : unitInterval) {x : M}
    (hx : x ∈ W) :
    (SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff θ).val x = θ.val x :=
  SmoothForm.mpullback_apply_eq_self_of_eventuallyEq_id _
    (timeSlice_eventuallyEq_id hW (hΦW t) hx) θ

/-- If a diffeotopy `Φ` fixes every point of an open set `W` at every time, then at each
point `x ∈ W` the pull-back of a vector field `X` along the time slice `Φ_t` has the value of `X`
at `x`. -/
theorem vectorField_mpullback_timeSlice_apply_of_mem {n : ℕ∞ω} {Φ : Diffeotopy I n M}
    (hW : IsOpen W) (hΦW : ∀ t, ∀ x ∈ W, Φ (t, x) = x) (X : Π x : M, TangentSpace I x)
    (t : unitInterval) {x : M} (hx : x ∈ W) :
    VectorField.mpullback I I (Φ.timeSlice t) X x = X x :=
  VectorField.mpullback_apply_eq_self_of_eventuallyEq_id (timeSlice_eventuallyEq_id hW (hΦW t) hx) X

end TauCeti.Diffeotopy

end
