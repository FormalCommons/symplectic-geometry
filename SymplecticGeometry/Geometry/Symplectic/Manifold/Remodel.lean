/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
public import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
public import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# The symplectic orientation on a manifold re-modelled on a Hermitian space

Let `X` be a real manifold charted on `Fin (n + 1) → ℂ`. Re-modelling it along the identification
of `Fin (n + 1) → ℂ` with the Hermitian space `EuclideanSpace ℂ (Fin (n + 1))` gives a copy
`Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X` of `X`, charted on
`EuclideanSpace ℂ (Fin (n + 1))`. The identity of `X` onto that copy is a smooth real
diffeomorphism (`SymplecticGeometry.remodelDiffeomorphRestrictScalars`), along which an
orientation of `X` can be carried (`TauCeti.Manifold.Orientation.map`).

## Main definitions

* `SymplecticGeometry.euclideanVolumeOrientation hτ`: the symplectic orientation of a
  nondegenerate two-form `τ` on `X`, reindexed to `Fin (2 * n + 1 + 1)` and carried to the copy
  of `X` re-modelled on `EuclideanSpace ℂ (Fin (n + 1))`.

## Main results

* `SymplecticGeometry.isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation` and
  `SymplecticGeometry.isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation`:
  the identity of `X`, in either direction between `X` and its copy, preserves orientation at
  every point, for the reindexed symplectic orientation of `τ` on `X` and
  `euclideanVolumeOrientation hτ` on the copy.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
  (the orientation of a symplectic manifold by its volume form).
-/

public section

open Module TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] {τ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) X}

/-- The symplectic orientation of a nondegenerate two-form `τ` on a real manifold `X` charted on
`Fin (n + 1) → ℂ`, reindexed to `Fin (2 * n + 1 + 1)` and carried to the copy of `X` re-modelled on
`EuclideanSpace ℂ (Fin (n + 1))` along the identity of `X`. -/
noncomputable def euclideanVolumeOrientation (hτ : τ.IsNondegenerate) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))
      (Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X) (Fin (2 * n + 1 + 1)) :=
  ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring))).map
    (remodelDiffeomorphRestrictScalars ℝ _ X) (by simp) (by simp [finrank_real_of_complex]; ring)

variable (hτ : τ.IsNondegenerate)

theorem euclideanVolumeOrientation_def :
    euclideanVolumeOrientation hτ =
      ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring))).map
        (remodelDiffeomorphRestrictScalars ℝ _ X) (by simp)
        (by simp [finrank_real_of_complex]; ring) :=
  (rfl)

/-- The identity of `X`, read from `X` to its re-modelled copy, preserves orientation at every
point, from the reindexed symplectic orientation of `τ` to `euclideanVolumeOrientation hτ`. -/
theorem isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation (x : X) :
    ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex
        (finCongr (by ring))).IsOrientationPreservingAt (euclideanVolumeOrientation hτ)
      (remodelHomeomorph _ X) x := by
  rw [← coe_remodelDiffeomorphRestrictScalars ℝ]
  exact Manifold.Orientation.isOrientationPreservingAt_map _ _ _ _ x

/-- The identity of `X`, read from its re-modelled copy to `X`, preserves orientation at every
point, from `euclideanVolumeOrientation hτ` to the reindexed symplectic orientation of `τ`. -/
theorem isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation
    (y : Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X) :
    (euclideanVolumeOrientation hτ).IsOrientationPreservingAt
      ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring)))
      (remodelHomeomorph _ X).symm y := by
  rw [← coe_remodelDiffeomorphRestrictScalars_symm ℝ]
  exact Manifold.Orientation.isOrientationPreservingAt_map_symm _ _ _ _ y

end SymplecticGeometry

end
