/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Regularity of covariant derivatives along the coordinate lines of a two-parameter family

Let `u : ℝ × ℝ → M` be a two-parameter family of points of a manifold and `ξ z` a tangent vector
at `u z` for each `z`. For fixed `t`, the map `s ↦ u (s, t)` is a curve, and Tau Ceti's
`CovariantDerivative.alongCurve` differentiates `s ↦ ξ (s, t)` along it; similarly in the second
coordinate. This file shows that these covariant derivatives along the coordinate lines depend on
`z` with one derivative less than `z ↦ (u z, ξ z)`, for a connection on `TM` of the matching
class: in particular continuously when `z ↦ (u z, ξ z)` is `C¹` and the connection is `C⁰`.

Along a coordinate line, the covariant derivative is Tau Ceti's covariant derivative
`CovariantDerivative.alongMap` of `ξ` along `u` in the direction `(1, 0)` or `(0, 1)`
(`CovariantDerivative.alongCurve_fst_eq_alongMap` and
`CovariantDerivative.alongCurve_snd_eq_alongMap`, which Tau Ceti keeps `private` and which the
library copies). The regularity is then Tau Ceti's `CovariantDerivative.contMDiffAt_alongMap_apply`
for the constant vector fields `(1, 0)` and `(0, 1)` on `ℝ × ℝ`.

## Main results

* `CovariantDerivative.contMDiff_alongCurve_fst`, `CovariantDerivative.contMDiff_alongCurve_snd`:
  for a `C^n` connection on `TM` and `z ↦ (u z, ξ z)` of class `C^(n + 1)`, the covariant
  derivatives along the coordinate lines are `C^n` as maps into the tangent bundle.
* `CovariantDerivative.continuous_alongCurve_fst`,
  `CovariantDerivative.continuous_alongCurve_snd`: the case `n = 0`, continuity.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)}

section Regularity

variable {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]

/-- For a `C^n` connection on `TM` and a two-parameter family `u` with a tangent field `ξ` along
it such that `z ↦ (u z, ξ z)` is `C^(n + 1)`, the covariant derivative of `ξ` along the first
coordinate lines of `u` is `C^n` in the parameters, as a map into the tangent bundle. -/
theorem contMDiff_alongCurve_fst
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (n + 1) fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n fun z ↦ TotalSpace.mk' E (u z)
      (cov.alongCurve (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) z.1) := by
  -- `u` is the uncurried form `fun z ↦ (fun q r ↦ u (q, r)) z.1 z.2` of a surface, up to the eta
  -- rule for pairs.
  have h (y : ℝ × ℝ) : cov.alongCurve (fun s ↦ u (s, y.2)) (fun s ↦ ξ (s, y.2)) y.1 =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ y (1, 0) :=
    alongCurve_fst_eq_alongMap cov (f := fun q r ↦ u (q, r)) (V := ξ)
      ((hξ y).mdifferentiableAt (by simp))
  simp_rw [h]
  exact fun z ↦ cov.contMDiffAt_alongMap_apply (hξ z)
    (contMDiff_tangentBundle_mk_const ((1, 0) : ℝ × ℝ) z)

/-- For a `C^n` connection on `TM` and a two-parameter family `u` with a tangent field `ξ` along
it such that `z ↦ (u z, ξ z)` is `C^(n + 1)`, the covariant derivative of `ξ` along the second
coordinate lines of `u` is `C^n` in the parameters, as a map into the tangent bundle. -/
theorem contMDiff_alongCurve_snd
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (n + 1) fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n fun z ↦ TotalSpace.mk' E (u z)
      (cov.alongCurve (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) z.2) := by
  -- As in `contMDiff_alongCurve_fst`, `u` is an uncurried surface up to the eta rule for pairs.
  have h (y : ℝ × ℝ) : cov.alongCurve (fun t ↦ u (y.1, t)) (fun t ↦ ξ (y.1, t)) y.2 =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ y (0, 1) :=
    alongCurve_snd_eq_alongMap cov (f := fun q r ↦ u (q, r)) (V := ξ)
      ((hξ y).mdifferentiableAt (by simp))
  simp_rw [h]
  exact fun z ↦ cov.contMDiffAt_alongMap_apply (hξ z)
    (contMDiff_tangentBundle_mk_const ((0, 1) : ℝ × ℝ) z)

end Regularity

variable [ContMDiffCovariantDerivative cov 0]

/-- For a continuous connection on `TM` and a two-parameter family `u` with a tangent field `ξ`
along it such that `z ↦ (u z, ξ z)` is `C¹`, the covariant derivative of `ξ` along the first
coordinate lines of `u` depends continuously on the parameters, as a map into the tangent
bundle. -/
theorem continuous_alongCurve_fst
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    Continuous fun z ↦ (⟨u z, cov.alongCurve (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) z.1⟩ :
      TangentBundle I M) :=
  (cov.contMDiff_alongCurve_fst (n := 0) (by simpa using hξ)).continuous

/-- For a continuous connection on `TM` and a two-parameter family `u` with a tangent field `ξ`
along it such that `z ↦ (u z, ξ z)` is `C¹`, the covariant derivative of `ξ` along the second
coordinate lines of `u` depends continuously on the parameters, as a map into the tangent
bundle. -/
theorem continuous_alongCurve_snd
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    Continuous fun z ↦ (⟨u z, cov.alongCurve (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) z.2⟩ :
      TangentBundle I M) :=
  (cov.contMDiff_alongCurve_snd (n := 0) (by simpa using hξ)).continuous

end CovariantDerivative

end
