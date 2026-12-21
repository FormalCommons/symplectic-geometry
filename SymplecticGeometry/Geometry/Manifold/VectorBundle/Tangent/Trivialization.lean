/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Tangent vectors in the trivializations of the tangent bundle

Facts on the coordinates of a tangent vector, and of a linear map into a tangent space, in a
trivialization of the tangent bundle.

* `TangentBundle.trivializationAt_apply_self_snd`: in the trivialization at its own base point,
  a tangent vector `v` at `x` has coordinate vector `v`. This is the fibre version of Tau Ceti's
  `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self`, and the converse direction of
  Tau Ceti's `TangentBundle.trivializationAt_symm_apply_self`.
* `TangentBundle.mfderivWithin_extChartAt_symm_trivializationAt_snd`: for `x` in the chart at
  `x₀`, the derivative of the inverse chart at `x₀`, taken at the chart point of `x`, sends the
  coordinate vector of `v` in the trivialization at `x₀` back to `v`. It is Mathlib's
  `TangentBundle.symmL_trivializationAt` applied to a vector.
* `TangentBundle.trivializationAt_hom_trivial_snd` and
  `TangentBundle.symmL_trivializationAt_hom_trivial_apply`: the trivialization at `y` of the bundle
  of continuous linear maps from a trivial bundle with fibre `F` to the tangent bundle, and its
  inverse, over a point of the chart at `y`: they compose a map with the derivative of the
  extended chart at `y`, and with the inverse of that derivative.
-/

public section

open Set Bundle
open scoped Manifold

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- In the trivialization of the tangent bundle at `x`, a tangent vector `v` at `x` has
coordinate vector `v`. -/
@[simp]
theorem trivializationAt_apply_self_snd (x : M) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x ⟨x, v⟩).2 = v :=
  ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (FiberBundle.mem_baseSet_trivializationAt' x) v).symm.trans
    (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x v)

/-- Let `x` be in the source of the chart at `x₀`. The derivative of the inverse of the extended
chart at `x₀`, at the chart point of `x`, sends the coordinate vector of a tangent vector `v` at
`x` in the trivialization at `x₀` to `v`. -/
theorem mfderivWithin_extChartAt_symm_trivializationAt_snd {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) (v : TangentSpace I x) :
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x)
      (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 = v :=
  (congrArg (fun L : E →L[𝕜] E ↦ L (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2)
    (symmL_trivializationAt (I := I) hx)).symm.trans ((Trivialization.symmL_apply _ hx _).trans
      (Trivialization.symm_apply_apply_mk (trivializationAt E (TangentSpace I) x₀) hx v))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The trivialization at `y` of the bundle of continuous linear maps from a trivial bundle to the
tangent bundle sends a map `φ : F →L[𝕜] T_x M` over a point `x` of the chart at `y` to its
composite with the derivative of the extended chart at `y`. -/
theorem trivializationAt_hom_trivial_snd (y : M) {x : M} (hx : x ∈ (chartAt H y).source)
    (φ : F →L[𝕜] TangentSpace I x) :
    (trivializationAt (F →L[𝕜] E) (fun x ↦ Trivial M F x →L[𝕜] TangentSpace I x) y
      ⟨x, φ⟩).2 = ((mfderiv I 𝓘(𝕜, E) (extChartAt I y) x).comp φ : F →L[𝕜] E) := by
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    continuousLinearMapAt_trivializationAt hx]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.symmL_trivialization]
  -- What is left is `ContinuousLinearMap.comp_id`, up to the identification of `Trivial M F x`
  -- and `T_{extChartAt I y x} E` with `F` and `E`, which `simp` does not see.
  rfl

/-- The inverse trivialization at `y` of the bundle of continuous linear maps from a trivial
bundle to the tangent bundle, over a point `x` of the chart at `y`, composes with the inverse of
the derivative of the extended chart at `y`. -/
theorem symmL_trivializationAt_hom_trivial_apply (y : M) {x : M}
    (hx : x ∈ (chartAt H y).source) (φ : F →L[𝕜] E) :
    (trivializationAt (F →L[𝕜] E) (fun x ↦ Trivial M F x →L[𝕜] TangentSpace I x) y).symmL
      𝕜 x φ = (mfderiv I 𝓘(𝕜, E) (extChartAt I y) x).inverse.comp φ := by
  set e := trivializationAt (F →L[𝕜] E) (fun x ↦ Trivial M F x →L[𝕜] TangentSpace I x) y
  have hb : x ∈ e.baseSet := by simpa [e] using hx
  have h : e.continuousLinearMapAt 𝕜 x
      ((mfderiv I 𝓘(𝕜, E) (extChartAt I y) x).inverse.comp φ) = φ := by
    rw [e.continuousLinearMapAt_apply_of_mem 𝕜 hb, trivializationAt_hom_trivial_snd y hx]
    ext v
    exact (isInvertible_mfderiv_extChartAt (by simpa using hx)).self_apply_inverse _
  conv_lhs => rw [← h]
  exact e.symmL_continuousLinearMapAt hb _

end TangentBundle

end
