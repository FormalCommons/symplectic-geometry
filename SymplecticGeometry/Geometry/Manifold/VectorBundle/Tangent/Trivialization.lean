/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Tangent vectors in the trivializations of the tangent bundle

Facts on the coordinates of a tangent vector, and of a linear map into a tangent space, in a
trivialization of the tangent bundle, and the derivative of such coordinates along a curve.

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
* `SymplecticGeometry.hasDerivAt_trivializationAt_sum_apply_add_apply`: along a curve `γ`, the
  fibre coordinate in the trivialization at `γ 0` of `t τ (1, 0) + Φ τ (t τ (0, 1))`, for a field
  `Φ τ` of endomorphisms continuous at `0` in tangent coordinates and a finite sum `t τ` of maps
  `ℝ × ℝ → T_(γ τ) M` whose readings vanish at `0`, has at `0` the derivative given by the
  derivatives of these readings and `Φ 0`, without a term for the motion of `Φ`. The
  trivialization carries `Φ τ` to its expression in tangent coordinates
  (`ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt`), which is applied to
  a sum of readings that vanishes at `0` (`HasFDerivWithinAt.clm_apply_of_eq_zero`). The
  Cauchy–Riemann type operators on cylinders have terms of this form.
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

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **The derivative of `t (1, 0) + Φ (t (0, 1))`, read in a trivialization.** Let `γ` be a curve
in `M` continuous at `0`, `Φ τ` an endomorphism of the tangent space at `γ τ` whose expression in
the tangent coordinates at `γ 0` is continuous at `0`, and `t i τ` finitely many linear maps from
`ℝ × ℝ` to the tangent space at `γ τ`. Suppose that each `t i τ`, read in the trivialization of the
tangent bundle at `γ 0`, vanishes at `τ = 0` and has there the derivative `S i`. Then the fibre
coordinate in that trivialization of `t τ (1, 0) + Φ τ (t τ (0, 1))`, with `t τ = ∑ i, t i τ`, has
at `0` the derivative `S (1, 0) + Φ 0 (S (0, 1))`, with `S = ∑ i, S i`: since the terms vanish at
`0`, the motion of `Φ` does not enter.

Expressions of this form are the terms of the Cauchy–Riemann type operators on cylinders, where
`Φ` is an almost complex structure along the curve. -/
theorem hasDerivAt_trivializationAt_sum_apply_add_apply {ι : Type*} [Fintype ι] {γ : ℝ → M}
    (hγ : ContinuousAt γ 0) (Φ : ∀ τ, TangentSpace I (γ τ) →L[ℝ] TangentSpace I (γ τ))
    (hΦ : ContinuousAt (fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (Φ τ)) 0)
    (t : ι → ∀ τ, (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ))
    (S : ι → (ℝ × ℝ) →L[ℝ] TangentSpace I (γ 0))
    (ht : ∀ i, HasDerivAt (fun τ ↦
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
        LinearMap.toContinuousLinearMap (t i τ)) (S i) 0)
    (ht0 : ∀ i, (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) ∘L
        LinearMap.toContinuousLinearMap (t i 0) = 0) :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0)
        ⟨γ τ, (∑ i, t i τ) (1, 0) + Φ τ ((∑ i, t i τ) (0, 1))⟩).2)
      ((∑ i, S i) (1, 0) + Φ 0 ((∑ i, S i) (0, 1)) : E) 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set Φc : ℝ → E →L[ℝ] E := fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (Φ τ)
  -- On the base set, the fibre coordinate is the reading `T`.
  have hT {τ : ℝ} (hτ : γ τ ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet)
      (Y : TangentSpace I (γ τ)) : (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, Y⟩).2 =
        T (γ τ) Y :=
    ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt_apply_of_mem ℝ hτ Y).symm
  -- The sum of the terms read in the trivialization at `γ 0`.
  set D : ℝ → (ℝ × ℝ) →L[ℝ] E := fun τ ↦ ∑ i, T (γ τ) ∘L LinearMap.toContinuousLinearMap (t i τ)
  have hD : HasDerivAt D (∑ i, S i) 0 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ht i
  have hD0 : D 0 = 0 := Finset.sum_eq_zero fun i _ ↦ ht0 i
  have hD' (r : ℝ × ℝ) : HasDerivAt (fun τ ↦ D τ r) ((∑ i, S i) r) 0 := by
    have h := hD.clm_apply (hasDerivAt_const (0 : ℝ) r)
    rwa [map_zero, add_zero] at h
  have hΦD : HasDerivAt (fun τ ↦ Φc τ (D τ (0, 1))) (Φc 0 ((∑ i, S i) (0, 1))) 0 := by
    have h := hasFDerivWithinAt_univ.1
      ((hD' (0, 1)).hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hΦ.continuousWithinAt
        (by simp [hD0]))
    exact h.hasDerivAt.congr_deriv (congrArg (Φc 0)
      ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans (one_smul ℝ _)))
  -- The sum of the readings is the reading of the sum.
  have hsum (τ : ℝ) (r : ℝ × ℝ) : D τ r = T (γ τ) ((∑ i, t i τ) r) := by
    simp only [D, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, map_sum]
  refine (((hD' (1, 0)).add hΦD).congr_deriv ?_).congr_of_eventuallyEq ?_
  · -- In the tangent coordinates at `γ 0`, `Φ 0` reads as itself.
    exact congrArg _ (congrFun (congrArg DFunLike.coe
      (TauCeti.Manifold.inCoordinates_tangentSpace_self (γ 0) (γ 0) (Φ 0))) _)
  · filter_upwards [ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
      (F₁ := E) (F₂ := E) hγ hγ Φ (fun τ ↦ (∑ i, t i τ) (0, 1)),
      hγ.eventually_mem_baseSet_trivializationAt E (TangentSpace I)] with τ hΦτ hτ
    rw [hT hτ, hT hτ] at hΦτ
    simp only [Pi.add_apply, hsum]
    rw [hT hτ, map_add]
    exact congrArg _ hΦτ.symm

end SymplecticGeometry

end
