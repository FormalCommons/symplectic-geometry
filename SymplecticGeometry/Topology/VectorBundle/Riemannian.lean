/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.VectorBundle.Riemannian

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Trivializations of a continuous Riemannian bundle, read in a Euclidean space

In a continuous Riemannian bundle `E` with finite-dimensional model fibre `F`, the fibre
coordinates of the trivialization at a point `x` are dominated by the bundle norm near `x`, after a
fixed injective continuous linear map from `F` to a Euclidean space
(`exists_injective_norm_trivializationAt_le`). The map is a scaled copy of `toEuclidean`, and the
bound comes from Mathlib's `eventually_norm_trivializationAt_lt`.

Such a map replaces the fibre coordinates, which carry no inner product, by vectors of a Euclidean
space, while losing no information and never increasing the norm near `x`.

The file also compares two Riemannian structures on a bundle whose fibres already carry a
topology. Each defines norms on the fibres for that topology, so the identity of a fibre is a
continuous linear map from one normed fibre to the other, hence bounded, and the two norms are
equivalent on each fibre (`Bundle.RiemannianMetric.exists_pos_norm_le_mul_norm`). No finite
dimension is needed. This lets a statement proved for the norms of one metric be used with those
of another, at the cost of a change of radius.
-/

public section

open Bundle Filter Function Module
open scoped Topology

section Trivialization

variable {B : Type*} (F : Type*) [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- In a continuous Riemannian bundle with finite-dimensional model fibre `F`, there is an
injective continuous linear map `A` from `F` to a Euclidean space such that, for every `y` near
`x` and every `v : E y`, the image under `A` of the fibre coordinates of `v` in the
trivialization at `x` has norm at most `‖v‖`. -/
theorem exists_injective_norm_trivializationAt_le (x : B) :
    ∃ A : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)), Injective A ∧
      ∀ᶠ y in 𝓝 x, ∀ v : E y, ‖A (trivializationAt F E x ⟨y, v⟩).2‖ ≤ ‖v‖ := by
  set e := trivializationAt F E x
  obtain ⟨C, hC, hCev⟩ := eventually_norm_trivializationAt_lt F E x
  set T : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    (toEuclidean : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F))).toContinuousLinearMap
  set c : ℝ := (C * (‖T‖ + 1))⁻¹
  have hc : 0 < c := by positivity
  refine ⟨c • T, ?_, ?_⟩
  · intro v w hvw
    simpa [T, hc.ne'] using hvw
  filter_upwards [hCev, FiberBundle.eventually_mem_baseSet_trivializationAt F E x]
    with y hy hyb v
  have h1 : ‖(e ⟨y, v⟩).2‖ ≤ C * ‖v‖ := by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hyb]
    exact (e.continuousLinearMapAt ℝ y).le_of_opNorm_le hy.le _
  have h2 : ‖(c • T) (e ⟨y, v⟩).2‖ ≤ c * (‖T‖ * (C * ‖v‖)) := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
    gcongr
    exact T.le_opNorm_of_le h1
  have hT : c * (‖T‖ * C) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg T]
  calc ‖(c • T) (e ⟨y, v⟩).2‖ ≤ c * (‖T‖ * C) * ‖v‖ := h2.trans_eq (by ring)
    _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hT

end Trivialization

section Comparison

namespace Bundle.RiemannianMetric

variable {B : Type*} {E : B → Type*}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]

/-- **The norms of two Riemannian structures on a fibre are equivalent.** For two Riemannian
metrics `g₁` and `g₂` on `E` and a point `b`, there is `C > 0` such that the norm of `g₁` of any
`v : E b` is at most `C` times its norm for `g₂`. -/
theorem exists_pos_norm_le_mul_norm (g₁ g₂ : RiemannianMetric E) (b : B) :
    ∃ C > 0, ∀ v : E b, (letI : RiemannianBundle E := ⟨g₁⟩; ‖v‖) ≤
      C * (letI : RiemannianBundle E := ⟨g₂⟩; ‖v‖) := by
  -- Both normed structures induce the topology of `E b`, so the identity is a continuous linear
  -- map between them; the instances are passed by hand since both live on `E b`.
  exact @ContinuousLinearMap.bound ℝ ℝ (E b) (E b)
    (letI : RiemannianBundle E := ⟨g₂⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨g₁⟩; inferInstance) _ _
    (letI : RiemannianBundle E := ⟨g₂⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨g₁⟩; inferInstance) (RingHom.id ℝ) _
    (ContinuousLinearMap.id ℝ (E b))

end Bundle.RiemannianMetric

end Comparison

end
