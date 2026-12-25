/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Two Riemannian structures give equivalent norms on each fibre

A `Bundle.RiemannianMetric` on a bundle whose fibres already carry a topology defines norms on the
fibres for that topology. So for two such metrics `g₁` and `g₂`, the identity of a fibre is a
continuous linear map from the fibre normed by `g₂` to the fibre normed by `g₁`, hence bounded:
there is `C > 0` with `‖v‖₁ ≤ C * ‖v‖₂` for every `v` in the fibre
(`Bundle.RiemannianMetric.exists_pos_norm_le_mul_norm`). No finite dimension is needed.

This lets a statement proved for the norms of one metric, such as a box measured with a metric
at a point, be used with the norms of another, at the cost of a change of radius.
-/

public section

open Bundle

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

end
