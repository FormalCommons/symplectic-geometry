/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.StableSubspace
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Lemma
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Negative directions of the critical Hessian in a Morse chart

Let `φ` be a Morse chart of `f` at a critical point `x`, with weights `wᵢ` and coordinates `cᵢ`.
Read through the derivative `dφ` of the chart at `x`, the critical Hessian of `f` at `x` is the
diagonal form `v ↦ Σᵢ wᵢ cᵢ(dφ v)²` (`TauCeti.MorseChart.hessianQuadraticForm_extChartAt`). So it
is nonnegative on the vectors whose coordinates of negative weight vanish. Hence on a subspace `V`
of the tangent space at `x` on which the critical Hessian is negative definite, the derivative of
the chart followed by the coordinates of negative weight is injective.

## Main results

* `TauCeti.MorseChart.injective_negativeCoord_mfderiv_of_criticalHessian_neg`: on a subspace on
  which the critical Hessian is negative definite, `φ.negativeCoord ∘ dφ` is injective.

## Implementation notes

The proof is the injectivity step of Tau Ceti's private
`TauCeti.MorseChart.bijective_negativeChangeAt` (in
`TauCeti.Geometry.Manifold.Morse.Stable.ChartChange`), where the negative definite subspace is that
of the vectors of negative weight of a second Morse chart and the derivative is that of the
transition map.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {x : M}

/-- On a subspace `V` of the tangent space at `x` on which the critical Hessian of `f` is negative
definite, the derivative at `x` of a Morse chart `φ` at `x`, followed by the coordinates of
negative weight, is injective. -/
theorem injective_negativeCoord_mfderiv_of_criticalHessian_neg (φ : MorseChart E f x)
    {V : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hV : ∀ v ∈ V, v ≠ 0 → criticalHessian 𝓘(ℝ, E) f x v v < 0) :
    Function.Injective (φ.negativeCoord ∘ₗ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart x).toLinearMap ∘ₗ V.subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv0
  -- The Hessian is negative at `v`, but it is `Σᵢ wᵢ zᵢ²` in the coordinates `z` of `v` in the
  -- chart, and the coordinates of negative weight of `v` vanish.
  have hneg := hV v v.property (by simpa using hv0)
  rw [(criticalHessian_apply_self (v : TangentSpace 𝓘(ℝ, E) x)).trans
    (φ.hessianQuadraticForm_extChartAt _)] at hneg
  refine hneg.not_ge (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hi : φ.weight i < 0
  · have hc : φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart x v) i = 0 :=
      (MorseBottChart.negativeCoord_apply _ _ ⟨i, hi⟩).symm.trans (congrFun hv ⟨i, hi⟩)
    rw [hc]
    simp
  · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)

end MorseChart

end TauCeti

end
