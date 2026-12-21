/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.StableSubspace
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.ChartChange
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Negative directions of the critical Hessian in a Morse chart

Let `φ` be a Morse chart of `f` at a critical point `x`, with weights `wᵢ` and coordinates `cᵢ`.
Read through the derivative `dφ` of the chart at `x`, the critical Hessian of `f` at `x` is the
diagonal form `v ↦ Σᵢ wᵢ cᵢ(dφ v)²` (`TauCeti.MorseChart.hessianQuadraticForm_extChartAt`). So it
is nonnegative on the vectors whose coordinates of negative weight vanish, since `dφ` sends them
into the stable subspace of `φ`, where Tau Ceti's `TauCeti.MorseChart.sum_weight_mul_coord_sq_pos`
applies. Hence on a subspace `V` of the tangent space at `x` on which the critical Hessian is
negative definite, the derivative of the chart followed by the coordinates of negative weight is
injective.

## Main results

* `TauCeti.MorseChart.injective_negativeCoord_mfderiv_of_criticalHessian_neg`: on a subspace on
  which the critical Hessian is negative definite, `φ.negativeCoord ∘ dφ` is injective.
* `TauCeti.MorseChart.injective_negativeCoord_fderiv_transition_mfderiv_of_criticalHessian_neg`:
  for a second Morse chart `φ'`, so is `φ'.negativeCoord ∘ D ∘ (P + s (1 - P)) ∘ dφ` for
  `s² ≤ 1`, where `D` is the derivative at `0` of the transition map `φ' ∘ φ⁻¹` and `P` the
  projection onto the coordinates of negative weight of `φ`.

## Implementation notes

The proof of the first result is the injectivity step of Tau Ceti's private
`TauCeti.MorseChart.bijective_negativeChangeAt` (in
`TauCeti.Geometry.Manifold.Morse.Stable.ChartChange`), where the negative definite subspace is that
of the vectors of negative weight of a second Morse chart and the derivative is that of the
transition map.

The second result scales the coordinates of nonnegative weight by `s`, which lowers the quadratic
form of the weights, and compares the two charts by Tau Ceti's
`TauCeti.MorseChart.sum_weight_mul_coord_fderiv_transition_sq`, which the library copies in
`SymplecticGeometry.Geometry.Manifold.Morse.Stable.ChartChange`; its injectivity argument is again
that of `TauCeti.MorseChart.bijective_negativeChangeAt`.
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
  -- So the chart vector of `v` lies in the stable subspace of `φ`, where the quadratic form of
  -- the weights is nonnegative.
  refine hneg.not_ge ?_
  set u : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart x v
  rcases eq_or_ne u 0 with hz | hz
  · rw [hz]; simp
  · exact (φ.sum_weight_mul_coord_sq_pos
      (φ.mem_stableSubspace_iff_negativeCoord_eq_zero.2 hv) hz).le

/-- **Deforming the chart change keeps it injective.** Let `φ`, `φ'` be Morse charts at `x`, `D`
the derivative at `0` of the transition map `φ' ∘ φ⁻¹`, and `P` the projection of the model onto
the vectors of negative weight of `φ` along those of nonnegative weight. On a subspace `V` of the
tangent space at `x` on which the critical Hessian of `f` is negative definite, the map
`v ↦ φ'.negativeCoord (D ((P + s (1 - P)) (dφ v)))` is injective for every `s` with `s² ≤ 1`.
For `s = 1` it is `φ'.negativeCoord ∘ dφ'`; for `s = 0` it is `φ.negativeCoord ∘ dφ` followed by
the change of negative coordinates `TauCeti.MorseChart.negativeChange`. -/
theorem injective_negativeCoord_fderiv_transition_mfderiv_of_criticalHessian_neg
    (φ φ' : MorseChart E f x) {V : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hV : ∀ v ∈ V, v ≠ 0 → criticalHessian 𝓘(ℝ, E) f x v v < 0) {s : ℝ} (hs : s ^ 2 ≤ 1) :
    Function.Injective (φ'.negativeCoord ∘ₗ
      (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0).toLinearMap ∘ₗ
      (φ.negativeExtend ∘ₗ φ.negativeCoord +
        s • (LinearMap.id - φ.negativeExtend ∘ₗ φ.negativeCoord)) ∘ₗ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart x).toLinearMap ∘ₗ V.subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv0
  set u : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart x v
  set y : E := φ.negativeExtend (φ.negativeCoord u) + s • (u - φ.negativeExtend (φ.negativeCoord u))
  have hy : φ'.negativeCoord (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 y) = 0 := hv
  -- The Hessian is negative at `v`: it is `Σᵢ wᵢ uᵢ²` in the coordinates `u` of `v` in `φ`.
  have hneg := hV v v.property (by simpa using hv0)
  rw [(criticalHessian_apply_self (v : TangentSpace 𝓘(ℝ, E) x)).trans
    (φ.hessianQuadraticForm_extChartAt _)] at hneg
  -- The image of `y` under the transition has vanishing coordinates of negative weight in `φ'`,
  -- so it lies in the stable subspace of `φ'`, where the quadratic form of `φ'` is nonnegative.
  have hl : 0 ≤ ∑ i, φ'.weight i *
      φ'.coord (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 y) i ^ 2 := by
    rcases eq_or_ne (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 y) 0 with hz | hz
    · rw [hz]; simp
    · exact (φ'.sum_weight_mul_coord_sq_pos
        (φ'.mem_stableSubspace_iff_negativeCoord_eq_zero.2 hy) hz).le
  -- The coordinates of `y` in `φ` are those of `u`, scaled by `s` at the nonnegative weights.
  have hr (i : Fin (Module.finrank ℝ E)) :
      φ.weight i * φ.coord y i ^ 2 ≤ φ.weight i * φ.coord u i ^ 2 := by
    have hyi : φ.coord y i = φ.coord (φ.negativeExtend (φ.negativeCoord u)) i +
        s * (φ.coord u i - φ.coord (φ.negativeExtend (φ.negativeCoord u)) i) := by
      simp [y]
    by_cases hi : φ.weight i < 0
    · rw [hyi, φ.coord_negativeExtend_of_weight_neg _ ⟨i, hi⟩, MorseBottChart.negativeCoord_apply]
      simp
    · rw [hyi, φ.coord_negativeExtend_of_not_weight_neg _ hi, zero_add, sub_zero, mul_pow,
        ← mul_assoc, mul_comm _ (s ^ 2), mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (not_lt.1 hi) (sq_nonneg _)) hs
  have h := φ.sum_weight_mul_coord_fderiv_transition_sq φ' y
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hr i]

end MorseChart

end TauCeti

end
