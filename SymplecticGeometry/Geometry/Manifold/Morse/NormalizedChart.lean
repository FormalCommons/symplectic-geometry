/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Matrix.DotProduct

/-!
# The first coordinates of a normalized Morse chart

Let `φ` be a Morse chart of `f` at a critical point `x` of Morse index `λ`, and let `ψ` be its
normalized chart (`TauCeti.MorseChart.normalizedChart`), in which
`f = f x - Σ_{j < λ} yⱼ² + Σ_{j ≥ λ} yⱼ²`. For `m ≤ dim M`, the map
`TauCeti.MorseChart.normalizedChartTake` sends a point `y` to the first `m` coordinates of `ψ y`.
When `m = λ` these are the coordinates of negative weight, and the map is the normal coordinate
`ν_x` of the stable manifold of `x` in the chart: where it vanishes on the chart source,
`f y = f x + ‖ψ y‖²`.

The normalized coordinates `TauCeti.MorseChart.normalizedCoord φ` sort the coordinates of `φ` by
weight, negative weights first, and divide them by `√2`. Restricted to the vectors whose
coordinates of positive weight vanish, they identify the space `{i // φ.weight i < 0} → ℝ` of
coordinates of negative weight with `EuclideanSpace ℝ (Fin λ)`. This file names that
identification, through which the first `λ` normalized coordinates read the coordinates of
negative weight of `φ`. It also gives the squared norm of the normalized coordinates, and says
when the normalized coordinates below or from index `λ` vanish.

## Main declarations

* `TauCeti.MorseChart.negativeWeightEquiv`: the `j`-th coordinate of negative weight in the sorted
  order, as an equivalence `Fin λ ≃ {i // φ.weight i < 0}`.
* `TauCeti.MorseChart.negativeNormalizedCoord`: the linear equivalence from the coordinates of
  negative weight onto `EuclideanSpace ℝ (Fin λ)`, with
  `TauCeti.MorseChart.normalizedCoord_negativeExtend`: it is the restriction of the normalized
  coordinates, and `TauCeti.MorseChart.normalizedCoord_symm_piLpExtendByZero`: the same, solved
  for the inverse of the normalized coordinates.
* `TauCeti.MorseChart.norm_normalizedCoord_sq`: the squared norm of the normalized coordinates is
  half the sum of the squares of the coordinates of `φ`.
* `TauCeti.MorseChart.forall_normalizedCoord_eq_zero_iff`: the normalized coordinates of index at
  least `λ` vanish exactly when the coordinates of positive weight do.
* `TauCeti.MorseChart.take_normalizedCoord_manifoldMorseIndex`: the first `λ` normalized
  coordinates of a vector are its coordinates of negative weight, read in
  `EuclideanSpace ℝ (Fin λ)`; so they vanish exactly when those do
  (`TauCeti.MorseChart.take_normalizedCoord_eq_zero_iff`).
* `TauCeti.MorseChart.normalizedChartTake`: the map `y ↦ (ψ y)_{< m}`.
* `TauCeti.MorseChart.normalizedChartTake_manifoldMorseIndex`: when `m = λ`, it sends `y` to the
  coordinates of negative weight of `φ y`, read in `EuclideanSpace ℝ (Fin λ)`.
* `TauCeti.MorseChart.normalizedChartTake_eq_zero_iff`: it vanishes at `y` exactly when the
  first `m` coordinates of `ψ y` do.
* `TauCeti.MorseChart.continuousOn_normalizedChartTake` and
  `TauCeti.MorseChart.mdifferentiableAt_normalizedChartTake`: it is continuous on the chart source,
  and differentiable at each of its points.
* `TauCeti.MorseChart.apply_eq_add_norm_sq_of_normalizedChartTake_eq_zero`: when `m` is the Morse
  index, `f y = f x + ‖ψ y‖²` where the map vanishes on the chart source.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §7.
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

namespace MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseChart E f x)

/-- The `j`-th coordinate of negative weight of a Morse chart of index `k`, for `j < k`, in the
order of `Tuple.sort φ.weight`: the coordinate that `TauCeti.MorseChart.normalizedCoord` puts at
position `j`. -/
noncomputable def negativeWeightEquiv :
    Fin (manifoldMorseIndex 𝓘(ℝ, E) f x) ≃ {i // φ.weight i < 0} :=
  (Fin.castLEquiv manifoldMorseIndex_le_finrank).trans
    ((Tuple.sort φ.weight).subtypeEquiv fun j ↦ by
      rw [weight_sort_apply]; split_ifs with h <;> simp [h])

/-- The `j`-th coordinate of negative weight is the coordinate at position `j` of the sorted
order. -/
@[simp]
theorem coe_negativeWeightEquiv (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :
    (φ.negativeWeightEquiv j : Fin (finrank ℝ E)) =
      Tuple.sort φ.weight (Fin.castLE manifoldMorseIndex_le_finrank j) :=
  (rfl)

/-- The coordinates of negative weight of a Morse chart of index `k`, sorted as in
`TauCeti.MorseChart.normalizedCoord`, divided by `√2` and read in `EuclideanSpace ℝ (Fin k)`. It is
the restriction of the normalized coordinates to the vectors whose coordinates of positive weight
vanish (`TauCeti.MorseChart.normalizedCoord_negativeExtend`). -/
noncomputable def negativeNormalizedCoord :
    ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :=
  (LinearEquiv.funCongrLeft ℝ ℝ φ.negativeWeightEquiv).trans
    ((LinearEquiv.smulOfNeZero ℝ _ (√2)⁻¹ (by positivity)).trans
      (EuclideanSpace.equiv (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) ℝ).symm.toLinearEquiv)

/-- The `j`-th negative normalized coordinate is the `j`-th coordinate of negative weight divided
by `√2`. -/
@[simp]
theorem negativeNormalizedCoord_apply (c : {i // φ.weight i < 0} → ℝ)
    (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :
    φ.negativeNormalizedCoord c j = (√2)⁻¹ * c (φ.negativeWeightEquiv j) := by
  simp [negativeNormalizedCoord, LinearEquiv.funCongrLeft_apply]

/-- **The negative normalized coordinates are induced by the normalized coordinates.** On the
vector whose coordinates of negative weight are `c` and whose other coordinates vanish, the
normalized coordinates are `φ.negativeNormalizedCoord c` extended by zero from the first `k`
coordinates, as in Tau Ceti's Morse cell maps. -/
theorem normalizedCoord_negativeExtend [FiniteDimensional ℝ E] (c : {i // φ.weight i < 0} → ℝ) :
    φ.normalizedCoord (φ.negativeExtend c) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb manifoldMorseIndex_le_finrank)
        (φ.negativeNormalizedCoord c) := by
  ext i
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply, normalizedCoord_apply]
  split_ifs with h
  · rw [negativeNormalizedCoord_apply]
    congr 1
    exact φ.coord_negativeExtend_of_weight_neg c (φ.negativeWeightEquiv ⟨i, h⟩)
  · rw [φ.coord_negativeExtend_of_not_weight_neg c (by rw [weight_sort_apply]; simp [h]),
      mul_zero]

/-- The inverse of the normalized coordinates of a Morse chart of index `k`, on the vector `v`
of `ℝᵏ` extended by zero, is the vector whose coordinates of negative weight are those of the
inverse of the negative normalized coordinates on `v`, and whose other coordinates vanish. -/
theorem normalizedCoord_symm_piLpExtendByZero [FiniteDimensional ℝ E]
    (v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) :
    φ.normalizedCoord.symm
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb manifoldMorseIndex_le_finrank) v) =
      φ.negativeExtend (φ.negativeNormalizedCoord.symm v) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, normalizedCoord_negativeExtend,
    LinearEquiv.apply_symm_apply]

variable [FiniteDimensional ℝ E]

/-- The squared norm of the normalized coordinates is half the sum of the squares of the
coordinates of the Morse chart. -/
theorem norm_normalizedCoord_sq (v : E) :
    ‖φ.normalizedCoord v‖ ^ 2 = 2⁻¹ * ∑ i, φ.coord v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_normalizedCoord, Matrix.dotProduct_self_eq_sum_sq]

/-- The normalized coordinates of index at least the Morse index vanish exactly when the
coordinates of positive weight do. -/
theorem forall_normalizedCoord_eq_zero_iff (v : E) :
    (∀ k : Fin (finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ k.val →
        φ.normalizedCoord v k = 0) ↔
      ∀ i, ¬φ.weight i < 0 → φ.coord v i = 0 := by
  have hw (k : Fin (finrank ℝ E)) :
      ¬φ.weight (Tuple.sort φ.weight k) < 0 ↔ manifoldMorseIndex 𝓘(ℝ, E) f x ≤ k.val := by
    rw [φ.weight_sort_apply]
    split_ifs with h <;> norm_num <;> omega
  simp only [normalizedCoord_apply, mul_eq_zero, inv_eq_zero, Real.sqrt_eq_zero',
    show ¬(2 : ℝ) ≤ 0 by norm_num, false_or]
  refine ⟨fun H i hi ↦ ?_, fun H k hk ↦ H _ ((hw k).2 hk)⟩
  have hi' : Tuple.sort φ.weight ((Tuple.sort φ.weight).symm i) = i :=
    (Tuple.sort φ.weight).apply_symm_apply i
  rw [← hi'] at hi ⊢
  exact H _ ((hw _).1 hi)

/-- The first `k` normalized coordinates of a vector `v`, `k` being the Morse index, are its
coordinates of negative weight read in `ℝᵏ` by `φ.negativeNormalizedCoord`. -/
theorem take_normalizedCoord_manifoldMorseIndex (v : E) :
    EuclideanSpace.take manifoldMorseIndex_le_finrank (φ.normalizedCoord v) =
      φ.negativeNormalizedCoord (φ.negativeCoord v) := by
  ext j
  rw [EuclideanSpace.take_apply, normalizedCoord_apply, negativeNormalizedCoord_apply,
    φ.negativeCoord_apply, coe_negativeWeightEquiv]

/-- When the Morse index is `m`, the first `m` normalized coordinates of a vector vanish exactly
when its coordinates of negative weight do. -/
theorem take_normalizedCoord_eq_zero_iff {m : ℕ} (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m)
    (hmE : m ≤ finrank ℝ E) (v : E) :
    EuclideanSpace.take hmE (φ.normalizedCoord v) = 0 ↔
      ∀ i, φ.weight i < 0 → φ.coord v i = 0 := by
  subst hm
  rw [take_normalizedCoord_manifoldMorseIndex, LinearEquiv.map_eq_zero_iff, funext_iff,
    Subtype.forall]
  simp [MorseBottChart.negativeCoord_apply]

variable {m : ℕ} (hm : m ≤ finrank ℝ E)

/-- The first `m` coordinates of the normalized chart of a Morse chart `φ`, for `m ≤ dim M`. When
`m` is the Morse index of the critical point, these are the coordinates of negative weight
(`TauCeti.MorseChart.normalizedChartTake_manifoldMorseIndex`). The map is meaningful on the source
of the chart. -/
def normalizedChartTake (y : M) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.take hm (φ.normalizedChart y)

theorem normalizedChartTake_def (y : M) :
    φ.normalizedChartTake hm y = EuclideanSpace.take hm (φ.normalizedChart y) :=
  (rfl)

@[simp]
theorem normalizedChartTake_apply (y : M) (j : Fin m) :
    φ.normalizedChartTake hm y j = φ.normalizedChart y (Fin.castLE hm j) := by
  rw [normalizedChartTake_def, EuclideanSpace.take_apply]

/-- **The first normalized coordinates are those of negative weight.** When `m` is the Morse
index `k` of `x`, the first `m` normalized coordinates of a point `y` are its coordinates of
negative weight in the chart `φ`, read in `ℝᵏ` by `φ.negativeNormalizedCoord`. -/
theorem normalizedChartTake_manifoldMorseIndex (y : M) :
    φ.normalizedChartTake manifoldMorseIndex_le_finrank y =
      φ.negativeNormalizedCoord (φ.negativeCoord (φ.toChart y)) := by
  rw [normalizedChartTake_def, normalizedChart_apply, take_normalizedCoord_manifoldMorseIndex]

/-- The first `m` normalized coordinates vanish at `y` exactly when the coordinates of `ψ y` of
index below `m` vanish. -/
theorem normalizedChartTake_eq_zero_iff {y : M} :
    φ.normalizedChartTake hm y = 0 ↔
      ∀ j : Fin (finrank ℝ E), j.val < m → φ.normalizedChart y j = 0 :=
  EuclideanSpace.take_eq_zero_iff hm

/-- The first `m` normalized coordinates vanish at the critical point, the centre of the chart. -/
@[simp]
theorem normalizedChartTake_self : φ.normalizedChartTake hm x = 0 := by
  rw [normalizedChartTake_def, normalizedChart_apply_self, EuclideanSpace.take_zero]

/-- The first `m` normalized coordinates are continuous on the source of the chart. -/
theorem continuousOn_normalizedChartTake :
    ContinuousOn (φ.normalizedChartTake hm) φ.toChart.source := by
  rw [show φ.normalizedChartTake hm = _ from funext (φ.normalizedChartTake_def hm),
    ← normalizedChart_source]
  exact (EuclideanSpace.continuous_take hm).comp_continuousOn
    φ.normalizedChart.toOpenPartialHomeomorph.continuousOn

/-- The first `m` normalized coordinates are differentiable at every point of the source of the
chart. -/
theorem mdifferentiableAt_normalizedChartTake {y : M} (hy : y ∈ φ.toChart.source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (φ.normalizedChartTake hm) y := by
  have htake : ContDiff ℝ 1 (EuclideanSpace.take (𝕜 := ℝ) hm) := by
    rw [contDiff_piLp]
    intro i
    simp only [EuclideanSpace.take_apply]
    fun_prop
  have hν : φ.normalizedChartTake hm = (EuclideanSpace.take hm ∘ φ.normalizedCoord) ∘ φ.toChart :=
    funext fun z ↦ by
      rw [normalizedChartTake_def, normalizedChart_apply, Function.comp_apply, Function.comp_apply]
  rw [hν]
  exact ((htake.differentiable one_ne_zero).comp φ.normalizedCoord.differentiable _
    ).mdifferentiableAt.comp y (φ.mdifferentiableAt_toChart hy)

/-- **`f` on the stable coordinate plane of a normalized chart.** When the Morse index of `x` is
`m` and the first `m` normalized coordinates vanish at a point `y` of the chart source, `f y` is
the critical value plus the square of the norm of the normalized chart at `y`. -/
theorem apply_eq_add_norm_sq_of_normalizedChartTake_eq_zero
    (hmx : manifoldMorseIndex 𝓘(ℝ, E) f x = m) {y : M} (hy : y ∈ φ.toChart.source)
    (h0 : φ.normalizedChartTake hm y = 0) :
    f y = f x + ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, EuclideanSpace.real_norm_sq_eq]
  refine congrArg (f x + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · rw [(φ.normalizedChartTake_eq_zero_iff hm).1 h0 j (hmx ▸ hj)]
    ring
  · rw [one_mul]

end MorseChart

end TauCeti

end
