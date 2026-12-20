/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign

/-!
# The normalized negative coordinates and the stable normal coordinates

Let `φ` be a Morse chart of `f` at a critical point `x` of Morse index `k`, in which the
pseudo-gradient `X` is linear, and let `ν = φ.normalizedChartTake _ : M → ℝᵏ` be the first `k`
normalized coordinates, those of negative weight. Tau Ceti's stable normal coordinates
`hX.stableNormal φ y : T_y M → ({i // φ.weight i < 0} → ℝ)` describe the normal space of the
stable manifold `W^s(x)` at a point `y` of it. This file shows that they are the differential of
`ν`, read through the identification `φ.negativeNormalizedCoord` of the coordinates of negative
weight with `ℝᵏ`: wherever `0` is a time of linear forward flow of `y` in the chart,

`dν_y = φ.negativeNormalizedCoord ∘ hX.stableNormal φ y`,

and at any time `T` of linear forward flow of `y` the same holds for `ν ∘ Φ_T`, with the factor
`e^{-T}`. Every point of `W^s(x)` has such times.

## Main declarations

* `TauCeti.MorseChart.normalizedChartTake_manifoldMorseIndex`: the first `k` normalized
  coordinates are the coordinates of negative weight of the chart, read in `ℝᵏ`.
* `TauCeti.IsAdaptedPseudoGradient.negativeNormalizedCoord_comp_stableNormal`: at a time `T` of
  linear forward flow of `y`, the stable normal coordinates at `y`, read in `ℝᵏ`, are `e^{-T}`
  times the differential of `ν ∘ Φ_T` at `y`.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_normalizedChartTake`: when `0` is such a time, the
  differential of `ν` at `y` is `φ.negativeNormalizedCoord ∘ hX.stableNormal φ y`.

Hutchings (§2.3) orients the spaces of flow lines by comparing the tangent space of an unstable
manifold with the normal space of a stable manifold. This file expresses that normal space, in the
coordinates of Tau Ceti, by the differential of the normalized negative coordinates of a Morse
chart.

## References

* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace MorseChart

variable {f : M → ℝ} {x : M} (φ : MorseChart E f x)

/-- **The first normalized coordinates are those of negative weight.** When `m` is the Morse
index `k` of `x`, the first `m` normalized coordinates of a point `y` are its coordinates of
negative weight in the chart `φ`, read in `ℝᵏ` by `φ.negativeNormalizedCoord`. -/
theorem normalizedChartTake_manifoldMorseIndex (y : M) :
    φ.normalizedChartTake manifoldMorseIndex_le_finrank y =
      φ.negativeNormalizedCoord (φ.negativeCoord (φ.toChart y)) := by
  ext j
  rw [normalizedChartTake_apply, normalizedChart_apply, normalizedCoord_apply,
    negativeNormalizedCoord_apply, φ.negativeCoord_apply, coe_negativeWeightEquiv]

end MorseChart

namespace IsAdaptedPseudoGradient

variable {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {hX : IsAdaptedPseudoGradient f X} {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- **The stable normal coordinates through the normalized chart, at a time of linear flow.** Let
`ν` be the first `k` normalized coordinates of `φ`, `k` the Morse index of `x`. If `T` is a time of
linear forward flow of `y` in `φ`, the stable normal coordinates at `y`, read in `ℝᵏ` by
`φ.negativeNormalizedCoord`, are `e^{-T}` times the differential of `ν ∘ Φ_T` at `y`. Every point
of `W^s(x)` has such times (`TauCeti.IsAdaptedPseudoGradient.eventually_mem_linearForwardTimes`). -/
theorem negativeNormalizedCoord_comp_stableNormal {y : M} {T : ℝ}
    (hT : T ∈ hX.linearForwardTimes φ y) :
    (φ.negativeNormalizedCoord.toContinuousLinearEquiv : ({i // φ.weight i < 0} → ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))).comp (hX.stableNormal φ y) =
      Real.exp (-T) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        (φ.normalizedChartTake (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)) ∘
          hX.flow T) y := by
  set L : E →L[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :=
    (φ.negativeNormalizedCoord.toContinuousLinearEquiv : _ →L[ℝ] _).comp
      (LinearMap.toContinuousLinearMap φ.negativeCoord)
  have hν : φ.normalizedChartTake manifoldMorseIndex_le_finrank ∘ hX.flow T =
      L ∘ (φ.toChart ∘ hX.flow T) :=
    funext fun z ↦ φ.normalizedChartTake_manifoldMorseIndex _
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.toChart ∘ hX.flow T) y :=
    (contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hT).mdifferentiableAt
      one_ne_zero
  have hs : hX.stableNormal φ y = Real.exp (-T) •
      (LinearMap.toContinuousLinearMap φ.negativeCoord).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.toChart ∘ hX.flow T) y) :=
    -- `stableNormal_apply` is this equality applied to a vector; `rw` cannot unfold the
    -- application, since the tangent spaces in the differential are only definitionally `E`.
    ContinuousLinearMap.ext (stableNormal_apply hφ hT)
  rw [hν, mfderiv_comp y L.mdifferentiableAt hd, L.mfderiv_eq, hs, ContinuousLinearMap.comp_smul]
  exact congrArg _ (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- **The differential of the normalized negative coordinates.** Let `ν` be the first `k`
normalized coordinates of `φ`, `k` the Morse index of `x`. At a point `y` of which `0` is a time of
linear forward flow in `φ`, the differential of `ν` at `y` is the stable normal coordinates at `y`
followed by `φ.negativeNormalizedCoord`. Near `x`, every point of `W^s(x)` is such a point
(`TauCeti.IsAdaptedPseudoGradient.exists_isOpen_forall_zero_mem_linearForwardTimes`). -/
theorem mfderiv_normalizedChartTake {y : M} (hy : 0 ∈ hX.linearForwardTimes φ y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        (φ.normalizedChartTake (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)))
        y =
      (φ.negativeNormalizedCoord.toContinuousLinearEquiv : ({i // φ.weight i < 0} → ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))).comp (hX.stableNormal φ y) := by
  rw [negativeNormalizedCoord_comp_stableNormal hφ hy, neg_zero, Real.exp_zero, one_smul,
    Flow.map_zero, Function.comp_id]

end IsAdaptedPseudoGradient

end TauCeti

end
