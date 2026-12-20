/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.Frame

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
* `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_le_ker_mfderiv_normalizedChartTake` and
  `TauCeti.IsAdaptedPseudoGradient.map_ker_mvfderiv_mfderiv_normalizedChartTake_eq_top`: at a
  point `y` of `W^s(x)` of which `0` is a time of linear forward flow, `dν_y` vanishes on the span
  of the tangent cone of `W^s(x)` at `y` and maps `ker df_y` onto `ℝᵏ`. These give the two
  conditions that
  `TauCeti.IsAdaptedPseudoGradient.bijective_comp_mfderiv_pushedMorseCellMap_subtype` asks of a
  linear map.
* `TauCeti.IsAdaptedPseudoGradient.mdifferentiableAt_normalizedChartTake` and
  `TauCeti.IsAdaptedPseudoGradient.normalizedChartTake_eq_zero_of_mem_stableSet`: at such a point
  `y`, `ν` is differentiable, and it vanishes when `y ∈ W^s(x)`.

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

/-- The differential of the normalized negative coordinates on a vector, at a point `y` of which
`0` is a time of linear forward flow in `φ`: the stable normal coordinates of the vector, read in
`ℝᵏ` by `φ.negativeNormalizedCoord`. -/
theorem mfderiv_normalizedChartTake_apply {y : M} (hy : 0 ∈ hX.linearForwardTimes φ y)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        (φ.normalizedChartTake (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)))
        y : E →L[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) v =
      φ.negativeNormalizedCoord (hX.stableNormal φ y v) := by
  rw [mfderiv_normalizedChartTake hφ hy]
  -- `ContinuousLinearMap.comp_apply` does not rewrite here: the composite is a map into `ℝᵏ`,
  -- while the differential takes values in a tangent space that is only definitionally `ℝᵏ`.
  rfl

/-- **The normalized negative coordinates kill the tangent space of the stable manifold.** Let `ν`
be the first `k` normalized coordinates of `φ`, `k` the Morse index of `x`. At a point `y` of
`W^s(x)` of which `0` is a time of linear forward flow in `φ`, the differential of `ν` at `y`
vanishes on the span of the tangent cone of `W^s(x)` at `y`. -/
theorem span_mtangentConeAt_le_ker_mfderiv_normalizedChartTake {y : M}
    (hys : y ∈ hX.flow.stableSet x) (hy : 0 ∈ hX.linearForwardTimes φ y) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet x) y) ≤
      LinearMap.ker ((mfderiv 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        (φ.normalizedChartTake (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)))
        y).toLinearMap : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) := by
  intro v hv
  have h := mfderiv_normalizedChartTake_apply hφ hy v
  rw [(stableNormal_eq_zero_iff hφ hys v).2 hv, map_zero] at h
  -- The kernel in the statement is that of the differential seen as a map `E →ₗ[ℝ] ℝᵏ`, whose
  -- source and target are only definitionally the tangent spaces, so neither `rw` nor
  -- `LinearMap.mem_ker` can be applied to it; membership in it is `h` by definition.
  exact h

/-- **The normalized negative coordinates map the level onto `ℝᵏ`.** Let `ν` be the first `k`
normalized coordinates of `φ`, `k` the Morse index of `x`. At a point `y` of `W^s(x)` of which `0`
is a time of linear forward flow in `φ`, the differential of `ν` at `y` maps the kernel of `df_y`
onto `ℝᵏ`. -/
theorem map_ker_mvfderiv_mfderiv_normalizedChartTake_eq_top {y : M}
    (hys : y ∈ hX.flow.stableSet x) (hy : 0 ∈ hX.linearForwardTimes φ y) :
    ((mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E).map ((mfderiv 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        (φ.normalizedChartTake (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)))
        y).toLinearMap : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) =
      ⊤ := by
  rw [eq_top_iff]
  rintro w -
  obtain ⟨u, rfl⟩ := φ.negativeNormalizedCoord.surjective w
  obtain ⟨v, hv, rfl⟩ := (hX.map_ker_mvfderiv_stableNormal_eq_top hφ hys).ge
    (Submodule.mem_top (x := u))
  refine ⟨v, hv, ?_⟩
  rw [ContinuousLinearMap.coe_coe, mfderiv_normalizedChartTake_apply hφ hy,
    ContinuousLinearMap.coe_coe]

omit hφ in
/-- **The normalized negative coordinates are differentiable along linear forward orbits.** At a
point `y` of which `0` is a time of linear forward flow in `φ`, the first `m` normalized
coordinates of `φ`, `m` the Morse index of `x`, are differentiable. -/
theorem mdifferentiableAt_normalizedChartTake {m : ℕ} (hm : m ≤ Module.finrank ℝ E)
    (hmx : manifoldMorseIndex 𝓘(ℝ, E) f x = m) {y : M} (hy : 0 ∈ hX.linearForwardTimes φ y) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (φ.normalizedChartTake hm) y := by
  subst hmx
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y := by
    have h := (contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hy).mdifferentiableAt
      one_ne_zero
    rwa [Flow.map_zero, Function.comp_id] at h
  set L : E →L[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :=
    (φ.negativeNormalizedCoord.toContinuousLinearEquiv : ({i // φ.weight i < 0} → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))).comp
      (LinearMap.toContinuousLinearMap φ.negativeCoord)
  have hν : φ.normalizedChartTake hm = L ∘ φ.toChart :=
    funext fun z ↦ φ.normalizedChartTake_manifoldMorseIndex z
  rw [hν]
  exact L.mdifferentiableAt.comp y hd

/-- **The normalized negative coordinates vanish on the stable manifold along linear forward
orbits.** At a point `y` of `W^s(x)` of which `0` is a time of linear forward flow in `φ`, the
first `m` normalized coordinates of `φ`, `m` the Morse index of `x`, vanish. -/
theorem normalizedChartTake_eq_zero_of_mem_stableSet {m : ℕ} (hm : m ≤ Module.finrank ℝ E)
    (hmx : manifoldMorseIndex 𝓘(ℝ, E) f x = m) {y : M} (hys : y ∈ hX.flow.stableSet x)
    (hy : 0 ∈ hX.linearForwardTimes φ y) :
    φ.normalizedChartTake hm y = 0 := by
  subst hmx
  have h := negativeCoord_toChart_flow_eq_zero_of_mem_stableSet hφ hys hy
  rw [Flow.map_zero, id_eq] at h
  rw [φ.normalizedChartTake_manifoldMorseIndex, h, map_zero]

end IsAdaptedPseudoGradient

end TauCeti

end
