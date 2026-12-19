/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign

/-!
# Unstable frames and stable normal coordinates under a change of function

Let `X` be a pseudo-gradient adapted both to `f` and to `g` (`hX` and `hX'`), and let `φ` be a
Morse chart of `f` at `x` such that `g = f + c` on the source of `φ`, so that
`φ.congrAddConst h` is a Morse chart of `g` with the same chart, coordinates and weights. The two
pseudo-gradients have the same flow (`TauCeti.IsAdaptedPseudoGradient.flow_congr`), and Tau
Ceti's constructions of `TauCeti/Geometry/Manifold/Morse/Stable/Frame.lean` use only the flow and
the chart, so they agree for `(hX, φ)` and `(hX', φ.congrAddConst h)`. The comparison map of a
trajectory then changes only in its first component, where the derivative of `f` is replaced by
that of `g`. This is the first step in showing that the signs of the trajectories, hence the
integral Morse complex, do not change when the critical levels are moved without changing the
field, as in Milnor's rearrangement theorem.

## Main results

* `TauCeti.MorseChart.congrAddConst_negativeCoord`, `congrAddConst_negativeExtend` and
  `congrAddConst_linearFlow`: the coordinates of negative weight, their extension by zero and the
  linear flow of `φ.congrAddConst h` are those of `φ`.
* `TauCeti.MorseChart.coord_mfderiv_congrAddConst`: if `X` is linear in `φ`, it is linear in
  `φ.congrAddConst h`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `linearForwardTimes_congrAddConst`, `linearBackwardTimes_congrAddConst`: the times of linear
  forward and backward flow agree.
* `stableNormal_congrAddConst`, `unstableFrame_congrAddConst`: so do the normal coordinates of the
  stable manifold and the frame of the unstable manifold, at their points.
* `trajectoryComparison_congrAddConst`, `snd_comp_trajectoryComparison_congrAddConst`: on a
  trajectory, the comparison map for `g` pairs the derivative of `g` along the unstable frame of
  `f` with the second component of the comparison map for `f`.

The lemmas on the negative coordinates and the stable and unstable data follow the proofs of Tau
Ceti's `TauCeti.MorseChart.pullback_negativeCoord`, `pullback_negativeExtend`,
`TauCeti.IsAdaptedPseudoGradient.stableNormal_pullback_apply` and
`mfderiv_unstableFrame_pullback`, with `φ.congrAddConst h` in place of a pulled-back chart.

## References

* [M. Audin, M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f g : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseChart

variable (φ : MorseChart E f x) {c : ℝ} (h : ∀ y ∈ φ.toChart.source, g y = f y + c)

/-- The coordinates of negative weight of `φ.congrAddConst h` are those of `φ`. -/
@[simp]
theorem congrAddConst_negativeCoord : (φ.congrAddConst h).negativeCoord = φ.negativeCoord := by
  ext v i
  exact (MorseBottChart.negativeCoord_apply _ v i).trans (φ.negativeCoord_apply v i).symm

/-- The extension by zero of the coordinates of negative weight of `φ.congrAddConst h` is that
of `φ`. -/
@[simp]
theorem congrAddConst_negativeExtend :
    (φ.congrAddConst h).negativeExtend = φ.negativeExtend := by
  refine LinearMap.ext fun v ↦ φ.coord.injective (funext fun i ↦ ?_)
  by_cases hi : φ.weight i < 0
  · exact (coord_negativeExtend_of_weight_neg (φ.congrAddConst h) v ⟨i, hi⟩).trans
      (coord_negativeExtend_of_weight_neg φ v ⟨i, hi⟩).symm
  · exact (coord_negativeExtend_of_not_weight_neg (φ.congrAddConst h) v hi).trans
      (coord_negativeExtend_of_not_weight_neg φ v hi).symm

/-- The linear flow of `φ.congrAddConst h` is that of `φ`. -/
@[simp]
theorem congrAddConst_linearFlow : (φ.congrAddConst h).linearFlow = φ.linearFlow := by
  ext t z i
  simp

/-- If `X` is linear in the Morse chart `φ` of `f`, it is linear in the Morse chart
`φ.congrAddConst h` of `g`. -/
theorem coord_mfderiv_congrAddConst
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∀ y ∈ (φ.congrAddConst h).toChart.source,
      (φ.congrAddConst h).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.congrAddConst h).toChart y (X y)) =
        fun i ↦ -((φ.congrAddConst h).weight i *
          (φ.congrAddConst h).coord ((φ.congrAddConst h).toChart y) i) := by
  simpa only [congrAddConst_toChart, congrAddConst_coord, congrAddConst_weight] using hφ

end MorseChart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) (hX' : IsAdaptedPseudoGradient g X)
  (φ : MorseChart E f x) {c : ℝ} (h : ∀ y ∈ φ.toChart.source, g y = f y + c)

/-- The times of linear forward flow of `y` in `φ.congrAddConst h` are those in `φ`. -/
theorem linearForwardTimes_congrAddConst (y : M) :
    hX'.linearForwardTimes (φ.congrAddConst h) y = hX.linearForwardTimes φ y := by
  ext T
  rw [mem_linearForwardTimes, mem_linearForwardTimes, MorseChart.congrAddConst_toChart,
    MorseChart.congrAddConst_coord, MorseChart.congrAddConst_linearFlow, hX.flow_congr hX']

/-- The times of linear backward flow of `y` in `φ.congrAddConst h` are those in `φ`. -/
theorem linearBackwardTimes_congrAddConst (y : M) :
    hX'.linearBackwardTimes (φ.congrAddConst h) y = hX.linearBackwardTimes φ y := by
  ext T
  rw [mem_linearBackwardTimes, mem_linearBackwardTimes, MorseChart.congrAddConst_toChart,
    MorseChart.congrAddConst_coord, MorseChart.congrAddConst_linearFlow, hX.flow_congr hX']

variable {φ}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))

include hφ

/-- **The normal coordinates do not change.** If `X` is linear in `φ`, then at a point `y` of
`W^s(x)` the normal coordinates of the stable manifold in `φ.congrAddConst h`, for `g`, are those
in `φ`, for `f`. -/
theorem stableNormal_congrAddConst {y : M} (hy : y ∈ hX.flow.stableSet x) :
    hX'.stableNormal (φ.congrAddConst h) y = hX.stableNormal φ y := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearForwardTimes hφ hy).exists
  have hT' : T ∈ hX'.linearForwardTimes (φ.congrAddConst h) y := by
    rwa [linearForwardTimes_congrAddConst hX hX']
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [stableNormal_apply (φ.coord_mfderiv_congrAddConst h hφ) hT', stableNormal_apply hφ hT,
    MorseChart.congrAddConst_negativeCoord, MorseChart.congrAddConst_toChart, hX.flow_congr hX']

/-- **The unstable frame does not change.** If `f` is Morse and `X` is linear in `φ`, then at a
point `y` of `W^u(x)` the frame of the unstable manifold in `φ.congrAddConst h`, for `g`, is the
frame in `φ`, for `f`. -/
theorem unstableFrame_congrAddConst (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet x) :
    hX'.unstableFrame (φ.congrAddConst h) y = hX.unstableFrame φ y := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hf hy).exists
  have hT' : T ∈ hX'.linearBackwardTimes (φ.congrAddConst h) y := by
    rwa [linearBackwardTimes_congrAddConst hX hX']
  refine ContinuousLinearMap.ext fun v ↦
    (isInvertible_mfderiv_toChart_comp_flow ((mem_linearBackwardTimes hX φ).1 hT).1).injective ?_
  have h' := mfderiv_unstableFrame (φ.coord_mfderiv_congrAddConst h hφ) hT' v
  rw [MorseChart.congrAddConst_toChart, MorseChart.congrAddConst_negativeExtend,
    ← hX.flow_congr hX'] at h'
  exact h'.trans (mfderiv_unstableFrame hφ hT v).symm

omit hφ

/-- **The comparison map under a change of function.** Let `f` be Morse, `X` linear in Morse
charts `φp` and `φq` of `f` at `p` and `q`, and `g` equal to `f` plus a constant on the source of
each. At a point `y` of `W^u(p) ∩ W^s(q)`, the comparison map for `g` in `φp.congrAddConst hp` and
`φq.congrAddConst hq` sends `v` to the derivative of `g` along the unstable frame of `f` at `y`
on `v`, paired with the normal coordinates of that vector for `f`. -/
theorem trajectoryComparison_congrAddConst (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q} {cp cq : ℝ}
    (hp : ∀ y ∈ φp.toChart.source, g y = f y + cp) (hq : ∀ y ∈ φq.toChart.source, g y = f y + cq)
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX'.trajectoryComparison (φp.congrAddConst hp) (φq.congrAddConst hq) y =
      ((mvfderiv 𝓘(ℝ, E) g y).comp (hX.unstableFrame φp y)).prod
        ((hX.stableNormal φq y).comp (hX.unstableFrame φp y)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [trajectoryComparison_apply, unstableFrame_congrAddConst hX hX' hp hφp hf hy.1,
    stableNormal_congrAddConst hX hX' hq hφq hy.2, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- **The second component of the comparison map does not change.** In the setting of
`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison_congrAddConst`, the comparison maps for `g`
and for `f` have the same normal component. -/
theorem snd_comp_trajectoryComparison_congrAddConst (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q} {cp cq : ℝ}
    (hp : ∀ y ∈ φp.toChart.source, g y = f y + cp) (hq : ∀ y ∈ φq.toChart.source, g y = f y + cq)
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    (ContinuousLinearMap.snd ℝ ℝ _).comp
        (hX'.trajectoryComparison (φp.congrAddConst hp) (φq.congrAddConst hq) y) =
      (ContinuousLinearMap.snd ℝ ℝ _).comp (hX.trajectoryComparison φp φq y) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    trajectoryComparison_congrAddConst hX hX' hf hp hq hφp hφq hy, trajectoryComparison_apply]
  simp

end IsAdaptedPseudoGradient

end TauCeti

end
