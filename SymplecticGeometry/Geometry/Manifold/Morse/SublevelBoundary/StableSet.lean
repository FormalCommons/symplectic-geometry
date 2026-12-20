/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableDisc
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalDegree
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Local

/-!
# The stable set of a critical point of a band below `c + ε`

Let `X` be a pseudo-gradient adapted to `f`, with orientation data
`𝔬 : TauCeti.MorseOrientation f X`, so that `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in each Morse
chart of `𝔬`. Let `D : 𝔬.BandCellChoice a b c` be choices of width `ε`, and `q` a critical point
of index `m` on the level `c`. In `M_{c+ε} = {f ≤ c + ε}`, the stable set `W^s(q)` of the flow of
`X` is the stable disc `S_q` of `q`
(`TauCeti.MorseOrientation.BandCellChoice.stableSet_inter_sublevel_eq_stableDisc`).

## Main declarations

* `TauCeti.MorseOrientation.BandCellChoice.flow_chart_symm_smul`: where `ν_q` vanishes, the
  flow at time `t` is the dilation by `e^{-t}` in the chart `D.chart q`, as long as the dilated
  points stay in the closed ball of radius `√(2ε)`. It is
  `TauCeti.IsAdaptedPseudoGradient.flow_normalizedChart_symm_smul` for the band's chart.
* `TauCeti.MorseOrientation.BandCellChoice.stableDisc_subset_stableSet`: `S_q ⊆ W^s(q)`.
* `TauCeti.MorseOrientation.BandCellChoice.stableSet_inter_sublevel_subset_stableDisc`:
  `W^s(q) ∩ M_{c+ε} ⊆ S_q`.
* `TauCeti.MorseOrientation.BandCellChoice.stableSet_inter_sublevel_eq_stableDisc`:
  `W^s(q) ∩ M_{c+ε} = S_q`.
* `TauCeti.MorseOrientation.BandCellChoice.mem_stableDiscNeighborhood_and_normalMap_eq_zero_iff`:
  for the attaching sphere `σ_d` of a point `p` pushed down to a level `d ≤ c + ε`, the zeros of
  the normal map `ν_q ∘ σ_d` among the points that `σ_d` sends into `V_q` are exactly the points
  that `σ_d` sends into `W^s(q)`.
* `TauCeti.MorseOrientation.BandCellChoice.zero_mem_linearForwardTimes_of_mem_stableDisc`:
  every point of `S_q` has `0` as a time of linear forward flow in the Morse chart of `𝔬` at
  `q`, and so has every point of `W^s(q) ∩ M_{c+ε}`
  (`TauCeti.MorseOrientation.BandCellChoice.zero_mem_linearForwardTimes_of_mem_stableSet`).

## The argument

For `W^s(q) ∩ M_{c+ε} ⊆ S_q`, follow a point `y` of `W^s(q)` forward, to a time `T` at which it
lies in the small ball on which `W^s(q)` is the zero set of `ν_q`
(`TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero`),
at a point with chart coordinates `v`. Flowing back from there for a time `s` gives the point with
coordinates `e^s v` while `e^s ‖v‖ ≤ √(2ε)`. If `e^T ‖v‖` were at least `√(2ε)`, the backward
orbit would meet the sphere of radius `√(2ε)` at some time `s ≤ T`, where `f = c + 2ε`; but that
point is the image of `y` at time `T - s ≥ 0`, where `f ≤ f y ≤ c + ε`. So `y` has coordinates
`e^T v`, of norm less than `√(2ε)`, and lies in `V_q` where `ν_q` vanishes, which is `S_q`
(`TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood_inter_preimage_zero`).

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §§3 and 7.
-/

public section

noncomputable section

open Filter Function Metric Set Module Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X} {a b c : ℝ}

namespace MorseOrientation.BandCellChoice

variable (D : 𝔬.BandCellChoice a b c) {m : ℕ}
  (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
  (hX : IsAdaptedPseudoGradient f X)

/-- **The flow on the zero set of `ν_q` is a dilation in the chart.** Let `v` be a vector whose
first `m` coordinates vanish. If `‖v‖ ≤ √(2ε)` and `e^{-t} ‖v‖ ≤ √(2ε)`, then the flow of `X` at
time `t` sends the point with chart coordinates `v` to the point with chart coordinates
`e^{-t} v`. -/
theorem flow_chart_symm_smul {v : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hv : EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) v = 0) {t : ℝ}
    (h1 : ‖v‖ ≤ √(2 * D.ε)) (h2 : Real.exp (-t) * ‖v‖ ≤ √(2 * D.ε)) :
    hX.flow t ((D.chart q.val).toPartialEquiv.symm v) =
      (D.chart q.val).toPartialEquiv.symm (Real.exp (-t) • v) := by
  rw [coe_chart_symm]
  refine hX.flow_normalizedChart_symm_smul (𝔬.chart q.val) (𝔬.coord_mfderiv_chart q.val)
    q.property _ hv fun s hs ↦ (D.closedBall_subset q.val (mem_closedBall_zero_iff.2 ?_)).1
  rw [norm_smul_of_nonneg (Real.exp_pos _).le]
  rcases mem_uIcc.1 hs with ⟨h, -⟩ | ⟨h, -⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans h1
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)).trans h2

/-- **The stable disc lies in the stable set.** Every point of the stable disc `S_q` flows to `q`
under the flow of `X`. -/
theorem stableDisc_subset_stableSet : D.stableDisc q ⊆ hX.flow.stableSet q := by
  intro y hy
  obtain ⟨hys, h0, hr⟩ := (D.mem_stableDisc_iff q).1 hy
  have hv := (D.negativeCoord_eq_take q y).symm.trans h0
  have h1 : ‖D.chart q.val y‖ ≤ √(2 * D.ε) :=
    hr.trans (Real.sqrt_le_sqrt (by linarith [D.ε_pos]))
  have hq : (D.chart q.val).toPartialEquiv.symm 0 = q := by
    rw [← D.chart q.val |>.toPartialEquiv.left_inv (D.mem_chart_source q.val), coe_chart,
      MorseChart.normalizedChart_apply_self]
  have hlim : Tendsto (fun t : ℝ ↦ (D.chart q.val).toPartialEquiv.symm
      (Real.exp (-t) • D.chart q.val y)) atTop (𝓝 q) := by
    have hc := (D.chart q.val).toOpenPartialHomeomorph.continuousAt_symm
      (D.closedBall_subset_chart_target q.val (mem_closedBall_self (Real.sqrt_nonneg _)))
    have ht : Tendsto (fun t : ℝ ↦ Real.exp (-t) • D.chart q.val y) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (D.chart q.val y)
    rw [← hq]
    exact hc.tendsto.comp ht
  rw [← (D.chart q.val).toPartialEquiv.left_inv hys]
  refine Flow.mem_stableSet.2 (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (D.flow_chart_symm_smul q hX hv h1 ?_).symm
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans h1

/-- Flowing back for a time `s` from a point `z` of the chart source at which `ν_q` vanishes, with
chart coordinates `v` of norm at most `√(2ε)`, gives a point of the chart source at which `ν_q`
vanishes, with chart coordinates `e^s v`, as long as `e^s ‖v‖ ≤ √(2ε)`. -/
private theorem flow_neg_mem_source_and_negativeCoord_eq_zero {z : M}
    (hz : z ∈ (D.chart q.val).source) (h0 : 𝔬.negativeCoord q z = 0)
    (h1 : ‖D.chart q.val z‖ ≤ √(2 * D.ε)) {s : ℝ}
    (hs : Real.exp s * ‖D.chart q.val z‖ ≤ √(2 * D.ε)) :
    hX.flow (-s) z ∈ (D.chart q.val).source ∧
      D.chart q.val (hX.flow (-s) z) = Real.exp s • D.chart q.val z ∧
      𝔬.negativeCoord q (hX.flow (-s) z) = 0 := by
  have hv := (D.negativeCoord_eq_take q z).symm.trans h0
  have hflow : hX.flow (-s) z =
      (D.chart q.val).toPartialEquiv.symm (Real.exp s • D.chart q.val z) := by
    conv_lhs => rw [← (D.chart q.val).toPartialEquiv.left_inv hz]
    rw [D.flow_chart_symm_smul q hX hv h1 (by rwa [neg_neg]), neg_neg]
  rw [hflow]
  refine D.chart_symm_mem_source_and_negativeCoord_eq_zero q
    (mem_closedBall_zero_iff.2 (by rwa [norm_smul_of_nonneg (Real.exp_pos _).le])) ?_
  rw [EuclideanSpace.take_smul, hv, smul_zero]

/-- **The stable set below `c + ε` lies in the stable disc.** Every point of `M_{c+ε}` whose orbit
under the flow of `X` converges to `q` lies on the stable disc `S_q`. -/
theorem stableSet_inter_sublevel_subset_stableDisc :
    hX.flow.stableSet q ∩ {y | f y ≤ c + D.ε} ⊆ D.stableDisc q := by
  rintro y ⟨hys, hyε : f y ≤ c + D.ε⟩
  have hε2 : 0 < √(2 * D.ε) := Real.sqrt_pos.2 (by linarith [D.ε_pos])
  obtain ⟨ρ, hρ, hs⟩ := hX.exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero
    (𝔬.chart q.val) (𝔬.coord_mfderiv_chart q.val) q.property
    (q.property ▸ manifoldMorseIndex_le_finrank)
  -- The orbit of `y` enters the small ball around `q` on which `W^s(q)` is the zero set of `ν_q`.
  have hN : (D.chart q.val).source ∩ D.chart q.val ⁻¹' ball 0 (min ρ √D.ε) ∈ 𝓝 (q : M) := by
    refine ((D.chart q.val).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨D.mem_chart_source q.val, ?_⟩
    rw [mem_preimage, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_chart,
      MorseChart.normalizedChart_apply_self]
    exact mem_ball_self <| lt_min hρ (Real.sqrt_pos.2 D.ε_pos)
  obtain ⟨T, hzs, hzb⟩ := ((Flow.mem_stableSet.1 hys).eventually hN).exists
  set z := hX.flow T y
  have hzb' : ‖D.chart q.val z‖ < min ρ √D.ε := mem_ball_zero_iff.1 hzb
  have h0 : 𝔬.negativeCoord q z = 0 := by
    rw [coe_chart] at hzb'
    rw [negativeCoord_def]
    exact (hs z ((D.chart_source _) ▸ hzs).1 (hzb'.trans_le (min_le_left _ _))).1
      (Flow.isInvariant_stableSet _ _ T hys)
  have h1 : ‖D.chart q.val z‖ ≤ √(2 * D.ε) := (hzb'.trans_le (min_le_right _ _)).le.trans
    (Real.sqrt_le_sqrt (by linarith [D.ε_pos]))
  have hback : ∀ s : ℝ, hX.flow (-s) z = hX.flow (T - s) y := fun s ↦ by
    rw [← Flow.map_add, neg_add_eq_sub]
  by_cases hTv : Real.exp T * ‖D.chart q.val z‖ < √(2 * D.ε)
  · -- The backward orbit stays in the ball up to time `T`, and ends at `y`.
    obtain ⟨hsrc, heq, hν⟩ := D.flow_neg_mem_source_and_negativeCoord_eq_zero q hX hzs h0 h1 hTv.le
    rw [hback, sub_self, Flow.map_zero_apply] at hsrc heq hν
    rw [← D.stableDiscNeighborhood_inter_preimage_zero q]
    refine ⟨(D.mem_stableDiscNeighborhood_iff q).2 ⟨hsrc, hyε, ?_⟩, hν⟩
    rwa [heq, mem_ball_zero_iff, norm_smul_of_nonneg (Real.exp_pos _).le]
  · -- Otherwise the backward orbit reaches the level `c + 2ε` at a time `S ≤ T`, above `f y`.
    push Not at hTv
    have hvp : 0 < ‖D.chart q.val z‖ := (norm_nonneg _).lt_of_ne fun h ↦ by
      rw [← h, mul_zero] at hTv
      exact absurd hTv (not_le.2 hε2)
    set S := Real.log (√(2 * D.ε) / ‖D.chart q.val z‖)
    have hS : Real.exp S * ‖D.chart q.val z‖ = √(2 * D.ε) := by
      rw [Real.exp_log (div_pos hε2 hvp), div_mul_cancel₀ _ hvp.ne']
    have hST : S ≤ T := by rwa [← Real.exp_le_exp, ← mul_le_mul_iff_left₀ hvp, hS]
    obtain ⟨hsrc, heq, hν⟩ := D.flow_neg_mem_source_and_negativeCoord_eq_zero q hX hzs h0 h1 hS.le
    have hf := D.apply_eq_add_norm_sq q hsrc hν
    rw [heq, norm_smul_of_nonneg (Real.exp_pos _).le, hS,
      Real.sq_sqrt (by linarith [D.ε_pos]), hback] at hf
    have hle : f (hX.flow (T - S) y) ≤ f (hX.flow 0 y) := hX.antitone_flow y (by linarith)
    rw [Flow.map_zero_apply, hf] at hle
    linarith [D.ε_pos]

/-- **In `M_{c+ε}`, the stable set is the stable disc.** The points of `M_{c+ε}` whose orbits
under the flow of `X` converge to `q` are exactly the points of the stable disc `S_q`. -/
theorem stableSet_inter_sublevel_eq_stableDisc :
    hX.flow.stableSet q ∩ {y | f y ≤ c + D.ε} = D.stableDisc q :=
  (D.stableSet_inter_sublevel_subset_stableDisc q hX).antisymm
    (subset_inter (D.stableDisc_subset_stableSet q hX) (D.stableDisc_subset_sublevel q))

/-- **In `M_{c+ε}`, the stable disc is the stable set.** A point `y` with `f y ≤ c + ε` lies on the
stable disc `S_q` exactly when its orbit under the flow of `X` converges to `q`. -/
theorem mem_stableDisc_iff_mem_stableSet {y : M} (hy : f y ≤ c + D.ε) :
    y ∈ D.stableDisc q ↔ y ∈ hX.flow.stableSet q :=
  ⟨fun h ↦ D.stableDisc_subset_stableSet q hX h,
    fun h ↦ D.stableSet_inter_sublevel_subset_stableDisc q hX ⟨h, hy⟩⟩

/-- **In `M_{c+ε}`, the zeros of `ν_q` in `V_q` are the points of `W^s(q)`.** A point `y` with
`f y ≤ c + ε` lies in `V_q` with `ν_q y = 0` exactly when its orbit converges to `q`. -/
theorem mem_stableDiscNeighborhood_and_negativeCoord_eq_zero_iff {y : M} (hy : f y ≤ c + D.ε) :
    y ∈ D.stableDiscNeighborhood q ∧ 𝔬.negativeCoord q y = 0 ↔ y ∈ hX.flow.stableSet q := by
  rw [← D.mem_stableDisc_iff_mem_stableSet q hX hy,
    ← D.stableDiscNeighborhood_inter_preimage_zero q, mem_inter_iff, mem_preimage,
    mem_singleton_iff]

/-- **The zeros of the normal map on the preimage of `V_q`.** Let `σ_d` be the attaching sphere
of a point `p` pushed down to the level `d`, and `w` a point of the sphere with
`f (σ_d w) ≤ c + ε`, as when `d ≤ c + ε`. Then `σ_d w` lies in the neighbourhood `V_q` of the
stable disc and is a zero of the normal map `ν_q ∘ σ_d` at `q` exactly when `σ_d w` lies in the
stable set `W^s(q)`. -/
theorem mem_stableDiscNeighborhood_and_normalMap_eq_zero_iff {p : M} (φ : MorseChart E f p)
    (hk : m + 1 ≤ finrank ℝ E) (ε d : ℝ) {w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hd : f (hX.pushedMorseSphereMap φ hk ε d w) ≤ c + D.ε) :
    hX.pushedMorseSphereMap φ hk ε d w ∈ D.stableDiscNeighborhood q ∧
        hX.normalMap φ (𝔬.chart q.val) hk ε d w = 0 ↔
      hX.pushedMorseSphereMap φ hk ε d w ∈ hX.flow.stableSet q := by
  rw [← D.mem_stableDiscNeighborhood_and_negativeCoord_eq_zero_iff q hX hd,
    IsAdaptedPseudoGradient.normalMap_def, negativeCoord_def]

/-- **Points of the stable disc have linear forward flow.** For every point `y` of the stable
disc `S_q`, `0` is a time of linear forward flow of `y` in the Morse chart of `𝔬` at `q`: the
linear forward orbit of the chart coordinates of `y` stays in the chart. -/
theorem zero_mem_linearForwardTimes_of_mem_stableDisc {y : M} (hy : y ∈ D.stableDisc q) :
    0 ∈ hX.linearForwardTimes (𝔬.chart q.val) y := by
  obtain ⟨hys, h0, hr⟩ := (D.mem_stableDisc_iff q).1 hy
  rw [negativeCoord_def] at h0
  refine hX.zero_mem_linearForwardTimes_of_normalizedChartTake_eq_zero (𝔬.chart q.val) q.property
    _ (D.chart_source q.val ▸ hys).1 h0 fun t ht ↦
      (D.closedBall_subset q.val (mem_closedBall_zero_iff.2 ?_)).1
  rw [coe_chart] at hr
  rw [norm_smul_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans
    (hr.trans (Real.sqrt_le_sqrt (by linarith [D.ε_pos])))

/-- **Points of the stable set below `c + ε` have linear forward flow.** For every point `y` of
`W^s(q)` with `f y ≤ c + ε`, `0` is a time of linear forward flow of `y` in the Morse chart of `𝔬`
at `q`. -/
theorem zero_mem_linearForwardTimes_of_mem_stableSet {y : M} (hys : y ∈ hX.flow.stableSet q)
    (hy : f y ≤ c + D.ε) : 0 ∈ hX.linearForwardTimes (𝔬.chart q.val) y :=
  D.zero_mem_linearForwardTimes_of_mem_stableDisc q hX
    (D.stableSet_inter_sublevel_subset_stableDisc q hX ⟨hys, hy⟩)

end MorseOrientation.BandCellChoice

end TauCeti

end
