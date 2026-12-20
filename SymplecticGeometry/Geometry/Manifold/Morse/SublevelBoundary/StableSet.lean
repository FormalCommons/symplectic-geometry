/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableDisc
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalDegree
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Local
import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell

/-!
# The stable set of a critical point of a band below `c + ε`

Let `X` be a pseudo-gradient adapted to `f`, with orientation data
`𝔬 : TauCeti.MorseOrientation f X`, so that `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in each Morse
chart of `𝔬`. Let `D : 𝔬.BandCellChoice a b c` be choices of width `ε`, and `q` a critical point
of index `m` on the level `c`. In `M_{c+ε} = {f ≤ c + ε}`, the stable set `W^s(q)` of the flow of
`X` is the stable disc `S_q` of `q`
(`TauCeti.MorseOrientation.BandCellChoice.mem_stableDisc_iff_mem_stableSet`).

## Main declarations

* `TauCeti.MorseOrientation.BandCellChoice.flow_eq_chart_symm_smul`: where `ν_q` vanishes, the
  flow at time `t` is the dilation by `e^{-t}` in the chart `D.chart q`, as long as the dilated
  points stay in the closed ball of radius `√(2ε)`.
* `TauCeti.MorseOrientation.BandCellChoice.stableDisc_subset_stableSet`: `S_q ⊆ W^s(q)`.
* `TauCeti.MorseOrientation.BandCellChoice.stableSet_inter_sublevel_subset_stableDisc`:
  `W^s(q) ∩ M_{c+ε} ⊆ S_q`.
* `TauCeti.MorseOrientation.BandCellChoice.mem_stableDiscNeighborhood_and_normalMap_eq_zero_iff`:
  for the attaching sphere `σ_d` of a point `p` pushed down to a level `d ≤ c + ε`, the zeros of
  the normal map `ν_q ∘ σ_d` among the points that `σ_d` sends into `V_q` are exactly the points
  that `σ_d` sends into `W^s(q)`.

## The argument

The dilation lemma is Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_of_forall_mem_uIcc` on the zero set of `ν_q`,
where the linear flow is the dilation by `e^{-t}`, as in the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_of_forall_coord_eq_zero`; it is read here in the
normalized chart and for times of either sign.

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

/-- **The flow on the zero set of `ν_q` is a dilation in the chart.** Let `y` be a point of the
source of `D.chart q` at which `ν_q` vanishes, with chart coordinates `v`. If `‖v‖ ≤ √(2ε)` and
`e^{-t} ‖v‖ ≤ √(2ε)`, then the flow of `X` at time `t` sends `y` to the point with chart
coordinates `e^{-t} v`. -/
theorem flow_eq_chart_symm_smul {y : M} (hy : y ∈ (D.chart q.val).source)
    (h0 : 𝔬.negativeCoord q y = 0) {t : ℝ} (h1 : ‖D.chart q.val y‖ ≤ √(2 * D.ε))
    (h2 : Real.exp (-t) * ‖D.chart q.val y‖ ≤ √(2 * D.ε)) :
    hX.flow t y = (D.chart q.val).toPartialEquiv.symm (Real.exp (-t) • D.chart q.val y) := by
  set φ := 𝔬.chart q.val
  have hm : m ≤ finrank ℝ E := q.property ▸ manifoldMorseIndex_le_finrank
  have hys : y ∈ φ.toChart.source := ((D.chart_source _) ▸ hy).1
  have hv : D.chart q.val y = φ.normalizedCoord (φ.toChart y) := by
    rw [coe_chart, MorseChart.normalizedChart_apply]
  set u := φ.coord (φ.toChart y)
  have hu : ∀ i, φ.weight i < 0 → u i = 0 :=
    (φ.take_normalizedCoord_eq_zero_iff q.property hm (φ.toChart y)).1 (by
      rw [← hv, ← D.negativeCoord_eq_take q, h0])
  -- On the coordinates of positive weight, the linear flow is the dilation by `e^{-s}`.
  have hlin : ∀ s, φ.linearFlow s u = Real.exp (-s) • u := fun s ↦ by
    ext i
    rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
    · rw [φ.linearFlow_of_weight_eq_neg_one hi, Pi.smul_apply, hu i (by rw [hi]; norm_num),
        mul_zero, smul_zero]
    · rw [φ.linearFlow_of_weight_eq_one hi, Pi.smul_apply, smul_eq_mul]
  have hcoord : ∀ s, φ.coord.symm (φ.linearFlow s u) =
      φ.normalizedCoord.symm (Real.exp (-s) • D.chart q.val y) := fun s ↦ by
    rw [hlin, map_smul, map_smul, hv, ContinuousLinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  have hflow := hX.flow_toChart_symm_of_forall_mem_uIcc φ (𝔬.coord_mfderiv_chart q.val)
    (z := u) (t := t) fun s hs ↦ by
      rw [hcoord]
      have hb : Real.exp (-s) * ‖D.chart q.val y‖ ≤ √(2 * D.ε) := by
        have hs' : -s ≤ max 0 (-t) := by
          rcases mem_uIcc.1 hs with ⟨h, _⟩ | ⟨h, _⟩
          · exact le_max_of_le_left (by linarith)
          · exact le_max_of_le_right (by linarith)
        calc Real.exp (-s) * ‖D.chart q.val y‖
            ≤ max (Real.exp 0) (Real.exp (-t)) * ‖D.chart q.val y‖ := by
              gcongr
              exact (Real.exp_le_exp.2 hs').trans_eq (Real.exp_monotone.map_max)
          _ ≤ √(2 * D.ε) := by
              rw [Real.exp_zero, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
              exact max_le h1 h2
      have hball : Real.exp (-s) • D.chart q.val y ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) √(2 * D.ε) := by
        rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hmem := D.closedBall_subset q.val hball
      rw [MorseChart.normalizedChart_target] at hmem
      exact hmem.1
  rw [φ.toChart_symm_coord_symm_coord hys, hcoord] at hflow
  rw [hflow, coe_chart_symm, MorseChart.normalizedChart_symm_apply]

/-- **The stable disc lies in the stable set.** Every point of the stable disc `S_q` flows to `q`
under the flow of `X`. -/
theorem stableDisc_subset_stableSet : D.stableDisc q ⊆ hX.flow.stableSet q := by
  intro y hy
  obtain ⟨hys, h0, hr⟩ := (D.mem_stableDisc_iff q).1 hy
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
  refine Flow.mem_stableSet.2 (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (D.flow_eq_chart_symm_smul q hX hys h0 h1 ?_).symm
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans h1

/-- **The stable set below `c + ε` lies in the stable disc.** Every point of `M_{c+ε}` whose orbit
under the flow of `X` converges to `q` lies on the stable disc `S_q`. -/
theorem stableSet_inter_sublevel_subset_stableDisc :
    hX.flow.stableSet q ∩ {y | f y ≤ c + D.ε} ⊆ D.stableDisc q := by
  rintro y ⟨hys, hyε⟩
  set φ := 𝔬.chart q.val
  have hm : m ≤ finrank ℝ E := q.property ▸ manifoldMorseIndex_le_finrank
  have hε2 : 0 < √(2 * D.ε) := Real.sqrt_pos.2 (by linarith [D.ε_pos])
  have hεε : √D.ε < √(2 * D.ε) := Real.sqrt_lt_sqrt D.ε_pos.le (by linarith [D.ε_pos])
  obtain ⟨ρ, hρ, hs⟩ := hX.exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero φ
    (𝔬.coord_mfderiv_chart q.val) q.property hm
  -- The orbit of `y` enters the small ball around `q` on which `W^s(q)` is the zero set of `ν_q`.
  have hN : (D.chart q.val).source ∩ D.chart q.val ⁻¹' ball 0 (min ρ √D.ε) ∈ 𝓝 (q : M) := by
    refine ((D.chart q.val).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨D.mem_chart_source q.val, ?_⟩
    rw [mem_preimage, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_chart,
      MorseChart.normalizedChart_apply_self]
    exact mem_ball_self <| lt_min hρ (Real.sqrt_pos.2 D.ε_pos)
  obtain ⟨T, hzs, hzb⟩ := ((Flow.mem_stableSet.1 hys).eventually hN).exists
  set z := hX.flow T y
  have hzW : z ∈ hX.flow.stableSet q := Flow.isInvariant_stableSet _ _ T hys
  have hzb' : ‖D.chart q.val z‖ < min ρ √D.ε := mem_ball_zero_iff.1 hzb
  have h0 : 𝔬.negativeCoord q z = 0 := by
    have hzφ : z ∈ φ.toChart.source := ((D.chart_source _) ▸ hzs).1
    rw [coe_chart] at hzb'
    rw [negativeCoord_def]
    exact (hs z hzφ (hzb'.trans_le (min_le_left _ _))).1 hzW
  have hvε : ‖D.chart q.val z‖ < √D.ε := hzb'.trans_le (min_le_right _ _)
  have h1 : ‖D.chart q.val z‖ ≤ √(2 * D.ε) := (hvε.trans hεε).le
  -- A point with chart coordinates `w` of norm at most `√(2ε)` in the zero set of `ν_q`.
  have hpt : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) √(2 * D.ε),
      EuclideanSpace.take hm w = 0 →
      (D.chart q.val).toPartialEquiv.symm w ∈ (D.chart q.val).source ∧
        D.chart q.val ((D.chart q.val).toPartialEquiv.symm w) = w ∧
        𝔬.negativeCoord q ((D.chart q.val).toPartialEquiv.symm w) = 0 := fun w hw hw0 ↦ by
    have ht := D.closedBall_subset_chart_target q.val hw
    have hw' := (D.chart q.val).toPartialEquiv.right_inv ht
    exact ⟨(D.chart q.val).toPartialEquiv.map_target ht, hw',
      by rw [D.negativeCoord_eq_take q, hw', hw0]⟩
  have htake : ∀ s : ℝ, EuclideanSpace.take hm (s • D.chart q.val z) = 0 := fun s ↦ by
    have h := (D.negativeCoord_eq_take q z).symm.trans h0
    ext j
    have hj := congrArg (· j) h
    simp only [EuclideanSpace.take_apply, PiLp.zero_apply] at hj ⊢
    rw [PiLp.smul_apply, hj, smul_zero]
  have hback : ∀ s : ℝ, hX.flow (-s) z = hX.flow (T - s) y := fun s ↦ by
    rw [← Flow.map_add, neg_add_eq_sub]
  by_cases hTv : Real.exp T * ‖D.chart q.val z‖ < √(2 * D.ε)
  · -- The backward orbit stays in the ball up to time `T`, and ends at `y`.
    have hy : hX.flow (-T) z = y := by rw [hback, sub_self, Flow.map_zero_apply]
    rw [D.flow_eq_chart_symm_smul q hX hzs h0 h1 (by rw [neg_neg]; exact hTv.le), neg_neg] at hy
    have hw : Real.exp T • D.chart q.val z ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) √(2 * D.ε) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hTv.le
    obtain ⟨hsrc, heq, hν⟩ := hpt _ hw (htake _)
    rw [hy] at hsrc heq hν
    rw [← D.stableDiscNeighborhood_inter_preimage_zero q]
    refine ⟨(D.mem_stableDiscNeighborhood_iff q).2 ⟨hsrc, hyε, ?_⟩, hν⟩
    rw [heq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hTv
  · -- Otherwise the backward orbit reaches the level `c + 2ε` before time `T`, above `f y`.
    exfalso
    push Not at hTv
    have hv0 : 0 < ‖D.chart q.val z‖ := by
      rcases (norm_nonneg (D.chart q.val z)).eq_or_lt with h | h
      · rw [← h, mul_zero] at hTv
        exact absurd hTv (not_le.2 hε2)
      · exact h
    set S := Real.log (√(2 * D.ε) / ‖D.chart q.val z‖)
    have hS : Real.exp S * ‖D.chart q.val z‖ = √(2 * D.ε) := by
      rw [Real.exp_log (div_pos hε2 hv0), div_mul_cancel₀ _ hv0.ne']
    have hST : S ≤ T := by
      rw [← Real.exp_le_exp, ← mul_le_mul_iff_left₀ hv0, hS]
      exact hTv
    have hp := D.flow_eq_chart_symm_smul q hX hzs h0 h1 (t := -S) (by rw [neg_neg, hS])
    rw [neg_neg, hback] at hp
    have hw : Real.exp S • D.chart q.val z ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) √(2 * D.ε) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hS]
    obtain ⟨hsrc, heq, hν⟩ := hpt _ hw (htake _)
    rw [← hp] at hsrc heq hν
    have hf := D.apply_eq_add_norm_sq q hsrc hν
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hS,
      Real.sq_sqrt (by linarith [D.ε_pos])] at hf
    have hle : f (hX.flow (T - S) y) ≤ f (hX.flow 0 y) :=
      hX.antitone_flow y (by linarith)
    rw [Flow.map_zero_apply, hf] at hle
    linarith [D.ε_pos, show f y ≤ c + D.ε from hyε]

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

end MorseOrientation.BandCellChoice

end TauCeti

end
