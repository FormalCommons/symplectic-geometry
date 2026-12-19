/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.CellBasis

/-!
# The stable disc of a critical point of a band

Let `f` be a Morse function with orientation data `𝔬`, let `D : 𝔬.BandCellChoice a b c` be choices
for the cells of the band `f⁻¹[a, b]`, of width `ε`, and let `q` be a critical point of index `m`
on the level `c`. In the chart `D.chart q`, the function is
`f = c - x₀² - ⋯ - x_{m-1}² + x_m² + ⋯ + x_{n-1}²`, and the chart contains the closed ball of
radius `√(2ε)` in its target. This file sets up the pieces with which the homology of the band is
read near `q`:

* `TauCeti.MorseOrientation.BandCellChoice.negativeCoord`: the map `ν_q : M → ℝᵐ` that takes the
  first `m` coordinates of `D.chart q`, those of negative weight;
* `TauCeti.MorseOrientation.BandCellChoice.stableDisc`: the disc `S_q` of the points of the chart
  source where `ν_q` vanishes and the chart has norm at most `√ε`. It is the image under the
  inverse chart of a closed `(n - m)`-disc
  (`TauCeti.MorseOrientation.BandCellChoice.stableDisc_eq_image`), so it is compact, and on it
  `c ≤ f ≤ c + ε`. In particular it lies in `M_{c+ε} = {f ≤ c + ε}` and misses `M_{c-ε}` and
  `M_a`;
* `TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood`: the set `V_q` of the points of
  the chart source in `M_{c+ε}` that the chart sends into the open ball of radius `√(2ε)`. It is
  open in `M_{c+ε}`, contains `S_q`, and meets the zero set of `ν_q` exactly in `S_q`
  (`TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood_inter_preimage_zero`), since
  where `ν_q` vanishes `f = c + ‖x‖²`.

The neighbourhood is taken inside `M_{c+ε}` and not inside `M_b`: when the chart reaches past the
radius `r` of the disc and `r² < b - c`, the zero set of `ν_q` runs on past the rim of the disc
inside `M_b`, so no neighbourhood of the disc in `M_b` meets it only in the disc, while inside
`M_{c+ε}` the bound `f ≤ c + ε` cuts it off at the rim.

For `m = 0` the map `ν_q` goes to a point and `V_q = S_q`
(`TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood_eq_stableDisc_of_eq_zero`); for
`m = dim M` the disc is the point `q`
(`TauCeti.MorseOrientation.BandCellChoice.stableDisc_eq_singleton_of_eq_finrank`).

Milnor (§7) counts the boundary of the cellular chain complex of a Morse function by intersecting
the left-hand (descending) sphere of one critical point with the right-hand (ascending) disc of
another. `S_q` is the part of the right-hand disc of `q` that lies in the chart and below the level
`c + ε`: along it `f` increases from `c`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §7.
-/

public section

noncomputable section

open Set Metric Module
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X} {a b c : ℝ}

namespace MorseOrientation.BandCellChoice

variable (D : 𝔬.BandCellChoice a b c) {m : ℕ}

/-- The map `ν_q : M → ℝᵐ` of a critical point `q` of index `m` on the level `c`: the first `m`
coordinates of the chart `D.chart q`, the coordinates of negative weight. It is meaningful on the
source of the chart. -/
def negativeCoord
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) (y : M) :
    EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) (D.chart q.val y)

variable (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
  manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})

theorem negativeCoord_def :
    D.negativeCoord q =
      EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) ∘ D.chart q.val :=
  (rfl)

theorem negativeCoord_apply (y : M) (j : Fin m) :
    D.negativeCoord q y j =
      D.chart q.val y (Fin.castLE (q.property ▸ manifoldMorseIndex_le_finrank) j) := by
  rw [negativeCoord_def, Function.comp_apply, EuclideanSpace.take_apply]

/-- `ν_q` vanishes at `y` exactly when the first `m` coordinates of `D.chart q` vanish at `y`. -/
theorem negativeCoord_eq_zero_iff {y : M} :
    D.negativeCoord q y = 0 ↔ ∀ j : Fin (finrank ℝ E), j.val < m → D.chart q.val y j = 0 := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (· ⟨j.val, hj⟩) h
    simpa [negativeCoord_apply] using this
  · ext j
    rw [negativeCoord_apply, PiLp.zero_apply]
    exact h _ j.isLt

/-- `ν_q` is continuous on the source of the chart. -/
theorem continuousOn_negativeCoord : ContinuousOn (D.negativeCoord q) (D.chart q.val).source :=
  (EuclideanSpace.continuous_take _).comp_continuousOn
    (D.chart q.val).toOpenPartialHomeomorph.continuousOn

/-- Where `ν_q` vanishes on the source of the chart, `f` is `c` plus the square of the norm of the
chart. -/
theorem apply_eq_add_norm_sq {y : M} (hy : y ∈ (D.chart q.val).source)
    (h0 : D.negativeCoord q y = 0) : f y = c + ‖D.chart q.val y‖ ^ 2 := by
  rw [D.eq_quadratic q.val y hy, EuclideanSpace.real_norm_sq_eq]
  refine congrArg (c + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [q.property]
  split_ifs with hj
  · rw [(D.negativeCoord_eq_zero_iff q).1 h0 j hj]
    ring
  · rw [one_mul]

/-- The **stable disc** `S_q` of a critical point `q` of index `m` on the level `c`: the points of
the source of `D.chart q` where `ν_q` vanishes and the chart has norm at most `√ε`. -/
def stableDisc : Set M :=
  {y ∈ (D.chart q.val).source | D.negativeCoord q y = 0 ∧ ‖D.chart q.val y‖ ≤ √D.ε}

theorem mem_stableDisc_iff {y : M} :
    y ∈ D.stableDisc q ↔
      y ∈ (D.chart q.val).source ∧ D.negativeCoord q y = 0 ∧ ‖D.chart q.val y‖ ≤ √D.ε :=
  Iff.rfl

/-- The closed ball of radius `√ε` lies in the target of the chart. -/
theorem closedBall_sqrt_ε_subset_chart_target :
    closedBall 0 √D.ε ⊆ (D.chart q.val).target :=
  (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul D.ε)).trans
    (D.closedBall_subset_chart_target q.val)

/-- The stable disc is the image, under the inverse of the chart, of the closed disc of radius
`√ε` in the coordinates of positive weight. -/
theorem stableDisc_eq_image :
    D.stableDisc q = (D.chart q.val).toPartialEquiv.symm ''
      (closedBall 0 √D.ε ∩
        {v : EuclideanSpace ℝ (Fin (finrank ℝ E)) |
          ∀ j : Fin (finrank ℝ E), j.val < m → v j = 0}) := by
  ext y
  constructor
  · rintro ⟨hy, h0, hr⟩
    exact ⟨D.chart q.val y, ⟨mem_closedBall_zero_iff.2 hr, (D.negativeCoord_eq_zero_iff q).1 h0⟩,
      (D.chart q.val).toPartialEquiv.left_inv hy⟩
  · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
    have ht := D.closedBall_sqrt_ε_subset_chart_target q hv
    have hv' : D.chart q.val ((D.chart q.val).toPartialEquiv.symm v) = v :=
      (D.chart q.val).toPartialEquiv.right_inv ht
    refine ⟨(D.chart q.val).toPartialEquiv.map_target ht, ?_, ?_⟩
    · rw [negativeCoord_eq_zero_iff, hv']
      exact hv0
    · rw [hv']
      exact mem_closedBall_zero_iff.1 hv

/-- The stable disc is compact. -/
theorem isCompact_stableDisc : IsCompact (D.stableDisc q) := by
  rw [stableDisc_eq_image]
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin (finrank ℝ E)) |
      ∀ j : Fin (finrank ℝ E), j.val < m → v j = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const
  exact ((isCompact_closedBall _ _).inter_right hclosed).image_of_continuousOn
    ((D.chart q.val).toOpenPartialHomeomorph.continuousOn_symm.mono
      (inter_subset_left.trans (D.closedBall_sqrt_ε_subset_chart_target q)))

/-- The stable disc is closed, `M` being Hausdorff. -/
theorem isClosed_stableDisc [T2Space M] : IsClosed (D.stableDisc q) :=
  (D.isCompact_stableDisc q).isClosed

/-- On the stable disc, `f ≥ c`. -/
theorem le_apply_of_mem_stableDisc {y : M} (hy : y ∈ D.stableDisc q) : c ≤ f y := by
  rw [D.apply_eq_add_norm_sq q hy.1 hy.2.1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- On the stable disc, `f ≤ c + ε`. -/
theorem apply_le_of_mem_stableDisc {y : M} (hy : y ∈ D.stableDisc q) : f y ≤ c + D.ε := by
  rw [D.apply_eq_add_norm_sq q hy.1 hy.2.1]
  have := pow_le_pow_left₀ (norm_nonneg _) hy.2.2 2
  rw [Real.sq_sqrt D.ε_pos.le] at this
  linarith

/-- The stable disc lies in `M_{c+ε}`. -/
theorem stableDisc_subset_sublevel : D.stableDisc q ⊆ {y | f y ≤ c + D.ε} :=
  fun _ hy ↦ D.apply_le_of_mem_stableDisc q hy

/-- The stable disc misses every sublevel `M_t` with `t < c`. -/
theorem disjoint_stableDisc_sublevel {t : ℝ} (ht : t < c) :
    Disjoint (D.stableDisc q) {y | f y ≤ t} :=
  disjoint_left.2 fun _ hy hyt ↦ (ht.trans_le (D.le_apply_of_mem_stableDisc q hy)).not_ge hyt

/-- The stable disc misses `M_{c-ε}`. -/
theorem disjoint_stableDisc_sublevel_sub_ε : Disjoint (D.stableDisc q) {y | f y ≤ c - D.ε} :=
  D.disjoint_stableDisc_sublevel q (sub_lt_self c D.ε_pos)

/-- The stable disc misses `M_a`. -/
theorem disjoint_stableDisc_sublevel_lower : Disjoint (D.stableDisc q) {y | f y ≤ a} :=
  D.disjoint_stableDisc_sublevel q (D.le_sub_ε.trans_lt (sub_lt_self c D.ε_pos))

/-- The neighbourhood `V_q` of the stable disc in `M_{c+ε}`: the points of the source of
`D.chart q` with `f ≤ c + ε` that the chart sends into the open ball of radius `√(2ε)`. -/
def stableDiscNeighborhood : Set M :=
  {y ∈ (D.chart q.val).source | f y ≤ c + D.ε ∧ D.chart q.val y ∈ ball 0 √(2 * D.ε)}

theorem mem_stableDiscNeighborhood_iff {y : M} :
    y ∈ D.stableDiscNeighborhood q ↔ y ∈ (D.chart q.val).source ∧ f y ≤ c + D.ε ∧
      D.chart q.val y ∈ ball 0 √(2 * D.ε) :=
  Iff.rfl

/-- The neighbourhood of the stable disc lies in `M_{c+ε}`. -/
theorem stableDiscNeighborhood_subset_sublevel :
    D.stableDiscNeighborhood q ⊆ {y | f y ≤ c + D.ε} :=
  fun _ hy ↦ hy.2.1

/-- The neighbourhood of the stable disc is open in the subspace `M_{c+ε}`. -/
theorem isOpen_stableDiscNeighborhood :
    IsOpen ((↑) ⁻¹' D.stableDiscNeighborhood q : Set {y | f y ≤ c + D.ε}) := by
  have hW : IsOpen ((D.chart q.val).source ∩ D.chart q.val ⁻¹' ball 0 √(2 * D.ε)) :=
    (D.chart q.val).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball
  convert hW.preimage continuous_subtypeVal using 1
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_inter_iff, mem_stableDiscNeighborhood_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy, h.2⟩⟩

/-- The neighbourhood contains the stable disc. -/
theorem stableDisc_subset_stableDiscNeighborhood :
    D.stableDisc q ⊆ D.stableDiscNeighborhood q := by
  intro y hy
  refine ⟨hy.1, D.apply_le_of_mem_stableDisc q hy, mem_ball_zero_iff.2 (hy.2.2.trans_lt ?_)⟩
  exact Real.sqrt_lt_sqrt D.ε_pos.le (by linarith [D.ε_pos])

/-- **The neighbourhood meets the zero set of `ν_q` exactly in the stable disc.** -/
theorem stableDiscNeighborhood_inter_preimage_zero :
    D.stableDiscNeighborhood q ∩ D.negativeCoord q ⁻¹' {0} = D.stableDisc q := by
  refine Subset.antisymm (fun y ⟨hy, h0⟩ ↦ ⟨hy.1, h0, ?_⟩) fun y hy ↦
    ⟨D.stableDisc_subset_stableDiscNeighborhood q hy, hy.2.1⟩
  have h := hy.2.1
  rw [D.apply_eq_add_norm_sq q hy.1 h0] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- For a critical point of index `0`, the neighbourhood is the stable disc. -/
theorem stableDiscNeighborhood_eq_stableDisc_of_eq_zero (hm : m = 0) :
    D.stableDiscNeighborhood q = D.stableDisc q := by
  subst hm
  have h : D.negativeCoord q ⁻¹' {0} = univ :=
    eq_univ_of_forall fun y ↦ Subsingleton.elim (D.negativeCoord q y) 0
  rw [← D.stableDiscNeighborhood_inter_preimage_zero q, h, inter_univ]

/-- For a critical point of index `dim M`, the stable disc is the point itself. -/
theorem stableDisc_eq_singleton_of_eq_finrank (hm : m = finrank ℝ E) :
    D.stableDisc q = {(q.val : M)} := by
  have hq : D.chart q.val (q : M) = 0 := by
    rw [coe_chart]
    exact MorseChart.normalizedChart_apply_self _
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ⟨D.mem_chart_source q.val, ?_, ?_⟩)
  · have hy0 : D.chart q.val y = 0 := by
      ext j
      exact (D.negativeCoord_eq_zero_iff q).1 hy.2.1 j (hm ▸ j.isLt)
    have hs := hy.1
    rw [chart_source] at hs
    rw [coe_chart] at hy0
    exact ((𝔬.chart q.val).normalizedChart_eq_zero_iff hs.1).1 hy0
  · rw [negativeCoord_eq_zero_iff, hq]
    exact fun _ _ ↦ rfl
  · rw [hq, norm_zero]
    exact Real.sqrt_nonneg _

end MorseOrientation.BandCellChoice

end TauCeti

end
