/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Matrix.DotProduct

/-!
# Descending cells of a Morse chart in normalized coordinates

Let `φ` be a Morse chart of `f` at `x`, on a manifold modelled on a finite-dimensional space `E`.
For `r ≥ 0`, the *descending cell* `TauCeti.MorseChart.descendingCell φ r` is the image of the
closed Euclidean ball of radius `r` in the coordinates of negative weight, the other coordinates
being `0`, under the inverse of the chart. This is the set that
`SymplecticGeometry.exists_morseChart_flow_mapsTo_sublevel_union_cells` attaches to a sublevel
set, for `r = √(2δ)`. This file reads it in the normalized chart
`TauCeti.MorseChart.normalizedChart` of Tau Ceti, where `f` is `f x` plus the signed sum of
squares of the Morse index `λ`.

## Main results

* `TauCeti.MorseChart.descendingCell_eq`: if the ball of radius `r ≥ 0` lies in the target,
  the descending cell is the set of points of the source whose normalized coordinates `u` have
  `‖u‖² ≤ r² / 2` and `u k = 0` for `k ≥ λ`.
* `TauCeti.MorseChart.take_normalizedCoord_eq_zero_iff`: when the index is `m`, the first `m`
  normalized coordinates vanish exactly when the coordinates of negative weight do, and
  `TauCeti.MorseChart.apply_eq_add_norm_sq_of_take_eq_zero`: where they vanish, `f` is `f x`
  plus the square of the norm of the normalized chart.
* `TauCeti.MorseChart.negativeExtend_mem_target_of_negativeDisc_subset`: if the closed disc of
  radius `√ε` in the first `λ` normalized coordinates lies in the target of the normalized
  chart, the closed ball of radius `√(2ε)` in the coordinates of negative weight lies in the
  target of `φ`.
* `TauCeti.MorseChart.morseCellMap_normalizedChart_image_closedBall`: under the same condition,
  the image of the unit disc under the cell `OpenPartialHomeomorph.morseCellMap` of the
  normalized chart is the descending cell of radius `√(2ε)`.
* `TauCeti.MorseChart.descendingCell_eq_singleton_of_manifoldMorseIndex_eq_zero`: at a critical
  point of index `0`, the descending cell is the point `x`, in any dimension.
* `TauCeti.MorseChart.exists_saddleChart_descendingCell`: at a critical point of index `1` on a
  surface, a chart `ψ` onto an open subset of `EuclideanSpace ℝ (Fin 2)`, with the source of `φ`,
  smooth with a smooth inverse, in which `f = f x - u₀² + u₁²` and in which the
  descending cell of radius `√(2δ)` is the arc `{‖u‖² ≤ δ, u₁ = 0}`. These are the charts of
  `SymplecticGeometry.exists_trivialization_union_descendingArcs`.
* `TauCeti.MorseChart.exists_saddleChart_subset_descendingCell`: such a chart,
  still centred at `x`, with its source inside a given open neighbourhood of `x`, and a radius
  `ρ` such that the description of the cell holds for `δ ≤ ρ²`.

The proof of `TauCeti.MorseChart.exists_saddleChart_descendingCell` follows that
of Tau Ceti's
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_saddle_chart_of_finrank_eq_two` for the
normal form; that theorem gives a saddle chart, but not one attached to a given Morse chart.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963,
  Lemma 2.2 and §3.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

namespace MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseChart E f x)

/-- The squares of the coordinates of `φ.negativeExtend c` add up to the squared Euclidean norm
of `c`. -/
theorem sum_coord_negativeExtend_sq (c : EuclideanSpace ℝ {i // φ.weight i < 0}) :
    ∑ i, φ.coord (φ.negativeExtend c.ofLp) i ^ 2 = ‖c‖ ^ 2 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ φ.weight i < 0), EuclideanSpace.norm_sq_eq]
  have h0 : ∑ i : {i // ¬φ.weight i < 0}, φ.coord (φ.negativeExtend c.ofLp) i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [φ.coord_negativeExtend_of_not_weight_neg _ i.property]; ring
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [φ.coord_negativeExtend_of_weight_neg, Real.norm_eq_abs, sq_abs]

/-- The *descending cell* of radius `r` of the Morse chart `φ`: the image under the inverse of
the chart of the closed Euclidean ball of radius `r` in the coordinates of negative weight, the
coordinates of positive weight being `0`. -/
noncomputable def descendingCell (r : ℝ) : Set M :=
  (fun c : EuclideanSpace ℝ {i // φ.weight i < 0} ↦ φ.toChart.symm (φ.negativeExtend c.ofLp)) ''
    Metric.closedBall 0 r

theorem descendingCell_def (r : ℝ) :
    φ.descendingCell r = (fun c : EuclideanSpace ℝ {i // φ.weight i < 0} ↦
      φ.toChart.symm (φ.negativeExtend c.ofLp)) '' Metric.closedBall 0 r := (rfl)

/-- A point lies in the descending cell of radius `r` exactly when it is the point of the chart
with coordinates `c` of negative weight and `0` of positive weight, for some `c` with
`‖c‖ ≤ r`. -/
theorem mem_descendingCell_iff {r : ℝ} {y : M} :
    y ∈ φ.descendingCell r ↔ ∃ c : EuclideanSpace ℝ {i // φ.weight i < 0}, ‖c‖ ≤ r ∧
      φ.toChart.symm (φ.negativeExtend c.ofLp) = y := by
  simp only [descendingCell_def, mem_image, mem_closedBall_zero_iff]

/-- The point of the chart with coordinates `c` of negative weight and `0` of positive weight lies
in the descending cell of radius `r` when `‖c‖ ≤ r`. -/
theorem toChart_symm_negativeExtend_mem_descendingCell {r : ℝ}
    {c : EuclideanSpace ℝ {i // φ.weight i < 0}} (hc : ‖c‖ ≤ r) :
    φ.toChart.symm (φ.negativeExtend c.ofLp) ∈ φ.descendingCell r :=
  φ.mem_descendingCell_iff.2 ⟨c, hc, rfl⟩

/-- The centre of a Morse chart lies in its descending cell of any radius `r ≥ 0`. -/
theorem mem_descendingCell_self {r : ℝ} (hr : 0 ≤ r) : x ∈ φ.descendingCell r := by
  simpa only [WithLp.ofLp_zero, map_zero, φ.toChart_symm_zero] using
    φ.toChart_symm_negativeExtend_mem_descendingCell (c := 0) (by simpa using hr)

/-- **The descending cell of index `0`.** At a critical point of index `0`, the image of a closed
ball of radius `r ≥ 0` in the (trivial) space of coordinates of negative weight under the inverse
of the Morse chart is the critical point. -/
theorem descendingCell_eq_singleton_of_manifoldMorseIndex_eq_zero
    (h : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) {r : ℝ} (hr : 0 ≤ r) :
    φ.descendingCell r = {x} := by
  have : IsEmpty {i // φ.weight i < 0} := ⟨fun i ↦ by
    have := i.property
    rw [φ.weight_eq_one_of_manifoldMorseIndex_eq_zero h] at this
    norm_num at this⟩
  have hconst : (fun v : EuclideanSpace ℝ {i // φ.weight i < 0} ↦
      φ.toChart.symm (φ.negativeExtend v.ofLp)) = fun _ ↦ x := by
    funext v
    rw [Subsingleton.elim v.ofLp 0, map_zero, φ.toChart_symm_zero]
  rw [descendingCell_def, hconst, (Metric.nonempty_closedBall.2 hr).image_const]

variable [FiniteDimensional ℝ E]

/-- The squared norm of the normalized coordinates is half the sum of the squares of the
coordinates of the Morse chart. -/
theorem norm_normalizedCoord_sq (v : E) :
    ‖φ.normalizedCoord v‖ ^ 2 = 2⁻¹ * ∑ i, φ.coord v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_normalizedCoord, Matrix.dotProduct_self_eq_sum_sq]

/-- The normalized coordinates of index at least the Morse index vanish exactly when the
coordinates of positive weight do. -/
theorem forall_normalizedCoord_eq_zero_iff (v : E) :
    (∀ k : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ k.val →
        φ.normalizedCoord v k = 0) ↔
      ∀ i, ¬φ.weight i < 0 → φ.coord v i = 0 := by
  have hw (k : Fin (Module.finrank ℝ E)) :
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

/-- When the Morse index is `m`, the first `m` normalized coordinates of a vector vanish exactly
when its coordinates of negative weight do. -/
theorem take_normalizedCoord_eq_zero_iff {m : ℕ} (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m)
    (hmE : m ≤ Module.finrank ℝ E) (v : E) :
    EuclideanSpace.take hmE (φ.normalizedCoord v) = 0 ↔
      ∀ i, φ.weight i < 0 → φ.coord v i = 0 := by
  subst hm
  rw [EuclideanSpace.take_eq_zero_iff, ← (Tuple.sort φ.weight).forall_congr_right
    (q := fun i ↦ φ.weight i < 0 → φ.coord v i = 0)]
  refine forall_congr' fun j ↦ ?_
  rw [φ.weight_sort_apply, normalizedCoord_apply, mul_eq_zero, inv_eq_zero,
    or_iff_right (by positivity)]
  split_ifs with hj <;> simp [hj]

/-- **`f` on the stable coordinate plane of a normalized chart.** When the Morse index is `m` and
the first `m` normalized coordinates of a point `y` of the chart source vanish, `f y` is the
critical value plus the square of the norm of the normalized chart at `y`. -/
theorem apply_eq_add_norm_sq_of_take_eq_zero {m : ℕ} (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m)
    (hmE : m ≤ Module.finrank ℝ E) {y : M} (hy : y ∈ φ.toChart.source)
    (h0 : EuclideanSpace.take hmE (φ.normalizedChart y) = 0) :
    f y = f x + ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, EuclideanSpace.real_norm_sq_eq]
  refine congrArg (f x + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · rw [(EuclideanSpace.take_eq_zero_iff hmE).1 h0 j (hm ▸ hj)]
    ring
  · rw [one_mul]

/-- **The descending cell in normalized coordinates.** If the closed ball of radius `r ≥ 0` in
the coordinates of negative weight lies in the target of the Morse chart, its image under the
inverse of the chart is the set of points of the source whose normalized coordinates `u` have
`‖u‖² ≤ r² / 2` and vanish from the index `λ` on, `λ` being the Morse index. -/
theorem descendingCell_eq {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ v : EuclideanSpace ℝ {i // φ.weight i < 0}, ‖v‖ ≤ r →
      φ.negativeExtend v.ofLp ∈ φ.toChart.target) :
    φ.descendingCell r =
      φ.toChart.source ∩ φ.normalizedChart ⁻¹' {u | ‖u‖ ^ 2 ≤ r ^ 2 / 2 ∧
        ∀ k : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ k.val → u k = 0} := by
  ext y
  simp only [mem_descendingCell_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    normalizedChart_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvT := hT v hv
    refine ⟨φ.toChart.map_target hvT, ?_, ?_⟩
    · rw [φ.toChart.right_inv hvT, norm_normalizedCoord_sq, sum_coord_negativeExtend_sq]
      have := pow_le_pow_left₀ (norm_nonneg v) hv 2
      linarith
    · rw [φ.toChart.right_inv hvT, forall_normalizedCoord_eq_zero_iff]
      exact fun i hi ↦ φ.coord_negativeExtend_of_not_weight_neg _ hi
  · rintro ⟨hy, hnorm, hzero⟩
    set w := φ.toChart y
    have hw : φ.negativeExtend (φ.negativeCoord w) = w :=
      φ.negativeExtend_negativeCoord ((φ.forall_normalizedCoord_eq_zero_iff w).1 hzero)
    set v : EuclideanSpace ℝ {i // φ.weight i < 0} := WithLp.toLp 2 (φ.negativeCoord w)
    have hvw : φ.negativeExtend v.ofLp = w := hw
    refine ⟨v, ?_, by rw [hvw, φ.toChart.left_inv hy]⟩
    have hsq : ‖v‖ ^ 2 ≤ r ^ 2 := by
      rw [← sum_coord_negativeExtend_sq, hvw]
      rw [norm_normalizedCoord_sq] at hnorm
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg v) hr two_ne_zero).1 hsq

/-- **From the negative disc of the normalized chart to the ball of negative coordinates.** If the
closed disc of radius `√ε ≥ 0` in the first `k` normalized coordinates, `k` being the Morse
index, lies in the target of the normalized chart of `φ`, then every vector with coordinates `c`
of negative weight, `‖c‖ ≤ √(2ε)`, and `0` of positive weight lies in the target of `φ`. -/
theorem negativeExtend_mem_target_of_negativeDisc_subset {k : ℕ} {ε : ℝ}
    (hkx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (hε : 0 ≤ ε)
    (hdisc : Metric.closedBall 0 √ε ∩
        {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {c : EuclideanSpace ℝ {i // φ.weight i < 0}} (hc : ‖c‖ ≤ √(2 * ε)) :
    φ.negativeExtend c.ofLp ∈ φ.toChart.target := by
  subst hkx
  have hsq : ‖c‖ ^ 2 ≤ 2 * ε := by
    have h := pow_le_pow_left₀ (norm_nonneg c) hc 2
    rwa [Real.sq_sqrt (by linarith)] at h
  have hmem := hdisc (a := φ.normalizedCoord (φ.negativeExtend c.ofLp)) ⟨?_, ?_⟩
  · simpa using hmem
  · rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_normalizedCoord_sq, sum_coord_negativeExtend_sq]
    linarith
  · exact (φ.forall_normalizedCoord_eq_zero_iff _).2 fun i hi ↦
      φ.coord_negativeExtend_of_not_weight_neg _ hi

/-- **The Morse cell of the normalized chart is a descending cell.** If the closed disc of radius
`√ε` in the first `k` normalized coordinates, `k` being the Morse index, lies in the target of
the normalized chart `ψ` of `φ`, then the image of the unit disc under the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` is the descending cell of radius `√(2ε)` of `φ`. -/
theorem morseCellMap_normalizedChart_image_closedBall {k : ℕ} {ε : ℝ} (hk : k ≤ Module.finrank ℝ E)
    (hkx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (hε : 0 < ε)
    (hdisc : Metric.closedBall 0 √ε ∩
        {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target) :
    φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε '' Metric.closedBall 0 1 =
      φ.descendingCell √(2 * ε) := by
  rw [OpenPartialHomeomorph.morseCellMap_image_closedBall hdisc hk hε,
    φ.descendingCell_eq (Real.sqrt_nonneg _) fun c hc ↦
      φ.negativeExtend_mem_target_of_negativeDisc_subset hkx hε.le hdisc hc,
    Real.sq_sqrt (by linarith), hkx]
  ext y
  simp

omit [FiniteDimensional ℝ E] in
/-- **The descending arc of index `1` on a surface.** At a critical point of index `1` of `f` on
a manifold modelled on a plane, the Morse chart `φ` followed by its normalized coordinates is a
chart `ψ` onto an open subset of `EuclideanSpace ℝ (Fin 2)` with the same source, centred at `x`,
smooth with a smooth inverse, in which `f = f x - u₀² + u₁²`; its target contains a closed ball
around `0`, and for `δ ≥ 0` such that the ball of radius `√(2δ)` in the coordinate of negative
weight lies in the target of `φ`, the image of that ball under the inverse of `φ` is the arc of
the points of the source with `‖ψ y‖² ≤ δ` and `ψ y 1 = 0`. -/
theorem exists_saddleChart_descendingCell (hdim : Module.finrank ℝ E = 2)
    (hindex : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)),
      ψ.source = φ.toChart.source ∧ ψ x = 0 ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ ψ.symm ψ.target ∧
      (∀ y ∈ ψ.source, f y = f x - ψ y 0 ^ 2 + ψ y 1 ^ 2) ∧
      (∃ ρ > 0, Metric.closedBall 0 ρ ⊆ ψ.target) ∧
      ∀ δ, 0 ≤ δ → (∀ v : EuclideanSpace ℝ {i // φ.weight i < 0}, ‖v‖ ≤ √(2 * δ) →
          φ.negativeExtend v.ofLp ∈ φ.toChart.target) →
        φ.descendingCell √(2 * δ) =
          ψ.source ∩ ψ ⁻¹' {u | ‖u‖ ^ 2 ≤ δ ∧ u 1 = 0} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  -- Relabel the normalized coordinates by `Fin 2`.
  set e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph.transHomeomorph e.toHomeomorph
  have hψe (y : M) : ψ y = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
      (φ.normalizedChart y) := by
    simp only [ψ, e, OpenPartialHomeomorph.transHomeomorph_apply,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply]
  have hsource : ψ.source = φ.toChart.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source,
      PartialDiffeomorph.toOpenPartialHomeomorph_source, φ.normalizedChart_source]
  have hψ (y : M) (k : Fin 2) : ψ y k = φ.normalizedChart y ((finCongr hdim).symm k) := by
    simp [hψe]
  have hnorm (y : M) : ‖ψ y‖ = ‖φ.normalizedChart y‖ := by
    rw [hψe, LinearIsometryEquiv.norm_map]
  have h1 : ((finCongr hdim).symm 1).val = 1 := by simp
  have hψx : ψ x = 0 := by
    rw [hψe, φ.normalizedChart_apply_self, map_zero]
  refine ⟨ψ, hsource, hψx, ?_, ?_, fun y hy ↦ ?_, ?_, fun δ hδ hT ↦ ?_⟩
  · exact e.contDiff.contMDiff.comp_contMDiffOn φ.normalizedChart.contMDiffOn_toFun
  · exact φ.normalizedChart.contMDiffOn_invFun.comp e.symm.contDiff.contMDiff.contMDiffOn
      fun _ hv ↦ hv
  · rw [φ.eq_quadratic_normalizedChart (hsource ▸ hy), hindex, ← Equiv.sum_comp (finCongr hdim.symm)
      (fun i ↦ (if i.val < 1 then -1 else 1) * φ.normalizedChart y i ^ 2), Fin.sum_univ_two,
      hψ, hψ]
    norm_num [Fin.val_cast]
    ring
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target 0
      (hψx ▸ ψ.map_source (hsource ▸ φ.mem_source))
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  · rw [φ.descendingCell_eq (Real.sqrt_nonneg _) hT,
      Real.sq_sqrt (by linarith), mul_div_cancel_left₀ _ two_ne_zero]
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hnorm, hindex, hsource]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [hψ]
    refine ⟨fun H ↦ H _ (by rw [h1]), fun H k hk ↦ ?_⟩
    rwa [show k = (finCongr hdim).symm 1 from Fin.ext (by have := k.isLt; omega)]

omit [FiniteDimensional ℝ E] in
/-- A saddle chart at a critical point `x` of index `1` on a surface, attached to a Morse chart
`φ` at `x`, centred at `x`, smooth with a smooth inverse and with source inside the source of
`φ` and inside a given open neighbourhood `s` of `x`: in the chart
`f = f x - u₀² + u₁²`, its target contains a closed ball of radius `ρ > 0`, and for
`0 ≤ δ ≤ ρ²` such that the ball of radius `√(2δ)` in the coordinates of negative weight lies
in the target of `φ`, the descending cell of `φ` of that radius is the arc
`{‖u‖² ≤ δ, u₁ = 0}`. -/
theorem exists_saddleChart_subset_descendingCell
    (hdim : Module.finrank ℝ E = 2) (hindex : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) {s : Set M}
    (hs : IsOpen s) (hx : x ∈ s) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)),
      ψ.source ⊆ φ.toChart.source ∩ s ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ ψ.symm ψ.target ∧
      (∀ y ∈ ψ.source, f y = f x - ψ y 0 ^ 2 + ψ y 1 ^ 2) ∧
      ∃ ρ > 0, Metric.closedBall 0 ρ ⊆ ψ.target ∧ ∀ δ, 0 ≤ δ → δ ≤ ρ ^ 2 →
        (∀ v : EuclideanSpace ℝ {i // φ.weight i < 0}, ‖v‖ ≤ √(2 * δ) →
          φ.negativeExtend v.ofLp ∈ φ.toChart.target) →
        φ.descendingCell √(2 * δ) = ψ.source ∩ ψ ⁻¹' {u | ‖u‖ ^ 2 ≤ δ ∧ u 1 = 0} := by
  obtain ⟨ψ₀, hsrc, hx0, hψ₀, hψ₀_symm, hfψ₀, -, hcell⟩ :=
    φ.exists_saddleChart_descendingCell hdim hindex
  have hxs : x ∈ ψ₀.source := hsrc ▸ φ.mem_source
  -- The chart points over `s` form an open set `U` around `ψ₀ x = 0`.
  set U := ψ₀.target ∩ ψ₀.symm ⁻¹' s
  have hU : IsOpen U := ψ₀.isOpen_inter_preimage_symm hs
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
    refine ⟨hx0 ▸ ψ₀.map_source hxs, ?_⟩
    rw [mem_preimage, ← hx0, ψ₀.left_inv hxs]
    exact hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  set ψ := ψ₀.restrOpen s hs
  have hψt : ψ.target = U := by simp [ψ, U, OpenPartialHomeomorph.restrOpen_toPartialEquiv]
  have hρU : Metric.closedBall 0 (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  refine ⟨ψ, (ψ₀.restrOpen_source s hs).trans_subset (inter_subset_inter_left _ hsrc.le),
    (ψ₀.restrOpen_source s hs).symm ▸ ⟨hxs, hx⟩, (ψ₀.coe_restrOpen hs).symm ▸ hx0,
    hψ₀.mono (by simp [ψ]), ?_, fun y hy ↦ hfψ₀ y ?_, r / 2,
    by positivity, hψt ▸ hρU, fun δ hδ hδρ hT ↦ ?_⟩
  · rw [ψ₀.coe_restrOpen_symm hs, hψt]
    exact hψ₀_symm.mono inter_subset_left
  · rw [ψ₀.restrOpen_source s hs] at hy
    exact hy.1
  rw [hcell δ hδ hT, ψ₀.restrOpen_source s hs, ψ₀.coe_restrOpen hs]
  refine Subset.antisymm (fun y ⟨hy, hyδ⟩ ↦ ⟨⟨hy, ?_⟩, hyδ⟩) fun y hy ↦ ⟨hy.1.1, hy.2⟩
  have hyU : ψ₀ y ∈ U := hρU <| mem_closedBall_zero_iff.2 <|
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hyδ.1.trans hδρ)
  simpa [ψ₀.left_inv hy] using hyU.2

end MorseChart

end TauCeti

end
