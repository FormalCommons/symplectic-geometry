/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The flow-out map of the lower level of the standard handle

Let `0 < a`, `0 < b` and `0 < c`, and let `∂₋` be the boundary of the sublevel
`{modelHandle (k + 1) 0 a b ≤ -c}` of `ℂᵏ⁺¹ × ℂ⁰`, with the manifold structure of a sublevel at a
regular value (`TauCeti.scalarRegularSublevelChartedSpace`), as in the statement of
`SymplecticGeometry.exists_diffeomorph_opens_mpullback_eq_modelHandle`. Its points are those of
the level `{modelHandle (k + 1) 0 a b = -c}` (`SymplecticGeometry.modelHandle_coe_boundary`, from
`TauCeti.boundary_scalarRegularSublevel`). This file studies the map
`SymplecticGeometry.modelHandleFlowOut k n a b c : ℝ × ∂₋ → ℂᵏ⁺¹ × ℂ⁰`, `χ (t, v) = φ_t v`,
where `φ` is the linear flow of the handle field `modelHandleField (k + 1) 0`.

Write `Eᵤ = {p | s p = 0}`, where `s = |x|²` is the first shape coordinate of `p = (x + i y, w)`:
the points whose first component has zero real part. The flow preserves `Eᵤ`
(`SymplecticGeometry.shape_fst_modelHandleField_flow_eq_zero_iff`), and the handle function is
`b t ≥ 0` on it, so `Eᵤ` does not meet the level `-c`.

## Main results

* `SymplecticGeometry.contMDiff_modelHandleFlowOut`: the flow-out map is smooth, as the linear
  flow (`ContinuousLinearMap.contMDiff_flow_uncurry`) composed with the inclusions of `∂₋` into
  the sublevel and of the sublevel into `ℂᵏ⁺¹ × ℂ⁰`.
* `SymplecticGeometry.injective_modelHandleFlowOut`: it is injective. If `φ_t v = φ_t' v'`, then
  `φ_{t - t'} v = v'`, and the handle function, strictly increasing along the orbit of `v`
  (`SymplecticGeometry.strictMono_modelHandle_modelHandleField_flow`), takes the value `-c` at
  the times `0` and `t - t'`.
* `SymplecticGeometry.range_modelHandleFlowOut`: its range is `Eᵤᶜ`. The orbit of a point `p`
  with `s p > 0` meets the level `-c` at some time `T`
  (`SymplecticGeometry.exists_modelHandle_modelHandleField_flow_eq`, by the intermediate value
  theorem), and then `p = χ (-T, φ_T p)`.
* `SymplecticGeometry.isOpen_range_modelHandleFlowOut`: the range is open.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.3, for the standard handle.
-/

public section

open Function Module Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {k n : ℕ}

/-! ### The flow-out map -/

section FlowOut

variable (k n) (a b c : ℝ)
  [ChartedSpace (EuclideanHalfSpace (n + 1))
    {p : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0) |
      modelHandle (k + 1) 0 a b p ≤ -c}]

/-- The **flow-out map of the lower level** of the standard handle of index `k + 1`: the map
`(t, v) ↦ φ_t v` from `ℝ × ∂₋` to `ℂᵏ⁺¹ × ℂ⁰`, where `∂₋` is the boundary of the sublevel
`{modelHandle (k + 1) 0 a b ≤ -c}` and `φ` the flow of the handle field. -/
noncomputable def modelHandleFlowOut
    (q : ℝ × (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
    EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0) :=
  (modelHandleField (k + 1) 0).flow q.1 (q.2 : {p | modelHandle (k + 1) 0 a b p ≤ -c})

/-- The flow-out map at `(t, v)` is the point `φ_t v`. -/
theorem modelHandleFlowOut_apply (t : ℝ)
    (v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
    modelHandleFlowOut k n a b c (t, v) =
      (modelHandleField (k + 1) 0).flow t (v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :=
  (rfl)

end FlowOut

variable {a b c : ℝ}

/-- The points of the lower level `∂₋` lie on the level `-c` of the handle function. -/
theorem modelHandle_coe_boundary (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c},
      modelHandle (k + 1) 0 a b
        ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
          EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = -c := by
  intro v
  exact (Set.ext_iff.1 (boundary_scalarRegularSublevel
    (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
    (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff) _).1 v.property

/-- **The flow-out map is smooth**, for the product of the model of `ℝ` and the model `𝓡 n` of
the boundary `∂₋` of the sublevel. -/
theorem contMDiff_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ∞
      (modelHandleFlowOut k n a b c) := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hι := contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf
  exact (modelHandleField (k + 1) 0).contMDiff_flow_uncurry (n := ⊤).comp (contMDiff_fst.prodMk
    ((hι.comp contMDiff_subtypeVal_boundary).comp contMDiff_snd))

/-- **The flow-out map is injective**: the orbit of a point of `∂₋` meets the level `-c` only
at time `0`, since the handle function increases strictly along it. -/
theorem injective_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    Injective (modelHandleFlowOut k n a b c) := by
  intro ⟨t, v⟩ ⟨t', v'⟩ h
  set A := modelHandleField (k + 1) 0
  have hv := modelHandle_coe_boundary ha hb hc hn v
  have hv' := modelHandle_coe_boundary ha hb hc hn v'
  rw [modelHandleFlowOut_apply, modelHandleFlowOut_apply] at h
  -- Flowing back by `t'`, the orbit of `v` reaches `v'` at the time `t - t'`.
  have h' : A.flow (t - t') (v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) =
      (v' : {p | modelHandle (k + 1) 0 a b p ≤ -c}) := by
    rw [sub_eq_neg_add, Flow.map_add, h, ← Flow.map_add, neg_add_cancel,
      Flow.map_zero_apply]
  have hmono := strictMono_modelHandle_modelHandleField_flow ha hb.le
    (shape_fst_pos_of_modelHandle_eq_neg ha hb.le hc hv)
  have htt : t - t' = 0 := hmono.injective <| by
    simp only [Flow.map_zero_apply, A, h', hv, hv']
  obtain rfl : t = t' := sub_eq_zero.1 htt
  rw [sub_self, Flow.map_zero_apply] at h'
  rw [Subtype.ext (Subtype.ext h')]

/-- **The range of the flow-out map** is the complement of the unstable set
`Eᵤ = {p | s p = 0}`, the points `p = (x + i y, w)` with `x = 0`. -/
theorem range_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    range (modelHandleFlowOut k n a b c) = {p | (shape p).1 = 0}ᶜ := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  set A := modelHandleField (k + 1) 0
  ext p
  simp only [mem_range, mem_compl_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, v⟩, rfl⟩
    rw [modelHandleFlowOut_apply, shape_fst_modelHandleField_flow_eq_zero_iff]
    exact (shape_fst_pos_of_modelHandle_eq_neg ha hb.le hc
      (modelHandle_coe_boundary ha hb hc hn v)).ne'
  · intro hp
    obtain ⟨T, hT⟩ := exists_modelHandle_modelHandleField_flow_eq ha hb.le hc
      (lt_of_le_of_ne (shape_fst_nonneg p) (Ne.symm hp))
    have hmem : (⟨A.flow T p, hT.le⟩ : {p | modelHandle (k + 1) 0 a b p ≤ -c}) ∈
        (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} := by
      rw [boundary_scalarRegularSublevel hreg hn (by simp) hf]
      exact hT
    refine ⟨(-T, ⟨_, hmem⟩), ?_⟩
    rw [modelHandleFlowOut_apply]
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **The range of the flow-out map is open**: it is the complement of the closed unstable set.
-/
theorem isOpen_range_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    IsOpen (range (modelHandleFlowOut k n a b c)) := by
  rw [range_modelHandleFlowOut ha hb hc hn]
  exact (isClosed_eq (contDiff_shape (n := 0)).continuous.fst continuous_const).isOpen_compl

end SymplecticGeometry

end
