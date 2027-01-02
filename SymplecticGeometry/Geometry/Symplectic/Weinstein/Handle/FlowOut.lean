/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Dynamics.Flow.LevelCrossing
public import Mathlib.Geometry.Manifold.Diffeomorph
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.Linear
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary

/-!
# The flow-out map of the lower level of the standard handle

Let `0 < a`, `0 < b` and `0 < c`, and let `∂₋` be the boundary of the sublevel
`{modelHandle (k + 1) 0 a b ≤ -c}` of `ℂᵏ⁺¹ × ℂ⁰`, with the manifold structure of a sublevel at a
regular value (`TauCeti.scalarRegularSublevelChartedSpace`), as in the statement of
`SymplecticGeometry.exists_diffeomorph_opens_mpullback_eq_modelHandle`. Its points are those of
the level `{modelHandle (k + 1) 0 a b = -c}`
(`TauCeti.apply_eq_of_mem_boundary_scalarRegularSublevel`, from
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
* `SymplecticGeometry.modelHandleFlowOutDiffeomorph`: the flow-out map is a diffeomorphism from
  `ℝ × ∂₋` onto the open set `Eᵤᶜ` (`SymplecticGeometry.modelHandleUnstableSetCompl`), with
  `SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_apply`. Its inverse is written down:
  `p ↦ (-T p, φ_{T p} p)`, where `T p = Flow.levelCrossingTime φ (modelHandle …) (-c) p` is the
  time at which the orbit of `p` crosses the level `-c`
  (`SymplecticGeometry.modelHandleFlowOutDiffeomorph_symm_apply_fst`,
  `SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_symm_apply_snd`). The orbit of a point
  of `∂₋` is on that level only at the time `0`, so the orbit of `φ_t v` crosses it at the time
  `-t` (`Flow.levelCrossingTime_flow_of_subsingleton`). Off `Eᵤ` the handle function
  increases strictly along the field where it equals `-c`
  (`SymplecticGeometry.mvfderiv_modelHandle_modelHandleField`), so the crossing time and the
  crossing point are smooth there (`TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant`,
  `TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`). A map into `∂₋` is smooth when
  its composite with the inclusion into `ℂᵏ⁺¹ × ℂ⁰` is
  (`TauCeti.contMDiff_iff_comp_coe_boundary_scalarRegularSublevel`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.3, for the standard handle.
-/

public section

open Function Module Set TauCeti TopologicalSpace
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
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  set A := modelHandleField (k + 1) 0
  have hv := apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v
  have hv' := apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v'
  rw [modelHandleFlowOut_apply, modelHandleFlowOut_apply] at h
  -- Flowing back by `t'`, the orbit of `v` reaches `v'` at the time `t - t'`.
  have h' : A.flow (t - t') (v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) =
      (v' : {p | modelHandle (k + 1) 0 a b p ≤ -c}) := by
    rw [sub_eq_neg_add, Flow.map_add, h, ← Flow.map_add, neg_add_cancel,
      Flow.map_zero_apply]
  -- The point `v` is not `0`, where the handle function vanishes.
  have hv0 : ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
      EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ≠ 0 := by
    intro h0
    have := shape_fst_pos_of_modelHandle_neg hb.le (hv ▸ neg_lt_zero.2 hc)
    simp [h0, shape_zero] at this
  have htt : t - t' = 0 := (strictMono_modelHandle_modelHandleField_flow ha hb hv0).injective <| by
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
    exact (shape_fst_pos_of_modelHandle_neg hb.le
      (apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v ▸
        neg_lt_zero.2 hc)).ne'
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

/-! ### The complement of the unstable set -/

/-- The complement of the unstable set `Eᵤ = {p | s p = 0}` of the handle field, as an open set
of `ℂᵏ × ℂᵐ`: the points `p = (x + i y, w)` with `x ≠ 0`. -/
noncomputable def modelHandleUnstableSetCompl (k m : ℕ) :
    Opens (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  ⟨{p | (shape p).1 = 0}ᶜ,
    (isClosed_eq (contDiff_shape (n := 0)).continuous.fst continuous_const).isOpen_compl⟩

@[simp]
theorem mem_modelHandleUnstableSetCompl {m : ℕ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    p ∈ modelHandleUnstableSetCompl k m ↔ (shape p).1 ≠ 0 :=
  Iff.rfl

/-! ### The flow-out map as a diffeomorphism -/

/-- **The flow-out map is a diffeomorphism onto the complement of the unstable set.** For
`0 < a`, `0 < b` and `0 < c`, the map `(t, v) ↦ φ_t v` is a diffeomorphism from `ℝ × ∂₋` onto
the open set `Eᵤᶜ = modelHandleUnstableSetCompl (k + 1) 0`
(`SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_apply`). Its inverse sends `p` to
`(-T, φ_T p)`, where `T` is the time at which the orbit of `p` crosses the level `-c`
(`SymplecticGeometry.modelHandleFlowOutDiffeomorph_symm_apply_fst`,
`SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_symm_apply_snd`). -/
noncomputable def modelHandleFlowOutDiffeomorph (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    (ℝ × (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}) ≃ₘ⟮𝓘(ℝ).prod (𝓡 n),
      𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))⟯
      modelHandleUnstableSetCompl (k + 1) 0 :=
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  -- The points of `∂₋` lie on the level `-c`, and are not `0`.
  have hv : ∀ v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c},
      modelHandle (k + 1) 0 a b (v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) = -c :=
    apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf
  have hv0 : ∀ v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c},
      ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ≠ 0 := fun v h0 ↦ by
    have := shape_fst_pos_of_modelHandle_neg hb.le ((hv v).symm ▸ neg_lt_zero.2 hc)
    simp [h0, shape_zero] at this
  -- An orbit of a point of `∂₋` is on the level `-c` only at the time `0`, so the orbit of
  -- `φ_t v` crosses it at the time `-t`.
  have hT0 : ∀ (t : ℝ) (v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}),
      Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c)
        ((modelHandleField (k + 1) 0).flow t (v : {p | modelHandle (k + 1) 0 a b p ≤ -c})) =
        -t := fun t v ↦ by
    have hsub : {s | modelHandle (k + 1) 0 a b ((modelHandleField (k + 1) 0).flow s
        (v : {p | modelHandle (k + 1) 0 a b p ≤ -c})) = -c}.Subsingleton := fun s hs s' hs' ↦
      (strictMono_modelHandle_modelHandleField_flow ha hb (hv0 v)).injective (hs.trans hs'.symm)
    rw [Flow.levelCrossingTime_flow_of_subsingleton hsub ⟨0, by rw [Flow.map_zero_apply, hv v]⟩,
      Flow.levelCrossingTime_eq_zero_of_subsingleton hsub (hv v), zero_sub]
  -- The crossing time and the crossing point of the level `-c` are smooth off `Eᵤ`.
  have hΦ : flowOf (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)))
      (fun p ↦ modelHandleField (k + 1) 0 p) = ⇑(modelHandleField (k + 1) 0).flow :=
    funext₂ (modelHandleField (k + 1) 0).flowOf_eq_flow
  have hinv : IsInvariant (modelHandleField (k + 1) 0).flow
      (modelHandleUnstableSetCompl (k + 1) 0 : Set _) := fun t p hp ↦
    (shape_fst_modelHandleField_flow_eq_zero_iff t).not.2 hp
  have hgv : ∀ y ∈ (modelHandleUnstableSetCompl (k + 1) 0 : Set _),
      modelHandle (k + 1) 0 a b y = -c → 0 <
        mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
          (modelHandle (k + 1) 0 a b) y (modelHandleField (k + 1) 0 y) := fun y hy _ ↦ by
    rw [mvfderiv_modelHandle_modelHandleField]
    have := lt_of_le_of_ne (shape_fst_nonneg y) (Ne.symm hy)
    positivity
  -- The orbit of a point off `Eᵤ` is on the level `-c` at its crossing time.
  have hcross : ∀ p : modelHandleUnstableSetCompl (k + 1) 0, modelHandle (k + 1) 0 a b
      ((modelHandleField (k + 1) 0).flow (Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow
        (modelHandle (k + 1) 0 a b) (-c) p) p) = -c := fun p ↦
    Flow.apply_flow_levelCrossingTime (exists_modelHandle_modelHandleField_flow_eq ha hb.le hc
      (lt_of_le_of_ne (shape_fst_nonneg _) (Ne.symm p.property)))
  have hex : ∀ p : modelHandleUnstableSetCompl (k + 1) 0, p.val ∈
      (modelHandleUnstableSetCompl (k + 1) 0 : Set _) ∩
        {x | ∃ t, modelHandle (k + 1) 0 a b ((modelHandleField (k + 1) 0).flow t x) = -c} :=
    fun p ↦ ⟨p.property, _, hcross p⟩
  have hT := contMDiffOn_levelCrossingTime_of_isInvariant (n := ⊤) le_top
    contMDiff_modelHandleField isCompleteVectorField_modelHandleField hΦ hf
    (modelHandleUnstableSetCompl (k + 1) 0).isOpen hinv hgv
  have hP := contMDiffOn_flow_levelCrossingTime_of_isInvariant (n := ⊤) le_top
    contMDiff_modelHandleField isCompleteVectorField_modelHandleField hΦ hf
    (modelHandleUnstableSetCompl (k + 1) 0).isOpen hinv hgv
  { toFun q := ⟨modelHandleFlowOut k n a b c q,
      (range_modelHandleFlowOut ha hb hc hn).subset (mem_range_self q)⟩
    invFun p :=
      (-Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c) p,
        ⟨⟨(modelHandleField (k + 1) 0).flow (Flow.levelCrossingTime
            (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c) p) p,
          (hcross p).le⟩, by
          rw [boundary_scalarRegularSublevel hreg hn (by simp) hf]
          exact hcross p⟩)
    left_inv := fun ⟨t, v⟩ ↦ by
      simp only [modelHandleFlowOut_apply,
        hT0, neg_neg, ← Flow.map_add,
        neg_add_cancel, Flow.map_zero_apply]
    right_inv := fun p ↦ Subtype.ext <| by
      simp only [modelHandleFlowOut_apply, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
      (contMDiff_modelHandleFlowOut ha hb hc hn)
    contMDiff_invFun :=
      ((hT.comp_contMDiff contMDiff_subtypeVal hex).neg).prodMk
        ((contMDiff_iff_comp_coe_boundary_scalarRegularSublevel hreg hn (by simp) hf le_rfl).2
          (hP.comp_contMDiff contMDiff_subtypeVal hex)) }

/-- The diffeomorphism `SymplecticGeometry.modelHandleFlowOutDiffeomorph` is the flow-out map. -/
theorem coe_modelHandleFlowOutDiffeomorph_apply (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ q, (modelHandleFlowOutDiffeomorph ha hb hc hn q :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
      modelHandleFlowOut k n a b c q :=
  fun _ ↦ rfl

/-- The time component of the inverse of `SymplecticGeometry.modelHandleFlowOutDiffeomorph` at
`p` is `-T`, where `T` is the time at which the orbit of `p` crosses the level `-c`. -/
theorem modelHandleFlowOutDiffeomorph_symm_apply_fst (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1)
    (p : modelHandleUnstableSetCompl (k + 1) 0) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ((modelHandleFlowOutDiffeomorph ha hb hc hn).symm p).1 =
      -Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c)
        p :=
  (rfl)

/-- The point of `∂₋` given by the inverse of `SymplecticGeometry.modelHandleFlowOutDiffeomorph`
at `p` is the point `φ_T p` where the orbit of `p` crosses the level `-c`. -/
theorem coe_modelHandleFlowOutDiffeomorph_symm_apply_snd (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1)
    (p : modelHandleUnstableSetCompl (k + 1) 0) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ((((modelHandleFlowOutDiffeomorph ha hb hc hn).symm p).2 :
        {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
      (modelHandleField (k + 1) 0).flow (Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow
        (modelHandle (k + 1) 0 a b) (-c) p) p :=
  (rfl)

end SymplecticGeometry

end
