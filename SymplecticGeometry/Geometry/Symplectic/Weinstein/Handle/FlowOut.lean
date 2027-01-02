/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StandardSphere
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.VectorField.Constant
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import Mathlib.Geometry.Manifold.Diffeomorph
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.Linear
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic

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

## The symplectic identities

Let `σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` be the constant form, `X` the handle field and
`α' = fillingContactForm σ' X'` the contact form on `∂₋` of the strong filling
`SymplecticGeometry.isStrongFilling_modelHandle`, for the pull-backs `σ'` and `X'` of `σ` and `X`
to the sublevel. The identities for the form and the field are in the conventions of
`SymplecticGeometry.IsStrongFilling.mpullback_completionEnd_completionForm` and
`SymplecticGeometry.IsStrongFilling.mfderiv_completionEnd_apply`, the same identities for the end
of the completion of a strong filling. The primitive `ι_X σ` pulls back to `eᵗ (-α')`, so it is
`-ι_X σ` that pulls back to `eᵗ α'`, as the primitive of the completion does
(`SymplecticGeometry.IsStrongFilling.mpullback_completionEnd_completionPrimitive`). The
identities are Tau Ceti's identities for the local Liouville flow out of a hypersurface,
`TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`,
`TauCeti.mpullback_flowOf_comp_mextDeriv_apply` and `TauCeti.mfderiv_flowOf_comp_apply`, applied
to the primitive `ι_X σ` of `σ` (`TauCeti.IsLiouvilleVectorField.mextDerivₗ_interiorₗ`) and the
inclusion of `∂₋`, whose pull-back of `ι_X σ` is `-α'`
(`SymplecticGeometry.fillingContactForm_scalarRegularSublevel_eq_neg_mpullback_interiorₗ`): the
local flow of the linear field `X` is its linear flow (`ContinuousLinearMap.flowOf_eq_flow`),
defined for all times.

* `SymplecticGeometry.modelHandleFlowOut_eq_flowOf`: the flow-out map is Tau Ceti's local flow
  map.
* `SymplecticGeometry.mpullback_modelHandleFlowOut`: `χ^* σ = d(eᵗ (-α'))`.
* `SymplecticGeometry.mpullback_modelHandleFlowOut_interior`: `χ^* (ι_X σ) = eᵗ (-α')`.
* `SymplecticGeometry.mfderiv_modelHandleFlowOut_apply`: `dχ (∂ₜ) = X ∘ χ`.

## Main results

* `SymplecticGeometry.contMDiff_modelHandleFlowOut`: the flow-out map is smooth, as the linear
  flow (`ContinuousLinearMap.contMDiff_flow_uncurry`) composed with the inclusions of `∂₋` into
  the sublevel and of the sublevel into `ℂᵏ⁺¹ × ℂ⁰`.
* `SymplecticGeometry.injective_modelHandleFlowOut`: it is injective. If `φ_t v = φ_t' v'`, then
  `φ_{t - t'} v = v'`, and the handle function, strictly increasing along the orbit of `v`
  (`SymplecticGeometry.strictMono_modelHandle_modelHandleField_flow`), takes the value `-c` at
  the times `0` and `t - t'`.
* `SymplecticGeometry.range_modelHandleFlowOut`: its range is the complement
  `SymplecticGeometry.modelHandleUnstableSetCompl (k + 1) 0` of `Eᵤ`, an open set
  (`SymplecticGeometry.isOpen_range_modelHandleFlowOut`). The orbit of a point `p` with `s p > 0`
  meets the level `-c` at some time `T`
  (`SymplecticGeometry.exists_modelHandle_modelHandleField_flow_eq`, by the intermediate value
  theorem), and then `p = χ (-T, φ_T p)`. A point of the sublevel on the level `-c` is in `∂₋`
  (`TauCeti.mem_boundary_scalarRegularSublevel_iff`).
* `SymplecticGeometry.levelCrossingTime_modelHandleFlowOut`: the orbit of a point of `∂₋` is on
  the level `-c` only at the time `0` (the points of `∂₋` are not `0`,
  `SymplecticGeometry.coe_ne_zero_of_mem_boundary_modelHandle`), so the orbit of `φ_t v` crosses
  it at the time `-t` (`Flow.levelCrossingTime_flow_of_subsingleton`).
* `SymplecticGeometry.contMDiffOn_levelCrossingTime_modelHandle`,
  `SymplecticGeometry.contMDiffOn_flow_levelCrossingTime_modelHandle`: off `Eᵤ`, an invariant set
  (`SymplecticGeometry.isInvariant_modelHandleUnstableSetCompl`) on which the handle function
  increases strictly along the field
  (`SymplecticGeometry.mvfderiv_modelHandle_modelHandleField_pos`), the time `T p` at which the
  orbit of `p` crosses the level `-c` and the crossing point `φ_{T p} p` are smooth
  (`TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant`,
  `TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`). The orbit is on the level at that
  time (`SymplecticGeometry.modelHandle_modelHandleField_flow_levelCrossingTime`).
* `SymplecticGeometry.modelHandleFlowOutDiffeomorph`: the flow-out map is a diffeomorphism from
  `ℝ × ∂₋` onto `Eᵤᶜ`, with `SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_apply`. Its
  inverse is `p ↦ (-T p, φ_{T p} p)`, where `T p = Flow.levelCrossingTime φ (modelHandle …) (-c) p`
  (`SymplecticGeometry.modelHandleFlowOutDiffeomorph_symm_apply_fst`,
  `SymplecticGeometry.coe_modelHandleFlowOutDiffeomorph_symm_apply_snd`). A map into `∂₋` is
  smooth when its composite with the inclusion into `ℂᵏ⁺¹ × ℂ⁰` is
  (`TauCeti.contMDiff_iff_comp_coe_boundary_scalarRegularSublevel`).

## Near the unstable set

Let `Λ'` be the attaching sphere in `∂₋`: its points whose image in `ℂᵏ⁺¹ × ℂ⁰` is in
`ι₀ (sphere 0 √(c / a))` (`SymplecticGeometry.range_modelDisc_inter_preimage_modelHandle_neg`).

* `SymplecticGeometry.tendsto_levelCrossingTime_modelHandle_atBot`,
  `SymplecticGeometry.tendsto_flow_levelCrossingTime_modelHandle_nhdsSet`: as `p` tends to a point
  of `Eᵤ` off `Eᵤ`, the crossing time `T p` tends to `-∞`, and the crossing point `φ_{T p} p`
  tends to the sphere `ι₀ (sphere 0 √(c / a))`, in the sense of `𝓝ˢ`. In the coordinates of
  `SymplecticGeometry.modelHandleField_flow_apply`, the level gives `a e^{-T}² s p ≥ c`, so
  `s p → 0` forces `e^{-T}` to blow up; then `t (φ_{T p} p) → 0` and `s (φ_{T p} p) → c / a`
  (`SymplecticGeometry.isProperMap_shape`, `IsClosedMap.comap_nhds_eq`,
  `SymplecticGeometry.preimage_shape_singleton_mk_zero`).
* `SymplecticGeometry.tendsto_fst_of_tendsto_modelHandleFlowOut`,
  `SymplecticGeometry.tendsto_snd_of_tendsto_modelHandleFlowOut`: if `χ (tᵢ, vᵢ)` tends to a
  point of `Eᵤ`, then `tᵢ → ∞` and `vᵢ` tends to `Λ'` in `∂₋`.
* `SymplecticGeometry.isOpen_compl_union_image_modelHandleFlowOut`: for an open `V ⊆ ∂₋` that
  contains `Λ'` and any `T`, the set `Eᵤ ∪ χ ((T, ∞) × V)` is open.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.3, for the standard handle.
-/

public section

open Filter Function Metric Module Set TauCeti Topology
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

/-- **The points of `∂₋` are not `0`**: they lie on the level `-c < 0`, and the handle function
vanishes at `0`. -/
theorem coe_ne_zero_of_mem_boundary_modelHandle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c},
      ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ≠ 0 := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  intro v h0
  have hv := apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v
  rw [h0, modelHandle_apply_zero] at hv
  linarith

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
  have htt : t - t' = 0 := (strictMono_modelHandle_modelHandleField_flow ha hb
      (coe_ne_zero_of_mem_boundary_modelHandle ha hb hc hn v)).injective <| by
    simp only [Flow.map_zero_apply, A, h', hv, hv']
  obtain rfl : t = t' := sub_eq_zero.1 htt
  rw [sub_self, Flow.map_zero_apply] at h'
  rw [Subtype.ext (Subtype.ext h')]

/-- **The range of the flow-out map** is the complement `modelHandleUnstableSetCompl (k + 1) 0` of
the unstable set `Eᵤ = {p | s p = 0}`, the points `p = (x + i y, w)` with `x ≠ 0`. -/
theorem range_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    range (modelHandleFlowOut k n a b c) = (modelHandleUnstableSetCompl (k + 1) 0 : Set _) := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  ext p
  simp only [mem_range, SetLike.mem_coe, mem_modelHandleUnstableSetCompl]
  constructor
  · rintro ⟨⟨t, v⟩, rfl⟩
    rw [modelHandleFlowOut_apply, Ne, shape_fst_modelHandleField_flow_eq_zero_iff]
    exact (shape_fst_pos_of_modelHandle_neg hb.le
      (apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v ▸
        neg_lt_zero.2 hc)).ne'
  · intro hp
    obtain ⟨T, hT⟩ := exists_modelHandle_modelHandleField_flow_eq ha hb.le hc
      (lt_of_le_of_ne (shape_fst_nonneg p) (Ne.symm hp))
    refine ⟨(-T, ⟨⟨_, hT.le⟩,
      (mem_boundary_scalarRegularSublevel_iff hreg hn (by simp) hf _).2 hT⟩), ?_⟩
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
  exact (modelHandleUnstableSetCompl _ _).isOpen

/-! ### Crossing the lower level -/

/-- **The orbit of `φ_t v`, for `v` in `∂₋`, crosses the level `-c` at the time `-t`**, since the
orbit of `v` is on that level only at the time `0`. -/
theorem levelCrossingTime_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ (t : ℝ) (v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}),
      Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c)
        (modelHandleFlowOut k n a b c (t, v)) = -t := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  intro t v
  have hv := apply_eq_of_mem_boundary_scalarRegularSublevel hreg hn (by simp) hf v
  have hsub : {s | modelHandle (k + 1) 0 a b ((modelHandleField (k + 1) 0).flow s
      (v : {p | modelHandle (k + 1) 0 a b p ≤ -c})) = -c}.Subsingleton := fun s hs s' hs' ↦
    (strictMono_modelHandle_modelHandleField_flow ha hb
      (coe_ne_zero_of_mem_boundary_modelHandle ha hb hc hn v)).injective (hs.trans hs'.symm)
  rw [modelHandleFlowOut_apply,
    Flow.levelCrossingTime_flow_of_subsingleton hsub ⟨0, by rw [Flow.map_zero_apply, hv]⟩,
    Flow.levelCrossingTime_eq_zero_of_subsingleton hsub hv, zero_sub]

variable {m : ℕ}

/-- **An orbit off the unstable set is on the level `-c` at its crossing time.** For `0 < a`,
`0 ≤ b`, `0 < c` and `p` with `s p ≠ 0`, the handle function is `-c` at `φ_T p`, where `T` is the
crossing time `Flow.levelCrossingTime` of the level `-c` for the orbit of `p`. -/
theorem modelHandle_modelHandleField_flow_levelCrossingTime (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∈ modelHandleUnstableSetCompl k m) :
    modelHandle k m a b ((modelHandleField k m).flow
      (Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c) p) p) = -c :=
  Flow.apply_flow_levelCrossingTime (exists_modelHandle_modelHandleField_flow_eq ha hb hc
    (lt_of_le_of_ne (shape_fst_nonneg _) (Ne.symm (mem_modelHandleUnstableSetCompl.1 hp))))

/-- **The crossing time of the level `-c` is smooth off the unstable set**, for `0 < a`, `0 ≤ b`
and `0 < c`. -/
theorem contMDiffOn_levelCrossingTime_modelHandle (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ) ∞
      (Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c))
      (modelHandleUnstableSetCompl k m) :=
  (contMDiffOn_levelCrossingTime_of_isInvariant (n := ⊤) le_top contMDiff_modelHandleField
    isCompleteVectorField_modelHandleField (funext₂ (modelHandleField k m).flowOf_eq_flow)
    (contDiff_modelHandle a b).contMDiff (modelHandleUnstableSetCompl k m).isOpen
    isInvariant_modelHandleUnstableSetCompl
    fun _ hy _ ↦ mvfderiv_modelHandle_modelHandleField_pos ha hb hy).mono
    fun _ hp ↦ ⟨hp, _, modelHandle_modelHandleField_flow_levelCrossingTime ha hb hc hp⟩

/-- **The crossing point of the level `-c` is smooth off the unstable set**: for `0 < a`, `0 ≤ b`
and `0 < c`, the map `p ↦ φ_{T p} p`, with `T p` the crossing time, is smooth there. -/
theorem contMDiffOn_flow_levelCrossingTime_modelHandle (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞
      (fun p ↦ (modelHandleField k m).flow
        (Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c) p) p)
      (modelHandleUnstableSetCompl k m) :=
  (contMDiffOn_flow_levelCrossingTime_of_isInvariant (n := ⊤) le_top contMDiff_modelHandleField
    isCompleteVectorField_modelHandleField (funext₂ (modelHandleField k m).flowOf_eq_flow)
    (contDiff_modelHandle a b).contMDiff (modelHandleUnstableSetCompl k m).isOpen
    isInvariant_modelHandleUnstableSetCompl
    fun _ hy _ ↦ mvfderiv_modelHandle_modelHandleField_pos ha hb hy).mono
    fun _ hp ↦ ⟨hp, _, modelHandle_modelHandleField_flow_levelCrossingTime ha hb hc hp⟩

/-- **The crossing time of the level `-c` tends to `-∞` at the unstable set.** For `0 < a`,
`0 ≤ b`, `0 < c` and `p₀` with `s p₀ = 0`, the time `T p` at which the orbit of `p` crosses the
level `-c` tends to `-∞` as `p → p₀` off `Eᵤ`: on that level `a e^{-T}² s p ≥ c`, and
`s p → 0`. -/
theorem tendsto_levelCrossingTime_modelHandle_atBot (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    {p₀ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp₀ : p₀ ∉ modelHandleUnstableSetCompl k m) :
    Tendsto (Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c))
      (𝓝[modelHandleUnstableSetCompl k m] p₀) atBot := by
  rw [mem_modelHandleUnstableSetCompl, not_not] at hp₀
  rw [tendsto_atBot]
  intro M
  have hs : Tendsto (fun p ↦ (shape p).1) (𝓝 p₀) (𝓝 0) := hp₀ ▸
    ((contDiff_shape (n := 0)).continuous.fst.tendsto p₀)
  have hpos : 0 < c / a * Real.exp M ^ 2 := by positivity
  filter_upwards [nhdsWithin_le_nhds (hs.eventually (gt_mem_nhds hpos)),
    self_mem_nhdsWithin] with p hp hpU
  set T := Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c) p
  have hlev := modelHandle_modelHandleField_flow_levelCrossingTime ha hb hc hpU
  rw [modelHandle_modelHandleField_flow] at hlev
  have hsp := lt_of_le_of_ne (shape_fst_nonneg p) (Ne.symm (mem_modelHandleUnstableSetCompl.1 hpU))
  have hY : 0 ≤ b * (Real.exp (2 * T) ^ 2 * ∑ j, (p.1 j).im ^ 2 +
      Real.exp (T / 2) ^ 2 * ‖p.2‖ ^ 2) := by positivity
  -- `a e^{-T}² s ≥ c`, while `a s < c e^{M}²`
  have h1 : c ≤ a * (Real.exp (-T) ^ 2 * (shape p).1) := by linarith
  have h2 : a * (shape p).1 < c * Real.exp M ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha] at hp; linarith
  have h3 : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add]; simp
  by_contra hTM
  have h4 : Real.exp M ≤ Real.exp T := Real.exp_le_exp.2 (le_of_not_ge hTM)
  have h5 : c * Real.exp M ^ 2 ≤ c * Real.exp T ^ 2 := by gcongr
  have h6 : a * (shape p).1 * (Real.exp (-T) * Real.exp T) ^ 2 < c * Real.exp T ^ 2 := by
    rw [h3]; linarith
  nlinarith [Real.exp_pos T, Real.exp_pos (-T)]

/-- **The crossing point of the level `-c` tends to the attaching sphere at the unstable set.**
For `0 < a`, `0 ≤ b`, `0 < c` and `p₀` with `s p₀ = 0`, the point `φ_{T p} p` where the orbit of
`p` crosses the level `-c` is eventually in each neighbourhood of the sphere
`ι₀ (sphere 0 √(c / a))` as `p → p₀` off `Eᵤ`. Since `T p → -∞`, the coordinate
`t = e^{2T}² |y|² + e^{T/2}² |w|²` of the crossing point tends to `0`, so its coordinate
`s = (c + b t) / a` tends to `c / a`. -/
theorem tendsto_flow_levelCrossingTime_modelHandle_nhdsSet (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) {p₀ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp₀ : p₀ ∉ modelHandleUnstableSetCompl k m) :
    Tendsto (fun p ↦ (modelHandleField k m).flow
        (Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c) p) p)
      (𝓝[modelHandleUnstableSetCompl k m] p₀) (𝓝ˢ (modelDisc k m '' sphere 0 √(c / a))) := by
  set T := Flow.levelCrossingTime (modelHandleField k m).flow (modelHandle k m a b) (-c)
  have hT := tendsto_levelCrossingTime_modelHandle_atBot ha hb hc hp₀
  -- Since the shape map is proper, it suffices that the shape tends to `(c / a, 0)`.
  rw [← preimage_shape_singleton_mk_zero (div_nonneg hc.le ha.le),
    ← isProperMap_shape.isClosedMap.comap_nhds_eq (contDiff_shape (n := 0)).continuous,
    tendsto_comap_iff]
  -- The coordinate `t` of the crossing point tends to `0`, since `T p → -∞`.
  have he₁ : Tendsto (fun p ↦ Real.exp (2 * T p)) (𝓝[modelHandleUnstableSetCompl k m] p₀)
      (𝓝 0) := Real.tendsto_exp_atBot.comp (hT.const_mul_atBot two_pos)
  have he₂ : Tendsto (fun p ↦ Real.exp (T p / 2)) (𝓝[modelHandleUnstableSetCompl k m] p₀)
      (𝓝 0) := Real.tendsto_exp_atBot.comp (hT.atBot_div_const two_pos)
  have hY : Continuous fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      ∑ j, (p.1 j).im ^ 2 := by fun_prop
  have hW : Continuous fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
      ‖p.2‖ ^ 2 := by fun_prop
  have ht : Tendsto (fun p ↦ (shape ((modelHandleField k m).flow (T p) p)).2)
      (𝓝[modelHandleUnstableSetCompl k m] p₀) (𝓝 0) := by
    simp_rw [shape_snd_modelHandleField_flow]
    simpa using ((he₁.pow 2).mul ((hY.tendsto p₀).mono_left nhdsWithin_le_nhds)).add
      ((he₂.pow 2).mul ((hW.tendsto p₀).mono_left nhdsWithin_le_nhds))
  -- On the level `-c`, the coordinate `s` is `(c + b t) / a`.
  have hs : Tendsto (fun p ↦ (shape ((modelHandleField k m).flow (T p) p)).1)
      (𝓝[modelHandleUnstableSetCompl k m] p₀) (𝓝 (c / a)) := by
    have h := (ht.const_mul b).const_add c |>.div_const a
    rw [mul_zero, add_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun p hp ↦ ?_)
    have hlev := modelHandle_modelHandleField_flow_levelCrossingTime ha hb hc hp
    rw [modelHandle_def] at hlev
    field_simp
    linarith
  exact hs.prodMk_nhds ht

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
  { toFun q := ⟨modelHandleFlowOut k n a b c q,
      (range_modelHandleFlowOut ha hb hc hn).subset (mem_range_self q)⟩
    invFun p :=
      (-Flow.levelCrossingTime (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c) p,
        ⟨⟨(modelHandleField (k + 1) 0).flow (Flow.levelCrossingTime
            (modelHandleField (k + 1) 0).flow (modelHandle (k + 1) 0 a b) (-c) p) p,
          (modelHandle_modelHandleField_flow_levelCrossingTime ha hb.le hc p.property).le⟩,
          (mem_boundary_scalarRegularSublevel_iff hreg hn (by simp) hf _).2
            (modelHandle_modelHandleField_flow_levelCrossingTime ha hb.le hc p.property)⟩)
    left_inv := fun ⟨t, v⟩ ↦ by
      have h := levelCrossingTime_modelHandleFlowOut ha hb hc hn t v
      rw [modelHandleFlowOut_apply] at h
      simp only [modelHandleFlowOut_apply, h, neg_neg, ← Flow.map_add, neg_add_cancel,
        Flow.map_zero_apply]
    right_inv := fun p ↦ Subtype.ext <| by
      simp only [modelHandleFlowOut_apply, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
      (contMDiff_modelHandleFlowOut ha hb hc hn)
    contMDiff_invFun :=
      ((contMDiffOn_levelCrossingTime_modelHandle ha hb.le hc).comp_contMDiff contMDiff_subtypeVal
        Subtype.property).neg.prodMk
        ((contMDiff_iff_comp_coe_boundary_scalarRegularSublevel hreg hn (by simp) hf le_rfl).2
          ((contMDiffOn_flow_levelCrossingTime_modelHandle ha hb.le hc).comp_contMDiff
            contMDiff_subtypeVal Subtype.property)) }

/-- The diffeomorphism `SymplecticGeometry.modelHandleFlowOutDiffeomorph` is the flow-out map. -/
@[simp]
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
@[simp]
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
@[simp]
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

/-! ### Near the unstable set -/

/-- **Near the unstable set the flow-out time tends to `+∞`.** If `χ (tᵢ, vᵢ)` tends to a point
`p₀` of `Eᵤ` along a filter `l` on `ℝ × ∂₋`, then `tᵢ → +∞`: the orbit of `χ (t, v)` crosses
the level `-c` at the time `-t`, which tends to `-∞`
(`SymplecticGeometry.tendsto_levelCrossingTime_modelHandle_atBot`). -/
theorem tendsto_fst_of_tendsto_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ {l : Filter (ℝ × (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c})}
      {p₀ : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)},
      p₀ ∉ modelHandleUnstableSetCompl (k + 1) 0 →
      Tendsto (modelHandleFlowOut k n a b c) l (𝓝 p₀) → Tendsto Prod.fst l atTop := by
  intro l p₀ hp₀ h
  let := scalarRegularSublevelChartedSpace
    ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
    (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
  have hW : Tendsto (modelHandleFlowOut k n a b c) l
      (𝓝[modelHandleUnstableSetCompl (k + 1) 0] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun q ↦
      (range_modelHandleFlowOut ha hb hc hn).subset (mem_range_self q)⟩
  rw [← tendsto_neg_atBot_iff]
  refine ((tendsto_levelCrossingTime_modelHandle_atBot ha hb.le hc hp₀).comp hW).congr
    fun q ↦ ?_
  exact levelCrossingTime_modelHandleFlowOut ha hb hc hn q.1 q.2

/-- **Near the unstable set the flow-out base point tends to the attaching sphere.** If
`χ (tᵢ, vᵢ)` tends to a point `p₀` of `Eᵤ` along a filter `l` on `ℝ × ∂₋`, then `vᵢ` is
eventually in each neighbourhood in `∂₋` of the attaching sphere `Λ'`, the points of `∂₋` in
`ι₀ (sphere 0 √(c / a))` (`SymplecticGeometry.range_modelDisc_inter_preimage_modelHandle_neg`).
The point `vᵢ` is the crossing point of the level `-c` of the orbit of `χ (tᵢ, vᵢ)`
(`SymplecticGeometry.tendsto_flow_levelCrossingTime_modelHandle_nhdsSet`), and every point of
that sphere lies in `∂₋`. -/
theorem tendsto_snd_of_tendsto_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ {l : Filter (ℝ × (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c})}
      {p₀ : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)},
      p₀ ∉ modelHandleUnstableSetCompl (k + 1) 0 →
      Tendsto (modelHandleFlowOut k n a b c) l (𝓝 p₀) →
      Tendsto Prod.snd l (𝓝ˢ {v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} |
        ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ∈
          modelDisc (k + 1) 0 '' sphere 0 √(c / a)}) := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  intro l p₀ hp₀ h
  let := scalarRegularSublevelChartedSpace
    ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
    (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
  set ι : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} →
    EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0) := fun v ↦ (v : {p | _})
  have hind : IsInducing ι :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  -- Every point of the attaching sphere is on the level `-c`, so it is a point of `∂₋`.
  have hS : modelDisc (k + 1) 0 '' sphere 0 √(c / a) ⊆ range ι := by
    intro x hx
    rw [← range_modelDisc_inter_preimage_modelHandle_neg (b := b) ha hc.le] at hx
    exact ⟨⟨⟨x, hx.2.le⟩, (mem_boundary_scalarRegularSublevel_iff hreg hn (by simp) hf _).2 hx.2⟩,
      rfl⟩
  have hW : Tendsto (modelHandleFlowOut k n a b c) l
      (𝓝[modelHandleUnstableSetCompl (k + 1) 0] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun q ↦
      (range_modelHandleFlowOut ha hb hc hn).subset (mem_range_self q)⟩
  -- The sphere in `∂₋` is its preimage under the inclusion `ι`, by the definition of `ι`.
  change Tendsto Prod.snd l (𝓝ˢ (ι ⁻¹' _))
  rw [hind.nhdsSet_eq_comap, image_preimage_eq_of_subset hS, tendsto_comap_iff]
  refine ((tendsto_flow_levelCrossingTime_modelHandle_nhdsSet ha hb.le hc hp₀).comp hW).congr
    fun q ↦ ?_
  simp only [comp_apply, levelCrossingTime_modelHandleFlowOut ha hb hc hn q.1 q.2]
  rw [modelHandleFlowOut_apply, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **The unstable set with a late flow-out of a neighbourhood of the attaching sphere is open.**
For an open set `V` of `∂₋` that contains the attaching sphere `Λ'` and any `T : ℝ`, the set
`Eᵤ ∪ χ ((T, ∞) × V)` is open in `ℂᵏ⁺¹ × ℂ⁰`. Off `Eᵤ` the flow-out map is an open embedding
(`SymplecticGeometry.modelHandleFlowOutDiffeomorph`); near a point of `Eᵤ`, the points off `Eᵤ`
are `χ (t, v)` with `t > T` and `v ∈ V`
(`SymplecticGeometry.tendsto_fst_of_tendsto_modelHandleFlowOut`,
`SymplecticGeometry.tendsto_snd_of_tendsto_modelHandleFlowOut`). -/
theorem isOpen_compl_union_image_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ {V : Set ((𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c})}, IsOpen V →
      {v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} |
        ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ∈
          modelDisc (k + 1) 0 '' sphere 0 √(c / a)} ⊆ V → ∀ T : ℝ,
      IsOpen ((modelHandleUnstableSetCompl (k + 1) 0 : Set _)ᶜ ∪
        modelHandleFlowOut k n a b c '' (Ioi T ×ˢ V)) := by
  intro V hV hSV T
  let := scalarRegularSublevelChartedSpace
    ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
    (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
  set χ := modelHandleFlowOutDiffeomorph ha hb hc hn
  have hχ : modelHandleFlowOut k n a b c = Subtype.val ∘ χ :=
    funext fun q ↦ (coe_modelHandleFlowOutDiffeomorph_apply ha hb hc hn q).symm
  rw [isOpen_iff_mem_nhds]
  rintro p (hp | hp)
  · -- Near a point of `Eᵤ`, the points off `Eᵤ` flow out of `V` at times later than `T`.
    have hl : Tendsto (modelHandleFlowOut k n a b c)
        (map χ.symm (comap Subtype.val (𝓝 p))) (𝓝 p) := by
      rw [tendsto_map'_iff]
      refine tendsto_comap.congr fun x ↦ ?_
      rw [comp_apply, hχ, comp_apply, Diffeomorph.apply_symm_apply]
    have h := ((tendsto_fst_of_tendsto_modelHandleFlowOut ha hb hc hn hp hl).eventually
      (eventually_gt_atTop T)).and
      ((tendsto_snd_of_tendsto_modelHandleFlowOut ha hb hc hn hp hl).eventually
        (hV.mem_nhdsSet.2 hSV))
    rw [eventually_map, eventually_comap] at h
    filter_upwards [h] with z hz
    by_cases hzU : z ∈ (modelHandleUnstableSetCompl (k + 1) 0 : Set _)
    · refine Or.inr ⟨χ.symm ⟨z, hzU⟩, hz _ rfl, ?_⟩
      rw [hχ, comp_apply, Diffeomorph.apply_symm_apply]
    · exact Or.inl hzU
  · -- The flow-out map is an open embedding.
    refine mem_of_superset ?_ subset_union_right
    refine IsOpen.mem_nhds ?_ hp
    rw [hχ, image_comp]
    exact (modelHandleUnstableSetCompl (k + 1) 0).isOpen.isOpenMap_subtypeVal _
      (χ.toHomeomorph.isOpenMap _ (isOpen_Ioi.prod hV))


/-! ### The symplectic identities of the flow-out map -/

section Identities

/-- The flow-out map is the local flow map `(t, v) ↦ φₜ (ι v)` of Tau Ceti, for the handle field
and the inclusion `ι` of `∂₋`, since the handle field is linear and complete. -/
theorem modelHandleFlowOut_eq_flowOf
    [ChartedSpace (EuclideanHalfSpace (n + 1))
      {p : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0) |
        modelHandle (k + 1) 0 a b p ≤ -c}] :
    modelHandleFlowOut k n a b c = fun q ↦
      flowOf (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)))
        (fun p ↦ modelHandleField (k + 1) 0 p :
          (p : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) →
            TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) p) q.1
        ((q.2 : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
          EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) :=
  funext fun q ↦ by rw [modelHandleFlowOut_apply, ContinuousLinearMap.flowOf_eq_flow]

/-- **The flow-out map pulls the handle primitive back to the symplectization form.** The map
`χ (t, v) = φ_t v` pulls the one-form `ι_X σ`, for the handle field `X` and the constant form
`σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, back to `eᵗ (-α')` on `ℝ × ∂₋`, where
`α' = fillingContactForm σ' X'` is the contact form of the strong filling
`isStrongFilling_modelHandle` on `∂₋`. -/
theorem mpullback_modelHandleFlowOut_interior (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff
    mpullback (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
        (modelHandleFlowOut k n a b c)
        (RoughForm.interior (fun p ↦ modelHandleField (k + 1) 0 p :
            (p : EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) →
              TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) p)
          ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth.val) =
      (-fillingContactForm
          (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
              (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
              (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff)
            ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
              (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth)
          (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection
        ).symplectization.val := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hι := (contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf).comp
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞))
      {p | modelHandle (k + 1) 0 a b p ≤ -c}).contMDiff
  have hX := contMDiff_modelHandleField (k := k + 1) (m := 0) (n := ∞)
  set σ := ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth
  have hβ : RoughForm.interior (fun p ↦ modelHandleField (k + 1) 0 p) σ.val =
      (σ.interiorₗ ⟨_, hX⟩).val :=
    (SmoothTwoForm.coe_interiorₗ (σ := σ) ⟨_, hX⟩).symm
  rw [modelHandleFlowOut_eq_flowOf, hβ,
    fillingContactForm_scalarRegularSublevel_eq_neg_mpullback_interiorₗ hn hf hreg _ hX _ hι,
    neg_neg]
  funext q
  exact mpullback_flowOf_comp_apply_eq_symplectization hX hι
    (isLiouvilleVectorField_modelHandleField.interior_mextDeriv_interiorₗ (X := ⟨_, hX⟩)
      (SymplecticForm.isSymplectic_constSmooth _).isClosed)
    ((modelHandleField (k + 1) 0).isCompleteVectorField.mem_flowDomain _ _)

/-- **The flow-out map pulls the handle form back to the symplectization form.** The map
`χ (t, v) = φ_t v` pulls the constant form `σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` back to
`d(eᵗ (-α'))` on `ℝ × ∂₋`, where `α' = fillingContactForm σ' X'` is the contact form of the
strong filling `isStrongFilling_modelHandle` on `∂₋`. -/
theorem mpullback_modelHandleFlowOut (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff
    mpullback (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
        (modelHandleFlowOut k n a b c)
        ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth.val =
      (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1 (-fillingContactForm
          (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
              (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
              (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff)
            ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
              (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth)
          (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection
        ).symplectization).val := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hι := (contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf).comp
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞))
      {p | modelHandle (k + 1) 0 a b p ≤ -c}).contMDiff
  have hX := contMDiff_modelHandleField (k := k + 1) (m := 0) (n := ∞)
  -- `σ = d(ι_X σ)` as smooth forms, rewritten on the left only.
  have hσ := congrArg Subtype.val
    (isLiouvilleVectorField_modelHandleField.mextDerivₗ_interiorₗ (X := ⟨_, hX⟩)
      (SymplecticForm.isSymplectic_constSmooth _).isClosed).symm
  rw [modelHandleFlowOut_eq_flowOf, hσ, mextDerivₗ_apply, mextDerivₗ_apply,
    fillingContactForm_scalarRegularSublevel_eq_neg_mpullback_interiorₗ hn hf hreg _ hX _ hι,
    neg_neg]
  funext q
  exact mpullback_flowOf_comp_mextDeriv_apply hX hι
    (isLiouvilleVectorField_modelHandleField.interior_mextDeriv_interiorₗ (X := ⟨_, hX⟩)
      (SymplecticForm.isSymplectic_constSmooth _).isClosed)
    ((modelHandleField (k + 1) 0).isCompleteVectorField.mem_flowDomain _ _)

/-- **The flow-out map carries the unit field to the handle field.** The differential of
`χ (t, v) = φ_t v` at each point `q` of `ℝ × ∂₋` sends the unit field `∂ₜ` to the handle
field `X (χ q)`. -/
theorem mfderiv_modelHandleFlowOut_apply (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    ∀ q, mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
        (modelHandleFlowOut k n a b c) q
        (Manifold.prodVectorField (constVectorField (1 : ℝ))
          (0 : (v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}) →
            TangentSpace (𝓡 n) v) q) =
      modelHandleField (k + 1) 0 (modelHandleFlowOut k n a b c q) := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hι := (contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf).comp
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞))
      {p | modelHandle (k + 1) 0 a b p ≤ -c}).contMDiff
  intro q
  rw [modelHandleFlowOut_eq_flowOf,
    mfderiv_flowOf_comp_apply
    (f := fun v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} ↦
      ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)))
    (contMDiff_modelHandleField (k := k + 1) (m := 0) (n := 1))
    ((hι q.2).mdifferentiableAt (by simp))
    ((modelHandleField (k + 1) 0).isCompleteVectorField.mem_flowDomain _ _),
    Manifold.prodVectorField_fst, Manifold.prodVectorField_snd, Pi.zero_apply, map_zero, map_zero,
    add_zero, constVectorField_apply, NormedSpace.fromTangentSpace_symm_apply]
  exact one_smul ℝ _

end Identities

end SymplecticGeometry

end
