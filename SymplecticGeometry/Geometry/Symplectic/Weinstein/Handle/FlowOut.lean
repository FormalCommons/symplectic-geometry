/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StandardSphere
public import TauCeti.Geometry.Manifold.VectorField.Constant
public import TauCeti.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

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
to the sublevel. The identities below are in the conventions of
`SymplecticGeometry.IsStrongFilling.mpullback_completionEnd_completionForm`,
`SymplecticGeometry.IsStrongFilling.mpullback_completionEnd_completionPrimitive` and
`SymplecticGeometry.IsStrongFilling.mfderiv_completionEnd_apply`, the same identities for the end
of the completion of a strong filling. They are Tau Ceti's identities for the local Liouville flow
out of a hypersurface, `TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`,
`TauCeti.mpullback_flowOf_comp_mextDeriv_apply` and `TauCeti.mfderiv_flowOf_comp_apply`, applied
to the primitive `ι_X σ` (`SymplecticGeometry.mextDeriv_interior_modelHandleField`) and the
inclusion of `∂₋`: the local flow of the linear field `X` is its linear flow
(`ContinuousLinearMap.flowOf_eq_flow`), defined for all times.

* `SymplecticGeometry.modelHandleFlowOut_eq_flowOf`: the flow-out map is Tau Ceti's local flow
  map.
* `SymplecticGeometry.mpullback_interiorₗ_modelHandleField_eq_neg_fillingContactForm`: the
  restriction of `ι_X σ` to `∂₋` is `-α'`, since the differential of the inclusion of the
  sublevel carries `X'` to `X`.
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

/-! ### The symplectic identities of the flow-out map -/

section Identities

/-- The restriction of the handle primitive `ι_X σ` to `∂₋` is minus the contact form
`α' = fillingContactForm σ' X'` of the strong filling `isStrongFilling_modelHandle`, where
`σ'` and `X'` are the pull-backs of `σ` and `X` to the sublevel. -/
theorem mpullback_interiorₗ_modelHandleField_eq_neg_fillingContactForm (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff
    ∀ (hι : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) ∞
        (fun v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} ↦
          ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
            EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))))
      (hX : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
        𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)).tangent ∞
        (fun p ↦ (⟨p, modelHandleField (k + 1) 0 p⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
            (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))))),
      SmoothForm.mpullback _ hι
          (((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth.interiorₗ
            ⟨fun p ↦ modelHandleField (k + 1) 0 p, hX⟩) =
        -fillingContactForm
          (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
              (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
              (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff)
            ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
              (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth)
          (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hW := contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hreg hn
  have hb' := (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞))
    {p | modelHandle (k + 1) 0 a b p ≤ -c}).contMDiff
  intro hι hX
  rw [fillingContactForm_def, neg_neg]
  refine Subtype.ext (funext fun v ↦ ?_)
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  have key : mpullback (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))
      Subtype.val (RoughForm.interior (fun p ↦ modelHandleField (k + 1) 0 p)
        ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth.val) v.val =
      RoughForm.interior (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection
        (SmoothForm.mpullback Subtype.val hW
          ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth).val v.val := by
    refine (mpullback_interior_at Subtype.val _ _ _
      (VectorField.mfderiv_apply_mpullback (hinv _) _)).trans ?_
    rw [IsStrongFilling.coe_fieldSection, SmoothForm.coe_mpullback]
  rw [show (fun v : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} ↦
      ((v : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
        EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))) =
      Subtype.val ∘ Subtype.val from rfl,
    mpullback_comp_at ((hb' v).mdifferentiableAt (by simp)) ((hW _).mdifferentiableAt (by simp)),
    SmoothTwoForm.coe_interiorₗ, SmoothTwoForm.coe_interiorₗ]
  exact mpullback_apply_congr key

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
      (σ.interiorₗ ⟨_, hX⟩).val := by
    rw [SmoothTwoForm.coe_interiorₗ]
    -- The section `⟨X, hX⟩` coerces back to `X`; `ContMDiffSection.coeFn_mk` does not match
    -- here since its coercion is to sections of `TangentSpace` in another form.
    rfl
  have hZβ : (mextDeriv (σ.interiorₗ ⟨_, hX⟩).val).interior (fun p ↦ modelHandleField (k + 1) 0 p)
      = (σ.interiorₗ ⟨_, hX⟩).val := by
    rw [← hβ, mextDeriv_interior_modelHandleField]
  rw [modelHandleFlowOut_eq_flowOf, hβ,
    ← mpullback_interiorₗ_modelHandleField_eq_neg_fillingContactForm ha hb hc hn hι hX]
  funext q
  exact mpullback_flowOf_comp_apply_eq_symplectization hX hι hZβ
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
  set σ := ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth
  have hβ : RoughForm.interior (fun p ↦ modelHandleField (k + 1) 0 p) σ.val =
      (σ.interiorₗ ⟨_, hX⟩).val := by
    rw [SmoothTwoForm.coe_interiorₗ]
    -- The section `⟨X, hX⟩` coerces back to `X`; `ContMDiffSection.coeFn_mk` does not match
    -- here since its coercion is to sections of `TangentSpace` in another form.
    rfl
  have hZβ : (mextDeriv (σ.interiorₗ ⟨_, hX⟩).val).interior (fun p ↦ modelHandleField (k + 1) 0 p)
      = (σ.interiorₗ ⟨_, hX⟩).val := by
    rw [← hβ, mextDeriv_interior_modelHandleField]
  rw [modelHandleFlowOut_eq_flowOf, ← mextDeriv_interior_modelHandleField, hβ, mextDerivₗ_apply,
    ← mpullback_interiorₗ_modelHandleField_eq_neg_fillingContactForm ha hb hc hn hι hX]
  funext q
  exact mpullback_flowOf_comp_mextDeriv_apply hX hι hZβ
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
