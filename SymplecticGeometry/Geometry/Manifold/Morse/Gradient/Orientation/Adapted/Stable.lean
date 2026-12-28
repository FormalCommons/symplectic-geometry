/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The coorientations of the stable manifolds against Tau Ceti's normal coordinates
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (hXg : hX.flow = negGradientFlow g hf) {q : M}
  {φ : MorseChart E f q}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))

variable (hX φ) in
/-- Tau Ceti's normal coordinates at `y`, as a linear map on the model space, the type of the
spans of tangent cones. -/
private noncomputable def stableNormalModel (y : M) : E →ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) where
  toFun v := hX.stableNormal φ y v
  map_add' := map_add (hX.stableNormal φ y)
  map_smul' := map_smul (hX.stableNormal φ y)

include hXg hφ in
/-- At a point `y` of the stable set of `q` for the negative gradient flow, the kernel of Tau
Ceti's normal coordinates is the span of the tangent cone of the stable set at `y`. -/
private theorem ker_stableNormal_eq_span_mtangentConeAt {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    LinearMap.ker (stableNormalModel hX φ y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y) := by
  ext v
  rw [LinearMap.mem_ker, ← hXg]
  exact IsAdaptedPseudoGradient.stableNormal_eq_zero_iff hφ (hXg ▸ hy) v

include hXg hφ in
/-- **The normal coordinates as an isomorphism on the normal space of the stable manifold.**
For an adapted pseudo-gradient `X` whose flow is the negative gradient flow of `f`, a Morse chart
`φ` at `q` in which `X` is linear, and a point `y` of the stable set of `q`, Tau Ceti's normal
coordinates `hX.stableNormal φ y`, which vanish exactly on the span of the tangent cone of the
stable set at `y`, as a linear isomorphism from the quotient by that span onto the coordinates
of negative weight of `φ`. -/
noncomputable def stableSetNormalEquiv {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    (TangentSpace 𝓘(ℝ, E) y ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y)) ≃ₗ[ℝ]
      ({i // φ.weight i < 0} → ℝ) :=
  (Submodule.quotEquivOfEq _ _
    (ker_stableNormal_eq_span_mtangentConeAt g hf hXg hφ hy).symm).trans
    ((stableNormalModel hX φ y).quotKerEquivOfSurjective
      (IsAdaptedPseudoGradient.surjective_stableNormal_of_mem hφ (hXg ▸ hy)))

/-- The value of `SymplecticGeometry.stableSetNormalEquiv` on the class of a tangent vector is
its normal coordinates. -/
@[simp]
theorem stableSetNormalEquiv_mk {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    stableSetNormalEquiv g hf hXg hφ hy (Submodule.Quotient.mk v) = hX.stableNormal φ y v :=
  (rfl)

/-- **The flow carries the normal coordinates.** The map that the time-`t` map of the negative
gradient flow induces from the normal space of the stable set of `q` at `y` to the one at its image
(`Flow.mfderivQuotientEquiv`), followed by the normal coordinates there, is `e^t` times the
normal coordinates at `y`. -/
theorem mfderivQuotientEquiv_trans_stableSetNormalEquiv {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) (t : ℝ) :
    (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
        (Flow.isInvariant_stableSet _ q) t rfl).trans
      (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)) =
      (stableSetNormalEquiv g hf hXg hφ hy).trans
        (LinearEquiv.smulOfNeZero ℝ _ (Real.exp t) (Real.exp_pos t).ne') := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearForwardTimes hφ (hXg ▸ hy)).exists
  refine LinearEquiv.ext fun v ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  have h := IsAdaptedPseudoGradient.stableNormal_mfderiv_flow (hX := hX) hφ hT t v
  rw [hXg] at h
  exact (congrArg (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy))
    (Flow.mfderivQuotientEquiv_mk _ _ _ t rfl v)).trans h

/-- **The flow carries the orientations read by the normal coordinates.** The map that the time-`t`
map of the negative gradient flow induces on the normal spaces of the stable set of `q` sends the
orientation that the inverse of the normal coordinates at `y` carries from an orientation `o` of
the coordinates of negative weight to the one that the inverse of the normal coordinates at the
image of `y` carries from `o`. -/
@[simp]
theorem orientationMap_mfderivQuotientEquiv_stableSetNormalEquiv_symm {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) (t : ℝ) {ι : Type*} [Finite ι]
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) ι) :
    Orientation.map ι (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
        one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl)
        (Orientation.map ι (stableSetNormalEquiv g hf hXg hφ hy).symm o) =
      Orientation.map ι
        (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)).symm o := by
  set N := stableSetNormalEquiv g hf hXg hφ hy
  set N' := stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)
  set F := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl
  have he := mfderivQuotientEquiv_trans_stableSetNormalEquiv g hf hXg hφ hy t
  have he' : N.symm.trans F =
      (LinearEquiv.smulOfNeZero ℝ _ (Real.exp t) (Real.exp_pos t).ne').trans N'.symm := by
    refine LinearEquiv.ext fun c ↦ N'.injective ?_
    have h := LinearEquiv.congr_fun he (N.symm c)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h]
  rw [← Orientation.map_trans, he', Orientation.map_trans,
    Orientation.map_smulOfNeZero_of_pos _ (Real.exp_pos t)]

include hXg hφ in
/-- At `q`, the normal coordinates, restricted to the unstable tangent space through
`SymplecticGeometry.unstableTangentEquivQuotientStable`, are
`SymplecticGeometry.unstableTangentChartEquiv`: both read the coordinates of negative weight in
the Morse chart. -/
theorem unstableTangentEquivQuotientStable_trans_stableSetNormalEquiv
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hqq : q ∈ (negGradientFlow g hf).stableSet q) :
    (unstableTangentEquivQuotientStable g hf hq).trans (stableSetNormalEquiv g hf hXg hφ hqq) =
      unstableTangentChartEquiv g hf hq φ := by
  refine LinearEquiv.ext fun v ↦ ?_
  have h1 := congrArg (stableSetNormalEquiv g hf hXg hφ hqq)
    (unstableTangentEquivQuotientStable_apply g hf hq v)
  exact h1.trans ((IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem hφ
    (IsAdaptedPseudoGradient.mem_linearForwardTimes_self (hX := hX)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) 0) _).trans
    (unstableTangentChartEquiv_apply g hf hq φ v).symm)

include hXg hφ in
/-- **The normal coordinates in the slice chart.** Let `ρ > 0` be such that the ball of radius `ρ`
about the reading of `q` in `SymplecticGeometry.stableSliceChart g hf hq` lies in the target of
that chart, and that `0` is a time of linear forward flow of each point of the stable set that
it reads there. Then at each point `w` of the stable set read in that ball, the normal
coordinates, composed with the inverse of the reading of the normal space in the chart, carry
each orientation of `E ⧸ stableSlice g hf hq` to the same orientation as at `q`. -/
theorem orientationMap_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q) {ρ : ℝ}
    (hρ : ∀ v ∈ Metric.ball (stableSliceChart g hf hq q) ρ,
      v ∈ (stableSliceChart g hf hq).target ∧
        ((stableSliceChart g hf hq).symm v ∈ (negGradientFlow g hf).stableSet q →
          0 ∈ hX.linearForwardTimes φ ((stableSliceChart g hf hq).symm v)))
    {w : M} (hwe : w ∈ (stableSliceChart g hf hq).source)
    (hw : w ∈ (negGradientFlow g hf).stableSet q)
    (hwρ : stableSliceChart g hf hq w ∈ Metric.ball (stableSliceChart g hf hq q) ρ)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ (E ⧸ stableSlice g hf hq))
    (o : Orientation ℝ (E ⧸ stableSlice g hf hq) ι) :
    Orientation.map ι ((stableSliceQuotientEquiv g hf hq hwe hw).symm.trans
        (stableSetNormalEquiv g hf hXg hφ hw)) o =
      Orientation.map ι ((stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)).symm.trans
        (stableSetNormalEquiv g hf hXg hφ
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints))) o := by
  sorry

/-- **The coorientations of a stable manifold are those of the normal coordinates.** Let `X` be an
adapted pseudo-gradient of `f` whose flow is the negative gradient flow, `q` a nondegenerate
critical point, `φ` a Morse chart at `q` in which `X` is linear, and `o` an orientation of the
coordinates of negative weight of `φ`. Orient `unstableTangent g hf q` by the image of `o` under
the inverse of `SymplecticGeometry.unstableTangentChartEquiv`. Then at every point `z` of the
stable set of `q`, the normal coordinates `hX.stableNormal φ z`, read on the normal space of the
stable set, carry the coorientation `SymplecticGeometry.stableCoorientation` to `o`. -/
theorem orientationMap_stableSetNormalEquiv_stableCoorientation
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).stableSet q) :
    Orientation.map _ (stableSetNormalEquiv g hf hXg hφ hz)
        (stableCoorientation g hf hq (Orientation.map _ (unstableTangentChartEquiv g hf hq φ).symm o)
          hz) = o := by
  set e := stableSliceChart g hf hq
  have hqe : q ∈ e.source := mem_stableSliceChart_source g hf hq
  have hqq := self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints
  obtain ⟨S, hSo, hqS, hS⟩ := hX.exists_isOpen_forall_zero_mem_linearForwardTimes hφ
  have hU : e.target ∩ e.symm ⁻¹' S ∈ 𝓝 (e q) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hqe))
      ((e.continuousAt_symm (e.map_source hqe)).preimage_mem_nhds
        (by rw [e.left_inv hqe]; exact hSo.mem_nhds hqS))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hρS : ∀ v ∈ Metric.ball (e q) ρ, v ∈ e.target ∧
      (e.symm v ∈ (negGradientFlow g hf).stableSet q → 0 ∈ hX.linearForwardTimes φ (e.symm v)) :=
    fun v hv ↦ ⟨(hball hv).1, fun h ↦ hS _ (hball hv).2 (hXg ▸ h)⟩
  have hV : e.source ∩ e ⁻¹' Metric.ball (e q) ρ ∈ 𝓝 q :=
    Filter.inter_mem (e.open_source.mem_nhds hqe)
      ((e.continuousAt hqe).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 ((Flow.mem_stableSet.1 hz).eventually hV)
  have hwT := Flow.isInvariant_stableSet _ q T hz
  set N := stableSetNormalEquiv g hf hXg hφ hz
  set Nw := stableSetNormalEquiv g hf hXg hφ hwT
  set Qw := stableSliceQuotientEquiv g hf hq (hT T le_rfl).1 hwT
  set F := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) T rfl
  rw [← Equiv.eq_symm_apply, Orientation.map_symm]
  apply (Orientation.map _ (F.trans Qw)).injective
  rw [stableCoorientation_eq g hf hq _ hz rfl fun u hu ↦ (hT u hu).1, map_stableCoorientationAt,
    Orientation.map_trans, orientationMap_mfderivQuotientEquiv_stableSetNormalEquiv_symm,
    stableSliceOrientation_def]
  -- Compare in the chart at `Φ_T z` and at `q`.
  have hC := orientationMap_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv g hf hXg hφ hq
    hρS (hT T le_rfl).1 hwT (hT T le_rfl).2
    (by rw [Fintype.card_fin, finrank_quotient_stableSlice])
    (Orientation.map _ (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq) hqq)
      (Orientation.map _ (stableSetNormalEquiv g hf hXg hφ hqq).symm o))
  have hUq := unstableTangentEquivQuotientStable_trans_stableSetNormalEquiv g hf hXg hφ hq hqq
  simp only [Orientation.map_trans, ← Orientation.map_symm, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply] at hC ⊢
  conv_rhs => rw [← hC, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  congr 1
  rw [← hUq]
  simp only [Orientation.map_symm]
  rw [← Orientation.map_trans]
  congr 2
  apply LinearEquiv.ext
  intro c
  apply (stableSetNormalEquiv g hf hXg hφ hqq).injective
  exact (((unstableTangentEquivQuotientStable g hf hq).trans
    (stableSetNormalEquiv g hf hXg hφ hqq)).apply_symm_apply c).trans
    ((stableSetNormalEquiv g hf hXg hφ hqq).apply_symm_apply c).symm

end SymplecticGeometry

end
