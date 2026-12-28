/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Dynamics.Flow.Chart
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The orientations of the unstable manifolds against Tau Ceti's unstable frames

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a Morse
function for which the negative gradient `-∇f` is an adapted pseudo-gradient, with proof `hX`.
At a critical point `p`, a Morse chart `φ` in which `-∇f` is linear gives Tau Ceti's unstable
frame `hX.unstableFrame φ z`, an isomorphism from the coordinates of negative weight `V⁻` of `φ`
onto the tangent space of the unstable manifold `W^u(p)` at each of its points `z`. This file shows
that the orientations `SymplecticGeometry.unstableSetOrientation` of `W^u(p)`, built from the
negative gradient flow alone, are those that the frame carries from an orientation of `V⁻`, when
the orientation of `W^u(p)` at `p` is the one that `SymplecticGeometry.unstableTangentChartEquiv`
matches with it.

## Main declarations

* `SymplecticGeometry.unstableSetFrameEquiv`: the unstable frame at a point `z` of `W^u(p)`, as a
  linear isomorphism from `V⁻` onto the span of the tangent cone of `W^u(p)` at `z`;
* `SymplecticGeometry.orientationMap_unstableSetTangentEquiv_unstableSetFrameEquiv`: the transport
  by the flow carries the frame orientations to each other;
* `SymplecticGeometry.orientationMap_unstableSetBoxChartEquiv_unstableSetFrameEquiv`: read in a box
  chart at `p`, the frame orientation at a point of the local unstable disc is the frame
  orientation at `p`;
* `SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv`: the comparison, for
  any adapted pseudo-gradient whose flow is the negative gradient flow;
* `TauCeti.IsAdaptedPseudoGradient.unstableSetOrientation_eq_map_unstableSetFrameEquiv`: the
  comparison for any proof that `-∇f` is adapted and any `TauCeti.MorseOrientation`;
* `SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv_of_isEuclidean`: the case
  of a metric that is Euclidean in a Morse chart at each critical point.

## Implementation notes

The adapted field gives no box chart in which the comparison is immediate: the Morse chart need
not be one in which `W^u(p)` is a coordinate subspace on a whole closed ball. So the comparison is
made in the box chart `q` with which `SymplecticGeometry.unstableSetOrientation` is read
(`SymplecticGeometry.orientationMap_unstableSetOrientation`). On the local unstable disc, the
points `w` of `ker P` of norm less than `ρ`, the maps `c ↦ dq (F_{q⁻¹ w} c)` from `V⁻` to `ker P`,
with `F` the unstable frame, form a continuous family of injective maps, by Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`. The disc is
convex, so `Orientation.map_eq_map_of_continuous` compares the map at a point of the disc with the
map at `0`, where the frame inverts `SymplecticGeometry.unstableTangentChartEquiv`
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_unstableFrame` at the time `0`). Points further out on
`W^u(p)` are flowed back into the disc: the flow carries the frame to a positive multiple of
itself (`TauCeti.IsAdaptedPseudoGradient.unstableFrame_flow`), and carries the orientations of
`SymplecticGeometry.unstableSetOrientation` to each other. This is the argument of
`SymplecticGeometry.eventually_orientationMap_unstableSetBoxChartEquiv_eq`
(`Morse/Gradient/Orientation/Unstable.lean`), with the frame in place of a second box chart.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the orientations of the unstable manifolds of an adapted pseudo-gradient).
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
  (hXg : hX.flow = negGradientFlow g hf) (hfM : IsMorse 𝓘(ℝ, E) f) {p : M}
  {φ : MorseChart E f p}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))

include hXg hfM hφ in
/-- At a point `y` of the unstable set of `p` for the negative gradient flow, the range of Tau
Ceti's unstable frame of an adapted pseudo-gradient whose flow is the negative gradient flow is
the span of the tangent cone of the unstable set at `y`. -/
theorem range_unstableFrame_eq_span_mtangentConeAt {y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet p) :
    LinearMap.range (hX.unstableFrame φ y).toLinearMap =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y) := by
  apply SetLike.coe_injective
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, ← hXg]
  exact IsAdaptedPseudoGradient.range_unstableFrame (hX := hX) hφ hfM (hXg ▸ hy)

/-- **The unstable frame as an isomorphism onto the tangent space of the unstable manifold.**
For an adapted pseudo-gradient `X` whose flow is the negative gradient flow of `f`, a Morse chart
`φ` at `p` in which `X` is linear, and a point `y` of the unstable set of `p`, Tau Ceti's unstable
frame `hX.unstableFrame φ y`, as a linear isomorphism from the coordinates of negative weight of
`φ` onto the span of the tangent cone of the unstable set at `y`. -/
noncomputable def unstableSetFrameEquiv {y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet p) :
    ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y) :=
  (LinearEquiv.ofInjective (hX.unstableFrame φ y).toLinearMap
      (IsAdaptedPseudoGradient.injective_unstableFrame_of_mem (hX := hX) hφ hfM (hXg ▸ hy))).trans
    (LinearEquiv.ofEq _ _ (range_unstableFrame_eq_span_mtangentConeAt g hf hXg hfM hφ hy))

/-- The value of `SymplecticGeometry.unstableSetFrameEquiv` is the unstable frame. -/
@[simp]
theorem coe_unstableSetFrameEquiv_apply {y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet p)
    (c : {i // φ.weight i < 0} → ℝ) :
    (unstableSetFrameEquiv g hf hXg hfM hφ hy c : E) = hX.unstableFrame φ y c :=
  (rfl)

/-- **The flow carries the frame orientations.** The transport
`SymplecticGeometry.unstableSetTangentEquiv g hf p t y`, the differential of the negative gradient
flow at time `t`, sends the orientation that the unstable frame at `y` carries from an orientation
`o` of the coordinates of negative weight to the one that the unstable frame at the image of `y`
carries from `o`. -/
theorem orientationMap_unstableSetTangentEquiv_unstableSetFrameEquiv {y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet p) (t : ℝ) {ι : Type*} [Finite ι]
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) ι) :
    Orientation.map ι (unstableSetTangentEquiv g hf p t y)
        (Orientation.map ι (unstableSetFrameEquiv g hf hXg hfM hφ hy) o) =
      Orientation.map ι (unstableSetFrameEquiv g hf hXg hfM hφ
        (Flow.isInvariant_unstableSet _ p t hy)) o := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hfM (hXg ▸ hy)).exists
  have he : (unstableSetFrameEquiv g hf hXg hfM hφ hy).trans (unstableSetTangentEquiv g hf p t y) =
      (unstableSetFrameEquiv g hf hXg hfM hφ (Flow.isInvariant_unstableSet _ p t hy)).trans
        (LinearEquiv.smulOfNeZero ℝ _ (Real.exp t) (Real.exp_pos t).ne') := by
    ext c
    have h := IsAdaptedPseudoGradient.unstableFrame_flow (hX := hX) hφ hT t c
    rw [hXg] at h
    simp only [LinearEquiv.trans_apply, unstableSetTangentEquiv_apply,
      coe_unstableSetFrameEquiv_apply, LinearEquiv.smulOfNeZero_apply, Submodule.coe_smul, h]
    have hv (v : E) : v = Real.exp t • Real.exp (-t) • v := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    exact hv _
  rw [← Orientation.map_trans, he, Orientation.map_trans, Orientation.map_smulOfNeZero_of_pos _
    (Real.exp_pos t)]

include hXg hφ in
/-- The unstable frame at `p` inverts `SymplecticGeometry.unstableTangentChartEquiv`: read in the
Morse chart, the frame at `p` puts the coordinates of negative weight in place. -/
theorem unstableSetFrameEquiv_self_trans_ofEq
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hpp : p ∈ (negGradientFlow g hf).unstableSet p) :
    (unstableSetFrameEquiv g hf hXg hfM hφ hpp).trans
        (LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm) =
      (unstableTangentChartEquiv g hf hp φ).symm := by
  ext c
  refine congrArg Subtype.val
    ((LinearEquiv.eq_symm_apply (unstableTangentChartEquiv g hf hp φ)).2 ?_)
  have h0 := IsAdaptedPseudoGradient.mfderiv_unstableFrame (hX := hX) hφ
    (IsAdaptedPseudoGradient.mem_linearBackwardTimes_self (hX := hX)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints) 0) c
  rw [neg_zero, Flow.map_zero, Function.comp_id, Real.exp_zero, one_smul] at h0
  -- `rw [LinearEquiv.trans_apply]` does not match: the two sides carry the module structures of `E`
  -- and of `TangentSpace 𝓘(ℝ, E) p`, which agree only up to unfolding.
  have hc := (congrArg Subtype.val (LinearEquiv.trans_apply
    (e₁₂ := unstableSetFrameEquiv g hf hXg hfM hφ hpp)
    (e₂₃ := LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm)
    c)).trans (LinearEquiv.coe_ofEq_apply _ _)
  rw [unstableTangentChartEquiv_apply, hc, coe_unstableSetFrameEquiv_apply]
  exact (congrArg φ.negativeCoord h0).trans (φ.negativeCoord_negativeExtend c)

/-- **The frame orientations in a box chart.** Let `q` be a box chart at `p`, as in
`SymplecticGeometry.unstableSetBoxChartEquiv`, and `w` a point of its local unstable disc: in the
source of `q`, with `‖q w‖ < ρ` and `P (q w) = 0`. Then the box-chart isomorphism at `w` sends the
orientation that the unstable frame at `w` carries from an orientation `o` of the coordinates of
negative weight to the one that the unstable frame at `p` carries from `o`. -/
theorem orientationMap_unstableSetBoxChartEquiv_unstableSetFrameEquiv {n : ℕ} (hn : 1 ≤ n)
    {P : E →L[ℝ] E} {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    {ρ : ℝ} (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
      (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))
    (hpq : p ∈ q.source) (hp0 : q p = 0) (hpp : p ∈ (negGradientFlow g hf).unstableSet p)
    {w : M} (hw : w ∈ q.source) (hwρ : ‖q w‖ < ρ) (hPw : P (q w) = 0)
    (hwW : w ∈ (negGradientFlow g hf).unstableSet p) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ ({i // φ.weight i < 0} → ℝ))
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) ι) :
    Orientation.map ι (unstableSetBoxChartEquiv g hf hn hq hρq hU hpq hp0 hw hwρ hPw)
        (Orientation.map ι (unstableSetFrameEquiv g hf hXg hfM hφ hwW) o) =
      Orientation.map ι ((unstableSetFrameEquiv g hf hXg hfM hφ hpp).trans
        (LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm))
        o := by
  have hq1 : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq
  set K := LinearMap.ker (P : E →ₗ[ℝ] E)
  set S : Set E := (K : Set E) ∩ Metric.ball 0 ρ
  -- The facts on a point `v` of the local unstable disc `S` that the proof uses.
  have hS {v : E} (hv : v ∈ S) : v ∈ q.target ∧ q.symm v ∈ q.source ∧ ‖q (q.symm v)‖ < ρ ∧
      P (q (q.symm v)) = 0 ∧ q.symm v ∈ (negGradientFlow g hf).unstableSet p := by
    have hvt : v ∈ q.target := hρq (Metric.ball_subset_closedBall hv.2)
    refine ⟨hvt, q.map_target hvt, by rw [q.right_inv hvt]; exact mem_ball_zero_iff.1 hv.2,
      by rw [q.right_inv hvt]; exact hv.1, ?_⟩
    exact (hU v (Metric.ball_subset_closedBall hv.2)).2 hv.1
  -- The derivative of `q` along the frame at a point of the disc takes its values in `K`.
  have hmem (x : S) (c : {i // φ.weight i < 0} → ℝ) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm x) (hX.unstableFrame φ (q.symm x) c) ∈ K := by
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hS x.property
    have h := (unstableSetChartKerEquiv g hf hn hq hρq hU h₁ h₂ h₃
      (unstableSetFrameEquiv g hf hXg hfM hφ h₄ c)).property
    rwa [coe_unstableSetChartKerEquiv_apply, coe_unstableSetFrameEquiv_apply] at h
  let L₀ (x : S) : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm x)).comp (hX.unstableFrame φ (q.symm x))
  let L (x : S) : ({i // φ.weight i < 0} → ℝ) →L[ℝ] K := (L₀ x).codRestrict K (hmem x)
  have hL (x : S) (c : {i // φ.weight i < 0} → ℝ) :
      (L x c : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm x) (hX.unstableFrame φ (q.symm x) c) :=
    ContinuousLinearMap.coe_codRestrict_apply _ _ _ _
  -- The family `L₀` is continuous, by the continuity of the frame along the unstable set.
  have hL₀c : Continuous L₀ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨hxt, h₁, -, -, h₄⟩ := hS x.property
    have h := IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame (hX := hX) hφ
      hfM (contMDiffAt_of_mem_maximalAtlas hq1 h₁) (hXg ▸ h₄)
    rw [hXg] at h
    have hcomp : ContinuousAt (fun x : S ↦ q.symm x) x :=
      (q.continuousAt_symm hxt).comp continuous_subtypeVal.continuousAt
    have h' := h.comp (f := fun x : S ↦ q.symm x) (s := Set.univ) hcomp.continuousWithinAt
      (fun y _ ↦ (hS y.property).2.2.2.2)
    convert (continuousWithinAt_univ _ _).1 h' using 1
    funext y
    ext c
    simp [L₀, mvfderiv, NormedSpace.fromTangentSpace_apply]
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`
    rfl
  have hLc : Continuous L := by
    refine (K.subtypeₗᵢ.postcomp (E := {i // φ.weight i < 0} → ℝ)
      (σ₁₂ := RingHom.id ℝ)).isometry.isUniformInducing.isInducing.continuous_iff.2 ?_
    convert hL₀c using 1
    funext x
    ext c
    exact hL x c
  have hinj (x : S) : Function.Injective (L x) := by
    obtain ⟨-, h₁, -, -, h₄⟩ := hS x.property
    intro a b hab
    have h := congrArg Subtype.val hab
    rw [hL, hL] at h
    exact IsAdaptedPseudoGradient.injective_unstableFrame_of_mem (hX := hX) hφ hfM (hXg ▸ h₄)
      ((isInvertible_mfderiv_chart hq1 h₁).injective h)
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hwρ
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1
    ((Submodule.convex K).inter (convex_ball 0 ρ)).isPreconnected
  have hp0' : ‖q p‖ < ρ := by rwa [hp0, norm_zero]
  have hPp : P (q p) = 0 := by rw [hp0, map_zero]
  set Kp := unstableSetChartKerEquiv g hf hn hq hρq hU hpq hp0' hPp
  set Kw := unstableSetChartKerEquiv g hf hn hq hρq hU hw hwρ hPw
  have hsymm0 : q.symm 0 = p := by rw [← hp0, q.left_inv hpq]
  have h := Orientation.map_eq_map_of_continuous hLc hinj
    (x₀ := ⟨0, K.zero_mem, by simpa using hρ⟩) (x₁ := ⟨q w, hPw, by simpa using hwρ⟩)
    (S := (unstableSetFrameEquiv g hf hXg hfM hφ hpp).trans Kp)
    (T := (unstableSetFrameEquiv g hf hXg hfM hφ hwW).trans Kw)
    (LinearMap.ext fun c ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.coe_coe, hL, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        coe_unstableSetChartKerEquiv_apply, coe_unstableSetFrameEquiv_apply]
      dsimp only
      rw [hsymm0])
    (LinearMap.ext fun c ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.coe_coe, hL, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        coe_unstableSetChartKerEquiv_apply, coe_unstableSetFrameEquiv_apply]
      dsimp only
      rw [q.left_inv hw])
    hι o
  rw [unstableSetBoxChartEquiv_def, ← Orientation.map_trans, ← LinearEquiv.trans_assoc,
    Orientation.map_trans _ _ o, ← h, ← Orientation.map_trans, LinearEquiv.trans_assoc]
  congr 2
  ext c
  -- both sides are vectors of `E`, through the identifications `LinearEquiv.ofEq`
  change ((Kp.symm (Kp (unstableSetFrameEquiv g hf hXg hfM hφ hpp c)) : _) : E) =
    (unstableSetFrameEquiv g hf hXg hfM hφ hpp c : E)
  rw [LinearEquiv.symm_apply_apply]

/-- **The orientations of an unstable manifold are those of the unstable frame.** Let `X` be an
adapted pseudo-gradient of the Morse function `f` whose flow is the negative gradient flow, `p` a
critical point, `φ` a Morse chart at `p` in which `X` is linear, and `o` an orientation of the
coordinates of negative weight of `φ`. Orient `unstableTangent g hf p` by the image of `o` under
the inverse of `SymplecticGeometry.unstableTangentChartEquiv`. Then at every point `z` of the
unstable set of `p`, the orientation `SymplecticGeometry.unstableSetOrientation` of the unstable
manifold is the image of `o` under the unstable frame `hX.unstableFrame φ z`. -/
theorem unstableSetOrientation_eq_map_unstableSetFrameEquiv
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) :
    unstableSetOrientation g hf hp
        (Orientation.map _ (unstableTangentChartEquiv g hf hp φ).symm o) hz =
      Orientation.map _ (unstableSetFrameEquiv g hf hXg hfM hφ hz) o := by
  obtain ⟨q, P, ρ, hq, hpq, hp0, hρ, hρq, hU⟩ :=
    exists_mem_maximalAtlas_closedBall_unstableSet_negGradientFlow_iff (g := g) (hf := hf) hp
  obtain ⟨T, hT⟩ := Filter.eventually_atBot.1
    ((negGradientFlow g hf).eventually_atBot_mem_source_norm_lt_of_mem_unstableSet hz hpq hp0 hρ)
  have hpp : p ∈ (negGradientFlow g hf).unstableSet p :=
    Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hp.mem_criticalPoints)
  have hzT := Flow.isInvariant_unstableSet _ p T hz
  have hPT := apply_chart_eq_zero_of_mem_unstableSet hU hzT (hT T le_rfl).1 (hT T le_rfl).2.le
  have h := orientationMap_unstableSetOrientation g hf hp
    (Orientation.map _ (unstableTangentChartEquiv g hf hp φ).symm o) hz le_rfl hq hρq hU hpq hp0 hT
  apply (Orientation.map _ ((unstableSetTangentEquiv g hf p T z).trans
    (unstableSetBoxChartEquiv g hf le_rfl hq hρq hU hpq hp0 (hT T le_rfl).1 (hT T le_rfl).2
      hPT))).injective
  rw [h, Orientation.map_trans, orientationMap_unstableSetTangentEquiv_unstableSetFrameEquiv,
    orientationMap_unstableSetBoxChartEquiv_unstableSetFrameEquiv g hf hXg hfM hφ le_rfl hq hρq hU
      hpq hp0 hpp (hT T le_rfl).1 (hT T le_rfl).2 hPT hzT
      ((Fintype.card_fin _).trans φ.finrank_negativeWeight_fun.symm),
    unstableSetFrameEquiv_self_trans_ofEq g hf hXg hfM hφ hp hpp]
  rfl

end SymplecticGeometry

namespace TauCeti.IsAdaptedPseudoGradient

open SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The orientations of the unstable manifolds of an adapted negative gradient.** If `-∇f` is an
adapted pseudo-gradient of the Morse function `f` for the metric `g`, with any proof `hX`, and
`𝔬` is orientation data for it, then at each critical point `p` and each point `z` of the
unstable set of `p`, the orientation `SymplecticGeometry.unstableSetOrientation` of the unstable
manifold, for the orientation of `unstableTangent g hf p` that
`SymplecticGeometry.unstableTangentChartEquiv` matches with `𝔬.orientation p`, is the image of
`𝔬.orientation p` under the unstable frame `hX.unstableFrame (𝔬.chart p) z`. -/
theorem unstableSetOrientation_eq_map_unstableSetFrameEquiv
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hfM : IsMorse 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (p : criticalPoints 𝓘(ℝ, E) f)
      {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p),
      unstableSetOrientation g hf
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (𝔬.chart p)).symm (𝔬.orientation p))
          hz =
        Orientation.map _ (unstableSetFrameEquiv g hf (hX.flow_eq_negGradientFlow hf) hfM
          (𝔬.coord_mfderiv_chart p) hz) (𝔬.orientation p) := by
  intro hX 𝔬 p z hz
  exact SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv g hf
    (hX.flow_eq_negGradientFlow hf) hfM (𝔬.coord_mfderiv_chart p) _ (𝔬.orientation p) hz

end TauCeti.IsAdaptedPseudoGradient

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The orientations of the unstable manifolds for a metric Euclidean in Morse charts.** If the
metric `g` is Euclidean in a Morse chart at each critical point of the smooth Morse function `f`,
then `-∇f` is an adapted pseudo-gradient (`TauCeti.isAdaptedPseudoGradient_neg_mgradient`), and
for orientation data `𝔬` of it, at each critical point `p` and each point `z` of the unstable set
of `p`, the orientation `SymplecticGeometry.unstableSetOrientation` of the unstable manifold, for
the orientation of `unstableTangent g hf₂ p` that `SymplecticGeometry.unstableTangentChartEquiv`
matches with `𝔬.orientation p`, is the image of `𝔬.orientation p` under the unstable frame in
the Morse chart `𝔬.chart p`. -/
theorem unstableSetOrientation_eq_map_unstableSetFrameEquiv_of_isEuclidean
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfM : IsMorse 𝓘(ℝ, E) f)
    (hφ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (p : criticalPoints 𝓘(ℝ, E) f)
      {z : M} (hz : z ∈ (negGradientFlow g hf₂).unstableSet p),
      unstableSetOrientation g hf₂
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf₂
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (𝔬.chart p)).symm
            (𝔬.orientation p)) hz =
        Orientation.map _ (unstableSetFrameEquiv g hf₂
          ((isAdaptedPseudoGradient_neg_mgradient hf hφ).flow_eq_negGradientFlow hf₂) hfM
          (𝔬.coord_mfderiv_chart p) hz) (𝔬.orientation p) :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (isAdaptedPseudoGradient_neg_mgradient hf hφ).unstableSetOrientation_eq_map_unstableSetFrameEquiv
    hf₂ hfM

end SymplecticGeometry

end
