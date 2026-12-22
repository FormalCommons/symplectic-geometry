/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Dynamics.Flow.LevelCrossing
public import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Topology.MetricSpace.Lipschitz
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Level-crossing times of the negative gradient flow, read in a box chart

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of a `C²` function
`f` on a compact manifold, and `a` a value. This file shows that the time
`Flow.levelCrossingTime φ f a` at which an orbit crosses the level `{f = a}` is `C^n`, when `f` is
`C^(n+1)` and `1 ≤ n`, at every point that is not critical and whose orbit meets the level, and
hence that it is Lipschitz on a closed ball around each such point when read in a box chart `B`
at a critical point through `B.read : B.stable × B.unstable → M`, `(x, y) ↦ B.q.symm (x + y)`.

These are the crossing times `ℓ±` of the levels `a±` above and below the critical point which
turn the box time of a glued orbit into its transit time between the levels: for an orbit that
meets the level, `Flow.levelCrossingTime_flow` gives `ℓ (φ t x) = ℓ x - t`, so the time from the
level `a⁺` to the level `a⁻` along the orbit of `x` is `t + ℓ⁻ (φ t x) - ℓ⁺ x` for every `t`, and
for an unbroken trajectory it is the transit time of
`SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime`.

## Main results

* `SymplecticGeometry.contMDiffAt_levelCrossingTime_negGradientFlow`: the crossing time is `C^n`
  for a `C^(n+1)` function, `1 ≤ n`, at a point that is not critical and whose orbit meets the
  level.
* `SymplecticGeometry.NegGradientBoxChart.eventually_addL_mem_target`: small boxes of
  `B.stable × B.unstable` lie, through `(x, y) ↦ x + y`, in the target of the chart of `B`.
* `SymplecticGeometry.NegGradientBoxChart.stableEquivRange`,
  `SymplecticGeometry.NegGradientBoxChart.unstableEquivKer`: the stable and unstable subspaces
  at `c` identified with the range and the kernel of `P` in the model space; through them,
  `B.addL` is the decomposition of `E` along `P`
  (`SymplecticGeometry.NegGradientBoxChart.addL_apply_eq_prodEquivOfIsCompl`), so a point read in
  `B.stable × B.unstable` or in `range P × ker P` is the same point of `M`
  (`SymplecticGeometry.NegGradientBoxChart.read_eq_symm_add`).
* `SymplecticGeometry.NegGradientBoxChart.readStable`: the stable coordinate of a point of `M`,
  `P (B.q x)` read back in `B.stable`; it recovers the stable part of a point read by the chart
  (`SymplecticGeometry.NegGradientBoxChart.readStable_read`) and is continuous on the source of
  the chart (`SymplecticGeometry.NegGradientBoxChart.continuousOn_readStable`).
* `SymplecticGeometry.NegGradientBoxChart.exists_lipschitzOnWith_comp_symm`: a map from `M` to a
  normed space that is `C¹` at a point of the target of a box chart is Lipschitz near it when read
  in that chart on `B.stable × B.unstable`, by `ContMDiffAt.exists_lipschitzOnWith_comp_symm`.
* `SymplecticGeometry.NegGradientBoxChart.exists_lipschitzOnWith_levelCrossingTime`: so is the
  crossing time, at a point that is not critical and whose orbit meets the level.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_lipschitzOnWith_levelCrossingTime`:
  with one constant and one radius around every point of a compact set of such points
  (`IsCompact.exists_forall_lipschitzOnWith_closedBall`).

## Implementation notes

The smoothness is that of `TauCeti.contMDiffAt_levelCrossingTime`
(`Geometry/Manifold/Flow/LevelCrossing.lean`), applied to `f` itself: near a point that is not
critical each orbit meets the level at most once
(`SymplecticGeometry.eventually_subsingleton_negGradientFlow_eq`), and
`df (-∇f) = -‖∇f‖² ≠ 0` on the level where the orbit crosses it. The Lipschitz bound is
`ContMDiffAt.exists_lipschitzOnWith_comp_symm`, by Mathlib's `ContDiffAt.exists_lipschitzOnWith`,
composed with the continuous linear map `(x, y) ↦ x + y`
(`SymplecticGeometry.NegGradientBoxChart.addL`).

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3,
  §1 (transversal sections).
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The crossing time of a level by the negative gradient flow is `C^n`** when `f` is
`C^(n+1)`, `1 ≤ n`, at a point `x` that is not a critical point of `f` and whose orbit meets the
level `{f = a}`. -/
theorem contMDiffAt_levelCrossingTime_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ∞} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : ℝ} {x : M}
    (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f) (hx : ∃ t, f (negGradientFlow g hf t x) = a) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (Flow.levelCrossingTime (negGradientFlow g hf) f a) x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  -- The crossing point is on the orbit of `x`, so it is not critical either: a critical point
  -- is a rest point, and flowing back from it would give `x` itself.
  set T := Flow.levelCrossingTime (negGradientFlow g hf) f a x
  have hyc : negGradientFlow g hf T x ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦ hxc <| by
    have hback := negGradientFlow_eq_self g hf h (-T)
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hback
    rwa [hback]
  exact contMDiffAt_levelCrossingTime hn (contMDiff_neg_mgradient hfn) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    (eventually_subsingleton_negGradientFlow_eq g hf hxc a) hx ((hfn.of_le le_self_add) _)
    (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 fun h ↦ hyc (mem_criticalPoints.2
      (mvfderiv_eq_zero_iff.1 h))).ne

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- The reading `tangentSpaceCastModel` of the stable subspace of a box chart is the range of its
projection `P`. -/
theorem map_stable : B.stable.map (tangentSpaceCastModel 𝓘(ℝ, E) c : _ →ₗ[ℝ] E) =
    LinearMap.range (B.P : E →ₗ[ℝ] E) := by
  ext v
  simp [Submodule.mem_map_equiv, mem_stable_iff]

/-- The reading `tangentSpaceCastModel` of the unstable subspace of a box chart is the kernel of
its projection `P`. -/
theorem map_unstable : B.unstable.map (tangentSpaceCastModel 𝓘(ℝ, E) c : _ →ₗ[ℝ] E) =
    LinearMap.ker (B.P : E →ₗ[ℝ] E) := by
  ext v
  simp [Submodule.mem_map_equiv, mem_unstable_iff]

/-- The stable subspace of a box chart, in the tangent space at the critical point, is identified
with the range of the projection `P` in the model space by `tangentSpaceCastModel`. -/
noncomputable def stableEquivRange [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    B.stable ≃L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E) :=
  (tangentSpaceCastModel 𝓘(ℝ, E) c).ofSubmodules _ _ B.map_stable

/-- The unstable subspace of a box chart, in the tangent space at the critical point, is identified
with the kernel of the projection `P` in the model space by `tangentSpaceCastModel`. -/
noncomputable def unstableEquivKer [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    B.unstable ≃L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E) :=
  (tangentSpaceCastModel 𝓘(ℝ, E) c).ofSubmodules _ _ B.map_unstable

@[simp]
theorem coe_stableEquivRange_apply [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (v : B.stable) :
    (B.stableEquivRange v : E) = tangentSpaceCastModel 𝓘(ℝ, E) c (v : TangentSpace 𝓘(ℝ, E) c) :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ _

@[simp]
theorem coe_stableEquivRange_symm_apply [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (v : LinearMap.range (B.P : E →ₗ[ℝ] E)) :
    (B.stableEquivRange.symm v : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (v : E) :=
  ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ _

@[simp]
theorem coe_unstableEquivKer_apply [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (v : B.unstable) :
    (B.unstableEquivKer v : E) = tangentSpaceCastModel 𝓘(ℝ, E) c (v : TangentSpace 𝓘(ℝ, E) c) :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ _

@[simp]
theorem coe_unstableEquivKer_symm_apply [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (v : LinearMap.ker (B.P : E →ₗ[ℝ] E)) :
    (B.unstableEquivKer.symm v : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (v : E) :=
  ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ _

/-- A pair of a stable and an unstable vector at the critical point is read by the chart of a box
chart as the sum, in the model space, of their images in the range and the kernel of `P`. -/
theorem addL_apply_eq_add [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (x : B.stable × B.unstable) :
    B.addL x = (B.stableEquivRange x.1 : E) + B.unstableEquivKer x.2 := by
  simp [addL_apply]

/-- The map `B.addL` from `B.stable × B.unstable` to the model space is the decomposition
`range P × ker P ≃ E` of the projection `P`, after the identifications `stableEquivRange` and
`unstableEquivKer`. -/
theorem addL_apply_eq_prodEquivOfIsCompl
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (x : B.stable × B.unstable) :
    B.addL x = Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P)
      (B.stableEquivRange x.1, B.unstableEquivKer x.2) := by
  rw [Submodule.coe_prodEquivOfIsCompl', addL_apply_eq_add]

/-- The point of `M` that a box chart reads as `x ∈ B.stable × B.unstable` is the image, under the
inverse of the chart, of the sum in the model space of the images of `x.1` in the range and of
`x.2` in the kernel of `P`. -/
theorem read_eq_symm_add [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (x : B.stable × B.unstable) :
    B.read x = B.q.symm ((B.stableEquivRange x.1 : E) + B.unstableEquivKer x.2) := by
  rw [read_def, addL_apply_eq_add]

/-- The stable coordinate of a point `x` of `M` in a box chart: the vector of the stable subspace
at the critical point whose reading in the model space is the projection `P (B.q x)` of the chart
value of `x` onto the range of `P`. -/
noncomputable def readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (x : M) :
    B.stable :=
  B.stableEquivRange.symm ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩

theorem readStable_def [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (x : M) :
    B.readStable x = B.stableEquivRange.symm ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩ := (rfl)

/-- The stable coordinate of `x` in a box chart, as a vector of the tangent space at the critical
point, is the projection `P (B.q x)` read in that tangent space. -/
@[simp]
theorem coe_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (x : M) :
    (B.readStable x : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (B.P (B.q x)) := by
  rw [readStable_def, coe_stableEquivRange_symm_apply]

/-- The image of the stable coordinate of `x` in the range of `P` is the projection `P (B.q x)` of
the chart value of `x`. -/
@[simp]
theorem stableEquivRange_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (x : M) :
    B.stableEquivRange (B.readStable x) = ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩ := by
  rw [readStable_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The projection `P` of a box chart sends the sum `B.addL x` of a stable and an unstable vector
to the image of the stable vector `x.1` in the range of `P`. -/
theorem P_addL [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (x : B.stable × B.unstable) : B.P (B.addL x) = B.stableEquivRange x.1 := by
  have h1 : B.P (B.stableEquivRange x.1 : E) = B.stableEquivRange x.1 :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap B.isIdempotentElem_P)).1
      (B.stableEquivRange x.1).property
  have h2 : B.P (B.unstableEquivKer x.2 : E) = 0 := (B.unstableEquivKer x.2).property
  rw [addL_apply_eq_add, map_add, h1, h2, add_zero]

/-- **The stable coordinate inverts the reading of a box chart**: the point `B.read y` has stable
coordinate `y.1`, for every `y` whose sum `B.addL y` lies in the target of the chart `B.q`. -/
theorem readStable_read [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) : B.readStable (B.read y) = y.1 := by
  rw [readStable_def, ContinuousLinearEquiv.symm_apply_eq, read_def, B.q.right_inv hy]
  exact Subtype.ext (B.P_addL y)

/-- The stable coordinate of a box chart is continuous on the source of the chart `B.q`. -/
theorem continuousOn_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    ContinuousOn B.readStable B.q.source :=
  (B.stableEquivRange.symm.continuous.comp (B.P.continuous.subtype_mk
    fun _ ↦ LinearMap.mem_range_self _ _)).comp_continuousOn
    B.q.continuousOn

/-- **Small boxes lie in the target of a box chart**: for every small `δ > 0`, the point
`x.1 + x.2` of every `x` in the box `‖x.1‖, ‖x.2‖ ≤ δ` of `B.stable × B.unstable` lies in the
target of the chart `B.q`. -/
theorem eventually_addL_mem_target :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL x ∈ B.q.target := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have h0 : B.addL 0 ∈ B.q.target := by
    rw [map_zero, ← B.apply_self]
    exact B.q.map_source B.mem_source
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (B.addL.continuous.continuousAt.preimage_mem_nhds (B.q.open_target.mem_nhds h0))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx
  refine hrt (mem_ball_zero_iff.2 ?_)
  rw [Prod.norm_def]
  exact (max_le (mem_closedBall_zero_iff.1 hx.1) (mem_closedBall_zero_iff.1 hx.2)).trans_lt hδ.2

/-- **A `C¹` map read in a box chart is locally Lipschitz.** Let `B` be a box chart at `c` and
`x₀ ∈ B.stable × B.unstable` a point whose sum `B.addL x₀` lies in the target of the chart `B.q`.
If `h : M → F` is `C¹` at the point `B.read x₀` of `M`, then `x ↦ h (B.read x)` is Lipschitz on a
closed ball of positive radius around `x₀`. -/
theorem exists_lipschitzOnWith_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ {x₀ : B.stable × B.unstable}, B.addL x₀ ∈ B.q.target →
      ∀ {h : M → F}, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 h (B.read x₀) →
        ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K (fun x ↦ h (B.read x)) (closedBall x₀ r) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro x₀ hx₀ h hh
  simp_rw [read_def] at hh ⊢
  -- `h ∘ B.q.symm` is Lipschitz near `B.addL x₀`, and `B.addL` is Lipschitz.
  obtain ⟨K, t, ht, hK⟩ := hh.exists_lipschitzOnWith_comp_symm
    (IsManifold.maximalAtlas_subset_of_le one_le_two B.mem_maximalAtlas) hx₀
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (B.addL.continuous.continuousAt.preimage_mem_nhds ht)
  exact ⟨K * ‖B.addL‖₊, r / 2, half_pos hr, hK.comp B.addL.lipschitzWith.lipschitzOnWith
    fun _ hx ↦ hrt (closedBall_subset_ball (half_lt_self hr) hx)⟩

/-- **The crossing time of a level, read in a box chart, is locally Lipschitz.** Let `B` be a box
chart at `c` for the negative gradient flow `φ` of `f`, and `x₀ ∈ B.stable × B.unstable` a point
whose sum `B.addL x₀` lies in the target of the chart `B.q`, such that `B.read x₀` is not a
critical point of `f` and its orbit meets the level `{f = a}`. Then
`x ↦ Flow.levelCrossingTime φ f a (B.read x)` is Lipschitz on a closed ball of positive radius
around `x₀`. -/
theorem exists_lipschitzOnWith_levelCrossingTime {a : ℝ} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ {x₀ : B.stable × B.unstable}, B.addL x₀ ∈ B.q.target →
      B.read x₀ ∉ criticalPoints 𝓘(ℝ, E) f → (∃ t, f (negGradientFlow g hf t (B.read x₀)) = a) →
        ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K
          (fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a (B.read x))
          (closedBall x₀ r) := fun hx₀ hxc hx ↦
  B.exists_lipschitzOnWith_comp_symm hx₀
    (contMDiffAt_levelCrossingTime_negGradientFlow g hf le_rfl hf hxc hx)

/-- **The crossing time of a level, read in a box chart, is uniformly Lipschitz near a compact
set.** Let `K ⊆ B.stable × B.unstable` be compact, such that for every `x ∈ K` the sum
`x.1 + x.2` (`B.addL x`) lies in the target of the chart `B.q`, and `B.read x` is not a critical
point of `f` and its orbit meets the level `{f = a}`. Then there are a constant `C` and a radius
`ρ > 0` such that `x ↦ Flow.levelCrossingTime φ f a (B.read x)` is `C`-Lipschitz on the closed
ball of radius `ρ` around every point of `K`. -/
theorem exists_forall_lipschitzOnWith_levelCrossingTime (a : ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ K : Set (B.stable × B.unstable), IsCompact K → (∀ x ∈ K, B.addL x ∈ B.q.target) →
      (∀ x ∈ K, B.read x ∉ criticalPoints 𝓘(ℝ, E) f ∧
        ∃ t, f (negGradientFlow g hf t (B.read x)) = a) →
      ∃ C : ℝ≥0, ∃ ρ > 0, ∀ x₀ ∈ K, LipschitzOnWith C
        (fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a (B.read x))
        (closedBall x₀ ρ) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro K hK hKt hKc
  exact hK.exists_forall_lipschitzOnWith_closedBall fun x hx ↦
    B.exists_lipschitzOnWith_levelCrossingTime (hKt x hx) (hKc x hx).1 (hKc x hx).2

end NegGradientBoxChart

end SymplecticGeometry

end
